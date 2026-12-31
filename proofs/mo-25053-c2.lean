import OMAStatements.S_mo_25053_c2

open MeasureTheory Filter Topology AddCircle
open scoped ENNReal

namespace OMA.S_mo_25053_c2

private noncomputable abbrev μ : Measure X := haarAddCircle
private abbrev Coeffs := ℤ →₀ ℂ

/- 有限系数检验的含义。连续函数的三角多项式一致逼近可上移一个常数，
从而变成逐点上界。对紧集的示性函数，先用测度正则性得到连续上界。 -/

private lemma intC {E : Type} [NormedAddCommGroup E] {f : X → E} (h : Continuous f) :
    Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma poly_mean (c : Coeffs) : (∫ x, poly c x ∂μ) = c 0 := by
  have key (k : ℤ) : (∫ x : X, fourier k x ∂μ) = if k = 0 then 1 else 0 := by
    have h := congrFun (fourierCoeff_fourier (T := 1) k) 0
    simpa only [fourierCoeff, neg_zero, fourier_zero, one_smul, Pi.single_apply,
      eq_comm (a := (0 : ℤ))] using h
  simp only [poly, Finsupp.sum, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    smul_eq_mul]
  rw [integral_finsetSum c.support (f := fun i (x : X) => c i * fourier i x)
    (fun i _ => intC (by fun_prop))]
  simp_rw [integral_const_mul, key]
  by_cases h : c 0 = 0 <;> simp [h]

private lemma major_mean (c : Coeffs) (d : ℝ) :
    (∫ x, (poly c x).re + d ∂μ) = (c 0).re + d := by
  rw [integral_add (intC (f := fun x => (poly c x).re) (by fun_prop)) (integrable_const _)]
  have h : (∫ x, (poly c x).re ∂μ) = (∫ x, poly c x ∂μ).re :=
    integral_re (intC (poly c).continuous)
  simp [h, poly_mean]

private lemma major_iff {g : X → ℝ} (hg : Continuous g) (t : ℝ) :
    Majorized g t ↔ (∫ x, g x ∂μ) < t := by
  constructor
  · rintro ⟨c,d,ht,h⟩
    rw [← major_mean] at ht
    exact lt_of_le_of_lt (integral_mono (intC hg)
      (intC ((Complex.continuous_re.comp (poly c).continuous).add continuous_const)) h) ht
  intro h
  let d := (t - ∫ x, g x ∂μ) / 3
  have hd : 0 < d := by unfold d; linarith
  let G : C(X, ℂ) := ⟨fun x => (g x : ℂ), Complex.continuous_ofReal.comp hg⟩
  have hG : G ∈ closure (↑(Submodule.span ℂ (Set.range (@fourier 1))) : Set C(X, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, span_fourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨P,hP,hdP⟩ := Metric.mem_closure_iff.mp hG d hd
  obtain ⟨c,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hP
  have hb (x : X) : |g x - (poly c x).re| < d := by
    have hdist : dist (G x) (poly c x) < d :=
      (ContinuousMap.dist_apply_le_dist x).trans_lt hdP
    rw [dist_eq_norm] at hdist
    exact (Complex.abs_re_le_norm (G x - poly c x)).trans_lt hdist
  refine ⟨c,d,?_,fun x => by linarith [(abs_lt.mp (hb x)).2]⟩
  rw [← major_mean]
  calc
    _ ≤ ∫ x, g x + 2 * d ∂μ := integral_mono
      (intC (f := fun x => (poly c x).re + d) (by fun_prop))
      (intC (f := fun x => g x + 2 * d) (by fun_prop))
      (fun x => by linarith [(abs_lt.mp (hb x)).1])
    _ < t := by
      rw [integral_add (intC hg) (integrable_const _)]
      simp only [integral_const, probReal_univ, one_smul]
      unfold d
      linarith

private lemma major_set {s : Set X} (hs : IsCompact s) {t : ℝ} (ht : 0 < t) :
    Majorized (s.indicator (fun _ => 1)) t ↔ μ s < ENNReal.ofReal t := by
  constructor
  · rintro ⟨c,d,hcd,h⟩
    rw [← major_mean] at hcd
    refine lt_of_le_of_lt (Integrable.measure_le_integral
      (intC (f := fun x => (poly c x).re + d) (by fun_prop)) ?_ ?_)
      ((ENNReal.ofReal_lt_ofReal_iff ht).mpr hcd)
    · exact .of_forall (fun x => le_trans (Set.indicator_nonneg (fun _ _ => zero_le_one) x) (h x))
    · intro x hx
      simpa only [Set.indicator_of_mem hx] using h x
  intro h
  rw [hs.measure_eq_biInf_integral_hasCompactSupport μ] at h
  simp only [iInf_lt_iff, exists_prop] at h
  obtain ⟨f,hf,_,he,hn,hft⟩ := h
  obtain ⟨c,d,hcd,hf'⟩ := (major_iff hf t).mpr ((ENNReal.ofReal_lt_ofReal_iff ht).mp hft)
  refine ⟨c,d,hcd,fun x => le_trans ?_ (hf' x)⟩
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx, he hx]; exact le_rfl
  · rw [Set.indicator_of_notMem hx]; exact hn x

variable {p : ℕ} [Fact (1 ≤ (p : ℝ≥0∞))]

private noncomputable def embed (p : ℕ) [Fact (1 ≤ (p : ℝ≥0∞))] (c : Coeffs) :
    Lp ℂ p μ := ContinuousMap.toLp p μ ℂ (poly c)

private lemma embed_ae (c : Coeffs) : ⇑(embed p c) =ᵐ[μ] poly c :=
  ContinuousMap.coeFn_toLp μ (poly c)

private lemma dense_poly (f : Lp ℂ p μ) {d : ℝ} (hd : 0 < d) :
    ∃ c : Coeffs, dist f (embed p c) < d := by
  have h : f ∈ closure (↑(Submodule.span ℂ (Set.range (@fourierLp 1 _ p _))) :
      Set (Lp ℂ p μ)) := by
    rw [← Submodule.topologicalClosure_coe, span_fourierLp_closure_eq_top (by simp)]
    exact Submodule.mem_top
  obtain ⟨g,hg,hfg⟩ := Metric.mem_closure_iff.mp h d hd
  obtain ⟨c,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
  refine ⟨c,?_⟩
  simpa only [embed, poly, Finsupp.sum, map_sum, map_smul, fourierLp] using hfg

private lemma major_input (hp : 1 ≤ p) (c : Coeffs) {d : ℝ} (hd : 0 < d) :
    Majorized (fun x => ‖poly c x‖ ^ p) (d ^ p) ↔ ‖embed p c‖ < d := by
  have hn : p ≠ 0 := by omega
  have h : ‖embed p c‖ ^ p = ∫ x, ‖poly c x‖ ^ p ∂μ := by
    rw [Lp.norm_def, eLpNorm_congr_ae (embed_ae c),
      toReal_eLpNorm (poly c).continuous.aestronglyMeasurable,
      lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by simp)
        (poly c).continuous.aestronglyMeasurable]
    simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
    exact Real.rpow_inv_natCast_pow (integral_nonneg fun _ => by positivity) hn
  rw [major_iff (g := fun x => ‖poly c x‖ ^ p) (by fun_prop), ← h, pow_lt_pow_iff_left₀
    (norm_nonneg _) hd.le hn]

/- 每个频率的特征值是两个单位复数的中点。中点位于开单位圆盘内，
或者两点相等。后一种情况下，幂收敛要求共同的值为 1。 -/

private lemma char_add (k : ℤ) (x y : X) :
    fourier k (x + y) = fourier k x * fourier k y := by
  simp only [fourier_apply, smul_add, toCircle_add, Circle.coe_mul]

private lemma char_eq (k : ℤ) (x y : X) :
    fourier k x = fourier k y ↔ k • x = k • y := by
  constructor
  · intro h
    exact injective_toCircle one_ne_zero (Subtype.ext h)
  · intro h; rw [fourier_apply, fourier_apply, h]

private lemma char_norm (k : ℤ) (x : X) : ‖fourier k x‖ = 1 :=
  Circle.norm_coe _

private lemma iter_succ (a b : X) (f : X → ℂ) (n : ℕ) (x : X) :
    (T (K := ℂ) a b)^[n+1] f x = ((T (K := ℂ) a b)^[n] f (x+a) + (T (K := ℂ) a b)^[n] f (x+b)) / 2 := by
  rw [Function.iterate_succ_apply']; rfl

private lemma iter_char (a b : X) (k : ℤ) (n : ℕ) (x : X) :
    (T (K := ℂ) a b)^[n] (fourier k) x = phase a b k ^ n * fourier k x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iter_succ, ih, ih, char_add, char_add, pow_succ]
    unfold phase
    ring

private lemma iter_poly (a b : X) (c : Coeffs) (n : ℕ) (x : X) :
    (T (K := ℂ) a b)^[n] (poly c) x = wave a b c n x := by
  induction n generalizing x with
  | zero => simp [wave, poly, Finsupp.sum]
  | succ n ih =>
    rw [iter_succ, ih, ih]
    simp only [wave, Finsupp.sum, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [char_add, char_add, pow_succ]
    unfold phase
    ring

private lemma wave_compact (a b : X) (c : Coeffs) (N : ℕ) (r : ℝ) :
    IsCompact {x | ∃ n : ℕ, n ≤ N ∧ r ≤ ‖wave a b c n x‖} := by
  have hc (n : ℕ) : Continuous (wave a b c n) := by
    unfold wave Finsupp.sum
    fun_prop
  have h := (Set.finite_Iic N).isClosed_biUnion
    (f := fun n => {x | r ≤ ‖wave a b c n x‖})
    (fun i _ => isClosed_le continuous_const (hc i).norm)
  apply IsClosed.isCompact
  convert h using 1
  ext x
  simp

private lemma necessary_freq {a b : X}
    (h : ∀ f : X → ℂ, MemLp f p μ →
      ∀ᵐ x ∂μ, ∃ L : ℂ, Tendsto (fun n => (T (K := ℂ) a b)^[n] f x) atTop (𝓝 L)) :
    ∀ k : ℤ, k • a = k • b → k • a = 0 := by
  intro k hk
  obtain ⟨x,L,hL⟩ := (h (fourier k) (ContinuousMap.memLp μ ℂ _)).exists
  have he : phase a b k = fourier k a := by
    rw [phase, ← (char_eq k a b).mpr hk]; ring
  simp only [iter_char, he] at hL
  have hn : ‖L‖ = 1 := by
    apply tendsto_nhds_unique hL.norm
    simp only [norm_mul, norm_pow, char_norm, one_pow, one_mul]
    exact tendsto_const_nhds
  have hl : L ≠ 0 := by intro h0; simp [h0] at hn
  have hshift := hL.comp (tendsto_add_atTop_nat 1)
  simp only [Function.comp_def, pow_succ, mul_right_comm _ (fourier k a)] at hshift
  have heq : L = L * fourier k a := tendsto_nhds_unique hshift (hL.mul_const _)
  have h1 : fourier k a = 1 := mul_left_cancel₀ hl (heq.symm.trans (mul_one L).symm)
  simpa only [smul_zero] using (char_eq k a 0).mp (h1.trans (fourier_eval_zero k).symm)

private lemma poly_limit {a b : X} (h : ∀ k : ℤ, k • a = k • b → k • a = 0)
    (c : Coeffs) (x : X) :
    ∃ L : ℂ, Tendsto (fun n => (T (K := ℂ) a b)^[n] (poly c) x) atTop (𝓝 L) := by
  have hpow (k : ℤ) : ∃ z : ℂ, Tendsto (fun n : ℕ => phase a b k ^ n) atTop (𝓝 z) := by
    by_cases he : fourier k a = fourier k b
    · have ho : fourier k a = 1 := by
        rw [← fourier_eval_zero (T := 1) k, char_eq, smul_zero]
        exact h k ((char_eq k a b).mp he)
      have h1 : phase a b k = 1 := by rw [phase, ← he, ho]; norm_num
      exact ⟨1, by simp [h1]⟩
    · refine ⟨0, tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_⟩
      have hm := (norm_midpoint_lt_iff ((char_norm k a).trans (char_norm k b).symm)).mpr he
      rw [char_norm, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat, one_div, ← div_eq_inv_mul] at hm
      exact hm
  choose z hz using hpow
  refine ⟨∑ k ∈ c.support, c k * z k * fourier k x, ?_⟩
  simp only [iter_poly, wave, Finsupp.sum]
  exact tendsto_finsetSum _ (fun k _ => ((hz k).const_mul _).mul_const _)

/- 每次迭代只用有限个平移，所以一次几乎处处收敛的子列抽取即可
处理所有次数。严格超水平集给出测度的下半连续性。 -/

private lemma shift_ae {P : X → Prop} (h : ∀ᵐ x ∂μ, P x) (a : X) :
    ∀ᵐ x ∂μ, P (x + a) :=
  (measurePreserving_add_right μ a).quasiMeasurePreserving.tendsto_ae.eventually h

private lemma iter_congr (a b : X) {f g : X → ℂ} (h : f =ᵐ[μ] g) :
    ∀ᵐ x ∂μ, ∀ n : ℕ, (T (K := ℂ) a b)^[n] f x = (T (K := ℂ) a b)^[n] g x := by
  rw [ae_all_iff]
  intro n
  induction n with
  | zero => exact h
  | succ n ih =>
    filter_upwards [shift_ae ih a, shift_ae ih b] with x h1 h2
    rw [iter_succ, iter_succ, h1, h2]

private lemma iter_linear (a b : X) {f g u : X → ℂ} (t : ℂ)
    (h : ∀ᵐ x ∂μ, u x = g x + t * f x) :
    ∀ᵐ x ∂μ, ∀ n : ℕ,
      (T (K := ℂ) a b)^[n] u x = (T (K := ℂ) a b)^[n] g x + t * (T (K := ℂ) a b)^[n] f x := by
  rw [ae_all_iff]
  intro n
  induction n with
  | zero => exact h
  | succ n ih =>
    filter_upwards [shift_ae ih a, shift_ae ih b] with x h1 h2
    rw [iter_succ, iter_succ, iter_succ, h1, h2]
    ring

private lemma iter_limit (a b : X) {f : ℕ → X → ℂ} {g : X → ℂ}
    (h : ∀ᵐ x ∂μ, Tendsto (fun i => f i x) atTop (𝓝 (g x))) :
    ∀ᵐ x ∂μ, ∀ n : ℕ, Tendsto (fun i => (T (K := ℂ) a b)^[n] (f i) x) atTop
      (𝓝 ((T (K := ℂ) a b)^[n] g x)) := by
  rw [ae_all_iff]
  intro n
  induction n with
  | zero => exact h
  | succ n ih =>
    filter_upwards [shift_ae ih a, shift_ae ih b] with x h1 h2
    simp only [iter_succ]
    exact (h1.add h2).div_const _

private def bad (a b : X) (r : ℝ) (f : X → ℂ) : Set X :=
  {x | ∃ n : ℕ, r < ‖(T (K := ℂ) a b)^[n] f x‖}

private lemma closed_bad (a b : X) (r : ℝ) (e : ℝ≥0∞) :
    IsClosed {f : Lp ℂ p μ | μ (bad a b r f) ≤ e} := by
  apply IsSeqClosed.isClosed
  intro f g hf hfg
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hfg).exists_seq_tendsto_ae
  let S (i : ℕ) : Set X := {x | ∀ j ≥ i, x ∈ bad a b r (f (φ j))}
  have hm : Monotone S := fun _ _ hij _ hx k hk => hx k (hij.trans hk)
  change μ (bad a b r g) ≤ e
  calc
    _ ≤ μ (⋃ i, S i) := by
      apply measure_mono_ae
      filter_upwards [iter_limit a b hφ] with x hx
      rintro ⟨n,hn⟩
      obtain ⟨i,hi⟩ := eventually_atTop.1 ((hx n).norm.eventually (lt_mem_nhds hn))
      exact Set.mem_iUnion.mpr ⟨i,fun j hj => ⟨n,hi j hj⟩⟩
    _ ≤ e := by
      rw [hm.measure_iUnion]
      exact iSup_le fun i => (measure_mono (show S i ⊆ bad a b r (f (φ i))
        from fun _ hx => hx i le_rfl)).trans (hf (φ i))

omit [Fact (1 ≤ (p : ℝ≥0∞))] in
private lemma tail_small (a b : X) (f : Lp ℂ p μ)
    (h : ∀ᵐ x ∂μ, ∃ C : ℝ, ∀ n : ℕ, ‖(T (K := ℂ) a b)^[n] f x‖ ≤ C)
    {e : ℝ≥0∞} (he : 0 < e) : ∃ m : ℕ, μ (bad a b m f) < e := by
  let S (m : ℕ) := bad a b m f
  have hm : Antitone S := by
    intro i j hij x hx
    obtain ⟨n,hn⟩ := hx
    exact ⟨n,lt_of_le_of_lt (by exact_mod_cast hij) hn⟩
  have hmeas (n : ℕ) : Measurable ((T (K := ℂ) a b)^[n] f) := by
    induction n with
    | zero => exact (Lp.stronglyMeasurable f).measurable
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      unfold T
      fun_prop
  have hs (m : ℕ) : NullMeasurableSet (S m) μ := by
    apply MeasurableSet.nullMeasurableSet
    unfold S bad
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun n => measurableSet_lt measurable_const (hmeas n).norm
  have hz : μ (⋂ i, S i) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [h] with x hx
    obtain ⟨C,hC⟩ := hx
    obtain ⟨m,hm⟩ := exists_nat_gt C
    intro hx
    obtain ⟨n,hn⟩ := Set.mem_iInter.mp hx m
    exact hn.not_ge ((hC n).trans hm.le)
  rw [hm.measure_iInter hs ⟨0,measure_ne_top μ _⟩] at hz
  exact iInf_lt_iff.mp (hz.trans_lt he)

/-- 用 Baire 定理把各个函数的几乎处处有界性变为零点附近统一的测度控制。 -/
private lemma necessary_test {a b : X} (hp : 1 ≤ p)
    (h : ∀ f : X → ℂ, MemLp f p μ →
      ∀ᵐ x ∂μ, ∃ C : ℝ, ∀ n : ℕ, ‖(T (K := ℂ) a b)^[n] f x‖ ≤ C) :
    FourierTest p a b := by
  intro r ε hr he
  let e := ENNReal.ofReal (ε / 3)
  have he' : 0 < e := ENNReal.ofReal_pos.mpr (by positivity)
  let S (m : ℕ) := {f : Lp ℂ p μ | μ (bad a b m f) ≤ e}
  have hcov : ⋃ m, S m = Set.univ := by
    apply Set.eq_univ_of_forall
    intro f
    obtain ⟨m,hm⟩ := tail_small a b f (h f (Lp.memLp f)) he'
    exact Set.mem_iUnion.mpr ⟨m,hm.le⟩
  obtain ⟨m,g,hg⟩ := nonempty_interior_of_iUnion_of_closed (f := S)
    (fun m => closed_bad a b (m : ℝ) e) hcov
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hg)
  have hg' : μ (bad a b m g) ≤ e := show g ∈ S m from interior_subset hg
  let t : ℝ := (2 * m + 1) / r
  have ht : 0 < t := by unfold t; positivity
  have htr : 2 * (m : ℝ) < t * r := by
    unfold t
    rw [div_mul_cancel₀ _ hr.ne']
    linarith
  have hd : 0 < ρ / t := div_pos hρ ht
  refine ⟨ρ / t,hd,?_⟩
  intro c N hc
  have hc' := (major_input hp c hd).mp hc
  let u := g + (t : ℂ) • embed p c
  have hu : μ (bad a b m u) ≤ e := by
    apply hball
    rw [Metric.mem_ball]
    unfold u
    rw [dist_self_add_left, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le, mul_comm]
    exact (lt_div_iff₀ ht).mp hc'
  have hl : ∀ᵐ x ∂μ, u x = g x + (t : ℂ) * poly c x := by
    filter_upwards [Lp.coeFn_add g ((t : ℂ) • embed p c), Lp.coeFn_smul (t : ℂ) (embed p c),
      embed_ae (p := p) c] with x hx hy hz
    change (g + (t : ℂ) • embed p c) x = _
    rw [hx, Pi.add_apply, hy, Pi.smul_apply, hz, smul_eq_mul]
  apply (major_set (wave_compact a b c N r) he).mpr
  calc
    _ ≤ μ (bad a b m u ∪ bad a b m g) := by
      apply measure_mono_ae
      filter_upwards [iter_linear a b (t : ℂ) hl] with x hx
      rintro ⟨n,_,hn⟩
      by_cases h1 : (m : ℝ) < ‖(T (K := ℂ) a b)^[n] u x‖
      · exact Or.inl ⟨n,h1⟩
      refine Or.inr ⟨n,?_⟩
      have h2 := norm_sub_le ((T (K := ℂ) a b)^[n] u x) ((T (K := ℂ) a b)^[n] g x)
      rw [hx n, add_sub_cancel_left, iter_poly, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht.le] at h2
      rw [hx n, iter_poly] at h1
      linarith [not_lt.mp h1, mul_le_mul_of_nonneg_left hn ht.le]
    _ ≤ e + e := (measure_union_le _ _).trans (add_le_add hu hg')
    _ < ENNReal.ofReal ε := by
      unfold e
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact (ENNReal.ofReal_lt_ofReal_iff he).mpr (by linarith)

/-- 对有限波列的统一估计，先令截断长度趋向无穷，再用闭性传到整个 L^p。 -/
private lemma maximal {a b : X} (hp : 1 ≤ p) (h : FourierTest p a b)
    {r ε : ℝ} (hr : 0 < r) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : Lp ℂ p μ, ‖f‖ < δ → μ (bad a b r f) ≤ ENNReal.ofReal ε := by
  obtain ⟨δ,hd,hδ⟩ := h r ε hr he
  have hpoly (c : Coeffs) (hc : ‖embed p c‖ < δ) :
      μ (bad a b r (embed p c)) ≤ ENNReal.ofReal ε := by
    let S (N : ℕ) := {x | ∃ n : ℕ, n ≤ N ∧ r ≤ ‖wave a b c n x‖}
    have hm : Monotone S := by
      intro i j hij x hx
      obtain ⟨n,hn,hx⟩ := hx
      exact ⟨n,hn.trans hij,hx⟩
    calc
      _ ≤ μ (⋃ N, S N) := by
        apply measure_mono_ae
        filter_upwards [iter_congr a b (embed_ae (p := p) c)] with x hx
        rintro ⟨n,hn⟩
        rw [hx n, iter_poly] at hn
        exact Set.mem_iUnion.mpr ⟨n,n,le_rfl,hn.le⟩
      _ ≤ ENNReal.ofReal ε := by
        rw [hm.measure_iUnion]
        exact iSup_le fun N => ((major_set (wave_compact a b c N r) he).mp
          (hδ c N ((major_input hp c hd).mpr hc))).le
  refine ⟨δ,hd,?_⟩
  intro f hf
  apply (closed_bad (p := p) a b r (ENNReal.ofReal ε)).closure_subset
  rw [Metric.mem_closure_iff]
  intro d hd'
  obtain ⟨c,hc⟩ := dense_poly f (lt_min hd' (sub_pos.mpr hf))
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hc
  refine ⟨embed p c,hpoly c ?_,h1⟩
  rw [dist_comm, dist_eq_norm] at h2
  linarith [norm_sub_norm_le (embed p c) f]

/-- 固定一个振幅，用三角多项式逼近并控制余项的所有迭代。
坏集的测度可任意小，再对可数个振幅取交即得几乎处处的 Cauchy 性质。 -/
private lemma sufficient {a b : X} (hp : 1 ≤ p)
    (hs : ∀ k : ℤ, k • a = k • b → k • a = 0) (ht : FourierTest p a b)
    (f : X → ℂ) (hf : MemLp f p μ) :
    ∀ᵐ x ∂μ, ∃ L : ℂ, Tendsto (fun n => (T (K := ℂ) a b)^[n] f x) atTop (𝓝 L) := by
  let good (η : ℝ) (x : X) := ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
    dist ((T (K := ℂ) a b)^[i] f x) ((T (K := ℂ) a b)^[j] f x) < η
  have block (η : ℝ) (hη : 0 < η) : ∀ᵐ x ∂μ, good η x := by
    rw [ae_iff]
    let A := {x | ¬good η x}
    change μ A = 0
    by_contra hA
    have ha := ENNReal.toReal_pos hA (measure_ne_top μ A)
    obtain ⟨δ,hδ,hmax⟩ := maximal hp ht (show 0 < η / 4 by positivity)
      (show 0 < (μ A).toReal / 2 by positivity)
    obtain ⟨c,hc⟩ := dense_poly (hf.toLp f) hδ
    let u := hf.toLp f - embed p c
    rw [dist_eq_norm] at hc
    have hu : ∀ᵐ x ∂μ, f x = poly c x + (1 : ℂ) * u x := by
      filter_upwards [Lp.coeFn_sub (hf.toLp f) (embed p c), hf.coeFn_toLp,
        embed_ae (p := p) c] with x h1 h2 h3
      unfold u
      rw [h1, Pi.sub_apply, h2, h3]
      ring
    have hsub : μ A ≤ μ (bad a b (η / 4) u) := by
      apply measure_mono_ae
      filter_upwards [iter_linear a b 1 hu] with x hx
      intro hbad
      by_contra hnot
      have hsmall (i : ℕ) : ‖(T (K := ℂ) a b)^[i] u x‖ ≤ η / 4 :=
        le_of_not_gt (fun hi => hnot ⟨i,hi⟩)
      obtain ⟨L,hL⟩ := poly_limit hs c x
      obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hL.cauchySeq (η / 2) (by positivity)
      apply hbad
      refine ⟨N,?_⟩
      intro i hi j hj
      rw [hx i, hx j, one_mul, one_mul]
      apply lt_of_le_of_lt (dist_add_add_le _ _ _ _)
      have hd := hN i hi j hj
      have hd' : dist ((T (K := ℂ) a b)^[i] u x) ((T (K := ℂ) a b)^[j] u x) ≤ η / 4 + η / 4 := by
        rw [dist_eq_norm]
        exact (norm_sub_le _ _).trans (add_le_add (hsmall i) (hsmall j))
      linarith
    have hle := hsub.trans (hmax u hc)
    have hlt : ENNReal.ofReal ((μ A).toReal / 2) < μ A :=
      (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (measure_ne_top μ A)).mpr (by linarith)
    exact hlt.not_ge hle
  have hall : ∀ᵐ x ∂μ, ∀ k : ℕ, good (1 / ((k : ℝ) + 1)) x :=
    ae_all_iff.mpr fun k => block _ (by positivity)
  filter_upwards [hall] with x hx
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε he
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt he
  obtain ⟨N,hN⟩ := hx k
  exact ⟨N,fun i hi j hj => (hN i hi j hj).trans hk⟩

/-- 整数频率上的限制等价于对差的阶作一次检验。 -/
private lemma freq_iff (a b : X) :
    (∀ k : ℤ, k • a = k • b → k • a = 0) ↔ addOrderOf (a - b) • a = 0 := by
  constructor
  · intro h
    have he := addOrderOf_nsmul_eq_zero (a - b)
    rw [smul_sub, sub_eq_zero] at he
    simpa only [natCast_zsmul] using h (addOrderOf (a - b)) (by simpa only [natCast_zsmul] using he)
  intro ha k hk
  have hd : (addOrderOf (a - b) : ℤ) ∣ k := by
    rw [addOrderOf_dvd_iff_zsmul_eq_zero, smul_sub, hk, sub_self]
  obtain ⟨j,rfl⟩ := hd
  rw [mul_comm, mul_smul, natCast_zsmul, ha, smul_zero]

/-- 在有限轨道上，所有迭代的模都不超过初值在该轨道上的最大模。 -/
private lemma finite_bound {a b : X} {m : ℕ} (hm : 0 < m)
    (ha : m • a = 0) (hb : m • b = 0) (f : X → ℂ) (x : X) :
    ∃ C : ℝ, ∀ n : ℕ, ‖(T (K := ℂ) a b)^[n] f x‖ ≤ C := by
  let F (i : Fin m × Fin m) := ‖f (x + i.1.val • a + i.2.val • b)‖
  obtain ⟨C,hC⟩ := (Set.finite_range F).bddAbove
  have hmod (y : X) (hy : m • y = 0) (i : ℕ) : (i % m) • y = i • y := by
    have he : i % m + m * (i / m) = i := Nat.mod_add_div i m
    calc
      _ = (i % m + m * (i / m)) • y := by
        rw [add_smul, mul_comm m, mul_smul, hy, smul_zero, add_zero]
      _ = i • y := by rw [he]
  have H (n i j : ℕ) : ‖(T (K := ℂ) a b)^[n] f (x + i • a + j • b)‖ ≤ C := by
    induction n generalizing i j with
    | zero =>
      have h := hC (Set.mem_range_self (f := F)
        (⟨i % m, Nat.mod_lt _ hm⟩, ⟨j % m, Nat.mod_lt _ hm⟩))
      simpa only [F, hmod a ha, hmod b hb, Function.iterate_zero_apply] using h
    | succ n ih =>
      rw [iter_succ, norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num : (0:ℝ) < 2),
        mul_two]
      apply (norm_add_le _ _).trans
      apply add_le_add
      · rw [show x + i • a + j • b + a = x + (i+1) • a + j • b by rw [succ_nsmul]; abel]
        exact ih (i+1) j
      · rw [show x + i • a + j • b + b = x + i • a + (j+1) • b by rw [succ_nsmul]; abel]
        exact ih i (j+1)
  exact ⟨C,fun n => by simpa using H n 0 0⟩

omit [Fact (1 ≤ (p : ℝ≥0∞))] in
private lemma real_iff_complex (a b : X) :
    (∀ f : X → ℝ, MemLp f p μ →
      ∀ᵐ x ∂μ, ∃ y : ℝ, Tendsto (fun n => (T (K := ℝ) a b)^[n] f x) atTop (𝓝 y)) ↔
    (∀ f : X → ℂ, MemLp f p μ →
      ∀ᵐ x ∂μ, ∃ y : ℂ, Tendsto (fun n => (T (K := ℂ) a b)^[n] f x) atTop (𝓝 y)) := by
  have hre (f : X → ℂ) (n : ℕ) (x : X) :
      ((T (K := ℂ) a b)^[n] f x).re =
        (T (K := ℝ) a b)^[n] (fun z => (f z).re) x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [iter_succ, Function.iterate_succ_apply']
      simp only [T, Complex.div_ofNat_re, Complex.add_re, ih]
  have him (f : X → ℂ) (n : ℕ) (x : X) :
      ((T (K := ℂ) a b)^[n] f x).im =
        (T (K := ℝ) a b)^[n] (fun z => (f z).im) x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [iter_succ, Function.iterate_succ_apply']
      simp only [T, Complex.div_ofNat_im, Complex.add_im, ih]
  constructor
  · intro h f hf
    filter_upwards [h (fun z => (f z).re) hf.re, h (fun z => (f z).im) hf.im]
      with x hx hy
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    refine ⟨u + v * Complex.I, ?_⟩
    have he (n : ℕ) : (T (K := ℂ) a b)^[n] f x =
        ((T (K := ℝ) a b)^[n] (fun z => (f z).re) x : ℂ) +
        ((T (K := ℝ) a b)^[n] (fun z => (f z).im) x : ℂ) * Complex.I := by
      rw [← hre, ← him, Complex.re_add_im]
    simp only [he]
    exact hu.ofReal.add (hv.ofReal.mul_const _)
  intro h f hf
  filter_upwards [h (fun z => (f z : ℂ)) hf.ofReal] with x hx
  obtain ⟨u,hu⟩ := hx
  refine ⟨u.re, ?_⟩
  have hlim := (Complex.continuous_re.tendsto u).comp hu
  simpa only [Function.comp_def, hre, Complex.ofReal_re] using hlim

end OMA.S_mo_25053_c2

open OMA.S_mo_25053_c2

theorem OMA.solution : type_of% @OMA.S_mo_25053_c2.main := by
  intro p hp a b
  rw [real_iff_complex]
  let : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨by exact_mod_cast hp⟩
  constructor
  · intro h
    rcases (Nat.eq_zero_or_pos (addOrderOf (a - b))) with h0 | hm
    · refine Or.inr ⟨h0, necessary_test hp ?_⟩
      intro f hf
      filter_upwards [h f hf] with x hx
      obtain ⟨L,hL⟩ := hx
      obtain ⟨C,hC⟩ := hL.norm.bddAbove_range
      exact ⟨C,fun n => hC (Set.mem_range_self n)⟩
    · exact Or.inl ⟨hm, (freq_iff a b).mp (necessary_freq h)⟩
  · rintro (⟨hm,ha⟩ | ⟨hm,ht⟩)
    · have hb := addOrderOf_nsmul_eq_zero (a - b)
      rw [smul_sub, sub_eq_zero] at hb
      apply sufficient hp ((freq_iff a b).mpr ha)
      exact necessary_test hp (fun f _ => .of_forall (finite_bound hm ha (hb.symm.trans ha) f))
    · exact sufficient hp ((freq_iff a b).mpr (by rw [hm, zero_smul])) ht
