import OMAStatements.S_mo_384689_c2

open OMA.S_mo_384689_c2 MeasureTheory Filter Topology Set
open scoped ContDiff

private theorem example1 :
    ∃ (a s : ℝ) (p : ℝ → ℝ) (u w : ℝ → Bool → ℝ → ℝ),
      0 < a ∧ 0 < s ∧ (∀ t, 0 ≤ p t) ∧ p 1 + p (-1) = 1 ∧
      (∀ ε : ℝ, 0 < ε → ∀ b : Bool,
        let speed : ℝ := if b then 1 else -1
        let inflow : ℝ := if b then 0 else 1
        ContDiff ℝ ⊤ (u ε b) ∧ ContDiff ℝ ⊤ (w ε b) ∧
        u ε b inflow = 1 ∧ w ε b inflow = 1 ∧
        ∀ x ∈ Set.Ioo (0 : ℝ) 1,
          speed * deriv (u ε b) x + (ε * a + s / ε) * u ε b x -
            (s / ε) * (p 1 * u ε b x + p (-1) * u ε (!b) x) = 0 ∧
          speed * deriv (w ε b) x + (s / ε) * w ε b x -
            (s / ε) * (p 1 * w ε b x + p (-1) * w ε (!b) x) = 0) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ x ∈ Set.Ioo (0 : ℝ) 1, c ≤ |u ε true x - w ε true x| := by
  let L (e : ℝ) := Real.sqrt (e ^ 2 + 1)
  let F (e x : ℝ) := Real.cosh (L e * (x - 1 / 2))
  let G (e x : ℝ) := Real.sinh (L e * (x - 1 / 2))
  let D (e : ℝ) := F e 1 + e / L e * G e 1
  have hL (e : ℝ) : 0 < L e := Real.sqrt_pos.2 (by positivity)
  have hL2 (e : ℝ) : (L e)^2 = e^2 + 1 := Real.sq_sqrt (by positivity)
  have hD (e : ℝ) (he : 0 < e) : 1 < D e := by
    have ht : 0 < L e * (1 - 1 / 2) := by positivity
    have hcos : 1 < F e 1 := Real.one_lt_cosh.mpr (ne_of_gt ht)
    have hsin : 0 ≤ G e 1 := Real.sinh_nonneg_iff.mpr ht.le
    dsimp [D]
    exact lt_of_lt_of_le hcos (le_add_of_nonneg_right (mul_nonneg (by positivity) hsin))
  let U (e : ℝ) (b : Bool) (x : ℝ) :=
    (F e x - (if b then 1 else -1) * (e / L e) * G e x) / D e
  refine ⟨1, 1, fun _ => 1/2, U, fun _ _ _ => 1, by norm_num, by norm_num,
    fun _ => by norm_num, by norm_num, ?_, ?_⟩
  · intro e he b
    have hDn : D e ≠ 0 := by linarith [hD e he]
    have hLn := (hL e).ne'
    have he' := he.ne'
    have hq (x : ℝ) : HasDerivAt (fun y : ℝ => L e * (y - 1 / 2)) (L e) x := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id x).sub_const (1 / 2)).const_mul (L e)
    have hF (x : ℝ) : HasDerivAt (F e) (G e x * L e) x :=
      (Real.hasDerivAt_cosh _).comp x (hq x)
    have hG (x : ℝ) : HasDerivAt (G e) (F e x * L e) x :=
      (Real.hasDerivAt_sinh _).comp x (hq x)
    have hU (b : Bool) (x : ℝ) : HasDerivAt (U e b)
        ((G e x * L e - (if b then 1 else -1) * (e / L e) * (F e x * L e)) / D e) x := by
      let m : ℝ := (if b then 1 else -1) * (e / L e)
      have h : HasDerivAt (fun y => F e y - m * G e y) (G e x * L e - m * (F e x * L e)) x :=
        (hF x).sub ((hG x).const_mul m)
      have hfun : U e b = fun y => (D e)⁻¹ * (F e y - m * G e y) := by
        funext y
        dsimp [U, m]
        rw [div_eq_mul_inv, mul_comm]
      have hval : (G e x * L e - m * (F e x * L e)) / D e =
          (D e)⁻¹ * (G e x * L e - m * (F e x * L e)) := by rw [div_eq_mul_inv, mul_comm]
      change HasDerivAt (U e b) ((G e x * L e - m * (F e x * L e)) / D e) x
      rw [hfun, hval]
      exact h.const_mul (D e)⁻¹
    refine ⟨by dsimp [U, F, G]; fun_prop, contDiff_const, ?_, rfl, ?_⟩
    · cases b
      · dsimp [U, D]
        apply (div_eq_iff hDn).2
        ring
      · have harg : L e * (0 - 1 / 2) = -(L e * (1 - 1 / 2)) := by ring
        change (F e 0 - 1 * (e / L e) * G e 0) / D e = 1
        have h₁ : F e 0 = F e 1 := by dsimp [F]; rw [harg, Real.cosh_neg]
        have h₂ : G e 0 = -G e 1 := by dsimp [G]; rw [harg, Real.sinh_neg]
        rw [h₁, h₂]
        apply (div_eq_iff hDn).2
        dsimp [D]
        ring
    · intro x _
      rw [(hU b x).deriv, deriv_const]
      cases b <;> constructor <;> simp [U] <;> field_simp <;>
        ring_nf <;> rw [hL2] <;> ring
  · refine ⟨1 - 1 / Real.cosh (1 / 2), ?_, fun e he => ⟨1 / 2, by norm_num, ?_⟩⟩
    · have hc : 1 < Real.cosh (1 / 2) := Real.one_lt_cosh.mpr (by norm_num)
      exact sub_pos.mpr ((div_lt_iff₀ (by linarith)).2 (by linarith))
    have hLe : 1 ≤ L e := by
      by_contra! h
      nlinarith [hL2 e, sq_nonneg e, mul_pos (sub_pos.mpr h) (show 0 < 1 + L e by positivity)]
    have harg : 1 / 2 ≤ L e * (1 - 1 / 2) := by linarith
    have hcos : Real.cosh (1 / 2) ≤ F e 1 :=
      Real.cosh_strictMonoOn.monotoneOn (by norm_num) (by exact le_trans (by norm_num) harg) harg
    have hsin : 0 ≤ G e 1 := Real.sinh_nonneg_iff.mpr (by positivity)
    have hden : Real.cosh (1 / 2) ≤ D e :=
      hcos.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) hsin))
    have hrec : 1 / D e ≤ 1 / Real.cosh (1 / 2) :=
      one_div_le_one_div_of_le (Real.cosh_pos _) hden
    change 1 - 1 / Real.cosh (1 / 2) ≤ |U e true (1/2) - 1|
    have hv : U e true (1/2) = 1 / D e := by simp [U, F, G]
    rw [hv]
    exact (sub_le_sub_left hrec 1).trans (by simpa only [neg_sub] using neg_le_abs (1 / D e - 1))

private theorem bounded_integrable {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) (B : ℝ)
    (hB : ∀ᵐ x ∂μ, |f x| ≤ B) : Integrable f μ :=
  (integrable_const B).mono' hf.aestronglyMeasurable
    (hB.mono fun x hx => by simpa only [Real.norm_eq_abs] using hx)

private theorem compact_bound {α : Type*} [TopologicalSpace α] {Z : Set α}
    (hZ : IsCompact Z) {f : α → ℝ} (hf : Continuous f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ Z, |f z| ≤ B := by
  obtain ⟨B, hB⟩ := hZ.bddAbove_image hf.abs.continuousOn
  exact ⟨max B 0, le_max_right _ _, fun z hz => (hB (mem_image_of_mem _ hz)).trans (le_max_left _ _)⟩

private theorem sphere_cancellation {n : ℕ} {p : ℝ → ℝ} (hp : Continuous p)
    (hp1 : ∀ v : S n, ∫ v', p (inner ℝ (v : E n) (v' : E n)) ∂sph n = 1)
    {f : E n → S n → ℝ} (hf : Measurable (Function.uncurry f))
    (B : ℝ) (hB : ∀ x v, |f x v| ≤ B) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ (x : E n) (v : S n), |∫ v', p (inner ℝ (v : E n) (v' : E n)) * f x v' ∂sph n| ≤ M) ∧
      Measurable (fun z : E n × S n => ∫ v', p (inner ℝ (z.2 : E n) (v' : E n)) * f z.1 v' ∂sph n) ∧
      ∀ x, (∫ v, ∫ v', p (inner ℝ (v : E n) (v' : E n)) * f x v' ∂sph n ∂sph n) =
        ∫ v, f x v ∂sph n := by
  let P : S n × S n → ℝ := fun z => p (inner ℝ (z.1 : E n) (z.2 : E n))
  have hP : Continuous P := hp.comp ((continuous_subtype_val.comp continuous_fst).inner
    (continuous_subtype_val.comp continuous_snd))
  letI : CompactSpace (S n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨C, hC, hPC⟩ := compact_bound (isCompact_univ : IsCompact (univ : Set (S n × S n))) hP
  have hfC (x : E n) (v v' : S n) : |P (v, v') * f x v'| ≤ C * |B| := by
    rw [abs_mul]
    exact mul_le_mul (hPC _ (mem_univ _)) ((hB _ _).trans (le_abs_self _)) (abs_nonneg _) hC
  refine ⟨C * |B| * (sph n).real univ, by positivity, ?_, ?_, ?_⟩
  · intro x v
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_of_norm_le_const (μ := sph n) (f := fun v' => P (v, v') * f x v')
        (ae_of_all _ fun v' => by simpa only [Real.norm_eq_abs] using hfC x v v'))
  · have hm : Measurable (fun z : (E n × S n) × S n => P (z.1.2, z.2) * f z.1.1 z.2) :=
      (hP.measurable.comp (measurable_fst.snd.prodMk measurable_snd)).mul
        (hf.comp (measurable_fst.fst.prodMk measurable_snd))
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := sph n)).measurable
  · intro x
    have hxy : Integrable (fun z : S n × S n => P z * f x z.2) ((sph n).prod (sph n)) :=
      bounded_integrable _ (hP.measurable.mul (hf.comp (measurable_const.prodMk measurable_snd))) _
        (ae_of_all _ (fun z => hfC x z.1 z.2))
    change (∫ v, ∫ v', P (v, v') * f x v' ∂sph n ∂sph n) = _
    rw [integral_integral_swap hxy]
    congr 1
    funext v
    rw [integral_mul_const]
    have h1 : (∫ v', P (v', v) ∂sph n) = 1 := by simpa only [P, real_inner_comm] using hp1 v
    rw [h1, one_mul]

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_384689_c2.main := by
  refine ⟨?_, example1⟩
  intro n hn X hX hBX a s p ha hs ⟨K, hK⟩ ha0 hapos hp hp1 u w c hc hsol hsmall
  let μ := (volume : Measure (E n)).restrict X
  let ν := sph n
  let ρ := μ.prod ν
  haveI : IsFiniteMeasure μ :=
    ⟨by simpa [μ, Measure.restrict_apply_univ] using hBX.measure_lt_top (μ := (volume : Measure (E n)))⟩
  haveI : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure (sph n))
  haveI : IsFiniteMeasure ρ := inferInstanceAs (IsFiniteMeasure (μ.prod ν))
  have hν : 0 < ν.real univ := by
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    rw [Measure.measure_univ_ne_zero]
    exact fun h => (Nat.ne_of_gt hn) (by simpa [ν, Measure.toSphere_eq_zero_iff_finrank] using h)
  have hx : ∀ᵐ z ∂ρ, z.1 ∈ X := by
    exact (Measure.ae_prod_iff_ae_ae (measurable_fst hX.measurableSet)).2
      ((ae_restrict_mem hX.measurableSet).mono fun _ hx => ae_of_all _ fun _ => hx)
  have hia : Integrable a μ := bounded_integrable _ ha K (ae_of_all _ fun x => (hK x).1)
  have hpos : ∃ g : E n → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ X ∧
      ¬ (∀ᵐ x ∂μ, g x * a x = 0) := by
    by_contra h
    apply hapos
    apply (ae_restrict_iff' hX.measurableSet).2
    apply hX.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (locallyIntegrableOn_of_locallyIntegrable_restrict hia.locallyIntegrable)
    intro g hd hg hgX
    have hz : ∀ᵐ x ∂μ, g x * a x = 0 := by
      by_contra hnz
      exact h ⟨g, hd, hg, hgX, hnz⟩
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := X)]
    · simpa [μ, smul_eq_mul] using integral_congr_ae hz
    · intro x hx
      have : g x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hx (hgX hm))
      simp [this]
  obtain ⟨g, hg, hgk, hgX, hgn⟩ := hpos
  let φ (x : E n) := g x * g x
  have hd : ContDiff ℝ 1 φ := (hg.of_le (by simp)).mul (hg.of_le (by simp))
  have hk : HasCompactSupport φ := hgk.mul_right
  have hφX : tsupport φ ⊆ X := (tsupport_mul_subset_left (f := g) (g := g)).trans hgX
  let T (z : E n × S n) := fderiv ℝ φ z.1 (z.2 : E n)
  let A (z : E n × S n) := a z.1 * φ z.1
  have hTc : Continuous T := (hd.continuous_fderiv_apply one_ne_zero).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  obtain ⟨L, hL, hTL⟩ := compact_bound
    (hBX.isCompact_closure.prod (isCompact_univ : IsCompact (univ : Set (S n)))) hTc
  obtain ⟨N, hN, hφN⟩ := compact_bound hBX.isCompact_closure hd.continuous
  have hTb : ∀ᵐ z ∂ρ, |T z| ≤ L :=
    hx.mono fun z hz => hTL z ⟨subset_closure hz, mem_univ _⟩
  have hAb : ∀ᵐ z ∂ρ, |A z| ≤ |K| * N := hx.mono fun z hz => by
    rw [show |A z| = |a z.1| * |φ z.1| from abs_mul _ _]
    exact mul_le_mul ((hK _).1.trans (le_abs_self _)) (hφN _ (subset_closure hz)) (abs_nonneg _) (abs_nonneg _)
  have hAm : Measurable A := ha.comp measurable_fst |>.mul (hd.continuous.measurable.comp measurable_fst)
  have hAi : Integrable A ρ := bounded_integrable _ hAm _ hAb
  have hJ : 0 < ∫ z, A z ∂ρ := by
    have hi : Integrable (fun x => a x * φ x) μ := bounded_integrable _
      (ha.mul hd.continuous.measurable) (|K| * N)
      ((ae_restrict_mem hX.measurableSet).mono fun x hx => by
        rw [abs_mul]
        exact mul_le_mul ((hK x).1.trans (le_abs_self _)) (hφN x (subset_closure hx)) (abs_nonneg _) (abs_nonneg _))
    have hnn : ∀ x, 0 ≤ a x * φ x := fun x => mul_nonneg (ha0 x) (mul_self_nonneg _)
    have hp : 0 < ∫ x, a x * φ x ∂μ := by
      apply lt_of_le_of_ne (integral_nonneg hnn)
      intro hz
      have hzero := (integral_eq_zero_iff_of_nonneg hnn hi).1 hz.symm
      apply hgn
      filter_upwards [hzero] with x hz
      simpa [φ, mul_eq_zero, or_comm, or_left_comm] using hz
    rw [integral_prod (fun z => A z) hAi]
    simp only [A, integral_const, smul_eq_mul, integral_const_mul]
    exact mul_pos hν hp
  have hwk (m gain : E n → ℝ) (hm : Measurable (fun z : E n × S n => m z.1 * φ z.1))
      (hg : Measurable (fun z : E n × S n => gain z.1 * φ z.1))
      (C D : ℝ) (hmB : ∀ᵐ z : E n × S n ∂ρ, |m z.1 * φ z.1| ≤ C)
      (hgB : ∀ᵐ z : E n × S n ∂ρ, |gain z.1 * φ z.1| ≤ D)
      (f : E n → S n → ℝ) (hf : IsSolution X (fun x => m x + gain x) gain p f) :
      (∫ z, (m z.1 * φ z.1 - T z) * f z.1 z.2 ∂ρ) = 0 := by
    obtain ⟨B, hB⟩ := hf.bdd
    obtain ⟨M, hM, hMb, hMm, hCanc⟩ := sphere_cancellation hp hp1 hf.meas B hB
    let V (z : E n × S n) := ∫ v', p (inner ℝ (z.2 : E n) (v' : E n)) * f z.1 v' ∂ν
    let Q (z : E n × S n) := gain z.1 * φ z.1
    have hmul {j k : E n × S n → ℝ} (hj : Measurable j) (hk : Measurable k)
        {J H : ℝ} (hJ : ∀ᵐ z ∂ρ, |j z| ≤ J) (hH : ∀ᵐ z ∂ρ, |k z| ≤ H) :
        Integrable (fun z => j z * k z) ρ :=
      bounded_integrable _ (hj.mul hk) (|J| * |H|) (by
        filter_upwards [hJ, hH] with z hj hk
        rw [abs_mul]
        exact mul_le_mul (hj.trans (le_abs_self _)) (hk.trans (le_abs_self _)) (abs_nonneg _) (abs_nonneg _))
    have hfb : ∀ᵐ z ∂ρ, |f z.1 z.2| ≤ B := ae_of_all _ fun z => hB z.1 z.2
    have hI := (hmul hm hf.meas hmB hfb).sub (hmul hTc.measurable hf.meas hTb hfb)
    have hQf : Integrable (fun z => Q z * f z.1 z.2) ρ := hmul hg hf.meas hgB hfb
    have hQV : Integrable (fun z => Q z * V z) ρ :=
      hmul hg hMm hgB (ae_of_all ρ fun z => hMb z.1 z.2)
    have hQe : (∫ z, Q z * f z.1 z.2 ∂ρ) = ∫ z, Q z * V z ∂ρ := by
      rw [integral_prod _ hQf, integral_prod _ hQV]
      simp only [Q, integral_const_mul, V, ν, hCanc]
    have h := hf.eq φ (fun _ => 1) hd hk hφX continuous_const
    simp only [mul_one] at h
    have heq : (∫ z, (m z.1 * φ z.1 - T z) * f z.1 z.2 ∂ρ) +
        ((∫ z, Q z * f z.1 z.2 ∂ρ) - ∫ z, Q z * V z ∂ρ) = 0 := by
      have hh := integral_add hI (hQf.sub hQV)
      have hsplit : (∫ z, Q z * f z.1 z.2 ∂ρ) - (∫ z, Q z * V z ∂ρ) =
          ∫ z, Q z * f z.1 z.2 - Q z * V z ∂ρ := (integral_sub hQf hQV).symm
      rw [hsplit]
      simp only [sub_mul]
      refine hh.symm.trans ?_
      convert h using 1
      apply integral_congr_ae
      exact ae_of_all _ (fun z => by dsimp [T, Q, V, Function.uncurry, Pi.sub_apply]; ring)
    linarith
  let J := ∫ z, A z ∂ρ
  let R := L * ρ.real univ
  have hR : 0 ≤ R := by positivity
  let k := min (c / 2) ((c / 2 * J) / (R + 1))
  have hk0 : 0 < k := lt_min (by positivity) (div_pos (mul_pos (by positivity) hJ) (by linarith))
  have hnear : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), e < 1 :=
    nhdsWithin_le_nhds (gt_mem_nhds (by norm_num))
  have hpositive : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), 0 < e :=
    self_mem_nhdsWithin
  obtain ⟨e, he, he1, heB⟩ := (hpositive.and (hnear.and (hsmall k hk0))).exists
  have he0 : 0 < e := he
  obtain ⟨hu, hw, hwc⟩ := hsol e he0
  let G (z : E n × S n) := (s z.1 / e) * φ z.1
  have hGm : Measurable G := (hs.comp measurable_fst |>.div_const e).mul
    (hd.continuous.measurable.comp measurable_fst)
  have hGb : ∀ᵐ z ∂ρ, |G z| ≤ (|K| / |e|) * N := hx.mono fun z hz => by
    dsimp [G]
    rw [abs_mul, abs_div]
    exact mul_le_mul (div_le_div_of_nonneg_right ((hK _).2.trans (le_abs_self _)) (abs_nonneg _))
      (hφN _ (subset_closure hz)) (abs_nonneg _) (by positivity)
  have hu0 := hwk (fun x => e * a x) (fun x => s x / e)
    (by simpa only [mul_assoc] using hAm.const_mul e) hGm (e * (|K| * N)) _
    (hAb.mono fun z hz => by simpa only [A, mul_assoc, abs_mul, abs_of_pos he0] using
      mul_le_mul_of_nonneg_left hz he0.le) hGb (u e) hu
  have hw0 := hwk (fun _ => 0) (fun x => s x / e)
    (by simp) hGm 0 _ (by simp) hGb (w e) (by simpa only [zero_add] using hw)
  have hbound : ∀ᵐ z ∂ρ, c / 2 ≤ u e z.1 z.2 := heB.mono fun z hz => by
    have hh := (abs_le.mp hz).1
    have hke := mul_le_of_le_one_right hk0.le he1.le
    have hkc : k ≤ c / 2 := min_le_left _ _
    linarith [hwc z.1 z.2]
  have hInt (f : E n → S n → ℝ) (hf : Measurable (Function.uncurry f))
      (B : ℝ) (hB : ∀ x v, |f x v| ≤ B) (j : E n × S n → ℝ) (hj : Measurable j)
      (H : ℝ) (hH : ∀ᵐ z ∂ρ, |j z| ≤ H) : Integrable (fun z => j z * f z.1 z.2) ρ :=
    bounded_integrable _ (hj.mul hf) (|H| * |B|) (hH.mono fun z hz => by
      rw [abs_mul]
      exact mul_le_mul (hz.trans (le_abs_self _)) ((hB _ _).trans (le_abs_self _)) (abs_nonneg _) (abs_nonneg _))
  obtain ⟨Bu, hBu⟩ := hu.bdd
  obtain ⟨Bw, hBw⟩ := hw.bdd
  have iAu := hInt (u e) hu.meas Bu hBu A hAm _ hAb
  have iTu := hInt (u e) hu.meas Bu hBu T hTc.measurable _ hTb
  have iTw := hInt (w e) hw.meas Bw hBw T hTc.measurable _ hTb
  have hEq : e * (∫ z, A z * u e z.1 z.2 ∂ρ) =
      ∫ z, T z * (u e z.1 z.2 - w e z.1 z.2) ∂ρ := by
    simp only [mul_sub, integral_sub iTu iTw]
    simp only [zero_mul, zero_sub, neg_mul, integral_neg] at hw0
    have hu' : ∫ z, e * (A z * u e z.1 z.2) - T z * u e z.1 z.2 ∂ρ = 0 := by
      convert hu0 using 1
      apply integral_congr_ae
      exact ae_of_all _ (fun z => by dsimp [A]; ring)
    rw [integral_sub (iAu.const_mul e) iTu, integral_const_mul] at hu'
    linarith
  have hlower : c / 2 * J ≤ ∫ z, A z * u e z.1 z.2 ∂ρ := by
    rw [show J = ∫ z, A z ∂ρ from rfl, ← integral_const_mul]
    apply integral_mono_ae (hAi.const_mul _) iAu
    filter_upwards [hbound] with z hz
    rw [mul_comm (c / 2)]
    exact mul_le_mul_of_nonneg_left hz (mul_nonneg (ha0 _) (mul_self_nonneg _))
  have hupper : |∫ z, T z * (u e z.1 z.2 - w e z.1 z.2) ∂ρ| ≤ e * (k * R) := by
    rw [show e * (k * R) = (L * (k * e)) * ρ.real univ by dsimp [R]; ring]
    simpa only [Real.norm_eq_abs] using (norm_integral_le_of_norm_le_const (μ := ρ)
      (f := fun z => T z * (u e z.1 z.2 - w e z.1 z.2)) (by
      filter_upwards [hTb, heB] with z ht hz
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ht hz (abs_nonneg _) hL))
  have hle : c / 2 * J ≤ k * R :=
    le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_left hlower he0.le).trans
      (hEq ▸ (le_abs_self _).trans hupper)) he0
  have hlt : k * R < c / 2 * J := by
    calc
      k * R < k * (R + 1) := mul_lt_mul_of_pos_left (by linarith) hk0
      _ ≤ c / 2 * J := (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
  exact (not_lt_of_ge hle) hlt
