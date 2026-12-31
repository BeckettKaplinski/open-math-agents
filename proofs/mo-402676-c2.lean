import OMAStatements.S_mo_402676_c2

open MeasureTheory ProbabilityTheory Set Filter
open scoped unitInterval Topology ENNReal

namespace OMA.S_mo_402676_c2

noncomputable section

local instance squareProb : IsProbabilityMeasure square := by
  unfold square
  infer_instance

local instance sampleProb (n : ℕ) : IsProbabilityMeasure (sampleLaw n) := by
  unfold sampleLaw
  infer_instance

variable {n k : ℕ}

private lemma edge_card (n : ℕ) : (edges n).card = n.choose 2 := by
  rw [edges, Finset.card_product_filter_lt]
  simp

private lemma sep_meas : Measurable separation := by
  unfold separation
  fun_prop

private lemma sep_bounds (z : Point × Point) : separation z ∈ Icc (0 : ℝ) (Real.sqrt 2) := by
  have h (x y : I) : ((x : ℝ) - y)^2 ≤ 1 := by
    have l : -1 ≤ (x : ℝ) - y := by linarith [x.2.1, y.2.2]
    have u : (x : ℝ) - y ≤ 1 := by linarith [x.2.2, y.2.1]
    nlinarith
  exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt (by
    linarith [h z.1.1 z.2.1, h z.1.2 z.2.2])⟩

private lemma iid (n : ℕ) :
    iIndepFun (fun (i : Fin n) (x : Sample n) => x i) (sampleLaw n) :=
  iIndepFun_pi (μ := fun _ : Fin n => square) (X := fun _ => id)
    (fun _ => measurable_id.aemeasurable)

private def hit (t : ℝ) (z : Point × Point) : ℝ :=
  if separation z ≤ t then 1 else 0

private def Y (t : ℝ) (e : Fin n × Fin n) (x : Sample n) : ℝ :=
  hit t (x e.1, x e.2)

private lemma hit_meas (t : ℝ) : Measurable (hit t) :=
  Measurable.ite (measurableSet_le sep_meas measurable_const) measurable_const measurable_const

private lemma Y_meas (t : ℝ) (e : Fin n × Fin n) : Measurable (Y t e) :=
  (hit_meas t).comp ((measurable_pi_apply e.1).prodMk (measurable_pi_apply e.2))

private lemma Y_mem (t : ℝ) (e : Fin n × Fin n) : MemLp (Y t e) 2 (sampleLaw n) := by
  refine memLp_of_bounded (a := 0) (b := 1) (Eventually.of_forall fun x => ?_)
    (Y_meas t e).aestronglyMeasurable _
  simp only [Y, hit]
  split <;> simp

private lemma Y_mean (t : ℝ) (e : Fin n × Fin n) (he : e ∈ edges n) :
    (∫ x, Y t e x ∂sampleLaw n) = F t := by
  have hne : e.1 ≠ e.2 := (Finset.mem_filter.mp he).2.ne
  have hmap : (sampleLaw n).map (fun x => (x e.1, x e.2)) = square.prod square := by
    have h (i : Fin n) : (sampleLaw n).map (fun x => x i) = square :=
      (measurePreserving_eval (fun _ : Fin n => square) i).map_eq
    rw [((iid n).indepFun hne).map_prod_eq_prod_map_map
      (measurable_pi_apply _).aemeasurable (measurable_pi_apply _).aemeasurable, h, h]
  unfold Y F
  rw [← hmap, map_measureReal_apply (by fun_prop) (measurableSet_le sep_meas measurable_const)]
  simpa [indicator, hit, Function.comp_def] using
    (integral_indicator_one (μ := sampleLaw n)
      (s := {x : Sample n | separation (x e.1, x e.2) ≤ t})
      (measurableSet_le (sep_meas.comp (by fun_prop)) measurable_const))

private lemma count_mean (n : ℕ) (t : ℝ) :
    (∫ x, count t x ∂sampleLaw n) = (n.choose 2 : ℝ) * F t := by
  change (∫ x, ∑ e ∈ edges n, Y t e x ∂sampleLaw n) = _
  rw [integral_finsetSum _ (fun e _ => (Y_mem t e).integrable (by norm_num))]
  calc
    _ = ∑ _e ∈ edges n, F t := Finset.sum_congr rfl (Y_mean t)
    _ = _ := by rw [Finset.sum_const, edge_card, nsmul_eq_mul]

private lemma cov_le (t : ℝ) (e f : Fin n × Fin n)
    (he : e ∈ edges n) (hf : f ∈ edges n) :
    cov[Y t e, Y t f; sampleLaw n] ≤ 1/4 := by
  rw [covariance_eq_sub (Y_mem t e) (Y_mem t f), Y_mean t e he, Y_mean t f hf]
  have aux : (∫ x, (Y t e * Y t f) x ∂sampleLaw n) ≤ F t := by
    rw [← Y_mean t e he]
    refine integral_mono ((Y_mem t e).integrable_mul (Y_mem t f))
      ((Y_mem t e).integrable (by norm_num)) ?_
    intro x
    simp only [Pi.mul_apply, Y, hit]
    split_ifs <;> norm_num
  nlinarith [sq_nonneg (F t - 1/2)]

/- 只有与 e 共享端点的边才可能对这一行的协方差和有贡献。 -/
private lemma cov_row (t : ℝ) (e : Fin n × Fin n) (he : e ∈ edges n) :
    ∑ f ∈ edges n, cov[Y t e, Y t f; sampleLaw n] ≤ (n : ℝ) := by
  let V : Finset (Fin n) := {e.1, e.2}
  let T := (V ×ˢ (Finset.univ : Finset (Fin n))) ∪ (Finset.univ ×ˢ V)
  have hV : V.card = 2 := Finset.card_pair (Finset.mem_filter.mp he).2.ne
  have hT : T.card ≤ 4 * n := by
    unfold T
    refine (Finset.card_union_le _ _).trans ?_
    simp only [Finset.card_product, hV, Finset.card_univ, Fintype.card_fin]
    omega
  have hzero (f : Fin n × Fin n) (hf : f ∈ edges n) (hout : f ∉ edges n ∩ T) :
      cov[Y t e, Y t f; sampleLaw n] = 0 := by
    have hd : e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2 := by
      simp only [Finset.mem_inter, hf, true_and, T, V, Finset.mem_union,
        Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ] at hout
      grind
    have hi := (iid n).indepFun_prodMk_prodMk (fun i => measurable_pi_apply i)
      e.1 e.2 f.1 f.2 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2
    exact (hi.comp (hit_meas t) (hit_meas t)).covariance_eq_zero (Y_mem t e) (Y_mem t f)
  rw [← Finset.sum_subset Finset.inter_subset_left hzero]
  refine (Finset.sum_le_card_nsmul _ _ (1/4 : ℝ)
    (fun f hf => cov_le t e f he (Finset.mem_inter.mp hf).1)).trans ?_
  rw [nsmul_eq_mul]
  have h : ((edges n ∩ T).card : ℝ) ≤ 4 * (n : ℝ) := by
    exact_mod_cast (Finset.card_le_card (Finset.inter_subset_right (s₁ := edges n))).trans hT
  linarith

private lemma count_var (n : ℕ) (t : ℝ) :
    variance (count (n := n) t) (sampleLaw n) ≤ (n.choose 2 : ℝ) * n := by
  change variance (fun x => ∑ e ∈ edges n, Y t e x) (sampleLaw n) ≤ _
  rw [variance_fun_sum' (fun e _ => Y_mem t e)]
  refine (Finset.sum_le_card_nsmul _ _ _ (cov_row t)).trans ?_
  rw [edge_card, nsmul_eq_mul]

private lemma count_tail (n : ℕ) (t g : ℝ) (hN : 0 < (n.choose 2 : ℝ)) (hg : 0 < g) :
    (sampleLaw n).real {x | (n.choose 2 : ℝ) * g ≤
      |count t x - (n.choose 2 : ℝ) * F t|} ≤ (n : ℝ) / ((n.choose 2 : ℝ) * g^2) := by
  have hmem : MemLp (count (n := n) t) 2 (sampleLaw n) :=
    memLp_finsetSum (edges n) (fun e _ => Y_mem t e)
  have h := meas_ge_le_variance_div_sq hmem (mul_pos hN hg)
  rw [count_mean] at h
  have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at hm
  apply hm.trans
  calc
    _ ≤ ((n.choose 2 : ℝ) * n) / ((n.choose 2 : ℝ) * g)^2 :=
      div_le_div_of_nonneg_right (count_var n t) (sq_nonneg _)
    _ = _ := by field_simp

/- 这一反演论证同时适用于经验计数和总体 CDF，无需假设距离互异或 CDF 连续。 -/
private structure Crossing (f : ℝ → ℝ) (s q : ℝ) : Prop where
  bounds : q ∈ Icc 0 (Real.sqrt 2)
  below : ∀ t < q, f t < s
  above : ∀ t > q, s ≤ f t

private lemma crossing (f : ℝ → ℝ) (s : ℝ) (hmono : Monotone f)
    (hneg : ∀ t < 0, f t < s) (htop : s ≤ f (Real.sqrt 2)) :
    Crossing f s (sInf {t | s ≤ f t}) := by
  have hne : {t | s ≤ f t}.Nonempty := ⟨_, htop⟩
  have h0 : 0 ∈ lowerBounds {t | s ≤ f t} :=
    fun t ht => le_of_not_gt fun ht0 => (hneg t ht0).not_ge ht
  have hbd : BddBelow {t | s ≤ f t} := ⟨_, h0⟩
  refine ⟨⟨le_csInf hne h0, csInf_le hbd htop⟩, ?_, ?_⟩
  · intro t ht
    exact lt_of_not_ge fun h => ht.not_ge (csInf_le hbd h)
  · intro t ht
    obtain ⟨a, ha, hat⟩ := exists_lt_of_csInf_lt hne ht
    exact le_trans ha (hmono hat.le)

private lemma pop_cross {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    Crossing F p (quantile p) := by
  apply crossing
  · intro a b hab
    exact measureReal_mono (fun z hz => le_trans hz hab)
  · intro t ht
    have hempty : {z | separation z ≤ t} = ∅ := by
      ext z
      simp only [mem_ofPred_eq, notMem_empty, iff_false]
      exact not_le.mpr (ht.trans_le (sep_bounds z).1)
    simpa [F, hempty] using hp
  · have hall : {z | separation z ≤ Real.sqrt 2} = univ :=
      eq_univ_of_forall fun z => (sep_bounds z).2
    simpa [F, hall] using hp'

private lemma emp_cross (hk : 1 ≤ k) (hk' : k ≤ n.choose 2) (x : Sample n) :
    Crossing (fun t => count t x) k (distanceOrder k x) := by
  apply crossing
  · intro a b hab
    unfold count
    refine Finset.sum_le_sum fun e _ => ?_
    by_cases ha : separation (x e.1, x e.2) ≤ a
    · simp [ha, ha.trans hab]
    · rw [if_neg ha]
      split <;> norm_num
  · intro t ht
    have hnil (z : Point × Point) : ¬ separation z ≤ t :=
      not_le.mpr (ht.trans_le (sep_bounds z).1)
    simp [count, hnil, show 0 < k by omega]
  · have hall (z : Point × Point) := (sep_bounds z).2
    simpa [count, hall, edge_card] using (show (k : ℝ) ≤ n.choose 2 by exact_mod_cast hk')

private lemma order_meas (hk : 1 ≤ k) (hk' : k ≤ n.choose 2) :
    Measurable (distanceOrder (n := n) k) := by
  have hm (t : ℝ) : Measurable (count (n := n) t) :=
    Finset.measurable_fun_sum (edges n) (fun e _ => Y_meas t e)
  apply measurable_of_Iio
  intro a
  have eq : (distanceOrder (n := n) k) ⁻¹' Iio a =
      ⋃ t : ℚ, {x : Sample n | (t : ℝ) < a ∧ (k : ℝ) ≤ count t x} := by
    ext x
    simp only [mem_preimage, mem_Iio, mem_iUnion, mem_ofPred_eq]
    constructor
    · intro h
      obtain ⟨t, h₁, h₂⟩ := exists_rat_btwn h
      exact ⟨t, h₂, (emp_cross hk hk' x).above _ h₁⟩
    · rintro ⟨t, ht, h⟩
      exact lt_of_le_of_lt (le_of_not_gt fun hu =>
        ((emp_cross hk hk' x).below _ hu).not_ge h) ht
  rw [eq]
  refine MeasurableSet.iUnion fun t => ?_
  exact (MeasurableSet.const _).inter (measurableSet_le measurable_const (hm t))

/- 将两点分别限制在 [0,u)² 和 [v,b]² 内，两个正方形边长均为 u = (b-a)/2。
每个坐标差的绝对值都落在 (a,b] 内，四维体积 u⁴ 给出相应的概率下界。 -/
private lemma diagonal (s : ℝ) (hs : 0 ≤ s) :
    Real.sqrt (s^2 + s^2) = Real.sqrt 2 * s := by
  rw [← two_mul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hs]

private lemma box_mass (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ((b-a)/2)^4 ≤ F (Real.sqrt 2 * b) - F (Real.sqrt 2 * a) := by
  let u : I := ⟨(b-a)/2, by constructor <;> linarith⟩
  let v : I := ⟨(a+b)/2, by constructor <;> linarith⟩
  let w : I := ⟨b, by constructor <;> linarith⟩
  let L := Iio u
  let R := Icc v w
  have mL : (volume : Measure I).real L = (b-a)/2 := by
    rw [measureReal_def, unitInterval.volume_Iio, ENNReal.toReal_ofReal u.2.1]
  have mR : (volume : Measure I).real R = (b-a)/2 := by
    rw [measureReal_def, unitInterval.volume_Icc]
    change (ENNReal.ofReal (b - (a+b)/2)).toReal = _
    rw [ENNReal.toReal_ofReal (by linarith)]
    ring
  let box : Set (Point × Point) := (L ×ˢ L) ×ˢ (R ×ˢ R)
  have mbox : (square.prod square).real box = ((b-a)/2)^4 := by
    unfold square box
    rw [measureReal_prod_prod, measureReal_prod_prod, measureReal_prod_prod, mL, mR]
    ring
  have side (x y : I) (hx : x ∈ L) (hy : y ∈ R) :
      a^2 < ((x : ℝ) - y)^2 ∧ ((x : ℝ) - y)^2 ≤ b^2 := by
    change (x : ℝ) < (b-a)/2 at hx
    change (a+b)/2 ≤ (y : ℝ) ∧ (y : ℝ) ≤ b at hy
    have h₁ : a < (y : ℝ) - x := by linarith [hy.1]
    have h₂ : (y : ℝ) - x ≤ b := by linarith [x.2.1, hy.2]
    rw [show ((x : ℝ) - y)^2 = ((y : ℝ) - x)^2 by ring]
    exact ⟨pow_lt_pow_left₀ h₁ ha (by decide), pow_le_pow_left₀ (ha.trans h₁.le) h₂ _⟩
  have hsub : {z | separation z ≤ Real.sqrt 2 * a} ⊆
      {z | separation z ≤ Real.sqrt 2 * b} :=
    fun _ hz => le_trans hz (mul_le_mul_of_nonneg_left hab.le (Real.sqrt_nonneg _))
  unfold F
  rw [← mbox, ← measureReal_sdiff hsub (measurableSet_le sep_meas measurable_const)]
  refine measureReal_mono ?_
  intro z hz
  obtain ⟨h₁,h₂⟩ := side z.1.1 z.2.1 hz.1.1 hz.2.1
  obtain ⟨h₃,h₄⟩ := side z.1.2 z.2.2 hz.1.2 hz.2.2
  change separation z ≤ Real.sqrt 2 * b ∧ ¬ separation z ≤ Real.sqrt 2 * a
  rw [not_le, ← diagonal a ha, ← diagonal b (ha.trans hab.le)]
  exact ⟨Real.sqrt_le_sqrt (add_le_add h₂ h₄),
    Real.sqrt_lt_sqrt (by positivity) (add_lt_add h₁ h₃)⟩

private lemma mass (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.sqrt 2) :
    ((b-a)/(2 * Real.sqrt 2))^4 ≤ F b - F a := by
  have h : 0 < Real.sqrt 2 := by positivity
  have hm := box_mass (a / Real.sqrt 2) (b / Real.sqrt 2) (by positivity)
    ((div_lt_div_iff_of_pos_right h).mpr hab) ((div_le_one h).mpr hb)
  rw [mul_div_cancel₀ _ h.ne', mul_div_cancel₀ _ h.ne'] at hm
  convert hm using 2
  ring

private lemma gap_bound {p q r : ℝ} (hq : Crossing F p q)
    (hr : 0 < r) (hr' : r ≤ Real.sqrt 2) :
    (r / (2 * Real.sqrt 2))^4 ≤ gap p q r := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have hsmall : (r / (2 * Real.sqrt 2))^4 ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  unfold gap
  refine le_min ?_ ?_
  · split
    · exact hsmall
    · next h =>
      have hc : Continuous (fun t : ℝ => ((t - (q-r)) / (2 * Real.sqrt 2))^4) := by
        fun_prop
      have ht := hc.continuousWithinAt (x := q) (s := Iio q)
      have he : ∀ᶠ t in 𝓝[<] q, ((t - (q-r)) / (2 * Real.sqrt 2))^4 ≤ p - F (q-r) := by
        filter_upwards [self_mem_nhdsWithin,
          (eventually_gt_nhds (show q-r < q by linarith)).filter_mono nhdsWithin_le_nhds]
          with t htq htr
        exact (mass _ _ (by linarith) htr (le_trans (le_of_lt (mem_Iio.mp htq)) hq.bounds.2)).trans
          (sub_le_sub (hq.below _ htq).le le_rfl)
      simpa only [sub_sub_cancel] using le_of_tendsto ht he
  · split
    · exact hsmall
    · next h =>
      have hc : Continuous (fun t : ℝ => (((q+r) - t) / (2 * Real.sqrt 2))^4) := by
        fun_prop
      have ht := hc.continuousWithinAt (x := q) (s := Ioi q)
      have he : ∀ᶠ t in 𝓝[>] q, (((q+r) - t) / (2 * Real.sqrt 2))^4 ≤ F (q+r) - p := by
        filter_upwards [self_mem_nhdsWithin,
          (eventually_lt_nhds (show q < q+r by linarith)).filter_mono nhdsWithin_le_nhds]
          with t htq htr
        exact (mass _ _ (le_trans hq.bounds.1 (le_of_lt (mem_Ioi.mp htq))) htr (by linarith)).trans
          (sub_le_sub le_rfl (hq.above _ htq))
      simpa only [add_sub_cancel_left] using le_of_tendsto ht he

private lemma uniform_bound (hn : 2 ≤ n) {r g : ℝ} (hr : 0 < r)
    (hg : (r / (2 * Real.sqrt 2))^4 ≤ g) :
    (n : ℝ) / ((n.choose 2 : ℝ) * g^2) ≤ 8192 / (((n : ℝ) - 1) * r^8) := by
  have hN : 0 < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hs : (Real.sqrt 2)^8 = 16 := by
    rw [show 8 = 2 * 4 by decide, pow_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  calc
    _ ≤ (n : ℝ) / ((n.choose 2 : ℝ) * ((r / (2 * Real.sqrt 2))^4)^2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hg 2) hN.le)
    _ = _ := by
      rw [← pow_mul, show 4 * 2 = 8 by decide, div_pow, mul_pow, hs, Nat.cast_choose_two]
      have hn0 : (0 : ℝ) < n := by linarith
      have hd : 0 < (n : ℝ) - 1 := by linarith
      field_simp
      ring

/- 分别在分位数两侧使用计数偏差界。 -/
private lemma order_tails (hk : 1 ≤ k) (hk' : k ≤ n.choose 2)
    (hN : 0 < (n.choose 2 : ℝ)) {p q r g : ℝ} (hp : (n.choose 2 : ℝ) * p = k)
    (hg : 0 < g) (hgap : g = gap p q r) :
    (sampleLaw n).real {x | distanceOrder k x < q - r} ≤
        (n : ℝ) / ((n.choose 2 : ℝ) * g^2) ∧
    (sampleLaw n).real {x | q + r < distanceOrder k x} ≤
        (n : ℝ) / ((n.choose 2 : ℝ) * g^2) := by
  constructor
  · refine le_trans (measureReal_mono ?_) (count_tail n (q-r) g hN hg)
    intro x hx
    change distanceOrder k x < q - r at hx
    simp only [mem_ofPred_eq]
    have hD := emp_cross hk hk' x
    have hqr : ¬ q ≤ r := by linarith [hD.bounds.1]
    have h : g ≤ p - F (q-r) := by
      rw [hgap, gap, if_neg hqr]
      exact min_le_left _ _
    have hc : (k : ℝ) ≤ count (q-r) x := hD.above _ hx
    refine le_trans ?_ (le_abs_self _)
    linarith [mul_le_mul_of_nonneg_left h hN.le]
  · refine le_trans (measureReal_mono ?_) (count_tail n (q+r) g hN hg)
    intro x hx
    change q + r < distanceOrder k x at hx
    simp only [mem_ofPred_eq]
    have hD := emp_cross hk hk' x
    have hqr : ¬ Real.sqrt 2 ≤ q+r := by linarith [hD.bounds.2]
    have h : g ≤ F (q+r) - p := by
      rw [hgap, gap, if_neg hqr]
      exact min_le_right _ _
    have hc : count (q+r) x < (k : ℝ) := hD.below _ hx
    refine le_trans ?_ (neg_le_abs _)
    linarith [mul_le_mul_of_nonneg_left h hN.le]

private lemma mean_estimate {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {D : Ω → ℝ} {q r B : ℝ}
    (hm : Measurable D) (hd : ∀ x, D x ∈ Icc 0 (Real.sqrt 2))
    (hq : q ∈ Icc 0 (Real.sqrt 2)) (hr : 0 < r)
    (hl : μ.real {x | D x < q-r} ≤ B) (hu : μ.real {x | q+r < D x} ≤ B) :
    |(∫ x, D x ∂μ) - q| ≤ r + Real.sqrt 2 * B := by
  have hi : Integrable D μ :=
    (memLp_of_bounded (Eventually.of_forall hd) hm.aestronglyMeasurable 1).integrable le_rfl
  have hs := Real.sqrt_nonneg 2
  rw [abs_le]
  constructor
  · let L := {x | D x < q-r}
    have hL : MeasurableSet L := measurableSet_lt hm measurable_const
    have hpt : (fun x => (q-r) - L.indicator (fun _ => Real.sqrt 2) x) ≤ D := by
      intro x
      dsimp only
      by_cases hx : x ∈ L
      · rw [indicator_of_mem hx]
        linarith [hq.2, (hd x).1]
      · rw [indicator_of_notMem hx]
        exact (sub_zero _).le.trans (not_lt.mp hx)
    have h := integral_mono ((integrable_const _).sub ((integrable_const _).indicator hL)) hi hpt
    rw [integral_sub' (integrable_const (q-r)) ((integrable_const (Real.sqrt 2)).indicator hL),
      integral_const, probReal_univ, one_smul, integral_indicator_const _ hL, smul_eq_mul] at h
    change μ.real L ≤ B at hl
    linarith [mul_le_mul_of_nonneg_right hl hs]
  · let U := {x | q+r < D x}
    have hU : MeasurableSet U := measurableSet_lt measurable_const hm
    have hpt : D ≤ (fun x => (q+r) + U.indicator (fun _ => Real.sqrt 2) x) := by
      intro x
      dsimp only
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx]
        linarith [hq.1, (hd x).2]
      · rw [indicator_of_notMem hx, add_zero]
        exact not_lt.mp hx
    have h := integral_mono hi ((integrable_const _).add ((integrable_const _).indicator hU)) hpt
    rw [integral_add' (integrable_const (q+r)) ((integrable_const (Real.sqrt 2)).indicator hU),
      integral_const, probReal_univ, one_smul, integral_indicator_const _ hU, smul_eq_mul] at h
    change μ.real U ≤ B at hu
    linarith [mul_le_mul_of_nonneg_right hu hs]

private lemma center_tail {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {D : Ω → ℝ} {q r B m : ℝ}
    (hr : 0 < r) (hB : 0 ≤ B)
    (hl : μ.real {x | D x < q-r} ≤ B) (hu : μ.real {x | q+r < D x} ≤ B)
    (hm : |m-q| ≤ r + Real.sqrt 2 * B) :
    μ.real {x | r < |D x - q|} ≤ 2 * B ∧
    μ.real {x | 2 * r + Real.sqrt 2 * B < |D x - m|} ≤ 2 * B ∧
    μ.real {x | 3 * r < |D x - m|} ≤ max 2 (Real.sqrt 2 / r) * B := by
  have ht : μ.real {x | r < |D x - q|} ≤ 2 * B := by
    rw [two_mul]
    refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add hl hu))
    intro x hx
    simp only [mem_ofPred_eq, lt_abs] at hx
    simp only [mem_union, mem_ofPred_eq]
    rcases hx with h|h
    · right; linarith
    · left; linarith
  have hc : μ.real {x | 2 * r + Real.sqrt 2 * B < |D x - m|} ≤ 2 * B := by
    refine le_trans (measureReal_mono ?_) ht
    intro x hx
    simp only [mem_ofPred_eq] at hx ⊢
    rw [abs_sub_comm] at hm
    linarith [abs_sub_le (D x) q m]
  refine ⟨ht, hc, ?_⟩
  by_cases h : Real.sqrt 2 * B ≤ r
  · refine le_trans (measureReal_mono ?_)
      (hc.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hB))
    intro x hx
    simp only [mem_ofPred_eq] at hx ⊢
    linarith
  · refine measureReal_le_one.trans (le_trans ?_
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hB))
    rw [div_mul_eq_mul_div, le_div_iff₀ hr]
    linarith

end

end OMA.S_mo_402676_c2

open OMA.S_mo_402676_c2

theorem OMA.solution : type_of% @OMA.S_mo_402676_c2.main := by
  intro n k hn hk hk' r hr hr'
  let N : ℝ := n.choose 2
  let p := (k : ℝ) / N
  let q := quantile p
  let g := gap p q r
  let B := (n : ℝ) / (N * g^2)
  let μ := sampleLaw n
  let D := distanceOrder (n := n) k
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hp : 0 < p := div_pos (Nat.cast_pos.mpr hk) hN
  have hp' : p ≤ 1 := (div_le_one hN).mpr (by unfold N; exact_mod_cast hk')
  have hq : Crossing F p q := pop_cross hp hp'
  have hgap := gap_bound hq hr hr'
  have hg : 0 < g := lt_of_lt_of_le (by positivity) hgap
  have hB : 0 ≤ B := by unfold B; positivity
  obtain ⟨hl, hu⟩ := order_tails hk hk' hN (p := p) (q := q) (r := r)
    (mul_div_cancel₀ _ hN.ne') hg rfl
  have hμ : IsProbabilityMeasure μ := sampleProb n
  have hm : |(∫ x, D x ∂μ) - q| ≤ r + Real.sqrt 2 * B :=
    mean_estimate (order_meas hk hk') (fun x => (emp_cross hk hk' x).bounds)
      hq.bounds hr hl hu
  exact ⟨hgap, uniform_bound hn hr hgap, hm, center_tail (μ := μ) hr hB hl hu hm⟩
