import OMAStatements.S_mo_299405_c2

open MeasureTheory ProbabilityTheory OMA.S_mo_299405_c2
open scoped ENNReal

variable {Ω α : Type} {n : ℕ} {X : Fin n → Ω → α}

/-- 指数化总对数似然，保留密度取零时的约定。 -/
private lemma exp_total (hn : 0 < n) (X : Fin n → Ω → α) (f : α → ℝ≥0∞) (ω : Ω) :
    EReal.exp ((n : EReal) * logLikelihood X f ω) = ∏ i, f (X i ω) := by
  have hn' : (0 : EReal) < n := EReal.coe_pos.mpr (Nat.cast_pos.mpr hn)
  rw [logLikelihood, EReal.mul_div_cancel (EReal.natCast_ne_bot n)
      (EReal.natCast_ne_top n) hn'.ne']
  induction (Finset.univ : Finset (Fin n)) using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, EReal.exp_add, ENNReal.exp_log, ih]

private lemma prod_rpow_nonzero (f : Fin n → ℝ≥0∞) (hf : ∀ i, f i ≠ 0) (s : ℝ) :
    (∏ i, (f i) ^ s) = (∏ i, f i) ^ s := by
  induction (Finset.univ : Finset (Fin n)) using Finset.induction with
  | empty => simp
  | insert i u hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ih,
      ENNReal.mul_rpow_of_ne_zero (hf i) (Finset.prod_ne_zero_iff.mpr (fun j _ => hf j))]

variable [MeasurableSpace Ω] [MeasurableSpace α] {Q : Measure Ω} {P μ : Measure α}

private lemma ae_samples (hlaw : ∀ i, HasLaw (X i) P Q) {R : α → Prop}
    (h : ∀ᵐ x ∂P, R x) : ∀ᵐ ω ∂Q, ∀ i, R (X i ω) := by
  refine ae_all_iff.mpr fun i => ae_of_ae_map (hlaw i).aemeasurable ?_
  rwa [(hlaw i).map_eq]

/-- 用独立性分解乘积的非负积分，再用共同分布写成单样本矩的 n 次幂。 -/
private lemma product_markov (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X Q)
    (hlaw : ∀ i, HasLaw (X i) P Q) {u : α → ℝ≥0∞} (hu : Measurable u)
    (z : ℝ) {A : Set Ω}
    (hA : ∀ᵐ ω ∂Q, ω ∈ A → ENNReal.ofReal (Real.exp z) ≤ ∏ i, u (X i ω)) :
    Q A ≤ (∫⁻ x, u x ∂P) ^ n / ENNReal.ofReal (Real.exp z) := by
  have hm : Measurable (fun ω => ∏ i, u (X i ω)) :=
    Finset.measurable_prod _ (fun i _ => hu.comp (hX i))
  have hprod : (∫⁻ ω, ∏ i, u (X i ω) ∂Q) = (∫⁻ x, u x ∂P) ^ n := by
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ (fun i ω => u (X i ω))
      (hi.comp (fun _ => u) (fun _ => hu)) (fun i => hu.comp (hX i))]
    calc
      _ = ∏ _i : Fin n, ∫⁻ x, u x ∂P :=
        Finset.prod_congr rfl fun i _ => (hlaw i).lintegral_comp hu.aemeasurable
      _ = _ := by simp
  rw [← hprod]
  exact (measure_mono_ae hA).trans (meas_ge_le_lintegral_div hm.aemeasurable
    (ENNReal.ofReal_pos.mpr (Real.exp_pos z)).ne' ENNReal.ofReal_ne_top)

/-- 负阶矩有限时，零密度集合对采样分布是零测集。 -/
private lemma likelihood_tail (hn : 0 < n) (hX : ∀ i, Measurable (X i))
    (hi : iIndepFun X Q) (hlaw : ∀ i, HasLaw (X i) P Q) {f : α → ℝ≥0∞}
    (hf : Measurable f) (a s : ℝ) {A : Set Ω}
    (ht : ∀ ω ∈ A, (a : EReal) * (s : EReal) ≤ logLikelihood X f ω * (s : EReal)) :
    Q A ≤ (∫⁻ x, (f x) ^ s ∂P) ^ n / ENNReal.ofReal (Real.exp (n * a * s)) := by
  have hu : Measurable (fun x => (f x) ^ s) := hf.pow measurable_const
  by_cases hfin : (∫⁻ x, (f x) ^ s ∂P) = ∞
  · rw [hfin, ENNReal.top_pow hn.ne', ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
    exact le_top
  have hpow : ∀ᵐ ω ∂Q, (∏ i, f (X i ω) ^ s) = (∏ i, f (X i ω)) ^ s := by
    rcases le_or_gt 0 s with hs | hs
    · exact Filter.Eventually.of_forall fun _ => ENNReal.prod_rpow_of_nonneg hs
    have hz : ∀ᵐ x ∂P, f x ≠ 0 := by
      filter_upwards [ae_lt_top hu hfin] with x hx hx0
      exact hx.ne (by rw [hx0, ENNReal.zero_rpow_of_neg hs])
    filter_upwards [ae_samples hlaw hz] with ω hω
    exact prod_rpow_nonzero _ hω s
  apply product_markov hX hi hlaw hu
  filter_upwards [hpow] with ω hω hmem
  rw [hω, ← exp_total hn X f ω, ← EReal.exp_mul, ← EReal.exp_coe]
  apply EReal.exp_monotone
  rw [EReal.coe_mul, EReal.coe_mul, EReal.coe_natCast, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (ht ω hmem) (EReal.coe_nonneg.mpr (Nat.cast_nonneg n))

/-- 对支配测度的密度 g 用似然比 f/g。归一化保证该比值在 P 下的期望至多为 1。 -/
private lemma likelihood_comparison (hn : 0 < n) (hX : ∀ i, Measurable (X i))
    (hi : iIndepFun X Q) (hlaw : ∀ i, HasLaw (X i) P Q) {f : α → ℝ≥0∞}
    (hf : Measurable f) (hnorm : (∫⁻ x, f x ∂μ) = 1)
    (g : α → ℝ≥0∞) (hg : Measurable g) (hfin : ∀ᵐ x ∂P, g x ≠ ∞)
    (hdom : P ≤ μ.withDensity g) (t : ℝ) :
    Q {ω | logLikelihood X g ω + (t : EReal) ≤ logLikelihood X f ω} ≤
      ENNReal.ofReal (Real.exp (-(n * t))) := by
  have hr : Measurable (fun x => f x / g x) := hf.div hg
  have hmoment : (∫⁻ x, f x / g x ∂P) ≤ 1 := by
    calc
      _ ≤ ∫⁻ x, f x / g x ∂μ.withDensity g := lintegral_mono' hdom le_rfl
      _ = ∫⁻ x, g x * (f x / g x) ∂μ := lintegral_withDensity_eq_lintegral_mul μ hg hr
      _ ≤ ∫⁻ x, f x ∂μ := lintegral_mono fun _ => ENNReal.mul_div_le
      _ = 1 := hnorm
  have hpos : ∀ᵐ x ∂P, g x ≠ 0 := by
    apply ae_mono hdom
    exact (ae_withDensity_iff hg).mpr (Filter.Eventually.of_forall fun _ h => h)
  have hn' : (0 : EReal) ≤ n := EReal.coe_nonneg.mpr (Nat.cast_nonneg n)
  calc
    _ ≤ (∫⁻ x, f x / g x ∂P) ^ n / ENNReal.ofReal (Real.exp (n * t)) := by
      apply product_markov hX hi hlaw hr
      filter_upwards [ae_samples hlaw hpos, ae_samples hlaw hfin] with ω hω hω' he
      change logLikelihood X g ω + (t : EReal) ≤ logLikelihood X f ω at he
      have h : EReal.exp ((n : EReal) * (logLikelihood X g ω + (t : EReal))) ≤
          EReal.exp ((n : EReal) * logLikelihood X f ω) :=
        EReal.exp_monotone (mul_le_mul_of_nonneg_left he hn')
      rw [EReal.left_distrib_of_nonneg_of_ne_top hn' (EReal.natCast_ne_top n),
        EReal.exp_add, exp_total hn, exp_total hn] at h
      rw [ENNReal.prod_div_distrib_of_ne_top (fun i _ => hω' i)]
      apply (ENNReal.le_div_iff_mul_le
        (.inl (Finset.prod_ne_zero_iff.mpr fun i _ => hω i))
        (.inl (ENNReal.prod_ne_top fun i _ => hω' i))).mpr
      rw [mul_comm, ← EReal.exp_coe, EReal.coe_mul, EReal.coe_natCast]
      exact h
    _ ≤ (1 : ℝ≥0∞) ^ n / ENNReal.ofReal (Real.exp (n * t)) :=
      ENNReal.div_le_div_right (pow_le_pow_left' hmoment n) _
    _ = _ := by
      rw [one_pow, one_div, Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]

theorem OMA.solution : type_of% @OMA.S_mo_299405_c2.main := by
  intro Ω α mΩ mα Q hQ P hP μ f hf hnorm n hn X hX hi hlaw
  have hcomp := likelihood_comparison hn hX hi hlaw hf hnorm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a s hs
    apply likelihood_tail hn hX hi hlaw hf
    exact fun _ h => mul_le_mul_of_nonneg_right h (EReal.coe_nonneg.mpr hs.le)
  · intro a s hs
    apply likelihood_tail hn hX hi hlaw hf
    exact fun _ h => EReal.mul_le_mul_of_nonpos_right h (EReal.coe_nonpos.mpr hs.le)
  · exact fun g hg hfin hdom t _ => hcomp g hg hfin hdom t
  · intro b hb t _
    have hconst (ω : Ω) :
        logLikelihood X (fun _ => ENNReal.ofReal (Real.exp b)) ω = (b : EReal) := by
      rw [logLikelihood, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        EReal.nsmul_eq_mul, ENNReal.log_ofReal_of_pos (Real.exp_pos b), Real.log_exp]
      have hn' : (0 : EReal) < n := EReal.coe_pos.mpr (Nat.cast_pos.mpr hn)
      exact (EReal.div_eq_iff (EReal.natCast_ne_bot n) (EReal.natCast_ne_top n)
        hn'.ne').mpr (mul_comm _ _)
    simpa only [hconst, EReal.coe_add] using
      hcomp (fun _ => ENNReal.ofReal (Real.exp b)) measurable_const
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_ne_top)
        (by rwa [withDensity_const]) t
