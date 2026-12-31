import OMAStatements.S_mo_336907_c2

open MeasureTheory ProbabilityTheory OMA.S_mo_336907_c2
open scoped RealInnerProductSpace Matrix ENNReal NNReal
noncomputable section

namespace CovarianceCounterexample

variable {m : ℕ} {I : Type} [Fintype I]

private lemma unit_exists (m : ℕ) [NeZero m] : ∃ u : Row m, ‖u‖ = 1 :=
  ⟨EuclideanSpace.basisFun (Fin m) ℝ 0, (EuclideanSpace.basisFun (Fin m) ℝ).orthonormal.1 0⟩

private lemma least_scalar [NeZero m] (s : ℝ) :
    leastEigenvalue (s • (1 : Matrix (Fin m) (Fin m) ℝ)) = s := by
  obtain ⟨v, hv⟩ := unit_exists m
  let _ : Nonempty {u : Row m // ‖u‖ = 1} := ⟨⟨v, hv⟩⟩
  have he (u : {u : Row m // ‖u‖ = 1}) :
      u.val.ofLp ⬝ᵥ ((s • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ u.val.ofLp) = s := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have h : u.val.ofLp ⬝ᵥ u.val.ofLp = 1 := by
      simpa [dotProduct, sq, u.property] using (EuclideanSpace.real_norm_sq_eq u.val).symm
    rw [h, mul_one]
  unfold leastEigenvalue
  simp_rw [he, Set.range_const, csInf_singleton]

private lemma sample_form (x : I → Row m) (u : Row m) :
    u.ofLp ⬝ᵥ (sampleCov x *ᵥ u.ofLp) =
      (Fintype.card I : ℝ)⁻¹ * ∑ i, ⟪u, x i⟫ ^ 2 := by
  unfold sampleCov
  dsimp only
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp [dotProduct, Matrix.mulVec, EuclideanSpace.inner_eq_star_dotProduct, sq]

private lemma least_le (x : I → Row m) (u : Row m) (hu : ‖u‖ = 1) :
    leastEigenvalue (sampleCov x) ≤ (Fintype.card I : ℝ)⁻¹ * ∑ i, ⟪u, x i⟫ ^ 2 := by
  rw [← sample_form]
  refine csInf_le ?_ ⟨⟨u, hu⟩, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨v, rfl⟩
  dsimp only
  rw [sample_form]
  positivity

private lemma projected_law (u : Row m) (hu : ‖u‖ = 1) :
    (stdGaussian (Row m)).map (fun x ↦ ⟪u, x⟫) = gaussianReal 0 1 := by
  change (stdGaussian (Row m)).map (innerSL ℝ u) = _
  rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, innerSL_apply_norm, hu]
  simp

private lemma orthogonal_direction (a : Fin 8 → Row 9) :
    ∃ u : Row 9, ‖u‖ = 1 ∧ ∀ i, ⟪u, a i⟫ = 0 := by
  let L : Row 9 →ₗ[ℝ] (Fin 8 → ℝ) := LinearMap.pi fun i ↦ innerₗ (Row 9) (a i)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) (by simp [Row]))
  refine ⟨‖v‖⁻¹ • v, norm_smul_inv_norm (𝕜 := ℝ) hv0, fun i ↦ ?_⟩
  have h : ⟪a i, v⟫ = 0 := congrFun (LinearMap.mem_ker.mp hv) i
  rw [real_inner_comm, real_inner_smul_right, h, mul_zero]

private lemma gaussian_product_density :
    (Measure.pi fun _ : Fin 10 ↦ gaussianReal 0 1) =
      (volume : Measure (Fin 10 → ℝ)).withDensity
        (fun x ↦ ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))) := by
  apply Measure.pi_eq
  intro s hs
  let ν := fun i : Fin 10 ↦ (volume : Measure ℝ).restrict (s i)
  have hi (i : Fin 10) : Integrable (gaussianPDFReal 0 1) (ν i) :=
    (integrable_gaussianPDFReal _ _).restrict
  have hnn (x : Fin 10 → ℝ) : 0 ≤ ∏ i, gaussianPDFReal 0 1 (x i) :=
    Finset.prod_nonneg fun _ _ ↦ gaussianPDFReal_nonneg _ _ _
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  change (∫⁻ x, ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))
    ∂((Measure.pi fun _ : Fin 10 ↦ volume).restrict (Set.univ.pi s))) = _
  rw [Measure.restrict_pi_pi, ← ofReal_integral_eq_lintegral_ofReal
    (Integrable.fintype_prod (f := fun _ ↦ gaussianPDFReal 0 1) hi) (ae_of_all _ hnn),
    integral_fintype_prod_eq_prod (fun _ : Fin 10 ↦ gaussianPDFReal 0 1)]
  simp_rw [gaussianReal_apply_eq_integral 0 (show (1 : ℝ≥0) ≠ 0 by simp)]
  exact ENNReal.ofReal_prod_of_nonneg fun _ _ ↦
    integral_nonneg (gaussianPDFReal_nonneg _ _)

/- 在十维开球内用球面上的密度作下界，体积因子中的 π 恰好消去。 -/
private def smallBall : Set (Fin 10 → ℝ) :=
  (WithLp.toLp 2) ⁻¹' Metric.ball (0 : Row 10) (Real.sqrt 2)

private lemma smallBall_meas : MeasurableSet smallBall :=
  measurableSet_ball.preimage (PiLp.volume_preserving_toLp (Fin 10)).measurable

private lemma smallBall_sum {x : Fin 10 → ℝ} (hx : x ∈ smallBall) :
    ∑ i, (x i) ^ 2 < 2 := by
  change dist (WithLp.toLp 2 x : Row 10) 0 < Real.sqrt 2 at hx
  rwa [dist_zero_right, Real.lt_sqrt (norm_nonneg _), EuclideanSpace.real_norm_sq_eq] at hx

private lemma density_on_ball (x : Fin 10 → ℝ) (hx : x ∈ smallBall) :
    (2 * Real.pi)⁻¹ ^ 5 * Real.exp (-1) ≤ ∏ i, gaussianPDFReal 0 1 (x i) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum,
    ← Finset.sum_div, Finset.sum_neg_distrib]
  have he : (Real.sqrt (2 * Real.pi))⁻¹ ^ 10 = (2 * Real.pi)⁻¹ ^ 5 := by
    rw [show (10 : ℕ) = 2 * 5 by rfl, pow_mul, inv_pow _ 2, Real.sq_sqrt (by positivity)]
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  linarith [smallBall_sum hx]

private lemma smallBall_prob :
    ENNReal.ofReal (Real.exp (-1) / 120) ≤
      (Measure.pi fun _ : Fin 10 ↦ gaussianReal 0 1) smallBall := by
  rw [gaussian_product_density, withDensity_apply _ smallBall_meas]
  let d := (2 * Real.pi)⁻¹ ^ 5 * Real.exp (-1)
  calc
    _ = ∫⁻ _ in smallBall, ENNReal.ofReal d := by
      rw [setLIntegral_const, smallBall,
        (PiLp.volume_preserving_toLp (Fin 10)).measure_preimage
          measurableSet_ball.nullMeasurableSet,
        InnerProductSpace.volume_ball_of_dim_even (k := 5) (by simp),
        finrank_euclideanSpace_fin, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (show 0 ≤ d by
          unfold d
          positivity)]
      congr 1
      unfold d
      rw [show (10 : ℕ) = 2 * 5 by rfl, pow_mul (Real.sqrt 2), Real.sq_sqrt (by norm_num)]
      norm_num [Nat.factorial]
      field_simp
      ring
    _ ≤ _ := setLIntegral_mono' smallBall_meas fun x hx ↦
      ENNReal.ofReal_le_ofReal (density_on_ball x hx)

private lemma numeric_gap : 4 * Real.exp (-9) < Real.exp (-1) / 120 := by
  have h : (480 : ℝ) < Real.exp 8 := by
    have t : Real.exp 8 = Real.exp 1 ^ 8 := by
      simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul 1 8
    rw [t]
    exact lt_of_lt_of_le (show (480 : ℝ) < (5 / 2 : ℝ) ^ 8 by norm_num)
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 8)
  rw [lt_div_iff₀ (by norm_num)]
  calc
    _ = Real.exp (-9) * 480 := by ring
    _ < Real.exp (-9) * Real.exp 8 := mul_lt_mul_of_pos_left h (Real.exp_pos _)
    _ = _ := by rw [← Real.exp_add]; norm_num

private abbrev Idx := Fin 8 ⊕ Fin 10

private lemma card_idx : Fintype.card Idx = 18 := by simp [Idx]

private def witnessSet : Set (Idx → Row 9) :=
  {x | ∃ u : Row 9, ‖u‖ = 1 ∧ ∑ i, ⟪u, x i⟫ ^ 2 < 2}

private lemma witness_meas : MeasurableSet witnessSet := by
  apply IsOpen.measurableSet
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨u, hu, hx⟩
  exact ⟨{y | ∑ i, ⟪u, y i⟫ ^ 2 < (2 : ℝ)}, fun _ hy ↦ ⟨u, hu, hy⟩,
    isOpen_lt (by fun_prop) continuous_const, hx⟩

private lemma projected_sample (u : Row 9) (hu : ‖u‖ = 1) :
    (Measure.pi fun _ : Fin 10 ↦ stdGaussian (Row 9)).map
      (fun x i ↦ ⟪u, x i⟫) = Measure.pi fun _ ↦ gaussianReal 0 1 := by
  rw [Measure.pi_map_pi (f := fun _ x ↦ ⟪u, x⟫) (fun _ ↦ by fun_prop)]
  simp_rw [projected_law u hu]

/- 先固定八行，再在每个截面内取正交方向。无需对方向作可测选择。 -/
private lemma witness_prob :
    ENNReal.ofReal (Real.exp (-1) / 120) ≤
      (Measure.pi fun _ : Idx ↦ stdGaussian (Row 9)) witnessSet := by
  let e := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Idx ↦ Row 9)).symm
  have mp := measurePreserving_sumPiEquivProdPi_symm (fun _ : Idx ↦ stdGaussian (Row 9))
  rw [← mp.measure_preimage_equiv witnessSet, Measure.prod_apply (e.measurable witness_meas)]
  let μ := Measure.pi fun _ : Fin 8 ↦ stdGaussian (Row 9)
  refine le_trans (b := ∫⁻ _ , ENNReal.ofReal (Real.exp (-1) / 120) ∂μ)
    (by simp [μ]) (lintegral_mono fun a ↦ ?_)
  obtain ⟨u, hu, ha⟩ := orthogonal_direction a
  refine smallBall_prob.trans ?_
  rw [← projected_sample u hu, Measure.map_apply (by fun_prop) smallBall_meas]
  apply measure_mono
  intro b hb
  refine ⟨u, hu, ?_⟩
  rw [Fintype.sum_sum_type]
  change (∑ i, ⟪u, a i⟫ ^ 2) + (∑ i, ⟪u, b i⟫ ^ 2) < 2
  simpa [ha] using smallBall_sum (x := fun i ↦ ⟪u, b i⟫) hb

private lemma gaussian_failure :
    ENNReal.ofReal (4 * Real.exp (-(Fintype.card Idx : ℝ) / 2)) <
      (Measure.pi fun _ : Idx ↦ multivariateGaussian 0 (1 : Matrix (Fin 9) (Fin 9) ℝ))
        {x | leastEigenvalue (sampleCov x) <
          leastEigenvalue (1 : Matrix (Fin 9) (Fin 9) ℝ) / 9} := by
  have h1 : leastEigenvalue (1 : Matrix (Fin 9) (Fin 9) ℝ) = 1 := by
    simpa only [one_smul] using least_scalar (m := 9) 1
  simp only [multivariateGaussian_zero_one, h1, card_idx]
  have hg : ENNReal.ofReal (4 * Real.exp (-(18 : ℝ) / 2)) <
      ENNReal.ofReal (Real.exp (-1) / 120) := by
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    rw [show -(18 : ℝ) / 2 = -9 by norm_num]
    exact numeric_gap
  push_cast
  refine hg.trans_le (witness_prob.trans (measure_mono ?_))
  rintro x ⟨u, hu, hx⟩
  apply lt_of_le_of_lt (least_le x u hu)
  rw [card_idx]
  push_cast
  linarith

/- 以概率 q 取零行，以概率 1 - q 取标准高斯行。 -/
private def mixture (m : ℕ) (q : ℝ) : Measure (Row m) :=
  ENNReal.ofReal q • Measure.dirac 0 + ENNReal.ofReal (1 - q) • stdGaussian (Row m)

variable {q : ℝ}

private lemma mixture_prob (m : ℕ) (hq : 0 < q) (hq' : q < 1) :
    IsProbabilityMeasure (mixture m q) := by
  constructor
  simp only [mixture, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
    mul_one, ← ENNReal.ofReal_add hq.le (sub_nonneg.mpr hq'.le), add_sub_cancel,
    ENNReal.ofReal_one]

private lemma mixture_integral {f : Row m → ℝ} (hq : 0 < q) (hq' : q < 1)
    (hf : Integrable f (stdGaussian (Row m))) :
    (∫ x, f x ∂mixture m q) = q * f 0 + (1 - q) * ∫ x, f x ∂stdGaussian (Row m) := by
  have hd : Integrable f (Measure.dirac 0) := integrable_dirac (by finiteness)
  rw [mixture, integral_add_measure (hd.smul_measure ENNReal.ofReal_ne_top)
    (hf.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_dirac, ENNReal.toReal_ofReal hq.le, ENNReal.toReal_ofReal (sub_nonneg.mpr hq'.le),
    smul_eq_mul, smul_eq_mul]

private lemma mixture_projections (hq : 0 < q) (hq' : q < 1)
    (u : Row m) (hu : ‖u‖ = 1) :
    HasSubgaussianMGF (fun x ↦ ⟪u, x⟫) 1 (mixture m q) ∧
    (∫ x, ⟪u, x⟫ ∂mixture m q) = 0 ∧ (∫ x, ⟪u, x⟫ ^ 2 ∂mixture m q) = 1 - q := by
  have hsg : HasSubgaussianMGF (fun x ↦ ⟪u, x⟫) 1 (stdGaussian (Row m)) := by
    rw [← HasSubgaussianMGF.id_map_iff (by fun_prop), projected_law u hu]
    exact ⟨fun t ↦ integrable_exp_mul_gaussianReal t, fun t ↦ by simp [mgf_id_gaussianReal]⟩
  have hi : Integrable (fun x ↦ ⟪u, x⟫) (stdGaussian (Row m)) := hsg.integrable
  have hz : (∫ x, ⟪u, x⟫ ∂stdGaussian (Row m)) = 0 :=
    integral_strongDual_stdGaussian (innerSL ℝ u)
  have hs : (∫ x, ⟪u, x⟫ ^ 2 ∂stdGaussian (Row m)) = 1 := by
    have hv := variance_dual_stdGaussian (innerSL ℝ u)
    rw [variance_eq_integral (by fun_prop), innerSL_apply_norm, hu] at hv
    simpa only [innerSL_apply_apply, hz, sub_zero, one_pow] using hv
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro t
    have hd : Integrable (fun x ↦ Real.exp (t * ⟪u, x⟫)) (Measure.dirac 0) :=
      integrable_dirac (by finiteness)
    exact (hd.smul_measure ENNReal.ofReal_ne_top).add_measure
      ((hsg.integrable_exp_mul t).smul_measure ENNReal.ofReal_ne_top)
  · intro t
    unfold mgf
    rw [mixture_integral hq hq' (hsg.integrable_exp_mul t), inner_zero_right, mul_zero,
      Real.exp_zero, mul_one, NNReal.coe_one, one_mul]
    have h := hsg.mgf_le t
    simp only [mgf, NNReal.coe_one, one_mul] at h
    have he : 1 ≤ Real.exp (t ^ 2 / 2) := Real.one_le_exp (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hq'.le),
      mul_le_mul_of_nonneg_left he hq.le]
  · rw [mixture_integral hq hq' hi, hz, inner_zero_right]
    ring
  · have hi2 := (IsGaussian.memLp_dual (stdGaussian (Row m)) (innerSL ℝ u) 2
      (by norm_num)).integrable_sq
    simp only [innerSL_apply_apply] at hi2
    rw [mixture_integral hq hq' hi2, hs, inner_zero_right]
    ring

private lemma choose_weight (n : ℕ) {p : ℝ} (hp : p < 1) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ p < q ^ n := by
  have hc : ContinuousAt (fun x : ℝ ↦ x ^ n) 1 := by fun_prop
  have he := hc.eventually_const_lt (show p < (1 : ℝ) ^ n by simpa using hp)
  obtain ⟨q, hq, hq0, hpn⟩ := ((frequently_lt_nhds (1 : ℝ)).and_eventually
    ((lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)).and he)).exists
  exact ⟨q, hq0, hq, hpn⟩

private lemma all_zero_prob (I : Type) [Fintype I] (m : ℕ) (hq : 0 < q) (hq' : q < 1) :
    ENNReal.ofReal (q ^ Fintype.card I) ≤
      (Measure.pi fun _ : I ↦ mixture m q) {0} := by
  let _ := mixture_prob m hq hq'
  rw [Measure.pi_singleton, ENNReal.ofReal_pow hq.le]
  have h0 : ENNReal.ofReal q ≤ mixture m q {0} := by
    unfold mixture
    rw [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton _),
      smul_eq_mul, mul_one]
    exact le_add_of_nonneg_right zero_le
  simp only [Pi.zero_apply, Finset.prod_const, Finset.card_univ]
  exact ENNReal.pow_le_pow_left h0

end CovarianceCounterexample

open CovarianceCounterexample

theorem OMA.solution : type_of% @OMA.S_mo_336907_c2.main := by
  constructor
  · intro h
    exact gaussian_failure.not_ge
      (h Idx 9 1 (by rw [card_idx]) Matrix.PosSemidef.one)
  · intro I _ m _ _ c p hc hp hp'
    obtain ⟨q, hq, hq', hpq⟩ := choose_weight (Fintype.card I) hp'
    have hs : 0 < 1 - q := sub_pos.mpr hq'
    refine ⟨mixture m q, 1 - q, mixture_prob m hq hq', hs, mixture_projections hq hq', ?_⟩
    refine ((ENNReal.ofReal_lt_ofReal_iff (hp.trans hpq)).mpr hpq).trans_le
      ((all_zero_prob I m hq hq').trans (measure_mono ?_))
    rintro x (rfl : x = 0)
    obtain ⟨u, hu⟩ := unit_exists m
    apply lt_of_le_of_lt (least_le _ u hu)
    rw [least_scalar]
    simpa using mul_pos hc hs

end
