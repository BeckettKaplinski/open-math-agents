import OMAStatements.S_mo_380588_c2

open MeasureTheory Matrix
open scoped ENNReal ComplexOrder

namespace OMA_mo_380588_c2_aux

open OMA.S_mo_380588_c2

lemma stdComplexGauss_nonneg (z : ℂ) : 0 ≤ stdComplexGauss z := by
  unfold stdComplexGauss; positivity

lemma stdComplexGauss_measurable : Measurable stdComplexGauss := by
  unfold stdComplexGauss
  exact measurable_const.mul (Real.measurable_exp.comp (Complex.continuous_normSq.measurable.neg))

lemma gammaPDF_nonneg (k : ℕ) (x : ℝ) : 0 ≤ gammaPDF k x := by
  unfold gammaPDF
  split_ifs with hx
  · exact div_nonneg (mul_nonneg (pow_nonneg hx.le _) (Real.exp_pos _).le) (by positivity)
  · exact le_rfl

lemma gammaPDF_measurable (k : ℕ) : Measurable (gammaPDF k) := by
  unfold gammaPDF
  exact Measurable.ite measurableSet_Ioi
    (((measurable_id.pow_const (k - 1)).mul (Real.measurable_exp.comp measurable_neg)).div_const _)
    measurable_const

lemma stdRealGauss_pdf_nonneg (x : ℝ) :
    0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by positivity

lemma stdRealGauss_isProb : IsProbabilityMeasure stdRealGaussMeasure := by
  refine ⟨?_⟩
  unfold stdRealGaussMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) volume := by
    have := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (Real.sqrt (2 * Real.pi))⁻¹
    refine this.congr (Filter.Eventually.of_forall fun x => by congr 2; ring)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall stdRealGauss_pdf_nonneg)]
  have hval : ∫ x : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) = 1 := by
    have heq : (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) =
        fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
      ext x; ring
    rw [heq, integral_const_mul, integral_gaussian (1 / 2)]
    rw [show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring,
        inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']
  rw [hval, ENNReal.ofReal_one]

lemma stdComplexGauss_isProb : IsProbabilityMeasure stdComplexGaussMeasure := by
  refine ⟨?_⟩
  unfold stdComplexGaussMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding]
  have hsplit : ∀ p : ℝ × ℝ,
      ENNReal.ofReal (stdComplexGauss (Complex.measurableEquivRealProd.symm p)) =
      ENNReal.ofReal ((Real.sqrt Real.pi)⁻¹ * Real.exp (-p.1 ^ 2)) *
      ENNReal.ofReal ((Real.sqrt Real.pi)⁻¹ * Real.exp (-p.2 ^ 2)) := by
    intro p
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold stdComplexGauss
    rw [show Complex.normSq (Complex.measurableEquivRealProd.symm p) = p.1 ^ 2 + p.2 ^ 2 by
      simp [Complex.normSq_apply, sq]]
    rw [show ((Real.sqrt Real.pi)⁻¹ * Real.exp (-p.1 ^ 2)) * ((Real.sqrt Real.pi)⁻¹ * Real.exp (-p.2 ^ 2)) =
        ((Real.sqrt Real.pi)⁻¹ * (Real.sqrt Real.pi)⁻¹) * (Real.exp (-p.1 ^ 2) * Real.exp (-p.2 ^ 2)) by ring,
        ← mul_inv, Real.mul_self_sqrt Real.pi_pos.le, ← Real.exp_add]
    congr 2; ring
  simp_rw [hsplit]
  have h1d_int : Integrable (fun x : ℝ => (Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2)) volume := by
    have := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul (Real.sqrt Real.pi)⁻¹
    refine this.congr (Filter.Eventually.of_forall fun x => by congr 2; ring)
  have h1d_val : ∫⁻ x : ℝ, ENNReal.ofReal ((Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2)) ∂volume = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal h1d_int (Filter.Eventually.of_forall fun _ => by positivity)]
    have : ∫ x : ℝ, (Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2) = 1 := by
      have heq : (fun x : ℝ => (Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2)) =
          fun x : ℝ => (Real.sqrt Real.pi)⁻¹ * Real.exp (-(1 : ℝ) * x ^ 2) := by
        ext x; ring
      rw [heq, integral_const_mul, integral_gaussian 1, div_one,
          inv_mul_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne']
    rw [this, ENNReal.ofReal_one]
  have hmeas1 : Measurable (fun x : ℝ => ENNReal.ofReal ((Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2))) := by
    fun_prop
  change ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((Real.sqrt Real.pi)⁻¹ * Real.exp (-p.1 ^ 2)) * ENNReal.ofReal ((Real.sqrt Real.pi)⁻¹ * Real.exp (-p.2 ^ 2)) ∂(volume.prod volume) = 1
  have hmp_p : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal ((Real.sqrt Real.pi)⁻¹ * Real.exp (-p.1 ^ 2)) *
        ENNReal.ofReal ((Real.sqrt Real.pi)⁻¹ * Real.exp (-p.2 ^ 2)) :=
    (hmeas1.comp measurable_fst).mul (hmeas1.comp measurable_snd)
  rw [lintegral_prod _ hmp_p.aemeasurable]
  have hstep : ∀ x : ℝ,
      ∫⁻ y : ℝ, ENNReal.ofReal ((Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2)) *
        ENNReal.ofReal ((Real.sqrt Real.pi)⁻¹ * Real.exp (-y ^ 2)) ∂volume =
      ENNReal.ofReal ((Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2)) := by
    intro x; rw [lintegral_const_mul _ hmeas1, h1d_val, mul_one]
  simp_rw [hstep]
  exact h1d_val

lemma gammaMeasure_lintegral_rpow {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : -(k : ℝ) < s) :
    ∫⁻ x : ℝ, ENNReal.ofReal (x ^ s) ∂(gammaMeasure k) =
      ENNReal.ofReal (Real.Gamma ((k : ℝ) + s) / Real.Gamma (k : ℝ)) := by
  unfold gammaMeasure
  have hd : Measurable fun x : ℝ => ENNReal.ofReal (gammaPDF k x) :=
    ENNReal.measurable_ofReal.comp (gammaPDF_measurable k)
  have hg : Measurable fun x : ℝ => ENNReal.ofReal (x ^ s) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const s)
  rw [lintegral_withDensity_eq_lintegral_mul volume hd hg]
  simp only [Pi.mul_apply]
  have hks_pos : 0 < (k : ℝ) + s := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hcompl : ∫⁻ x in (Set.Ioi (0 : ℝ))ᶜ,
      ENNReal.ofReal (gammaPDF k x) * ENNReal.ofReal (x ^ s) ∂volume = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Ioi.compl (g := 0) fun x hx => by
      unfold gammaPDF; simp only [Set.mem_compl_iff, Set.mem_Ioi] at hx; rw [if_neg hx]; simp]
    simp
  rw [← lintegral_add_compl _ measurableSet_Ioi, hcompl, add_zero]
  have hcongr : ∀ x ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (gammaPDF k x) * ENNReal.ofReal (x ^ s) =
      ENNReal.ofReal (((Nat.factorial (k - 1) : ℝ)⁻¹) * (Real.exp (-x) * x ^ (((k : ℝ) + s) - 1))) := by
    intro x hx
    have hx_pos : 0 < x := hx
    rw [← ENNReal.ofReal_mul (gammaPDF_nonneg k x)]
    congr 1
    unfold gammaPDF; rw [if_pos hx_pos]
    have hpow : x ^ (k - 1) * x ^ s = x ^ (((k : ℝ) + s) - 1) := by
      rw [← Real.rpow_natCast x (k - 1), ← Real.rpow_add hx_pos]
      congr 1; rw [Nat.cast_sub hk, Nat.cast_one]; ring
    calc x ^ (k - 1) * Real.exp (-x) / (Nat.factorial (k - 1) : ℝ) * x ^ s
        = (Nat.factorial (k - 1) : ℝ)⁻¹ * (Real.exp (-x) * (x ^ (k - 1) * x ^ s)) := by ring
      _ = _ := by rw [hpow]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr]
  have hint_gamma : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (((k : ℝ) + s) - 1)) (Set.Ioi 0) volume :=
    Real.GammaIntegral_convergent hks_pos
  have hint : IntegrableOn
      (fun x : ℝ => (Nat.factorial (k - 1) : ℝ)⁻¹ * (Real.exp (-x) * x ^ (((k : ℝ) + s) - 1)))
      (Set.Ioi 0) volume := hint_gamma.const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ioi) fun x hx => by
      exact mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_of_lt hx) _)))]
  congr 1
  rw [integral_const_mul, ← Real.Gamma_eq_integral hks_pos]
  have hGk : Real.Gamma (k : ℝ) = (Nat.factorial (k - 1) : ℝ) := by
    have : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (Nat.sub_add_cancel hk).symm
    rw [this, Real.Gamma_nat_eq_factorial]
  rw [hGk, div_eq_inv_mul]

lemma gammaMeasure_isProb {k : ℕ} (hk : 1 ≤ k) : IsProbabilityMeasure (gammaMeasure k) := by
  refine ⟨?_⟩
  have h := gammaMeasure_lintegral_rpow hk (s := 0) (by
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    linarith)
  simp only [Real.rpow_zero, ENNReal.ofReal_one, lintegral_one, add_zero] at h
  have hGpos : 0 < Real.Gamma (k : ℝ) := Real.Gamma_pos_of_pos (by exact_mod_cast hk)
  rw [div_self hGpos.ne', ENNReal.ofReal_one] at h
  exact h

lemma gammaMeasure_Iic_zero (k : ℕ) : gammaMeasure k (Set.Iic 0) = 0 := by
  unfold gammaMeasure
  rw [withDensity_apply _ measurableSet_Iic]
  rw [setLIntegral_congr_fun measurableSet_Iic (g := 0) fun x hx => by
    unfold gammaPDF; rw [if_neg (not_lt_of_ge hx)]; simp]
  simp

lemma lintegral_exp_one_polar (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z : ℂ, f (Complex.normSq z) ∂stdComplexGaussMeasure =
      ∫⁻ u : ℝ, f u ∂(gammaMeasure 1) := by
  unfold stdComplexGaussMeasure gammaMeasure
  have hd1 : Measurable fun z : ℂ => ENNReal.ofReal (stdComplexGauss z) :=
    ENNReal.measurable_ofReal.comp stdComplexGauss_measurable
  have hg1 : Measurable fun z : ℂ => f (Complex.normSq z) := hf.comp Complex.continuous_normSq.measurable
  have hd2 : Measurable fun x : ℝ => ENNReal.ofReal (gammaPDF 1 x) :=
    ENNReal.measurable_ofReal.comp (gammaPDF_measurable 1)
  rw [lintegral_withDensity_eq_lintegral_mul volume hd1 hg1,
      lintegral_withDensity_eq_lintegral_mul volume hd2 hf]
  simp only [Pi.mul_apply]
  rw [← Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding]
  have hrew : ∀ p : ℝ × ℝ,
      ENNReal.ofReal (stdComplexGauss (Complex.measurableEquivRealProd.symm p)) *
        f (Complex.normSq (Complex.measurableEquivRealProd.symm p)) =
      ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2))) * f (p.1 ^ 2 + p.2 ^ 2) := by
    intro p
    simp [stdComplexGauss, Complex.normSq_apply, sq]
  simp_rw [hrew]
  rw [← lintegral_comp_polarCoord_symm]
  have hpolar : ∀ q : ℝ × ℝ,
      q ∈ polarCoord.target →
      ENNReal.ofReal q.1 * (ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-((polarCoord.symm q).1 ^ 2 + (polarCoord.symm q).2 ^ 2))) *
        f ((polarCoord.symm q).1 ^ 2 + (polarCoord.symm q).2 ^ 2)) =
      ENNReal.ofReal (q.1 * Real.pi⁻¹ * Real.exp (-q.1 ^ 2)) * f (q.1 ^ 2) := by
    intro q hq
    have hr : 0 < q.1 := hq.1
    have hsq : (polarCoord.symm q).1 ^ 2 + (polarCoord.symm q).2 ^ 2 = q.1 ^ 2 := by
      simp only [polarCoord_symm_apply]
      calc (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2
          = q.1 ^ 2 * (Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2) := by ring
        _ = q.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    rw [hsq, ← mul_assoc, ← ENNReal.ofReal_mul hr.le]
    congr 2; ring
  simp only [smul_eq_mul]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hpolar]
  rw [show polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi from rfl,
      show (volume : Measure (ℝ × ℝ)).restrict (Set.Ioi 0 ×ˢ Set.Ioo (-Real.pi) Real.pi) =
        (volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) from (Measure.prod_restrict _ _).symm]
  have hm_r : Measurable fun r : ℝ => ENNReal.ofReal (r * Real.pi⁻¹ * Real.exp (-r ^ 2)) * f (r ^ 2) :=
    (ENNReal.measurable_ofReal.comp ((measurable_id.mul_const _).mul
      (Real.measurable_exp.comp (measurable_id.pow_const 2).neg))).mul
      (hf.comp (measurable_id.pow_const 2))
  have hm_r' : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (p.1 * Real.pi⁻¹ * Real.exp (-p.1 ^ 2)) * f (p.1 ^ 2) :=
    hm_r.comp measurable_fst
  rw [lintegral_prod _ hm_r'.aemeasurable]
  have hθ_int : ∀ r : ℝ,
      ∫⁻ _θ in Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (r * Real.pi⁻¹ * Real.exp (-r ^ 2)) * f (r ^ 2) ∂volume =
      ENNReal.ofReal (2 * Real.pi) *
        (ENNReal.ofReal (r * Real.pi⁻¹ * Real.exp (-r ^ 2)) * f (r ^ 2)) := by
    intro r
    rw [setLIntegral_const, Real.volume_Ioo, mul_comm]
    congr 2; ring
  simp_rw [hθ_int]
  have hsimp_r : ∀ r ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (2 * Real.pi) *
        (ENNReal.ofReal (r * Real.pi⁻¹ * Real.exp (-r ^ 2)) * f (r ^ 2)) =
      ENNReal.ofReal (2 * r) * (ENNReal.ofReal (Real.exp (-r ^ 2)) * f (r ^ 2)) := by
    intro r hr
    have hr0 : 0 ≤ r := le_of_lt hr
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi)]
    conv_rhs => rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * r)]
    congr 2; field_simp [Real.pi_pos.ne']
  rw [setLIntegral_congr_fun measurableSet_Ioi hsimp_r]
  have hchg := lintegral_image_eq_lintegral_abs_deriv_mul (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi
    (f := fun r : ℝ => r ^ 2) (f' := fun r : ℝ => 2 * r)
    (fun r _ => (by simpa using hasDerivAt_pow 2 r : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r).hasDerivWithinAt)
    (fun x hx y hy hxy => by
      have hx0 : 0 < x := hx; have hy0 : 0 < y := hy
      nlinarith)
    (fun u : ℝ => ENNReal.ofReal (Real.exp (-u)) * f u)
  have himg : (fun r : ℝ => r ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨r, hr, rfl⟩; positivity
    · intro hu; exact ⟨Real.sqrt u, Real.sqrt_pos.mpr hu, Real.sq_sqrt hu.le⟩
  rw [himg] at hchg
  have hpos_d : ∀ r ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal |2 * r| * (ENNReal.ofReal (Real.exp (-r ^ 2)) * f (r ^ 2)) =
      ENNReal.ofReal (2 * r) * (ENNReal.ofReal (Real.exp (-r ^ 2)) * f (r ^ 2)) := by
    intro r hr; rw [abs_of_pos (by linarith [Set.mem_Ioi.mp hr])]
  rw [← setLIntegral_congr_fun measurableSet_Ioi hpos_d, ← hchg]
  have hrhs_zero : ∫⁻ u in (Set.Ioi (0 : ℝ))ᶜ, ENNReal.ofReal (gammaPDF 1 u) * f u ∂volume = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Ioi.compl (g := 0) fun u hu => by
      unfold gammaPDF; simp only [Set.mem_compl_iff, Set.mem_Ioi] at hu; rw [if_neg hu]; simp]
    simp
  conv_rhs => rw [← lintegral_add_compl _ (measurableSet_Ioi (a := (0 : ℝ))), hrhs_zero, add_zero]
  refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  unfold gammaPDF; rw [if_pos (Set.mem_Ioi.mp hu)]; simp

lemma beta_nat_integral (a b : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ b =
      ((Nat.factorial a : ℝ) * (Nat.factorial b : ℝ)) / (Nat.factorial (a + b + 1) : ℝ) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero]
    rw [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero a), sub_zero]
    have hf : (Nat.factorial (a + 1) : ℝ) = ((a + 1 : ℕ) : ℝ) * (Nat.factorial a : ℝ) := by
      exact_mod_cast Nat.factorial_succ a
    have h1 : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : (Nat.factorial a : ℝ) ≠ 0 := by positivity
    rw [hf]; field_simp [h1, h2]; push_cast; rfl
  | succ b ih =>
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => t ^ (a + 1) / ((a + 1 : ℕ) : ℝ) * (1 - t) ^ (b + 1))
          (t ^ a * (1 - t) ^ (b + 1) -
            ((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ) * (t ^ (a + 1) * (1 - t) ^ b)) t := by
      intro t _
      have h1 : HasDerivAt (fun t : ℝ => t ^ (a + 1) / ((a + 1 : ℕ) : ℝ)) (t ^ a) t := by
        refine ((hasDerivAt_pow (a + 1) t).div_const _).congr_deriv ?_
        have hne : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        simp only [Nat.add_sub_cancel]; field_simp [hne]
      have h2 : HasDerivAt (fun t : ℝ => (1 - t) ^ (b + 1)) (-((b + 1 : ℕ) : ℝ) * (1 - t) ^ b) t := by
        have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
          simpa [sub_eq_add_neg] using (hasDerivAt_id t).neg.const_add (1 : ℝ)
        refine ((hsub.pow (b + 1))).congr_deriv ?_
        simp only [Nat.add_sub_cancel]; ring
      refine (h1.mul h2).congr_deriv ?_; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((((continuous_pow a).mul ((continuous_const.sub continuous_id).pow (b + 1))).sub
        (continuous_const.mul ((continuous_pow (a + 1)).mul ((continuous_const.sub continuous_id).pow b)))).intervalIntegrable 0 1)
    simp only [sub_self, zero_pow (Nat.succ_ne_zero b), mul_zero, zero_pow (Nat.succ_ne_zero a), zero_div, sub_zero] at hftc
    have hi1 : IntervalIntegrable (fun t : ℝ => t ^ a * (1 - t) ^ (b + 1)) volume 0 1 :=
      ((continuous_pow a).mul ((continuous_const.sub continuous_id).pow (b + 1))).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun t : ℝ => ((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ) * (t ^ (a + 1) * (1 - t) ^ b)) volume 0 1 :=
      (continuous_const.mul ((continuous_pow (a + 1)).mul ((continuous_const.sub continuous_id).pow b))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul] at hftc
    have hftc' : (∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ (b + 1)) = ((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ) * ∫ x in (0 : ℝ)..1, x ^ (a + 1) * (1 - x) ^ b := by linarith
    rw [hftc', ih (a + 1)]

    have ha1 : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfa : (Nat.factorial (a + 1) : ℝ) = ((a + 1 : ℕ) : ℝ) * (Nat.factorial a : ℝ) := by
      exact_mod_cast Nat.factorial_succ a
    have hfb : (Nat.factorial (b + 1) : ℝ) = ((b + 1 : ℕ) : ℝ) * (Nat.factorial b : ℝ) := by
      exact_mod_cast Nat.factorial_succ b
    have hsum : a + 1 + b + 1 = a + (b + 1) + 1 := by omega
    rw [hsum, hfa, hfb]; field_simp [ha1]

lemma lintegral_gamma_add {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x : ℝ, ∫⁻ y : ℝ, f (x + y) ∂(gammaMeasure b) ∂(gammaMeasure a) =
      ∫⁻ s : ℝ, f s ∂(gammaMeasure (a + b)) := by
  have hrew : ∀ g : ℝ → ℝ≥0∞, Measurable g → ∀ k : ℕ,
      ∫⁻ x : ℝ, g x ∂(gammaMeasure k) = ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (gammaPDF k x) * g x ∂volume := by
    intro g hg k
    unfold gammaMeasure
    have hdk : Measurable fun x : ℝ => ENNReal.ofReal (gammaPDF k x) := ENNReal.measurable_ofReal.comp (gammaPDF_measurable k)
    rw [lintegral_withDensity_eq_lintegral_mul volume hdk hg]
    simp only [Pi.mul_apply]
    have hz : ∫⁻ x in (Set.Ioi (0 : ℝ))ᶜ, ENNReal.ofReal (gammaPDF k x) * g x ∂volume = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Ioi.compl (g := 0) fun x hx => by
        unfold gammaPDF; simp only [Set.mem_compl_iff, Set.mem_Ioi] at hx; rw [if_neg hx]; simp]
      simp
    rw [← lintegral_add_compl _ measurableSet_Ioi, hz, add_zero]
  rw [hrew _ (by
    have hmf : Measurable (fun p : ℝ × ℝ => f (p.1 + p.2)) := hf.comp (measurable_fst.add measurable_snd)
    have : SigmaFinite (gammaMeasure b) := by
      have := gammaMeasure_isProb hb; infer_instance
    exact hmf.lintegral_prod_right') a]
  have hinner : ∀ x ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (gammaPDF a x) * ∫⁻ y : ℝ, f (x + y) ∂(gammaMeasure b) =
      ∫⁻ s in Set.Ioi x, ENNReal.ofReal (gammaPDF a x * gammaPDF b (s - x)) * f s ∂volume := by
    intro x _
    have hfx : Measurable fun y : ℝ => f (x + y) := hf.comp (measurable_const.add measurable_id)
    have hprod_m : Measurable fun y : ℝ => ENNReal.ofReal (gammaPDF b y) * f (x + y) :=
      (ENNReal.measurable_ofReal.comp (gammaPDF_measurable b)).mul hfx
    rw [hrew _ hfx b, ← lintegral_const_mul _ hprod_m]
    have hshift := lintegral_add_left_eq_self (μ := volume)
      (fun s : ℝ => Set.indicator (Set.Ioi x) (fun s => ENNReal.ofReal (gammaPDF a x * gammaPDF b (s - x)) * f s) s) x
    rw [show ∫⁻ y : ℝ, ENNReal.ofReal (gammaPDF a x) * (ENNReal.ofReal (gammaPDF b y) * f (x + y)) ∂volume.restrict (Set.Ioi 0) =
          ∫⁻ y : ℝ, Set.indicator (Set.Ioi 0) (fun y => ENNReal.ofReal (gammaPDF a x) * (ENNReal.ofReal (gammaPDF b y) * f (x + y))) y ∂volume from
            (lintegral_indicator measurableSet_Ioi _).symm,
        show ∫⁻ s : ℝ, ENNReal.ofReal (gammaPDF a x * gammaPDF b (s - x)) * f s ∂volume.restrict (Set.Ioi x) =
          ∫⁻ s : ℝ, Set.indicator (Set.Ioi x) (fun s => ENNReal.ofReal (gammaPDF a x * gammaPDF b (s - x)) * f s) s ∂volume from
            (lintegral_indicator measurableSet_Ioi _).symm,
        ← hshift]
    refine lintegral_congr fun y => ?_
    by_cases hy : 0 < y
    · have hxy : x < x + y := by linarith
      simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hy), Set.indicator_of_mem (Set.mem_Ioi.mpr hxy),
        add_sub_cancel_left]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (gammaPDF_nonneg a x)]
    · have hxy : ¬ x < x + y := by linarith
      simp [Set.mem_Ioi, hy, hxy]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
  have hswap : ∫⁻ x in Set.Ioi (0 : ℝ),
      ∫⁻ s in Set.Ioi x, ENNReal.ofReal (gammaPDF a x * gammaPDF b (s - x)) * f s ∂volume =
      ∫⁻ s in Set.Ioi (0 : ℝ),
        (∫⁻ x in Set.Ioo (0 : ℝ) s, ENNReal.ofReal (gammaPDF a x * gammaPDF b (s - x)) ∂volume) * f s ∂volume := by
    have hm_pair : Measurable (fun p : ℝ × ℝ =>
        Set.indicator {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2}
          (fun q => ENNReal.ofReal (gammaPDF a q.1 * gammaPDF b (q.2 - q.1)) * f q.2) p) := by
      refine Measurable.indicator ?_ ((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_snd))
      exact (ENNReal.measurable_ofReal.comp
        (((gammaPDF_measurable a).comp measurable_fst).mul
          ((gammaPDF_measurable b).comp (measurable_snd.sub measurable_fst)))).mul
        (hf.comp measurable_snd)
    have hlhs : ∫⁻ x in Set.Ioi (0 : ℝ),
        ∫⁻ s in Set.Ioi x, ENNReal.ofReal (gammaPDF a x * gammaPDF b (s - x)) * f s ∂volume =
        ∫⁻ x : ℝ, ∫⁻ s : ℝ,
          Set.indicator {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2}
            (fun q => ENNReal.ofReal (gammaPDF a q.1 * gammaPDF b (q.2 - q.1)) * f q.2) (x, s) ∂volume := by
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun x => ?_
      by_cases hx : 0 < x
      · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hx), ← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun s => ?_
        by_cases hxs : x < s
        · simp [Set.mem_Ioi, hx, hxs]
        · simp [Set.mem_Ioi, hxs]
      · rw [Set.indicator_of_notMem (by simp [Set.mem_Ioi, hx])]
        symm
        simp [hx]
    have hrhs : ∫⁻ s in Set.Ioi (0 : ℝ),
        (∫⁻ x in Set.Ioo (0 : ℝ) s, ENNReal.ofReal (gammaPDF a x * gammaPDF b (s - x)) ∂volume) * f s ∂volume =
        ∫⁻ s : ℝ, ∫⁻ x : ℝ,
          Set.indicator {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2}
            (fun q => ENNReal.ofReal (gammaPDF a q.1 * gammaPDF b (q.2 - q.1)) * f q.2) (x, s) ∂volume := by
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun s => ?_
      by_cases hs : 0 < s
      · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hs),
            ← lintegral_mul_const (f s) (show Measurable fun x : ℝ => ENNReal.ofReal (gammaPDF a x * gammaPDF b (s - x)) from
              ENNReal.measurable_ofReal.comp ((gammaPDF_measurable a).mul ((gammaPDF_measurable b).comp (measurable_const.sub measurable_id)))),
            ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun x => ?_
        by_cases hx : x ∈ Set.Ioo 0 s
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show (x, s) ∈ {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2} from hx)]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show (x, s) ∉ {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2} from hx)]
      · rw [Set.indicator_of_notMem (by simp [Set.mem_Ioi, hs])]
        symm
        have hzero : ∀ x : ℝ, ¬ (0 < x ∧ x < s) := fun x ⟨h1, h2⟩ => hs (h1.trans h2)
        simp [hzero]
    rw [hlhs, hrhs, lintegral_lintegral_swap hm_pair.aemeasurable]
  rw [hswap, hrew f hf (a + b)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  congr 1
  have hs_pos : 0 < s := hs
  have hconv : ∫⁻ x in Set.Ioo (0 : ℝ) s, ENNReal.ofReal (gammaPDF a x * gammaPDF b (s - x)) ∂volume =
      ENNReal.ofReal (gammaPDF (a + b) s) := by
    have hcongr_x : ∀ x ∈ Set.Ioo (0 : ℝ) s,
        ENNReal.ofReal (gammaPDF a x * gammaPDF b (s - x)) =
        ENNReal.ofReal (s ^ (a + b - 2) * Real.exp (-s) / ((Nat.factorial (a - 1) : ℝ) * (Nat.factorial (b - 1) : ℝ)) *
          ((x / s) ^ (a - 1) * (1 - x / s) ^ (b - 1))) := by
      intro x hx
      congr 1
      unfold gammaPDF
      rw [if_pos hx.1, if_pos (sub_pos.mpr hx.2)]
      have hsub_eq : 1 - x / s = (s - x) / s := by field_simp [hs_pos.ne']
      have hspow : s ^ (a + b - 2) = s ^ (a - 1) * s ^ (b - 1) := by
        rw [← pow_add, show (a - 1) + (b - 1) = a + b - 2 by omega]
      have hexp : Real.exp (-x) * Real.exp (-(s - x)) = Real.exp (-s) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsub_eq, hspow, div_pow, div_pow]
      field_simp [hs_pos.ne']
      linear_combination x ^ (a - 1) * (s - x) ^ (b - 1) * hexp
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr_x]
    have hchg := lintegral_image_eq_lintegral_abs_deriv_mul (s := Set.Ioo (0 : ℝ) 1) measurableSet_Ioo
      (f := fun t : ℝ => s * t) (f' := fun _ : ℝ => s)
      (fun t _ => (by simpa using (hasDerivAt_id t).const_mul s : HasDerivAt (fun t : ℝ => s * t) s t).hasDerivWithinAt)
      (fun _ _ _ _ h => mul_left_cancel₀ hs_pos.ne' h)
      (fun x : ℝ => ENNReal.ofReal (s ^ (a + b - 2) * Real.exp (-s) /
        ((Nat.factorial (a - 1) : ℝ) * (Nat.factorial (b - 1) : ℝ)) *
        ((x / s) ^ (a - 1) * (1 - x / s) ^ (b - 1))))
    have himg : (fun t : ℝ => s * t) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 s := by
      ext x; simp only [Set.mem_image, Set.mem_Ioo]
      constructor
      · rintro ⟨t, ⟨h0, h1⟩, rfl⟩; exact ⟨by positivity, by nlinarith⟩
      · rintro ⟨h0, h1⟩; exact ⟨x / s, ⟨by positivity, (div_lt_one hs_pos).mpr h1⟩, mul_div_cancel₀ x hs_pos.ne'⟩
    rw [himg] at hchg
    rw [hchg]
    have hsimp_t : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal |s| * ENNReal.ofReal (s ^ (a + b - 2) * Real.exp (-s) /
          ((Nat.factorial (a - 1) : ℝ) * (Nat.factorial (b - 1) : ℝ)) *
          ((s * t / s) ^ (a - 1) * (1 - s * t / s) ^ (b - 1))) =
        ENNReal.ofReal (s ^ (a + b - 1) * Real.exp (-s) /
          ((Nat.factorial (a - 1) : ℝ) * (Nat.factorial (b - 1) : ℝ)) *
          (t ^ (a - 1) * (1 - t) ^ (b - 1))) := by
      intro t _
      rw [abs_of_pos hs_pos, ← ENNReal.ofReal_mul hs_pos.le, mul_div_cancel_left₀ t hs_pos.ne']
      congr 1
      have hspow : s * s ^ (a + b - 2) = s ^ (a + b - 1) := by
        conv_rhs => rw [show a + b - 1 = (a + b - 2) + 1 by omega, pow_succ']
      calc s * (s ^ (a + b - 2) * Real.exp (-s) / ((Nat.factorial (a - 1) : ℝ) * (Nat.factorial (b - 1) : ℝ)) *
              (t ^ (a - 1) * (1 - t) ^ (b - 1)))
          = (s * s ^ (a + b - 2)) * Real.exp (-s) / ((Nat.factorial (a - 1) : ℝ) * (Nat.factorial (b - 1) : ℝ)) *
              (t ^ (a - 1) * (1 - t) ^ (b - 1)) := by ring
        _ = _ := by rw [hspow]
    rw [setLIntegral_congr_fun measurableSet_Ioo hsimp_t]
    have hint_t : IntegrableOn (fun t : ℝ =>
        s ^ (a + b - 1) * Real.exp (-s) / ((Nat.factorial (a - 1) : ℝ) * (Nat.factorial (b - 1) : ℝ)) *
        (t ^ (a - 1) * (1 - t) ^ (b - 1))) (Set.Ioo (0 : ℝ) 1) volume :=
      (continuous_const.mul ((continuous_pow (a - 1)).mul ((continuous_const.sub continuous_id).pow (b - 1)))).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hnn_t : ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
        0 ≤ s ^ (a + b - 1) * Real.exp (-s) / ((Nat.factorial (a - 1) : ℝ) * (Nat.factorial (b - 1) : ℝ)) *
        (t ^ (a - 1) * (1 - t) ^ (b - 1)) :=
      Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ioo) fun t ht =>
        mul_nonneg (div_nonneg (mul_nonneg (pow_nonneg hs_pos.le _) (Real.exp_pos _).le) (by positivity))
          (mul_nonneg (pow_nonneg ht.1.le _) (pow_nonneg (sub_nonneg.mpr ht.2.le) _))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_t hnn_t]
    congr 1
    rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_const_mul, beta_nat_integral (a - 1) (b - 1),
        show (a - 1) + (b - 1) + 1 = a + b - 1 by omega]
    unfold gammaPDF; rw [if_pos hs_pos]
    have hfa : (Nat.factorial (a - 1) : ℝ) ≠ 0 := by positivity
    have hfb : (Nat.factorial (b - 1) : ℝ) ≠ 0 := by positivity
    have hfab : (Nat.factorial (a + b - 1) : ℝ) ≠ 0 := by positivity
    field_simp [hfa, hfb, hfab]
  exact hconv

lemma stdRealGauss_pair_map_complex :
    (stdRealGaussMeasure.prod stdRealGaussMeasure).map
      (fun p : ℝ × ℝ => (⟨p.1 / Real.sqrt 2, p.2 / Real.sqrt 2⟩ : ℂ)) =
      stdComplexGaussMeasure := by
  have := stdRealGauss_isProb
  have := stdComplexGauss_isProb
  let φ : ℝ × ℝ → ℂ := fun p => ⟨p.1 / Real.sqrt 2, p.2 / Real.sqrt 2⟩
  have hφ_meas : Measurable φ := by
    change Measurable (Complex.measurableEquivRealProd.symm ∘ fun p : ℝ × ℝ => (p.1 / Real.sqrt 2, p.2 / Real.sqrt 2))
    exact Complex.measurableEquivRealProd.symm.measurable.comp
      ((measurable_fst.div_const _).prodMk (measurable_snd.div_const _))
  ext s hs
  rw [Measure.map_apply hφ_meas hs]
  have hprod_lhs : (stdRealGaussMeasure.prod stdRealGaussMeasure) (φ ⁻¹' s) =
      ∫⁻ x : ℝ, ∫⁻ y : ℝ,
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) *
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2)) *
        Set.indicator s 1 (φ (x, y)) ∂volume ∂volume := by
    rw [← lintegral_indicator_one (hφ_meas hs),
        lintegral_prod _ (measurable_one.indicator (hφ_meas hs)).aemeasurable]
    unfold stdRealGaussMeasure
    rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by
      exact ((measurable_one.indicator (hφ_meas hs)).lintegral_prod_right'))]
    simp only [Pi.mul_apply]
    refine lintegral_congr fun x => ?_
    have hdr : Measurable fun y : ℝ => ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2)) := by fun_prop
    have hgr : Measurable fun y : ℝ => Set.indicator (φ ⁻¹' s) (1 : ℝ × ℝ → ℝ≥0∞) (x, y) :=
      (measurable_one.indicator (hφ_meas hs)).comp (measurable_const.prodMk measurable_id)
    rw [lintegral_withDensity_eq_lintegral_mul volume hdr hgr]
    simp only [Pi.mul_apply]
    have hmul_y : Measurable fun y : ℝ =>
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2)) *
        Set.indicator (φ ⁻¹' s) 1 (x, y) := hdr.mul hgr
    rw [← lintegral_const_mul _ hmul_y]
    refine lintegral_congr fun y => ?_
    rw [mul_assoc]
    congr 2
  rw [hprod_lhs]
  have hscale : ∀ g : ℝ → ℝ≥0∞,
      ∫⁻ x : ℝ, g (x / Real.sqrt 2) ∂volume = ENNReal.ofReal (Real.sqrt 2) * ∫⁻ u : ℝ, g u ∂volume := by
    intro g
    have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hchg := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
      (f := fun u : ℝ => Real.sqrt 2 * u) (f' := fun _ : ℝ => Real.sqrt 2)
      (fun u _ => (by simpa using (hasDerivAt_id u).const_mul (Real.sqrt 2) : HasDerivAt (fun u : ℝ => Real.sqrt 2 * u) (Real.sqrt 2) u).hasDerivWithinAt)
      (fun _ _ _ _ h => mul_left_cancel₀ hpos.ne' h)
      (fun x : ℝ => g (x / Real.sqrt 2))
    have himg : (fun u : ℝ => Real.sqrt 2 * u) '' Set.univ = Set.univ := by
      ext x; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
      exact ⟨x / Real.sqrt 2, mul_div_cancel₀ x hpos.ne'⟩
    rw [himg, setLIntegral_univ, setLIntegral_univ] at hchg
    rw [hchg, abs_of_pos hpos, ← lintegral_const_mul' (ENNReal.ofReal (Real.sqrt 2)) _ (by simp)]
    refine lintegral_congr fun u => ?_
    congr 2; field_simp [hpos.ne']
  have h1 : ∀ x : ℝ,
      ∫⁻ y : ℝ, ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) *
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2)) *
        Set.indicator s 1 (φ (x, y)) ∂volume =
      ENNReal.ofReal (Real.sqrt 2) * ∫⁻ v : ℝ,
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) *
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-v ^ 2)) *
        Set.indicator s 1 ⟨x / Real.sqrt 2, v⟩ ∂volume := by
    intro x
    have := hscale fun v => ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) *
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-v ^ 2)) *
      Set.indicator s 1 ⟨x / Real.sqrt 2, v⟩
    rw [← this]
    refine lintegral_congr fun y => ?_
    congr 2; congr 2; congr 1
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  simp_rw [h1]
  have hmp_m1 : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-p.1 ^ 2 / 2)) *
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-p.2 ^ 2)) *
      Set.indicator s 1 ⟨p.1 / Real.sqrt 2, p.2⟩ :=
    ((by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-p.1 ^ 2 / 2))).mul
      (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-p.2 ^ 2)))).mul
      ((measurable_one.indicator hs).comp (Complex.measurableEquivRealProd.symm.measurable.comp
        ((measurable_fst.div_const _).prodMk measurable_snd)))
  rw [lintegral_const_mul _ hmp_m1.lintegral_prod_right']
  have h2 := hscale fun u => ∫⁻ v : ℝ,
    ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2)) *
    ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-v ^ 2)) *
    Set.indicator s 1 ⟨u, v⟩ ∂volume
  have hrew2 : (fun x : ℝ => ∫⁻ v : ℝ,
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) *
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-v ^ 2)) *
      Set.indicator s 1 ⟨x / Real.sqrt 2, v⟩ ∂volume) =
    fun x : ℝ => ∫⁻ v : ℝ,
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x / Real.sqrt 2) ^ 2)) *
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-v ^ 2)) *
      Set.indicator s 1 ⟨x / Real.sqrt 2, v⟩ ∂volume := by
    ext x; refine lintegral_congr fun v => ?_
    congr 2; congr 2; congr 1
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  rw [hrew2, h2, ← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg 2), Real.mul_self_sqrt (by norm_num)]
  have hmp_m2 : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-p.1 ^ 2)) *
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-p.2 ^ 2)) *
      Set.indicator s 1 ⟨p.1, p.2⟩ :=
    ((by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-p.1 ^ 2))).mul
      (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-p.2 ^ 2)))).mul
      ((measurable_one.indicator hs).comp Complex.measurableEquivRealProd.symm.measurable)
  rw [← lintegral_const_mul _ hmp_m2.lintegral_prod_right']
  have hcombine : ∀ u : ℝ,
      ENNReal.ofReal 2 * ∫⁻ v : ℝ,
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2)) *
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-v ^ 2)) *
        Set.indicator s 1 ⟨u, v⟩ ∂volume =
      ∫⁻ v : ℝ,
        ENNReal.ofReal (stdComplexGauss (Complex.measurableEquivRealProd.symm (u, v))) *
        Set.indicator s 1 (Complex.measurableEquivRealProd.symm (u, v)) ∂volume := by
    intro u
    rw [← lintegral_const_mul _ (by
      refine ((by fun_prop : Measurable fun v : ℝ => ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2))).mul
        (by fun_prop : Measurable fun v : ℝ => ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-v ^ 2)))).mul ?_
      exact (measurable_one.indicator hs).comp (Complex.measurableEquivRealProd.symm.measurable.comp (measurable_const.prodMk measurable_id)))]
    refine lintegral_congr fun v => ?_
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2)))]
    congr 2
    unfold stdComplexGauss
    rw [show Complex.normSq (Complex.measurableEquivRealProd.symm (u, v)) = u ^ 2 + v ^ 2 by
      simp [Complex.normSq_apply, sq]]
    rw [show 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2)) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-v ^ 2)) =
        2 * ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
          (Real.exp (-u ^ 2) * Real.exp (-v ^ 2)) by ring,
        ← mul_inv, Real.mul_self_sqrt (by positivity : 0 ≤ 2 * Real.pi), ← Real.exp_add]
    field_simp [Real.pi_pos.ne']; congr 2; ring
  simp_rw [hcombine]
  have hmp_c : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal (stdComplexGauss (Complex.measurableEquivRealProd.symm p)) *
      Set.indicator s 1 (Complex.measurableEquivRealProd.symm p) :=
    ((ENNReal.measurable_ofReal.comp stdComplexGauss_measurable).mul
      (measurable_one.indicator hs)).comp Complex.measurableEquivRealProd.symm.measurable
  have hcv := Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding
    (fun z : ℂ => ENNReal.ofReal (stdComplexGauss z) * Set.indicator s 1 z)
  rw [show (∫⁻ x : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal (stdComplexGauss (Complex.measurableEquivRealProd.symm (x, y))) *
        Set.indicator s 1 (Complex.measurableEquivRealProd.symm (x, y)) ∂volume ∂volume) =
      ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (stdComplexGauss (Complex.measurableEquivRealProd.symm z)) *
        Set.indicator s 1 (Complex.measurableEquivRealProd.symm z) ∂volume from
        (lintegral_prod _ hmp_c.aemeasurable).symm]
  rw [hcv]
  unfold stdComplexGaussMeasure
  rw [withDensity_apply _ hs, ← lintegral_indicator hs]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ s <;> simp [hz]

lemma lintegral_rowGauss_normSq_sum (k : ℕ) (hk : 1 ≤ k) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z : Fin k → ℂ, f (∑ i : Fin k, Complex.normSq (z i))
      ∂(Measure.pi fun _ : Fin k => stdComplexGaussMeasure) =
      ∫⁻ x : ℝ, f x ∂(gammaMeasure k) := by
  have := stdComplexGauss_isProb
  induction k generalizing f with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin 1 => stdComplexGaussMeasure) 0
      rw [← hmp.symm.lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 1 => ℂ) 0).symm.measurableEmbedding]
      have hsplit : ∀ p : ℂ × (Fin 0 → ℂ),
          ∑ i : Fin 1, Complex.normSq ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 1 => ℂ) 0).symm p i) =
          Complex.normSq p.1 := fun p => by simp [MeasurableEquiv.piFinSuccAbove]
      simp_rw [hsplit]
      have hm0 : Measurable fun p : ℂ × (Fin 0 → ℂ) => f (Complex.normSq p.1) :=
        hf.comp (Complex.continuous_normSq.measurable.comp measurable_fst)
      rw [lintegral_prod _ hm0.aemeasurable]
      simp only [lintegral_const, measure_univ, mul_one]
      exact lintegral_exp_one_polar f hf
    | succ k =>
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 2) => stdComplexGaussMeasure) 0
      rw [← hmp.symm.lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) => ℂ) 0).symm.measurableEmbedding]
      have hsplit : ∀ p : ℂ × (Fin (k + 1) → ℂ),
          ∑ i : Fin (k + 2), Complex.normSq ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) => ℂ) 0).symm p i) =
          Complex.normSq p.1 + ∑ j : Fin (k + 1), Complex.normSq (p.2 j) := fun p => by
        rw [Fin.sum_univ_succ]; simp [MeasurableEquiv.piFinSuccAbove]
      simp_rw [hsplit]
      have hmeas_p : Measurable fun p : ℂ × (Fin (k + 1) → ℂ) =>
          f (Complex.normSq p.1 + ∑ j : Fin (k + 1), Complex.normSq (p.2 j)) :=
        hf.comp ((Complex.continuous_normSq.measurable.comp measurable_fst).add
          (Finset.measurable_sum Finset.univ fun j _ =>
            Complex.continuous_normSq.measurable.comp ((measurable_pi_apply j).comp measurable_snd)))
      rw [lintegral_prod _ hmeas_p.aemeasurable]
      have hstep : ∀ z : ℂ,
          ∫⁻ y : Fin (k + 1) → ℂ, f (Complex.normSq z + ∑ j : Fin (k + 1), Complex.normSq (y j))
            ∂(Measure.pi fun _ : Fin (k + 1) => stdComplexGaussMeasure) =
          ∫⁻ y : ℝ, f (Complex.normSq z + y) ∂(gammaMeasure (k + 1)) := fun z =>
        ih (Nat.succ_pos k) (fun y => f (Complex.normSq z + y)) (hf.comp (measurable_const.add measurable_id))
      simp_rw [hstep]
      have hg_meas : Measurable fun x : ℝ => ∫⁻ y : ℝ, f (x + y) ∂(gammaMeasure (k + 1)) := by
        have := gammaMeasure_isProb (Nat.succ_pos k)
        exact (hf.comp (measurable_fst.add measurable_snd)).lintegral_prod_right'
      rw [lintegral_exp_one_polar _ hg_meas, lintegral_gamma_add le_rfl (Nat.succ_pos k) f hf,
          show 1 + (k + 1) = k + 2 by omega]

lemma measurePreserving_curry_pi (m r : ℕ) (μ : Measure ℝ) [SigmaFinite μ] :
    MeasurePreserving (MeasurableEquiv.curry (Fin m) (Fin r) ℝ)
      (Measure.pi fun _ : Fin m × Fin r => μ)
      (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin r => μ) := by
  induction m with
  | zero =>
    refine ⟨(MeasurableEquiv.curry (Fin 0) (Fin r) ℝ).measurable, ?_⟩
    haveI : IsProbabilityMeasure (Measure.pi fun _ : Fin 0 => Measure.pi fun _ : Fin r => μ) :=
      ⟨by rw [Measure.pi_univ]; simp⟩
    refine (Measure.pi_eq (μ := fun _ : Fin 0 => Measure.pi fun _ : Fin r => μ) fun s _ => ?_).symm
    have huniv : Set.univ.pi s = Set.univ := by ext f; simp
    rw [huniv, Measure.map_apply (MeasurableEquiv.curry (Fin 0) (Fin r) ℝ).measurable MeasurableSet.univ,
        Set.preimage_univ, Measure.pi_univ]
    simp
  | succ m ih =>
    let p : Fin (m + 1) × Fin r → Prop := fun q => q.1 = 0
    have hsplit := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin (m + 1) × Fin r => μ) p
    let e1 : Fin r ≃ {q : Fin (m + 1) × Fin r // p q} :=
      { toFun := fun j => ⟨(0, j), rfl⟩
        invFun := fun q => q.1.2
        left_inv := fun _ => rfl
        right_inv := fun q => Subtype.ext (Prod.ext q.2.symm rfl) }
    let e2 : Fin m × Fin r ≃ {q : Fin (m + 1) × Fin r // ¬ p q} :=
      { toFun := fun q => ⟨(q.1.succ, q.2), Fin.succ_ne_zero q.1⟩
        invFun := fun q => (q.1.1.pred q.2, q.1.2)
        left_inv := fun q => by ext <;> simp
        right_inv := fun q => Subtype.ext (Prod.ext (Fin.succ_pred _ q.2) rfl) }
    have h1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : {q : Fin (m + 1) × Fin r // p q} => ℝ) e1).symm
        (Measure.pi fun _ : {q : Fin (m + 1) × Fin r // p q} => μ) (Measure.pi fun _ : Fin r => μ) :=
      (measurePreserving_piCongrLeft (fun _ : {q : Fin (m + 1) × Fin r // p q} => μ) e1).symm
    have h2 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : {q : Fin (m + 1) × Fin r // ¬ p q} => ℝ) e2).symm
        (Measure.pi fun _ : {q : Fin (m + 1) × Fin r // ¬ p q} => μ) (Measure.pi fun _ : Fin m × Fin r => μ) :=
      (measurePreserving_piCongrLeft (fun _ : {q : Fin (m + 1) × Fin r // ¬ p q} => μ) e2).symm
    have hprod := ((MeasurePreserving.id (Measure.pi fun _ : Fin r => μ)).prod ih).comp ((h1.prod h2).comp hsplit)
    have htop := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => Measure.pi fun _ : Fin r => μ) 0).symm
    convert htop.comp hprod using 1
    funext g i j
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro k; rfl

lemma wishartDetCDF_measurable (m n : ℕ) : Measurable (wishartDetCDF m n) := by
  induction m with
  | zero => exact measurable_const.ite measurableSet_Ioi measurable_const
  | succ m ih =>
    change Measurable fun b : ℝ => ∫ x in Set.Ioi (0 : ℝ), gammaPDF (n - m) x * wishartDetCDF m n (b / x)
    have hm : Measurable fun p : ℝ × ℝ => gammaPDF (n - m) p.2 * wishartDetCDF m n (p.1 / p.2) :=
      ((gammaPDF_measurable (n - m)).comp measurable_snd).mul (ih.comp (measurable_fst.div measurable_snd))
    exact hm.stronglyMeasurable.integral_prod_right.measurable

lemma gammaMeasure_eq_chiSqHalfLaw {k : ℕ} (hk : 1 ≤ k) :
    gammaMeasure k = chiSqHalfLaw k := by
  have := stdRealGauss_isProb
  have := stdComplexGauss_isProb
  have hpi_map : (Measure.pi fun _ : Fin k => stdRealGaussMeasure.prod stdRealGaussMeasure).map
      (fun (p : Fin k → ℝ × ℝ) (i : Fin k) => (⟨(p i).1 / Real.sqrt 2, (p i).2 / Real.sqrt 2⟩ : ℂ)) =
      Measure.pi fun _ : Fin k => stdComplexGaussMeasure := by
    let φ : ℝ × ℝ → ℂ := fun p => ⟨p.1 / Real.sqrt 2, p.2 / Real.sqrt 2⟩
    have hφ_m : Measurable φ :=
      Complex.measurableEquivRealProd.symm.measurable.comp
        ((measurable_fst.div_const _).prodMk (measurable_snd.div_const _))
    calc _ = Measure.pi fun _ : Fin k => (stdRealGaussMeasure.prod stdRealGaussMeasure).map φ :=
            Measure.pi_map_pi fun _ => hφ_m.aemeasurable
      _ = _ := by congr 1; funext _; exact stdRealGauss_pair_map_complex
  let e : Fin k × Fin 2 ≃ Fin (2 * k) := finProdFinEquiv.trans (finCongr (by ring))
  let toPair : (Fin (2 * k) → ℝ) → (Fin k → ℝ × ℝ) := fun g i => (g (e (i, 0)), g (e (i, 1)))
  have hmp_pair : MeasurePreserving toPair
      (Measure.pi fun _ : Fin (2 * k) => stdRealGaussMeasure)
      (Measure.pi fun _ : Fin k => stdRealGaussMeasure.prod stdRealGaussMeasure) := by
    have h1 := measurePreserving_piCongrLeft (fun _ : Fin (2 * k) => stdRealGaussMeasure) e
    have h2 : MeasurePreserving (MeasurableEquiv.curry (Fin k) (Fin 2) ℝ)
        (Measure.pi fun _ : Fin k × Fin 2 => stdRealGaussMeasure)
        (Measure.pi fun _ : Fin k => Measure.pi fun _ : Fin 2 => stdRealGaussMeasure) :=
      measurePreserving_curry_pi k 2 stdRealGaussMeasure
    have h3 : MeasurePreserving (fun (h : Fin k → Fin 2 → ℝ) (i : Fin k) => (h i 0, h i 1))
        (Measure.pi fun _ : Fin k => Measure.pi fun _ : Fin 2 => stdRealGaussMeasure)
        (Measure.pi fun _ : Fin k => stdRealGaussMeasure.prod stdRealGaussMeasure) := by
      refine ⟨measurable_pi_lambda _ fun i => ((measurable_pi_apply 0).comp (measurable_pi_apply i)).prodMk
          ((measurable_pi_apply 1).comp (measurable_pi_apply i)), ?_⟩
      calc _ = Measure.pi fun _ : Fin k => (Measure.pi fun _ : Fin 2 => stdRealGaussMeasure).map
              (MeasurableEquiv.piFinTwo fun _ : Fin 2 => ℝ) :=
            Measure.pi_map_pi fun _ => (MeasurableEquiv.piFinTwo fun _ : Fin 2 => ℝ).measurable.aemeasurable
        _ = _ := by
            congr 1; funext _
            exact (measurePreserving_piFinTwo (fun _ : Fin 2 => stdRealGaussMeasure)).map_eq
    convert (h3.comp h2).comp h1.symm using 1
    funext g i; rfl
  ext s hs
  unfold chiSqHalfLaw
  rw [Measure.map_apply (by fun_prop) hs]
  have hf := lintegral_rowGauss_normSq_sum k hk (Set.indicator s (1 : ℝ → ℝ≥0∞)) (measurable_one.indicator hs)
  have hsum_m : Measurable fun z : Fin k → ℂ => Set.indicator s (1 : ℝ → ℝ≥0∞) (∑ i : Fin k, Complex.normSq (z i)) :=
    (measurable_one.indicator hs).comp (Finset.measurable_sum Finset.univ fun i _ => Complex.continuous_normSq.measurable.comp (measurable_pi_apply i))
  have hmap_m : Measurable fun p : Fin k → ℝ × ℝ => fun i : Fin k => (⟨(p i).1 / Real.sqrt 2, (p i).2 / Real.sqrt 2⟩ : ℂ) :=
    measurable_pi_lambda _ fun i => Complex.measurableEquivRealProd.symm.measurable.comp
      (((measurable_fst.div_const _).prodMk (measurable_snd.div_const _)).comp (measurable_pi_apply i))
  rw [← hpi_map, lintegral_map hsum_m hmap_m] at hf
  have hcomp_p : ∫⁻ a : Fin (2 * k) → ℝ,
      Set.indicator s (1 : ℝ → ℝ≥0∞) (∑ i : Fin k, Complex.normSq (⟨(toPair a i).1 / Real.sqrt 2, (toPair a i).2 / Real.sqrt 2⟩ : ℂ))
        ∂(Measure.pi fun _ : Fin (2 * k) => stdRealGaussMeasure) =
      ∫⁻ b : Fin k → ℝ × ℝ,
        Set.indicator s (1 : ℝ → ℝ≥0∞) (∑ i : Fin k, Complex.normSq (⟨(b i).1 / Real.sqrt 2, (b i).2 / Real.sqrt 2⟩ : ℂ))
          ∂(Measure.pi fun _ : Fin k => stdRealGaussMeasure.prod stdRealGaussMeasure) :=
    hmp_pair.lintegral_comp (hsum_m.comp hmap_m)
  rw [← hcomp_p] at hf
  have hnorm_eq : ∀ g : Fin (2 * k) → ℝ,
      ∑ i : Fin k, Complex.normSq (⟨(toPair g i).1 / Real.sqrt 2, (toPair g i).2 / Real.sqrt 2⟩ : ℂ) =
      (1 / 2 : ℝ) * ∑ j : Fin (2 * k), (g j) ^ 2 := by
    intro g
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_two]
    simp only [toPair, Complex.normSq_apply]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    nlinarith [hsq]
  simp_rw [hnorm_eq] at hf
  rw [lintegral_indicator hs] at hf
  simp only [Pi.one_apply, setLIntegral_one] at hf
  have hlhs : ∫⁻ g : Fin (2 * k) → ℝ, Set.indicator s (1 : ℝ → ℝ≥0∞) ((1 / 2 : ℝ) * ∑ j : Fin (2 * k), (g j) ^ 2)
      ∂(Measure.pi fun _ : Fin (2 * k) => stdRealGaussMeasure) =
      (Measure.pi fun _ : Fin (2 * k) => stdRealGaussMeasure)
        ((fun g => (1 / 2 : ℝ) * ∑ j : Fin (2 * k), (g j) ^ 2) ⁻¹' s) := by
    have hm : MeasurableSet ((fun g : Fin (2 * k) → ℝ => (1 / 2 : ℝ) * ∑ j : Fin (2 * k), (g j) ^ 2) ⁻¹' s) :=
      (by fun_prop : Measurable fun g : Fin (2 * k) → ℝ => (1 / 2 : ℝ) * ∑ j : Fin (2 * k), (g j) ^ 2) hs
    rw [← lintegral_indicator_one hm]
    refine lintegral_congr fun g => by by_cases hg : ((1 / 2 : ℝ) * ∑ j : Fin (2 * k), (g j) ^ 2) ∈ s <;> simp only [Set.indicator, Set.mem_preimage, Pi.one_apply, one_div] at hg ⊢ <;> simp [hg]
  rw [← hlhs, hf]

lemma measurePreserving_piComplexToPiReal (n : ℕ) :
    MeasurePreserving (MeasurableEquiv.piCongrRight fun _ : Fin n => Complex.measurableEquivPi)
      (Measure.pi fun _ : Fin n => (volume : Measure ℂ))
      (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)) := by
  induction n with
  | zero =>
    refine ⟨(MeasurableEquiv.piCongrRight fun _ : Fin 0 => Complex.measurableEquivPi).measurable, ?_⟩
    refine (Measure.pi_eq (μ := fun _ : Fin 0 => Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)) fun s _ => ?_).symm
    have huniv : Set.univ.pi s = Set.univ := by ext f; simp
    rw [huniv, Measure.map_apply (MeasurableEquiv.piCongrRight _).measurable MeasurableSet.univ,
        Set.preimage_univ, Measure.pi_univ]
    simp
  | succ n ih =>
    have h1 := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℂ)) 0
    have h2 := Complex.volume_preserving_equiv_pi.prod ih
    have h3 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)) 0).symm
    convert (h3.comp h2).comp h1 using 1
    funext z i j
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro k; rfl

lemma rowGauss_unitary_invariant {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (f : (Fin n → ℂ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z : Fin n → ℂ, f (U (WithLp.toLp 2 z)).ofLp
      ∂(Measure.pi fun _ : Fin n => stdComplexGaussMeasure) =
      ∫⁻ z : Fin n → ℂ, f z ∂(Measure.pi fun _ : Fin n => stdComplexGaussMeasure) := by
  have := stdComplexGauss_isProb
  have hpi_eq : (Measure.pi fun _ : Fin n => stdComplexGaussMeasure) =
      (volume : Measure (Fin n → ℂ)).withDensity
        fun z => ENNReal.ofReal (Real.pi⁻¹ ^ n * Real.exp (-∑ i : Fin n, Complex.normSq (z i))) := by
    have hind : ∀ (m : ℕ),
        (Measure.pi fun _ : Fin m => stdComplexGaussMeasure) =
        (volume : Measure (Fin m → ℂ)).withDensity
          fun z => ENNReal.ofReal (Real.pi⁻¹ ^ m * Real.exp (-∑ i : Fin m, Complex.normSq (z i))) := by
      intro m
      refine Measure.pi_eq fun s hs => ?_
      rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
      have hfactor : ∀ z : Fin m → ℂ,
          Set.indicator (Set.univ.pi s) (fun z => ENNReal.ofReal (Real.pi⁻¹ ^ m * Real.exp (-∑ i : Fin m, Complex.normSq (z i)))) z =
          ∏ i : Fin m, Set.indicator (s i) (fun w => ENNReal.ofReal (stdComplexGauss w)) (z i) := by
        intro z
        by_cases hz : z ∈ Set.univ.pi s
        · rw [Set.indicator_of_mem hz]
          have : ∀ i : Fin m, z i ∈ s i := fun i => hz i (Set.mem_univ i)
          simp_rw [Set.indicator_of_mem (this _)]
          rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => stdComplexGauss_nonneg _]
          congr 1; unfold stdComplexGauss
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Real.exp_sum, Finset.sum_neg_distrib]
        · rw [Set.indicator_of_notMem hz]
          simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hz
          obtain ⟨i₀, hi₀⟩ := hz
          exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
      rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
      simp_rw [hfactor]
      have hlint : ∀ (r : ℕ) (g : Fin r → ℂ → ℝ≥0∞), (∀ i, Measurable (g i)) →
          ∫⁻ z : Fin r → ℂ, ∏ i : Fin r, g i (z i) ∂(Measure.pi fun _ : Fin r => (volume : Measure ℂ)) =
          ∏ i : Fin r, ∫⁻ w : ℂ, g i w ∂volume := by
        intro r; induction r with
        | zero => intro _ _; simp
        | succ r ih =>
          intro g hg
          have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) => (volume : Measure ℂ)) 0
          rw [← hmp.symm.lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => ℂ) 0).symm.measurableEmbedding]
          have hsp : ∀ p : ℂ × (Fin r → ℂ),
              ∏ i : Fin (r + 1), g i ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => ℂ) 0).symm p i) =
              g 0 p.1 * ∏ j : Fin r, g j.succ (p.2 j) := fun p => by
            rw [Fin.prod_univ_succ]; simp [MeasurableEquiv.piFinSuccAbove]
          simp_rw [hsp]
          have hfg : Measurable fun p : ℂ × (Fin r → ℂ) => g 0 p.1 * ∏ j : Fin r, g j.succ (p.2 j) :=
            ((hg 0).comp measurable_fst).mul
              (Finset.measurable_prod Finset.univ fun j _ => (hg j.succ).comp ((measurable_pi_apply j).comp measurable_snd))
          rw [lintegral_prod _ hfg.aemeasurable]
          have hst : ∀ w : ℂ,
              ∫⁻ y : Fin r → ℂ, g 0 w * ∏ j : Fin r, g j.succ (y j) ∂(Measure.pi fun _ : Fin r => (volume : Measure ℂ)) =
              g 0 w * ∏ j : Fin r, ∫⁻ u : ℂ, g j.succ u ∂volume := by
            intro w
            have hpm : Measurable fun y : Fin r → ℂ => ∏ j : Fin r, g j.succ (y j) :=
              Finset.measurable_prod Finset.univ fun j _ => (hg j.succ).comp (measurable_pi_apply j)
            rw [lintegral_const_mul _ hpm, ih (fun j => g j.succ) (fun j => hg j.succ)]
          simp_rw [hst]
          rw [lintegral_mul_const _ (hg 0), Fin.prod_univ_succ]
      rw [show (volume : Measure (Fin m → ℂ)) = Measure.pi fun _ : Fin m => (volume : Measure ℂ) from rfl,
          hlint m (fun i w => Set.indicator (s i) (fun w => ENNReal.ofReal (stdComplexGauss w)) w)
            (fun i => (ENNReal.measurable_ofReal.comp stdComplexGauss_measurable).indicator (hs i))]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [lintegral_indicator (hs i), ← withDensity_apply _ (hs i)]; rfl
    exact hind n
  -- Build volume-preserving equivalence ψ : (Fin n → ℂ) ≃ᵐ EuclideanSpace ℝ (Fin n × Fin 2)
  let U_R : EuclideanSpace ℝ (Fin n × Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n × Fin 2) :=
    { toFun := fun v => WithLp.toLp 2 fun p => Complex.measurableEquivPi
        ((U (WithLp.toLp 2 fun i => Complex.measurableEquivPi.symm fun j => v.ofLp (i, j))).ofLp p.1) p.2
      invFun := fun v => WithLp.toLp 2 fun p => Complex.measurableEquivPi
        ((U.symm (WithLp.toLp 2 fun i => Complex.measurableEquivPi.symm fun j => v.ofLp (i, j))).ofLp p.1) p.2
      map_add' := fun v w => by
        ext p; rcases p with ⟨i, j⟩
        have hadd : (WithLp.toLp 2 fun k => Complex.measurableEquivPi.symm fun j' => (v + w).ofLp (k, j')) =
            (WithLp.toLp 2 fun k => Complex.measurableEquivPi.symm fun j' => v.ofLp (k, j')) +
            (WithLp.toLp 2 fun k => Complex.measurableEquivPi.symm fun j' => w.ofLp (k, j')) := by
          ext k; simp [Complex.measurableEquivPi]; ring
        rw [hadd, map_add]; fin_cases j <;> simp [Complex.measurableEquivPi]
      map_smul' := fun r v => by
        ext p; rcases p with ⟨i, j⟩
        have hsm : (WithLp.toLp 2 fun k => Complex.measurableEquivPi.symm fun j' => (r • v).ofLp (k, j')) =
            (r : ℂ) • (WithLp.toLp 2 fun k => Complex.measurableEquivPi.symm fun j' => v.ofLp (k, j')) := by
          ext k; simp [Complex.measurableEquivPi]; ring
        rw [hsm, map_smul]; fin_cases j <;> simp [Complex.measurableEquivPi]
      left_inv := fun v => by
        ext p; rcases p with ⟨i, j⟩
        have : (WithLp.toLp 2 fun k => Complex.measurableEquivPi.symm fun j' => Complex.measurableEquivPi
            ((U (WithLp.toLp 2 fun i' => Complex.measurableEquivPi.symm fun j'' => v.ofLp (i', j''))).ofLp k) j') =
            U (WithLp.toLp 2 fun i' => Complex.measurableEquivPi.symm fun j'' => v.ofLp (i', j'')) := by
          ext k; simp [Complex.measurableEquivPi]
        dsimp only; rw [this, LinearIsometryEquiv.symm_apply_apply]; fin_cases j <;> simp [Complex.measurableEquivPi]
      right_inv := fun v => by
        ext p; rcases p with ⟨i, j⟩
        have : (WithLp.toLp 2 fun k => Complex.measurableEquivPi.symm fun j' => Complex.measurableEquivPi
            ((U.symm (WithLp.toLp 2 fun i' => Complex.measurableEquivPi.symm fun j'' => v.ofLp (i', j''))).ofLp k) j') =
            U.symm (WithLp.toLp 2 fun i' => Complex.measurableEquivPi.symm fun j'' => v.ofLp (i', j'')) := by
          ext k; simp [Complex.measurableEquivPi]
        dsimp only; rw [this, LinearIsometryEquiv.apply_symm_apply]; fin_cases j <;> simp [Complex.measurableEquivPi]
      norm_map' := fun v => by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
            Fintype.sum_prod_type, Fintype.sum_prod_type]
        let z : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun i => Complex.measurableEquivPi.symm fun j => v.ofLp (i, j)
        have hz_eq : ∑ i : Fin n, ∑ j : Fin 2, ‖v.ofLp (i, j)‖ ^ 2 = ‖z‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Fin.sum_univ_two, Complex.sq_norm]
          simp [z, Complex.measurableEquivPi, Complex.normSq_apply, Real.norm_eq_abs, sq]
        have hUz_eq : ∑ i : Fin n, ∑ j : Fin 2, ‖Complex.measurableEquivPi ((U z).ofLp i) j‖ ^ 2 = ‖U z‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Fin.sum_univ_two, Complex.sq_norm]
          simp [Complex.measurableEquivPi, Complex.normSq_apply, Real.norm_eq_abs, sq]
        change ∑ i : Fin n, ∑ j : Fin 2, ‖Complex.measurableEquivPi ((U z).ofLp i) j‖ ^ 2 = _
        rw [hUz_eq, hz_eq, U.norm_map] }
  let e_vol : (Fin n → ℂ) ≃ᵐ EuclideanSpace ℝ (Fin n × Fin 2) :=
    (MeasurableEquiv.piCongrRight fun _ : Fin n => Complex.measurableEquivPi).trans
      ((MeasurableEquiv.curry (Fin n) (Fin 2) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin n × Fin 2 → ℝ)))
  have he_mp : MeasurePreserving e_vol volume volume := by
    have h1 : MeasurePreserving (MeasurableEquiv.piCongrRight fun _ : Fin n => Complex.measurableEquivPi)
        (Measure.pi fun _ : Fin n => (volume : Measure ℂ))
        (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)) :=
      measurePreserving_piComplexToPiReal n
    have h2 : MeasurePreserving (MeasurableEquiv.curry (Fin n) (Fin 2) ℝ).symm
        (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin 2 => (volume : Measure ℝ))
        (Measure.pi fun _ : Fin n × Fin 2 => (volume : Measure ℝ)) :=
      (measurePreserving_curry_pi n 2 (volume : Measure ℝ)).symm
    have h3 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n × Fin 2 → ℝ)) volume volume :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n × Fin 2)).symm
    exact h3.comp (h2.comp h1)
  have hnorm_sum : ∀ z : Fin n → ℂ,
      ∑ i : Fin n, Complex.normSq ((U (WithLp.toLp 2 z)).ofLp i) =
      ∑ i : Fin n, Complex.normSq (z i) := by
    intro z
    have := congr_arg (· ^ 2) (U.norm_map (WithLp.toLp 2 z))
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at this
    simpa [Complex.sq_norm] using this
  have hmp_U : MeasurePreserving (fun z : Fin n → ℂ => (U (WithLp.toLp 2 z)).ofLp) volume volume := by
    have hcomp := (he_mp.symm.comp U_R.measurePreserving).comp he_mp
    convert hcomp using 1
    funext z; ext i
    have hsym : ∀ w : Fin n → Fin 2 → ℝ,
        (MeasurableEquiv.piCongrRight fun _ : Fin n => Complex.measurableEquivPi).symm w i =
        Complex.measurableEquivPi.symm (w i) := fun _ => rfl
    change (U (WithLp.toLp 2 z)).ofLp i =
      Complex.measurableEquivPi.symm (fun j => Complex.measurableEquivPi
        ((U (WithLp.toLp 2 fun i' => Complex.measurableEquivPi.symm (Complex.measurableEquivPi (z i')))).ofLp i) j)
    simp only [MeasurableEquiv.symm_apply_apply]
  rw [hpi_eq]
  have hd_meas : Measurable fun z : Fin n → ℂ =>
      ENNReal.ofReal (Real.pi⁻¹ ^ n * Real.exp (-∑ i : Fin n, Complex.normSq (z i))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp
      (Finset.measurable_sum Finset.univ fun i _ => Complex.continuous_normSq.measurable.comp (measurable_pi_apply i)).neg))
  have hfU : Measurable fun z : Fin n → ℂ => f (U (WithLp.toLp 2 z)).ofLp :=
    hf.comp (((PiLp.continuous_ofLp 2 (fun _ : Fin n => ℂ)).comp (U.continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin n => ℂ)))).measurable)
  rw [lintegral_withDensity_eq_lintegral_mul volume hd_meas hfU,
      lintegral_withDensity_eq_lintegral_mul volume hd_meas hf]
  simp only [Pi.mul_apply]
  have heq_f : ∀ z : Fin n → ℂ,
      ENNReal.ofReal (Real.pi⁻¹ ^ n * Real.exp (-∑ i : Fin n, Complex.normSq (z i))) * f (U (WithLp.toLp 2 z)).ofLp =
      ENNReal.ofReal (Real.pi⁻¹ ^ n * Real.exp (-∑ i : Fin n, Complex.normSq ((U (WithLp.toLp 2 z)).ofLp i))) *
        f (U (WithLp.toLp 2 z)).ofLp := fun z => by rw [hnorm_sum z]
  simp_rw [heq_f]
  let hU_homeo : (Fin n → ℂ) ≃ₜ (Fin n → ℂ) :=
    { toFun := fun z => (U (WithLp.toLp 2 z)).ofLp
      invFun := fun z => (U.symm (WithLp.toLp 2 z)).ofLp
      left_inv := fun z => by simp
      right_inv := fun z => by simp
      continuous_toFun := (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℂ)).comp (U.continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin n => ℂ)))
      continuous_invFun := (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℂ)).comp (U.symm.continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin n => ℂ))) }
  exact hmp_U.lintegral_comp_emb hU_homeo.measurableEmbedding (fun z : Fin n → ℂ => ENNReal.ofReal (Real.pi⁻¹ ^ n * Real.exp (-∑ i : Fin n, Complex.normSq (z i))) * f z)

lemma det_mul_conjTranspose_real_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    (A * A.conjTranspose).det.im = 0 ∧ 0 ≤ (A * A.conjTranspose).det.re := by
  have hpsd : (A * A.conjTranspose).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose A
  have hdet_nn : 0 ≤ (A * A.conjTranspose).det := hpsd.det_nonneg
  exact ⟨(Complex.nonneg_iff.mp hdet_nn).2.symm, (Complex.nonneg_iff.mp hdet_nn).1⟩

lemma det_mul_conjTranspose_eq_zero_of_lt {m n : ℕ} (hnm : n < m) (A : Matrix (Fin m) (Fin n) ℂ) :
    (A * A.conjTranspose).det = 0 := by
  have hnot_inj : ¬ Function.Injective A.conjTranspose.mulVecLin := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp at hle
    omega
  rw [← LinearMap.ker_eq_bot] at hnot_inj
  have : ∃ v : Fin m → ℂ, v ≠ 0 ∧ A.conjTranspose.mulVec v = 0 := by
    by_contra hall; push Not at hall
    apply hnot_inj; rw [Submodule.eq_bot_iff]
    intro v hv; by_contra hne; exact hall v hne hv
  obtain ⟨v, hv0, hv⟩ := this
  obtain ⟨i, hi⟩ : ∃ i : Fin m, v i ≠ 0 := by
    by_contra h; push Not at h; exact hv0 (funext h)
  exact Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors
    (by rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]) (mem_nonZeroDivisors_of_ne_zero hi)

lemma det_mul_conjTranspose_snoc {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin n) ℂ)
    (hdet' : ((Matrix.of fun i : Fin m => fun j : Fin n => A i.castSucc j) *
      (Matrix.of fun i : Fin m => fun j : Fin n => A i.castSucc j).conjTranspose).det ≠ 0) :
    let A' : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun i j => A i.castSucc j
    let W : Submodule ℂ (EuclideanSpace ℂ (Fin n)) :=
      Submodule.span ℂ (Set.range fun r : Fin m => WithLp.toLp 2 (A' r))
    let u : EuclideanSpace ℂ (Fin n) := Wᗮ.starProjection (WithLp.toLp 2 (A (Fin.last m)))
    (A * A.conjTranspose).det.re = (A' * A'.conjTranspose).det.re * ‖u‖ ^ 2 := by
  intro A' W u
  have hdecomp : WithLp.toLp 2 (A (Fin.last m)) = W.starProjection (WithLp.toLp 2 (A (Fin.last m))) + u := by
    dsimp only [u]; rw [Submodule.starProjection_orthogonal_val, add_sub_cancel]
  have hw_mem : W.starProjection (WithLp.toLp 2 (A (Fin.last m))) ∈ W := W.starProjection_apply_mem _
  rw [Submodule.mem_span_range_iff_exists_fun] at hw_mem
  obtain ⟨c, hc⟩ := hw_mem
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := fun i j =>
    if i = j then 1
    else if i = Fin.last m then
      if hj : j.val < m then -c ⟨j.val, hj⟩ else 0
    else 0
  have hL_det : L.det = 1 := by
    have htri : L.BlockTriangular OrderDual.toDual := by
      intro i j hij
      have hlt : i < j := hij
      have hne : i ≠ j := hlt.ne
      have hnl : i ≠ Fin.last m := fun h => by
        rw [h] at hlt; exact not_lt_of_ge (Fin.le_last j) hlt
      simp [L, hne, hnl]
    rw [htri.det]
    refine Finset.prod_eq_one fun i _ => ?_
    have : Unique {a : Fin (m + 1) // OrderDual.toDual a = i} :=
      ⟨⟨⟨i.ofDual, rfl⟩⟩, fun ⟨a, ha⟩ => Subtype.ext (OrderDual.toDual.injective ha)⟩
    rw [Matrix.det_unique]
    change L (default : {a : Fin (m + 1) // OrderDual.toDual a = i}).1 (default : {a : Fin (m + 1) // OrderDual.toDual a = i}).1 = 1
    simp [L]
  let B : Matrix (Fin (m + 1)) (Fin n) ℂ := L * A
  have hB_cast : ∀ i : Fin m, B i.castSucc = A' i := by
    intro i; ext j
    simp only [B, Matrix.mul_apply, A', Matrix.of_apply]
    rw [Finset.sum_eq_single i.castSucc]
    · simp [L]
    · intro k _ hki
      have hnl : i.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last i).ne
      simp [L, hki.symm, hnl]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hB_last : B (Fin.last m) = u.ofLp := by
    ext j
    simp only [B, Matrix.mul_apply]
    rw [Fin.sum_univ_castSucc]
    have hlast_one : L (Fin.last m) (Fin.last m) = 1 := by simp [L]
    have hsum_c : ∑ i : Fin m, L (Fin.last m) i.castSucc * A i.castSucc j =
        -(∑ i : Fin m, c i * A' i j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hne : Fin.last m ≠ i.castSucc := (Fin.castSucc_lt_last i).ne'
      simp [L, hne, i.isLt, A']
    rw [hlast_one, one_mul, hsum_c]
    have hcj : (∑ i : Fin m, c i * A' i j) = (W.starProjection (WithLp.toLp 2 (A (Fin.last m)))).ofLp j := by
      have := congr_arg (fun v : EuclideanSpace ℂ (Fin n) => v.ofLp j) hc
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    have hdj := congr_arg (fun v : EuclideanSpace ℂ (Fin n) => v.ofLp j) hdecomp
    rw [hcj]; simp only [PiLp.add_apply] at hdj; rw [hdj]; ring
  have hBB_det : (B * B.conjTranspose).det = (A * A.conjTranspose).det := by
    have : B * B.conjTranspose = L * (A * A.conjTranspose) * L.conjTranspose := by
      dsimp only [B]; rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc A]
    rw [this, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hL_det, star_one, one_mul, mul_one]
  have horth : ∀ i : Fin m, ∑ j : Fin n, A' i j * star (u.ofLp j) = 0 := by
    intro i
    have hiW : WithLp.toLp 2 (A' i) ∈ W := Submodule.subset_span ⟨i, rfl⟩
    have huP : u ∈ Wᗮ := Wᗮ.starProjection_apply_mem _
    have h0 : inner ℂ u (WithLp.toLp 2 (A' i)) = 0 := inner_eq_zero_symm.mp (huP _ hiW)
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
    simpa [dotProduct, mul_comm] using h0
  have hnorm_u : ∑ j : Fin n, u.ofLp j * star (u.ofLp j) = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    have : ∑ j : Fin n, Complex.normSq (u.ofLp j) = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simpa [Complex.sq_norm]
    rw [← this, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [RCLike.star_def, Complex.mul_conj]
  let e : Fin m ⊕ Fin 1 ≃ Fin (m + 1) := finSumFinEquiv
  have he_inl : ∀ i : Fin m, e (Sum.inl i) = i.castSucc := fun i => by ext; simp [e]
  have he_inr : ∀ i : Fin 1, e (Sum.inr i) = Fin.last m := fun i => by
    fin_cases i; ext; simp [e, Fin.last]
  let Mblk : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℂ :=
    Matrix.fromBlocks (A' * A'.conjTranspose) 0 0 (Matrix.of fun _ _ => ((‖u‖ ^ 2 : ℝ) : ℂ))
  have hMblk : (B * B.conjTranspose).reindex e.symm e.symm = Mblk := by
    ext x y
    rcases x with i | i <;> rcases y with j | j
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Mblk,
        Matrix.fromBlocks_apply₁₁, Matrix.mul_apply, Matrix.conjTranspose_apply, he_inl]
      refine Finset.sum_congr rfl fun k _ => by rw [congr_fun (hB_cast i) k, congr_fun (hB_cast j) k]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Mblk,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, he_inl, he_inr]
      have : ∀ k : Fin n, B i.castSucc k * star (B (Fin.last m) k) = A' i k * star (u.ofLp k) :=
        fun k => by rw [congr_fun (hB_cast i) k, congr_fun hB_last k]
      simp_rw [this]; exact horth i
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Mblk,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, he_inl, he_inr]
      have := congr_arg star (horth j)
      simp only [star_sum, star_mul', star_star, star_zero] at this
      have hterm : ∀ k : Fin n, B (Fin.last m) k * star (B j.castSucc k) = u.ofLp k * star (A' j k) :=
        fun k => by rw [congr_fun hB_last k, congr_fun (hB_cast j) k]
      have hsum : ∑ k : Fin n, B (Fin.last m) k * star (B j.castSucc k) =
          ∑ k : Fin n, star (A' j k) * u.ofLp k :=
        Finset.sum_congr rfl fun k _ => by rw [hterm k, mul_comm]
      rw [hsum]; exact this
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Mblk,
        Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, he_inr]
      have hterm : ∀ k : Fin n, B (Fin.last m) k * star (B (Fin.last m) k) = u.ofLp k * star (u.ofLp k) :=
        fun k => by rw [congr_fun hB_last k]
      simp_rw [hterm]; exact hnorm_u
  have hdet_eq : (A * A.conjTranspose).det = (A' * A'.conjTranspose).det * ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hBB_det, ← Matrix.det_reindex_self e.symm (B * B.conjTranspose), hMblk]
    simp [Mblk]
  rw [hdet_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring

lemma wishart_det_lintegral (m n : ℕ) (hmn : m ≤ n) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ A : Fin m → Fin n → ℂ, f ((Matrix.of A * (Matrix.of A).conjTranspose).det.re) ∂(wishartMatrixMeasure m n) =
      ∫⁻ g : Fin m → ℝ, f (∏ k : Fin m, g k) ∂(Measure.pi fun k : Fin m => gammaMeasure (n - k.val)) := by
  have := stdComplexGauss_isProb
  have hgp : ∀ k : Fin m, IsProbabilityMeasure (gammaMeasure (n - k.val)) :=
    fun k => gammaMeasure_isProb (by omega)
  induction m generalizing f with
  | zero =>
    have h1 : ∀ A : Fin 0 → Fin n → ℂ, (Matrix.of A * (Matrix.of A).conjTranspose).det.re = 1 := fun A => by
      simp [Matrix.det_fin_zero]
    simp_rw [h1]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const]
    have hW : IsProbabilityMeasure (wishartMatrixMeasure 0 n) := by
      unfold wishartMatrixMeasure; infer_instance
    have hG : IsProbabilityMeasure (Measure.pi fun k : Fin 0 => gammaMeasure (n - k.val)) := inferInstance
    rw [measure_univ, measure_univ]
  | succ m ih =>
    have hm_le : m ≤ n := by omega
    have hW_prob : IsProbabilityMeasure (wishartMatrixMeasure m n) := by
      unfold wishartMatrixMeasure; infer_instance
    have hR_prob : IsProbabilityMeasure (Measure.pi fun _ : Fin n => stdComplexGaussMeasure) := inferInstance
    have hmp_W := measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) => Measure.pi fun _ : Fin n => stdComplexGaussMeasure) (Fin.last m)
    have hmp_G := measurePreserving_piFinSuccAbove
      (fun k : Fin (m + 1) => gammaMeasure (n - k.val)) (Fin.last m)
    have hdet_meas : ∀ r : ℕ, Measurable fun A : Fin r → Fin n → ℂ => (Matrix.of A * (Matrix.of A).conjTranspose).det.re := by
      intro r
      have hc : Continuous fun A : Fin r → Fin n → ℂ => (Matrix.of A * (Matrix.of A).conjTranspose).det.re := by
        change Continuous fun A : Matrix (Fin r) (Fin n) ℂ => (A * A.conjTranspose).det.re
        exact Complex.continuous_re.comp ((continuous_id.matrix_mul continuous_id.matrix_conjTranspose).matrix_det)
      exact hc.measurable
    rw [show wishartMatrixMeasure (m + 1) n =
        Measure.pi fun _ : Fin (m + 1) => Measure.pi fun _ : Fin n => stdComplexGaussMeasure from rfl]
    rw [← hmp_W.symm.lintegral_comp_emb
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Fin n → ℂ) (Fin.last m)).symm.measurableEmbedding,
        ← hmp_G.symm.lintegral_comp_emb
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)).symm.measurableEmbedding]
    have hmw_p : Measurable fun p : (Fin n → ℂ) × (Fin m → Fin n → ℂ) =>
        f ((Matrix.of ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Fin n → ℂ) (Fin.last m)).symm p) *
            (Matrix.of ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Fin n → ℂ) (Fin.last m)).symm p)).conjTranspose).det.re) :=
      hf.comp ((hdet_meas (m + 1)).comp
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Fin n → ℂ) (Fin.last m)).symm.measurable)
    have hmg_p : Measurable fun p : ℝ × (Fin m → ℝ) =>
        f (∏ k : Fin (m + 1), (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)).symm p k) :=
      hf.comp ((Finset.measurable_prod Finset.univ fun k _ => measurable_pi_apply k).comp
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)).symm.measurable)
    rw [lintegral_prod_symm _ hmw_p.aemeasurable, lintegral_prod_symm _ hmg_p.aemeasurable]
    have hpos_ae : ∀ᵐ A' : Fin m → Fin n → ℂ ∂(wishartMatrixMeasure m n),
        0 < (Matrix.of A' * (Matrix.of A').conjTranspose).det.re := by
      rw [ae_iff]
      have h0 : wishartMatrixMeasure m n {A' | ¬ 0 < (Matrix.of A' * (Matrix.of A').conjTranspose).det.re} =
          ∫⁻ A' : Fin m → Fin n → ℂ,
            Set.indicator (Set.Iic (0 : ℝ)) 1 ((Matrix.of A' * (Matrix.of A').conjTranspose).det.re) ∂(wishartMatrixMeasure m n) := by
        have hset : {A' : Fin m → Fin n → ℂ | ¬ 0 < (Matrix.of A' * (Matrix.of A').conjTranspose).det.re} =
            (fun A' => (Matrix.of A' * (Matrix.of A').conjTranspose).det.re) ⁻¹' Set.Iic 0 := by
          ext A'; simp [not_lt]
        rw [hset, ← lintegral_indicator_one ((hdet_meas m) measurableSet_Iic)]
        exact lintegral_congr fun A' => by by_cases h : (Matrix.of A' * (Matrix.of A').conjTranspose).det.re ≤ 0 <;> simp [h]
      have hgp' : ∀ k : Fin m, IsProbabilityMeasure (gammaMeasure (n - k.val)) :=
        fun k => gammaMeasure_isProb (by omega)
      rw [h0, ih hm_le (Set.indicator (Set.Iic 0) 1) (measurable_one.indicator measurableSet_Iic) hgp']
      have hprod_pos : ∀ᵐ g : Fin m → ℝ ∂(Measure.pi fun k : Fin m => gammaMeasure (n - k.val)),
          0 < ∏ k : Fin m, g k := by
        have hall : ∀ k : Fin m, ∀ᵐ g : Fin m → ℝ ∂(Measure.pi fun j : Fin m => gammaMeasure (n - j.val)),
            0 < g k := by
          intro k
          rw [ae_iff]
          have : {g : Fin m → ℝ | ¬ 0 < g k} = (fun g : Fin m → ℝ => g k) ⁻¹' Set.Iic 0 := by ext g; simp [not_lt]
          rw [this, ← Measure.map_apply (measurable_pi_apply k) measurableSet_Iic,
              (measurePreserving_eval (fun j : Fin m => gammaMeasure (n - j.val)) k).map_eq]
          exact gammaMeasure_Iic_zero (n - k.val)
        filter_upwards [ae_all_iff.mpr hall] with g hg
        exact Finset.prod_pos fun k _ => hg k
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [hprod_pos] with g hg
      exact Set.indicator_of_notMem (not_le_of_gt hg) (1 : ℝ → ℝ≥0∞)
    have hinner_eq : ∀ᵐ A' : Fin m → Fin n → ℂ ∂(wishartMatrixMeasure m n),
        ∫⁻ a : Fin n → ℂ,
          f ((Matrix.of ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Fin n → ℂ) (Fin.last m)).symm (a, A')) *
              (Matrix.of ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Fin n → ℂ) (Fin.last m)).symm (a, A'))).conjTranspose).det.re)
            ∂(Measure.pi fun _ : Fin n => stdComplexGaussMeasure) =
        ∫⁻ x : ℝ, f ((Matrix.of A' * (Matrix.of A').conjTranspose).det.re * x) ∂(gammaMeasure (n - m)) := by
      filter_upwards [hpos_ae] with A' hA'_pos
      have hdet_ne : (Matrix.of A' * (Matrix.of A').conjTranspose).det ≠ 0 := fun h => by rw [h] at hA'_pos; simp at hA'_pos
      let W : Submodule ℂ (EuclideanSpace ℂ (Fin n)) :=
        Submodule.span ℂ (Set.range fun r : Fin m => WithLp.toLp 2 (A' r))
      have hlin_ind : LinearIndependent ℂ (fun r : Fin m => WithLp.toLp 2 (A' r)) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hcj : ∀ j : Fin n, ∑ r : Fin m, c r * A' r j = 0 := fun j => by
          have := congr_arg (fun v : EuclideanSpace ℂ (Fin n) => v.ofLp j) hc
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
        let M : Matrix (Fin m) (Fin n) ℂ := Matrix.of A'
        have hmul : c ᵥ* (M * M.conjTranspose) = 0 := by
          ext t
          simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, Pi.zero_apply]
          calc ∑ r : Fin m, c r * ∑ j : Fin n, M r j * star (M t j)
              = ∑ r : Fin m, ∑ j : Fin n, c r * (M r j * star (M t j)) :=
                Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
            _ = ∑ j : Fin n, ∑ r : Fin m, c r * M r j * star (M t j) := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by ring
            _ = ∑ j : Fin n, (∑ r : Fin m, c r * M r j) * star (M t j) :=
                Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
            _ = 0 := Finset.sum_eq_zero fun j _ => by change (∑ r : Fin m, c r * A' r j) * star (M t j) = 0; rw [hcj j, zero_mul]
        have hinv := congr_arg (fun v => Matrix.vecMul v (M * M.conjTranspose)⁻¹) hmul
        rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_ne),
            Matrix.vecMul_one, Matrix.zero_vecMul] at hinv
        exact fun r => congr_fun hinv r
      have hfinW : Module.finrank ℂ W = m := by
        simpa [W] using finrank_span_eq_card hlin_ind
      have hfinP : Module.finrank ℂ Wᗮ = n - m := by
        have hadd := Submodule.finrank_add_finrank_orthogonal W
        rw [finrank_euclideanSpace_fin, hfinW] at hadd; omega
      let bW := stdOrthonormalBasis ℂ W
      let bP := stdOrthonormalBasis ℂ Wᗮ
      let eW : Fin m ≃ Fin (Module.finrank ℂ W) := finCongr hfinW.symm
      let eP : Fin (n - m) ≃ Fin (Module.finrank ℂ Wᗮ) := finCongr hfinP.symm
      let b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) :=
        OrthonormalBasis.mk (v := fun i : Fin n =>
          if hi : i.val < m then (bW (eW ⟨i.val, hi⟩)).1
          else (bP (eP ⟨i.val - m, by omega⟩)).1)
          (by
            rw [orthonormal_iff_ite]
            intro i j
            by_cases hi : i.val < m <;> by_cases hj : j.val < m
            · simp only [hi, hj, ↓reduceDIte]
              by_cases hij : i = j
              · subst hij; simp only [↓reduceIte]; exact_mod_cast (by
                  have hn := bW.orthonormal.1 (eW ⟨i.val, hi⟩)
                  change ‖(bW (eW ⟨i.val, hi⟩)).1‖ = 1 at hn
                  rw [inner_self_eq_norm_sq_to_K, hn]; simp : inner ℂ (bW (eW ⟨i.val, hi⟩)).1 (bW (eW ⟨i.val, hi⟩)).1 = 1)
              · have hne : eW ⟨i.val, hi⟩ ≠ eW ⟨j.val, hj⟩ := fun h => hij (Fin.ext
                  (congr_arg (Fin.val : Fin m → ℕ) (eW.injective h)))
                simp only [hij, ↓reduceIte]
                exact bW.orthonormal.2 hne
            · simp only [hi, hj, ↓reduceDIte]
              have hij : i ≠ j := fun h => hj (h ▸ hi)
              simp only [hij, ↓reduceIte]
              exact (bP (eP ⟨j.val - m, by omega⟩)).2 (bW (eW ⟨i.val, hi⟩)).1 (bW (eW ⟨i.val, hi⟩)).2
            · simp only [hi, hj, ↓reduceDIte]
              have hij : i ≠ j := fun h => hi (h ▸ hj)
              simp only [hij, ↓reduceIte]
              exact inner_eq_zero_symm.mp ((bP (eP ⟨i.val - m, by omega⟩)).2 (bW (eW ⟨j.val, hj⟩)).1 (bW (eW ⟨j.val, hj⟩)).2)
            · simp only [hi, hj, ↓reduceDIte]
              by_cases hij : i = j
              · subst hij; simp only [↓reduceIte]; exact_mod_cast (by
                  have hn := bP.orthonormal.1 (eP ⟨i.val - m, by omega⟩)
                  change ‖(bP (eP ⟨i.val - m, by omega⟩)).1‖ = 1 at hn
                  rw [inner_self_eq_norm_sq_to_K, hn]; simp : inner ℂ (bP (eP ⟨i.val - m, by omega⟩)).1 (bP (eP ⟨i.val - m, by omega⟩)).1 = 1)
              · have hne : eP ⟨i.val - m, by omega⟩ ≠ eP ⟨j.val - m, by omega⟩ := fun h => hij (Fin.ext (by
                  have hval := congr_arg (Fin.val : Fin (n - m) → ℕ) (eP.injective h)
                  dsimp only at hval; omega))
                simp [hij, ← Submodule.coe_inner, bP.orthonormal.2 hne])
          (by
            refine le_of_eq ?_
            have hspan : Submodule.span ℂ (Set.range fun i : Fin n =>
                if hi : i.val < m then (bW (eW ⟨i.val, hi⟩)).1
                else (bP (eP ⟨i.val - m, by omega⟩)).1) = ⊤ := by
              rw [eq_top_iff]; intro v _
              have hv := Submodule.starProjection_add_starProjection_orthogonal (K := W) v
              let S := Submodule.span ℂ (Set.range fun i : Fin n =>
                if hi : i.val < m then (bW (eW ⟨i.val, hi⟩)).1
                else (bP (eP ⟨i.val - m, by omega⟩)).1)
              have hW_mem : (W.starProjection v : EuclideanSpace ℂ (Fin n)) ∈ S := by
                have hrep := congr_arg Subtype.val (bW.sum_repr (W.orthogonalProjection v))
                simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hrep
                rw [show (W.starProjection v : EuclideanSpace ℂ (Fin n)) = (W.orthogonalProjection v).1 from rfl, ← hrep]
                refine Submodule.sum_mem S fun r _ => Submodule.smul_mem S _ (Submodule.subset_span ?_)
                refine ⟨⟨(eW.symm r).val, by omega⟩, ?_⟩
                simp [(eW.symm r).isLt]
              have hP_mem : (Wᗮ.starProjection v : EuclideanSpace ℂ (Fin n)) ∈ S := by
                have hrep := congr_arg Subtype.val (bP.sum_repr (Wᗮ.orthogonalProjection v))
                simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hrep
                rw [show (Wᗮ.starProjection v : EuclideanSpace ℂ (Fin n)) = (Wᗮ.orthogonalProjection v).1 from rfl, ← hrep]
                refine Submodule.sum_mem S fun r _ => Submodule.smul_mem S _ (Submodule.subset_span ?_)
                refine ⟨⟨m + (eP.symm r).val, by omega⟩, ?_⟩
                have hnm' : ¬ (m + (eP.symm r).val < m) := by omega
                simp [hnm']
              rw [← hv]
              exact S.add_mem hW_mem hP_mem
            exact hspan.symm)
      let U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) := b.repr
      have hproj_norm : ∀ a : Fin n → ℂ,
          ‖Wᗮ.starProjection (WithLp.toLp 2 a)‖ ^ 2 =
            ∑ j : Fin (n - m), Complex.normSq ((U (WithLp.toLp 2 a)).ofLp ⟨m + j.val, by omega⟩) := by
        intro a
        let w : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 a
        have h1 : ‖Wᗮ.orthogonalProjection w‖ ^ 2 =
            ∑ r : Fin (Module.finrank ℂ Wᗮ), ‖bP.repr (Wᗮ.orthogonalProjection w) r‖ ^ 2 := by
          rw [← EuclideanSpace.norm_sq_eq]
          exact congr_arg (· ^ 2) (bP.repr.norm_map _).symm
        change ‖Wᗮ.orthogonalProjection w‖ ^ 2 = _
        rw [h1, ← Equiv.sum_comp eP]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Complex.sq_norm, bP.repr_apply_apply,
            show (U w).ofLp ⟨m + j.val, by omega⟩ = b.repr w ⟨m + j.val, by omega⟩ from rfl,
            b.repr_apply_apply]
        have hb_eq : b ⟨m + j.val, by omega⟩ = (bP (eP j)).1 := by
          simp [b, OrthonormalBasis.coe_mk, show ¬ (m + j.val < m) by omega]
        rw [hb_eq]
        have hinner := Submodule.inner_starProjection_left_eq_right Wᗮ (bP (eP j)).1 w
        have hfix : Wᗮ.starProjection (bP (eP j)).1 = (bP (eP j)).1 :=
          Submodule.starProjection_eq_self_iff.mpr (bP (eP j)).2
        rw [hfix] at hinner
        exact congr_arg Complex.normSq (by simpa [Submodule.coe_inner] using hinner)
      have hsnoc : ∀ a : Fin n → ℂ,
          ((Matrix.of ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Fin n → ℂ) (Fin.last m)).symm (a, A'))) *
           (Matrix.of ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Fin n → ℂ) (Fin.last m)).symm (a, A'))).conjTranspose).det.re =
          (Matrix.of A' * (Matrix.of A').conjTranspose).det.re * ‖Wᗮ.starProjection (WithLp.toLp 2 a)‖ ^ 2 := by
        intro a
        let A : Matrix (Fin (m + 1)) (Fin n) ℂ :=
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Fin n → ℂ) (Fin.last m)).symm (a, A')
        have hA_cast : (Matrix.of fun i : Fin m => fun j : Fin n => A i.castSucc j) = A' := by
          ext i j; simp [A, MeasurableEquiv.piFinSuccAbove, Fin.succAbove_last]
        have hA_last : A (Fin.last m) = a := by
          ext j; simp [A, MeasurableEquiv.piFinSuccAbove]
        have hd := det_mul_conjTranspose_snoc A (by rwa [hA_cast])
        have hW_eq : Submodule.span ℂ (Set.range fun r : Fin m => WithLp.toLp 2 ((Matrix.of fun i j => A i.castSucc j) r)) = W := by
          congr 1; ext v; simp [W, hA_cast]
        dsimp only at hd
        rw [hW_eq, hA_cast, hA_last] at hd
        exact hd
      simp_rw [hsnoc, hproj_norm]
      have hinv := rowGauss_unitary_invariant U
        (fun z : Fin n → ℂ => f ((Matrix.of A' * (Matrix.of A').conjTranspose).det.re *
          ∑ j : Fin (n - m), Complex.normSq (z ⟨m + j.val, by omega⟩)))
        (hf.comp (measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ =>
          Complex.continuous_normSq.measurable.comp (measurable_pi_apply _))))
      rw [hinv]
      let p_idx : Fin n → Prop := fun i => m ≤ i.val
      let : DecidablePred p_idx := Classical.decPred p_idx
      have hmp_split := measurePreserving_piEquivPiSubtypeProd
        (fun _ : Fin n => stdComplexGaussMeasure) p_idx
      let e_tail : Fin (n - m) ≃ {i : Fin n // p_idx i} :=
        { toFun := fun j => ⟨⟨m + j.val, by omega⟩, by simp [p_idx]⟩
          invFun := fun i => ⟨i.1.val - m, by have := i.2; simp [p_idx] at this; omega⟩
          left_inv := fun j => by ext; simp
          right_inv := fun i => by apply Subtype.ext; apply Fin.ext; dsimp only; have := i.2; dsimp only [p_idx] at this; omega }
      have hmp_tail := (measurePreserving_piCongrLeft (fun _ : {i : Fin n // p_idx i} => stdComplexGaussMeasure) e_tail).symm
      rw [← hmp_split.symm.lintegral_comp_emb (MeasurableEquiv.piEquivPiSubtypeProd _ p_idx).symm.measurableEmbedding,
          lintegral_prod _ (by fun_prop)]
      have hconst_snd : ∀ z1 : {i : Fin n // p_idx i} → ℂ,
          ∫⁻ z2 : {i : Fin n // ¬p_idx i} → ℂ,
            f ((Matrix.of A' * (Matrix.of A').conjTranspose).det.re * ∑ j : Fin (n - m),
              Complex.normSq (((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => ℂ) p_idx).symm (z1, z2)) ⟨m + j.val, by omega⟩))
              ∂(Measure.pi fun _ => stdComplexGaussMeasure) =
          f ((Matrix.of A' * (Matrix.of A').conjTranspose).det.re * ∑ j : Fin (n - m), Complex.normSq (z1 (e_tail j))) := by
        intro z1
        have heq_s : ∀ z2, ∀ j : Fin (n - m),
            ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => ℂ) p_idx).symm (z1, z2)) ⟨m + j.val, by omega⟩ =
            z1 (e_tail j) := fun z2 j => by
          simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply, p_idx, e_tail]
        simp_rw [heq_s, lintegral_const, measure_univ, mul_one]
      simp_rw [hconst_snd]
      rw [← hmp_tail.symm.lintegral_comp_emb (MeasurableEquiv.piCongrLeft (fun _ : {i : Fin n // p_idx i} => ℂ) e_tail).measurableEmbedding]
      have hrew_t : ∀ a : Fin (n - m) → ℂ, ∀ j : Fin (n - m),
          ((MeasurableEquiv.piCongrLeft (fun _ : {i : Fin n // p_idx i} => ℂ) e_tail).symm.symm a) (e_tail j) = a j :=
        fun a j => by simp [MeasurableEquiv.piCongrLeft]
      simp_rw [hrew_t]
      exact lintegral_rowGauss_normSq_sum (n - m) (by omega)
        (fun x => f ((Matrix.of A' * (Matrix.of A').conjTranspose).det.re * x)) (hf.comp (measurable_const.mul measurable_id))
    change ∫⁻ y : Fin m → Fin n → ℂ, ∫⁻ x : Fin n → ℂ,
        f ((Matrix.of ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Fin n → ℂ) (Fin.last m)).symm (x, y)) *
            (Matrix.of ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Fin n → ℂ) (Fin.last m)).symm (x, y))).conjTranspose).det.re)
          ∂(Measure.pi fun _ : Fin n => stdComplexGaussMeasure) ∂(wishartMatrixMeasure m n) = _
    rw [lintegral_congr_ae hinner_eq]
    have hinner_m : Measurable fun d : ℝ => ∫⁻ x : ℝ, f (d * x) ∂(gammaMeasure (n - m)) := by
      haveI := gammaMeasure_isProb (by omega : 1 ≤ n - m)
      have hdm : Measurable fun p : ℝ × ℝ => f (p.1 * p.2) := hf.comp (measurable_fst.mul measurable_snd)
      exact hdm.lintegral_prod_right'
    rw [ih hm_le _ hinner_m (fun k => gammaMeasure_isProb (by omega))]
    simp_rw [Fin.succAbove_last]
    rw [show (Fin.last m : Fin (m + 1)).val = m from rfl]
    refine lintegral_congr fun g' => lintegral_congr fun x => ?_
    congr 1
    rw [Fin.prod_univ_castSucc]
    simp [MeasurableEquiv.piFinSuccAbove]

lemma wishart_det_cdf_eq (m n : ℕ) (hmn : m ≤ n) :
    ∀ b : ℝ,
      (Measure.pi fun k : Fin m => gammaMeasure (n - k.val)) {g | ∏ k : Fin m, g k < b} =
        ENNReal.ofReal (wishartDetCDF m n b) ∧
      wishartDetCDF m n b ∈ Set.Icc (0 : ℝ) 1 := by
  have hgp : ∀ k : Fin m, IsProbabilityMeasure (gammaMeasure (n - k.val)) :=
    fun k => gammaMeasure_isProb (by omega)
  induction m with
  | zero =>
    intro b
    simp only [Finset.univ_eq_empty, Finset.prod_empty, wishartDetCDF]
    by_cases hb : 1 < b
    · simp [hb, measure_univ]
    · simp [hb]
  | succ m ih =>
    intro b
    have hlast_p : IsProbabilityMeasure (gammaMeasure (n - m)) := gammaMeasure_isProb (by omega)
    have hmp := measurePreserving_piFinSuccAbove (fun k : Fin (m + 1) => gammaMeasure (n - k.val)) (Fin.last m)
    have hmeas_set : MeasurableSet {g : Fin (m + 1) → ℝ | ∏ k : Fin (m + 1), g k < b} :=
      measurableSet_lt (Finset.measurable_prod Finset.univ fun k _ => measurable_pi_apply k) measurable_const
    have heq_m : (Measure.pi fun k : Fin (m + 1) => gammaMeasure (n - k.val)) {g | ∏ k : Fin (m + 1), g k < b} =
        ∫⁻ x : ℝ, (Measure.pi fun k : Fin m => gammaMeasure (n - k.val)) {g' | (∏ k : Fin m, g' k) * x < b}
          ∂(gammaMeasure (n - m)) := by
      rw [← lintegral_indicator_one hmeas_set,
          ← hmp.symm.lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)).symm.measurableEmbedding,
          lintegral_prod _ (show Measurable fun p : ℝ × (Fin m → ℝ) =>
            Set.indicator {g : Fin (m + 1) → ℝ | ∏ k : Fin (m + 1), g k < b} 1
              ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)).symm p) from
            (measurable_one.indicator hmeas_set).comp
              (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)).symm.measurable).aemeasurable]
      refine lintegral_congr fun x => ?_
      have hm' : MeasurableSet {g' : Fin m → ℝ | (∏ k : Fin m, g' k) * x < b} :=
        measurableSet_lt ((Finset.measurable_prod Finset.univ fun k _ => measurable_pi_apply k).mul_const x) measurable_const
      simp_rw [Fin.succAbove_last]
      change (∫⁻ y : Fin m → ℝ, Set.indicator {g | ∏ k, g k < b} 1
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)).symm (x, y))
        ∂(Measure.pi fun k : Fin m => gammaMeasure (n - k.val))) =
        (Measure.pi fun k : Fin m => gammaMeasure (n - k.val)) {g' | (∏ k : Fin m, g' k) * x < b}
      rw [← lintegral_indicator_one hm']
      refine lintegral_congr fun g' => ?_
      have hp : ∏ k : Fin (m + 1), (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)).symm (x, g') k =
          (∏ k : Fin m, g' k) * x := by
        rw [Fin.prod_univ_castSucc]; simp [MeasurableEquiv.piFinSuccAbove]
      by_cases h : (∏ k : Fin m, g' k) * x < b <;> simp [hp, h]
    rw [heq_m]
    have hdg : Measurable fun x : ℝ => ENNReal.ofReal (gammaPDF (n - m) x) :=
      ENNReal.measurable_ofReal.comp (gammaPDF_measurable (n - m))
    have hgm : Measurable fun x : ℝ => (Measure.pi fun k : Fin m => gammaMeasure (n - k.val)) {g' | (∏ k : Fin m, g' k) * x < b} := by
      have hm_eq : ∀ x : ℝ, (Measure.pi fun k : Fin m => gammaMeasure (n - k.val)) {g' | (∏ k : Fin m, g' k) * x < b} =
          ∫⁻ g' : Fin m → ℝ, Set.indicator {p : ℝ × (Fin m → ℝ) | (∏ k : Fin m, p.2 k) * p.1 < b} 1 (x, g')
            ∂(Measure.pi fun k : Fin m => gammaMeasure (n - k.val)) := fun x => by
        have hms : MeasurableSet {g' : Fin m → ℝ | (∏ k : Fin m, g' k) * x < b} :=
          measurableSet_lt ((Finset.measurable_prod Finset.univ fun k _ => measurable_pi_apply k).mul_const x) measurable_const
        rw [← lintegral_indicator_one hms]
        exact lintegral_congr fun g' => by by_cases h : (∏ k : Fin m, g' k) * x < b <;> simp [h]
      simp_rw [hm_eq]
      have : ∀ k : Fin m, IsProbabilityMeasure (gammaMeasure (n - k.val)) := fun k => gammaMeasure_isProb (by omega)
      exact (measurable_one.indicator (measurableSet_lt
        ((Finset.measurable_prod Finset.univ fun k _ => (measurable_pi_apply k).comp measurable_snd).mul measurable_fst)
        measurable_const)).lintegral_prod_right'
    rw [show gammaMeasure (n - m) = volume.withDensity (fun x => ENNReal.ofReal (gammaPDF (n - m) x)) from rfl,
        lintegral_withDensity_eq_lintegral_mul volume hdg hgm]
    simp only [Pi.mul_apply]
    have hcompl : ∫⁻ x in (Set.Ioi (0 : ℝ))ᶜ,
        ENNReal.ofReal (gammaPDF (n - m) x) *
          (Measure.pi fun k : Fin m => gammaMeasure (n - k.val)) {g' | (∏ k : Fin m, g' k) * x < b} ∂volume = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Ioi.compl (g := 0) fun x hx => by
        unfold gammaPDF; simp only [Set.mem_compl_iff, Set.mem_Ioi] at hx; rw [if_neg hx]; simp]
      simp
    rw [← lintegral_add_compl _ measurableSet_Ioi, hcompl, add_zero]
    have hcongr : ∀ x ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal (gammaPDF (n - m) x) *
          (Measure.pi fun k : Fin m => gammaMeasure (n - k.val)) {g' | (∏ k : Fin m, g' k) * x < b} =
        ENNReal.ofReal (gammaPDF (n - m) x * wishartDetCDF m n (b / x)) := by
      intro x hx
      have hx_pos : 0 < x := hx
      have hset : {g' : Fin m → ℝ | (∏ k : Fin m, g' k) * x < b} =
          {g' : Fin m → ℝ | ∏ k : Fin m, g' k < b / x} := by
        ext g'; simp [lt_div_iff₀ hx_pos]
      rw [hset, (ih (by omega) (fun k => gammaMeasure_isProb (by omega)) (b / x)).1, ← ENNReal.ofReal_mul (gammaPDF_nonneg _ _)]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr]
    have hcdf_nn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ wishartDetCDF m n (b / x) := fun x _ => (ih (by omega) (fun k => gammaMeasure_isProb (by omega)) (b / x)).2.1
    have hcdf_le1 : ∀ x ∈ Set.Ioi (0 : ℝ), wishartDetCDF m n (b / x) ≤ 1 := fun x _ => (ih (by omega) (fun k => gammaMeasure_isProb (by omega)) (b / x)).2.2
    have hpdf_int : IntegrableOn (gammaPDF (n - m)) (Set.Ioi 0) volume := by
      have h1 := gammaMeasure_lintegral_rpow (by omega : 1 ≤ n - m) (s := 0) (by
        have : (0 : ℝ) < ((n - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - m)
        linarith)
      have hmeas_g : AEStronglyMeasurable (gammaPDF (n - m)) (volume.restrict (Set.Ioi 0)) :=
        (gammaPDF_measurable (n - m)).aestronglyMeasurable
      refine ⟨hmeas_g, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ioi) fun x _ => gammaPDF_nonneg _ _)]
      have : ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (gammaPDF (n - m) x) ∂volume = 1 := by
        have hp := (gammaMeasure_isProb (by omega : 1 ≤ n - m)).measure_univ
        unfold gammaMeasure at hp
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
            ← lintegral_add_compl _ (measurableSet_Ioi (a := (0 : ℝ)))] at hp
        have hz : ∫⁻ x in (Set.Ioi (0 : ℝ))ᶜ, ENNReal.ofReal (gammaPDF (n - m) x) ∂volume = 0 := by
          rw [setLIntegral_congr_fun measurableSet_Ioi.compl (g := 0) fun x hx => by
            unfold gammaPDF; simp only [Set.mem_compl_iff, Set.mem_Ioi] at hx; rw [if_neg hx]; simp]
          simp
        rw [hz, add_zero] at hp; exact hp
      rw [this]; exact ENNReal.one_lt_top
    have hcdf_meas : Measurable (wishartDetCDF m n) := wishartDetCDF_measurable m n
    have hint : IntegrableOn (fun x : ℝ => gammaPDF (n - m) x * wishartDetCDF m n (b / x)) (Set.Ioi 0) volume := by
      refine hpdf_int.mono' ((gammaPDF_measurable (n - m)).mul (hcdf_meas.comp (measurable_const.div measurable_id))).aestronglyMeasurable ?_
      refine Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ioi) fun x hx => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gammaPDF_nonneg _ _), abs_of_nonneg (hcdf_nn x hx)]
      nlinarith [gammaPDF_nonneg (n - m) x, hcdf_le1 x hx]
    have hlin_eq : ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (gammaPDF (n - m) x * wishartDetCDF m n (b / x)) ∂volume =
        ENNReal.ofReal (wishartDetCDF (m + 1) n b) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ioi) fun x hx =>
          mul_nonneg (gammaPDF_nonneg _ _) (hcdf_nn x hx))]
      rfl
    refine ⟨hlin_eq, ?_, ?_⟩
    · exact setIntegral_nonneg measurableSet_Ioi fun x hx => mul_nonneg (gammaPDF_nonneg _ _) (hcdf_nn x hx)
    · have hle := setIntegral_mono_on hint hpdf_int measurableSet_Ioi fun x hx => by
        nlinarith [gammaPDF_nonneg (n - m) x, hcdf_le1 x hx]
      have hp_eq : ∫ x in Set.Ioi (0 : ℝ), gammaPDF (n - m) x = 1 := by
        have hp := (gammaMeasure_isProb (by omega : 1 ≤ n - m)).measure_univ
        unfold gammaMeasure at hp
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
            ← lintegral_add_compl _ (measurableSet_Ioi (a := (0 : ℝ)))] at hp
        have hz : ∫⁻ x in (Set.Ioi (0 : ℝ))ᶜ, ENNReal.ofReal (gammaPDF (n - m) x) ∂volume = 0 := by
          rw [setLIntegral_congr_fun measurableSet_Ioi.compl (g := 0) fun x hx => by
            unfold gammaPDF; simp only [Set.mem_compl_iff, Set.mem_Ioi] at hx; rw [if_neg hx]; simp]
          simp
        rw [hz, add_zero, ← ofReal_integral_eq_lintegral_ofReal hpdf_int
          (Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ioi) fun x _ => gammaPDF_nonneg _ _),
          ← ENNReal.ofReal_one] at hp
        exact (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg measurableSet_Ioi fun x _ => gammaPDF_nonneg _ _) zero_le_one).mp hp
      exact hle.trans hp_eq.le

lemma wishartDetCDF_one_eq {n : ℕ} (hn : 1 ≤ n) {b : ℝ} (hb : 0 < b) :
    wishartDetCDF 1 n b =
      1 - Real.exp (-b) * ∑ j ∈ Finset.range n, b ^ j / (Nat.factorial j : ℝ) := by
  simp only [wishartDetCDF]
  have hrew : ∫ x in Set.Ioi (0 : ℝ), gammaPDF (n - 0) x * (if 1 < b / x then (1 : ℝ) else 0) =
      ∫ x in Set.Ioo (0 : ℝ) b, gammaPDF n x := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi, ← MeasureTheory.integral_indicator measurableSet_Ioo]
    congr 1; ext x
    by_cases hx : 0 < x
    · by_cases hxb : x < b
      · have : 1 < b / x := (one_lt_div hx).mpr hxb
        simp [Set.mem_Ioi, Set.mem_Ioo, hx, hxb, this]
      · have : ¬ 1 < b / x := not_lt_of_ge ((div_le_one hx).mpr (le_of_not_gt hxb))
        simp [Set.mem_Ioi, Set.mem_Ioo, hx, hxb, this]
    · simp [Set.mem_Ioi, Set.mem_Ioo, hx]
  rw [hrew, MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hb.le]
  let F : ℝ → ℝ := fun x => -Real.exp (-x) * ∑ j ∈ Finset.range n, x ^ j / (Nat.factorial j : ℝ)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) b,
      HasDerivAt F (x ^ (n - 1) * Real.exp (-x) / (Nat.factorial (n - 1) : ℝ)) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => -Real.exp (-x)) (Real.exp (-x)) x := by
      have := ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg).neg
      exact this.congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ => ∑ j ∈ Finset.range n, x ^ j / (Nat.factorial j : ℝ))
        (∑ j ∈ Finset.range (n - 1), x ^ j / (Nat.factorial j : ℝ)) x := by
      have hd : ∀ j ∈ Finset.range n,
          HasDerivAt (fun x : ℝ => x ^ j / (Nat.factorial j : ℝ))
            (if j = 0 then 0 else x ^ (j - 1) / (Nat.factorial (j - 1) : ℝ)) x := by
        intro j _
        cases j with
        | zero => simp; exact hasDerivAt_const x 1
        | succ j =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          refine ((hasDerivAt_pow (j + 1) x).div_const _).congr_deriv ?_
          have hf : (Nat.factorial (j + 1) : ℝ) = ((j + 1 : ℕ) : ℝ) * (Nat.factorial j : ℝ) := by
            exact_mod_cast Nat.factorial_succ j
          have hne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          rw [hf]; simp only [Nat.add_sub_cancel]; field_simp [hne]
      refine (HasDerivAt.fun_sum hd).congr_deriv ?_
      cases n with
      | zero => omega
      | succ k =>
        rw [Finset.sum_range_succ']
        simp [Nat.add_sub_cancel]
    refine (h1.mul h2).congr_deriv ?_
    cases n with
    | zero => omega
    | succ k =>
      rw [Finset.sum_range_succ, Nat.add_sub_cancel]; ring
  have hcongr : ∫ x in (0 : ℝ)..b, gammaPDF n x =
      ∫ x in (0 : ℝ)..b, x ^ (n - 1) * Real.exp (-x) / (Nat.factorial (n - 1) : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    have : ∀ᵐ x : ℝ, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [this] with x hx hmem
    rw [Set.uIoc_of_le hb.le] at hmem
    unfold gammaPDF; rw [if_pos hmem.1]
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((continuous_pow (n - 1)).mul (Real.continuous_exp.comp continuous_neg)).div_const _ |>.intervalIntegrable 0 b)]
  cases n with
  | zero => omega
  | succ k =>
    simp only [F, neg_zero, Real.exp_zero, neg_mul, one_mul, Finset.sum_range_succ',
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, zero_pow (Nat.succ_ne_zero _), zero_div,
      Finset.sum_const_zero, zero_add]
    ring

lemma continuous_wishartDet (m n : ℕ) :
    Continuous fun A : Fin m → Fin n → ℂ => (Matrix.of A * (Matrix.of A).conjTranspose).det.re := by
  have hc : Continuous fun A : Matrix (Fin m) (Fin n) ℂ => (A * A.conjTranspose).det.re :=
    Complex.continuous_re.comp ((continuous_id.matrix_mul continuous_id.matrix_conjTranspose).matrix_det)
  exact hc

lemma main_proof : type_of% @OMA.S_mo_380588_c2.main := by
  have hsc := stdComplexGauss_isProb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1
    exact ⟨hsc, fun k hk => ⟨gammaMeasure_isProb hk, gammaMeasure_eq_chiSqHalfLaw hk⟩,
      fun _ _ A => det_mul_conjTranspose_real_nonneg (Matrix.of A)⟩
  · -- Part 2
    constructor
    · intro m n hmn b _
      have hdet_m : Measurable fun A : Fin m → Fin n → ℂ => (Matrix.of A * (Matrix.of A).conjTranspose).det.re := (continuous_wishartDet m n).measurable
      have hprod_m : Measurable fun g : Fin m → ℝ => ∏ k : Fin m, g k :=
        Finset.measurable_prod Finset.univ fun k _ => measurable_pi_apply k
      have hlhs : wishartMatrixMeasure m n {A | (Matrix.of A * (Matrix.of A).conjTranspose).det.re < b} =
          ∫⁻ A, Set.indicator (Set.Iio b) 1 ((Matrix.of A * (Matrix.of A).conjTranspose).det.re) ∂(wishartMatrixMeasure m n) := by
        rw [show {A : Fin m → Fin n → ℂ | (Matrix.of A * (Matrix.of A).conjTranspose).det.re < b} = (fun A => (Matrix.of A * (Matrix.of A).conjTranspose).det.re) ⁻¹' Set.Iio b from rfl, ← lintegral_indicator_one (hdet_m measurableSet_Iio)]
        exact lintegral_congr fun A => by by_cases h : (Matrix.of A * (Matrix.of A).conjTranspose).det.re < b <;> simp [h]
      have hrhs : (Measure.pi fun k : Fin m => gammaMeasure (n - k.val)) {g | ∏ k : Fin m, g k < b} =
          ∫⁻ g, Set.indicator (Set.Iio b) 1 (∏ k : Fin m, g k) ∂(Measure.pi fun k : Fin m => gammaMeasure (n - k.val)) := by
        rw [show {g : Fin m → ℝ | ∏ k : Fin m, g k < b} = (fun g => ∏ k : Fin m, g k) ⁻¹' Set.Iio b from rfl, ← lintegral_indicator_one (hprod_m measurableSet_Iio)]
        exact lintegral_congr fun g => by by_cases h : ∏ k : Fin m, g k < b <;> simp [h]
      rw [hlhs, hrhs]
      exact wishart_det_lintegral m n hmn _ (measurable_one.indicator measurableSet_Iio)
    · intro m n hnm b hb
      have huniv : {A : Fin m → Fin n → ℂ | (Matrix.of A * (Matrix.of A).conjTranspose).det.re < b} = Set.univ := by
        ext A; simp [det_mul_conjTranspose_eq_zero_of_lt hnm (Matrix.of A), hb]
      have hprob : IsProbabilityMeasure (wishartMatrixMeasure m n) := by
        unfold wishartMatrixMeasure; infer_instance
      rw [huniv, measure_univ]
  · -- Part 3
    intro m n hmn b _
    have hdet_m : Measurable fun A : Fin m → Fin n → ℂ => (Matrix.of A * (Matrix.of A).conjTranspose).det.re := (continuous_wishartDet m n).measurable
    have hprod_m : Measurable fun g : Fin m → ℝ => ∏ k : Fin m, g k :=
      Finset.measurable_prod Finset.univ fun k _ => measurable_pi_apply k
    have h2 : wishartMatrixMeasure m n {A | (Matrix.of A * (Matrix.of A).conjTranspose).det.re < b} =
        (Measure.pi fun k : Fin m => gammaMeasure (n - k.val)) {g | ∏ k : Fin m, g k < b} := by
      rw [show wishartMatrixMeasure m n {A | (Matrix.of A * (Matrix.of A).conjTranspose).det.re < b} =
          ∫⁻ A, Set.indicator (Set.Iio b) 1 ((Matrix.of A * (Matrix.of A).conjTranspose).det.re) ∂(wishartMatrixMeasure m n) by
            rw [show {A : Fin m → Fin n → ℂ | (Matrix.of A * (Matrix.of A).conjTranspose).det.re < b} = (fun A => (Matrix.of A * (Matrix.of A).conjTranspose).det.re) ⁻¹' Set.Iio b from rfl, ← lintegral_indicator_one (hdet_m measurableSet_Iio)]
            exact lintegral_congr fun A => by by_cases h : (Matrix.of A * (Matrix.of A).conjTranspose).det.re < b <;> simp [h],
          show (Measure.pi fun k : Fin m => gammaMeasure (n - k.val)) {g | ∏ k : Fin m, g k < b} =
          ∫⁻ g, Set.indicator (Set.Iio b) 1 (∏ k : Fin m, g k) ∂(Measure.pi fun k : Fin m => gammaMeasure (n - k.val)) by
            rw [show {g : Fin m → ℝ | ∏ k : Fin m, g k < b} = (fun g => ∏ k : Fin m, g k) ⁻¹' Set.Iio b from rfl, ← lintegral_indicator_one (hprod_m measurableSet_Iio)]
            exact lintegral_congr fun g => by by_cases h : ∏ k : Fin m, g k < b <;> simp [h]]
      exact wishart_det_lintegral m n hmn _ (measurable_one.indicator measurableSet_Iio)
    have ⟨hcdf_eq, hcdf_mem⟩ := wishart_det_cdf_eq m n hmn b
    exact ⟨h2.trans hcdf_eq, hcdf_mem⟩
  · -- Part 4
    refine ⟨fun n hn b hb => wishartDetCDF_one_eq hn hb, fun n hn b hb => ?_⟩
    unfold wishartDetCDF
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [wishartDetCDF_one_eq (by omega) (div_pos hb hx)]
    congr 2; rw [show -(b / x) = -b / x by ring]
  · -- Part 5
    have hmellin : ∀ (m n : ℕ), m ≤ n → ∀ s : ℝ, -((n - m + 1 : ℕ) : ℝ) < s →
        ∫ A : Fin m → Fin n → ℂ, ((Matrix.of A * (Matrix.of A).conjTranspose).det.re) ^ s ∂(wishartMatrixMeasure m n) =
          ∏ k : Fin m, Real.Gamma (((n - k.val : ℕ) : ℝ) + s) / Real.Gamma ((n - k.val : ℕ) : ℝ) := by
      intro m n hmn s hs
      have hdet_m : Measurable fun A : Fin m → Fin n → ℂ => (Matrix.of A * (Matrix.of A).conjTranspose).det.re := (continuous_wishartDet m n).measurable
      have hnn : ∀ A : Fin m → Fin n → ℂ, 0 ≤ ((Matrix.of A * (Matrix.of A).conjTranspose).det.re) ^ s :=
        fun A => Real.rpow_nonneg (det_mul_conjTranspose_real_nonneg (Matrix.of A)).2 s
      have hlin : ∫⁻ A : Fin m → Fin n → ℂ, ENNReal.ofReal (((Matrix.of A * (Matrix.of A).conjTranspose).det.re) ^ s)
            ∂(wishartMatrixMeasure m n) =
          ENNReal.ofReal (∏ k : Fin m, Real.Gamma (((n - k.val : ℕ) : ℝ) + s) / Real.Gamma ((n - k.val : ℕ) : ℝ)) := by
        rw [wishart_det_lintegral m n hmn (fun x => ENNReal.ofReal (x ^ s))
              (ENNReal.measurable_ofReal.comp (measurable_id.pow_const s))]
        have hgp : ∀ k : Fin m, IsProbabilityMeasure (gammaMeasure (n - k.val)) :=
          fun k => gammaMeasure_isProb (by omega)
        have hpos_ae : ∀ᵐ g : Fin m → ℝ ∂(Measure.pi fun k : Fin m => gammaMeasure (n - k.val)),
            ∀ k : Fin m, 0 < g k := by
          rw [ae_all_iff]
          intro k; rw [ae_iff]
          have : {g : Fin m → ℝ | ¬ 0 < g k} = (fun g : Fin m → ℝ => g k) ⁻¹' Set.Iic 0 := by ext g; simp [not_lt]
          rw [this, ← Measure.map_apply (measurable_pi_apply k) measurableSet_Iic,
              (measurePreserving_eval (fun j : Fin m => gammaMeasure (n - j.val)) k).map_eq]
          exact gammaMeasure_Iic_zero (n - k.val)
        have hcongr_p : ∀ᵐ g : Fin m → ℝ ∂(Measure.pi fun k : Fin m => gammaMeasure (n - k.val)),
            ENNReal.ofReal ((∏ k : Fin m, g k) ^ s) = ∏ k : Fin m, ENNReal.ofReal ((g k) ^ s) := by
          filter_upwards [hpos_ae] with g hg
          rw [← Real.finsetProd_rpow _ _ fun k _ => (hg k).le,
              ENNReal.ofReal_prod_of_nonneg fun k _ => Real.rpow_nonneg (hg k).le s]
        rw [lintegral_congr_ae hcongr_p]
        have hlint_pi : ∀ (r : ℕ) (μ : Fin r → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
            (g : Fin r → ℝ → ℝ≥0∞), (∀ i, Measurable (g i)) →
            ∫⁻ y : Fin r → ℝ, ∏ i : Fin r, g i (y i) ∂(Measure.pi μ) = ∏ i : Fin r, ∫⁻ x : ℝ, g i x ∂(μ i) := by
          intro r; induction r with
          | zero => intro μ _ _ _; simp
          | succ r ihr =>
            intro μ _ g hg
            have hmp := measurePreserving_piFinSuccAbove μ 0
            rw [← hmp.symm.lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => ℝ) 0).symm.measurableEmbedding]
            have hsp : ∀ p : ℝ × (Fin r → ℝ),
                ∏ i : Fin (r + 1), g i ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => ℝ) 0).symm p i) =
                g 0 p.1 * ∏ j : Fin r, g j.succ (p.2 j) := fun p => by
              rw [Fin.prod_univ_succ]; simp [MeasurableEquiv.piFinSuccAbove]
            simp_rw [hsp]
            have hmp_s : Measurable fun p : ℝ × (Fin r → ℝ) => g 0 p.1 * ∏ j : Fin r, g j.succ (p.2 j) :=
              ((hg 0).comp measurable_fst).mul
                (Finset.measurable_prod Finset.univ fun j : Fin r => fun _ => (hg j.succ).comp ((measurable_pi_apply j).comp measurable_snd))
            rw [lintegral_prod _ hmp_s.aemeasurable]
            have hst : ∀ x : ℝ, ∫⁻ y : Fin r → ℝ, g 0 x * ∏ j : Fin r, g j.succ (y j) ∂(Measure.pi fun j => μ j.succ) =
                g 0 x * ∏ j : Fin r, ∫⁻ u : ℝ, g j.succ u ∂(μ j.succ) := fun x => by
              have hpm : Measurable fun y : Fin r → ℝ => ∏ j : Fin r, g j.succ (y j) :=
                Finset.measurable_prod Finset.univ fun j _ => (hg j.succ).comp (measurable_pi_apply j)
              rw [lintegral_const_mul _ hpm, ihr (fun j => μ j.succ) (fun j => g j.succ) (fun j => hg j.succ)]
            simp_rw [Fin.succAbove_zero, hst]
            rw [lintegral_mul_const _ (hg 0), Fin.prod_univ_succ]
        rw [hlint_pi m (fun k => gammaMeasure (n - k.val)) (fun _ x => ENNReal.ofReal (x ^ s))
              (fun _ => ENNReal.measurable_ofReal.comp (measurable_id.pow_const s))]
        have hfac : ∀ k : Fin m,
            ∫⁻ x : ℝ, ENNReal.ofReal (x ^ s) ∂(gammaMeasure (n - k.val)) =
            ENNReal.ofReal (Real.Gamma (((n - k.val : ℕ) : ℝ) + s) / Real.Gamma ((n - k.val : ℕ) : ℝ)) := by
          intro k
          have hk1 : 1 ≤ n - k.val := by omega
          have hks : -((n - k.val : ℕ) : ℝ) < s := by
            have : ((n - m + 1 : ℕ) : ℝ) ≤ ((n - k.val : ℕ) : ℝ) := by exact_mod_cast (by omega : n - m + 1 ≤ n - k.val)
            linarith
          exact gammaMeasure_lintegral_rpow hk1 hks
        simp_rw [hfac]
        rw [← ENNReal.ofReal_prod_of_nonneg fun k _ => by
          have hk1 : (0 : ℝ) < ((n - k.val : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k.val)
          have hks : 0 < ((n - k.val : ℕ) : ℝ) + s := by
            have : ((n - m + 1 : ℕ) : ℝ) ≤ ((n - k.val : ℕ) : ℝ) := by exact_mod_cast (by omega : n - m + 1 ≤ n - k.val)
            linarith
          exact div_nonneg (Real.Gamma_pos_of_pos hks).le (Real.Gamma_pos_of_pos hk1).le]
      have hfin : Integrable (fun A : Fin m → Fin n → ℂ => ((Matrix.of A * (Matrix.of A).conjTranspose).det.re) ^ s)
          (wishartMatrixMeasure m n) := by
        refine ⟨((hdet_m.pow_const s).aestronglyMeasurable), ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnn), hlin]
        exact ENNReal.ofReal_lt_top
      have hreal := ofReal_integral_eq_lintegral_ofReal hfin (Filter.Eventually.of_forall hnn)
      rw [hlin] at hreal
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn)
        (Finset.prod_nonneg fun k _ => by
          have hk1 : (0 : ℝ) < ((n - k.val : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k.val)
          have hks : 0 < ((n - k.val : ℕ) : ℝ) + s := by
            have : ((n - m + 1 : ℕ) : ℝ) ≤ ((n - k.val : ℕ) : ℝ) := by exact_mod_cast (by omega : n - m + 1 ≤ n - k.val)
            linarith
          exact div_nonneg (Real.Gamma_pos_of_pos hks).le (Real.Gamma_pos_of_pos hk1).le)).mp hreal
    refine ⟨hmellin, fun m n r hmn => ?_⟩
    have hm := hmellin m n hmn (r : ℝ) (by
      have hpos : (0 : ℝ) < ((n - m + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos (n - m))
      have hrnn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith)
    have hpow : (fun A : Fin m → Fin n → ℂ => ((Matrix.of A * (Matrix.of A).conjTranspose).det.re) ^ r) =
        fun A => ((Matrix.of A * (Matrix.of A).conjTranspose).det.re) ^ (r : ℝ) := by ext A; exact (Real.rpow_natCast _ r).symm
    rw [hpow, hm]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hk_pos : (0 : ℝ) < ((n - k.val : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k.val)
    clear hm hpow
    induction r with
    | zero => simp [div_self (Real.Gamma_pos_of_pos hk_pos).ne']
    | succ r ihr =>
      rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity : ((n - k.val : ℕ) : ℝ) + (r : ℝ) ≠ 0),
          mul_div_assoc, ihr, Finset.prod_range_succ, mul_comm]
      congr 1; push_cast; ring
  · -- Part 6 (parent mo-380588 verbatim)
    intro n A
    rw [Matrix.det_mul, Matrix.det_conjTranspose]

end OMA_mo_380588_c2_aux

theorem OMA.solution : type_of% @OMA.S_mo_380588_c2.main :=
  OMA_mo_380588_c2_aux.main_proof
