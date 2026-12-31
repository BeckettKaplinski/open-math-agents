import OMAReductions.R_erdos_1181_R1
import Mathlib

-- Credit: @Qwert-ly
-- Preserves upstream credits: @para1lel (reduction R1)
-- Reduction erdos-1181.R1 of Erdős Problem 1181
-- Credit: @para1lel
-- Source: https://www.erdosproblems.com/1181
-- Credit: @mattdorman

namespace ZagierPNT

noncomputable section

open Filter Set MeasureTheory Chebyshev Asymptotics
open scoped Topology FourierTransform Real ComplexConjugate ContDiff

-- Remove the pole before taking the logarithmic derivative.
private def Z : ℂ → ℂ := Function.update (fun s ↦ (s - 1) * riemannZeta s) 1 1

private lemma Z_deriv {s : ℂ} (hs : s ≠ 1) :
    HasDerivAt Z (riemannZeta s + (s - 1) * deriv riemannZeta s) s := by
  have h := ((hasDerivAt_id' s).sub_const (1 : ℂ)).mul
    (differentiableAt_riemannZeta hs).hasDerivAt
  simp only [one_mul] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hs] with w hw
  simp only [Z, Function.update_of_ne hw, Pi.mul_apply]

private lemma Z_diff : Differentiable ℂ Z := by
  intro s
  by_cases hs : s = 1
  · subst s
    refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact (Z_deriv hw).differentiableAt
    · simpa only [Z, continuousAt_update_same] using riemannZeta_residue_one
  exact (Z_deriv hs).differentiableAt

private lemma Z_ne {s : ℂ} (hs : 1 ≤ s.re) : Z s ≠ 0 := by
  by_cases h : s = 1
  · simp [h, Z]
  rw [Z, Function.update_of_ne h]
  exact mul_ne_zero (sub_ne_zero.mpr h) (riemannZeta_ne_zero_of_one_le_re hs)

private def G (z : ℂ) : ℂ := (-deriv Z (z + 1) / Z (z + 1) - 1) / (z + 1)

private lemma G_cont {z : ℂ} (hz : 0 ≤ z.re) : ContinuousAt G z := by
  have hs : 1 ≤ (z + 1).re := by rw [Complex.add_re, Complex.one_re]; linarith
  have hn : z + 1 ≠ 0 := fun h ↦ by simp only [h, Complex.zero_re] at hs; linarith
  have hc : ContinuousAt (fun w : ℂ ↦ w + 1) z := by fun_prop
  exact (((Z_diff.deriv.continuous.continuousAt.comp hc).neg.div
    (Z_diff.continuous.continuousAt.comp hc) (Z_ne hs)).sub continuousAt_const).div hc hn

private lemma G_eq {z : ℂ} (hz : 0 < z.re) :
    G z = (-deriv riemannZeta (z + 1) / riemannZeta (z + 1)) / (z + 1) - 1 / z := by
  have hs : 1 < (z + 1).re := by rw [Complex.add_re, Complex.one_re]; linarith
  have hn : z + 1 ≠ 1 := fun h ↦ by simp [h] at hs
  have h₀ : z ≠ 0 := fun h ↦ by simp [h] at hz
  have h₁ : z + 1 ≠ 0 := fun h ↦ by simp only [h, Complex.zero_re] at hs; linarith
  have hζ := riemannZeta_ne_zero_of_one_le_re hs.le
  rw [G, (Z_deriv hn).deriv, Z, Function.update_of_ne hn, add_sub_cancel_right]
  field_simp
  ring

-- The integral representation of the von Mangoldt series gives the transform
-- without having to separate the prime powers in the complex half-plane.
private lemma psi_sum (x : ℝ) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n = psi x := by
  have he : Finset.Icc 1 ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc, Nat.lt_iff_add_one_le, zero_add]
  rw [he, psi]

private lemma psi_integral {s : ℂ} (hs : 1 < s.re) :
    (∫ t : ℝ in Ioi 0, Complex.exp (-s * t) * (psi (Real.exp t) : ℂ)) =
      (-deriv riemannZeta s / riemannZeta s) / s := by
  have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k)
      =O[atTop] fun n ↦ (n : ℝ) ^ (1 : ℝ) := by
    refine isBigO_iff.mpr ⟨Real.log 4 + 4, Eventually.of_forall fun n ↦ ?_⟩
    have he := psi_sum (n : ℝ)
    rw [Nat.floor_natCast] at he
    rw [he, Real.rpow_one, Real.norm_of_nonneg (psi_nonneg _),
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact psi_le_const_mul_self (Nat.cast_nonneg _)
  have he := LSeries_eq_mul_integral_of_nonneg ArithmeticFunction.vonMangoldt
    zero_le_one hs hO (fun _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
  have hn : s ≠ 0 := fun h ↦ by simp only [h, Complex.zero_re] at hs; linarith
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, he,
    mul_div_cancel_left₀ _ hn]
  simp_rw [← Complex.ofReal_sum, psi_sum]
  have hc := integral_comp_exp_Ioi (fun y : ℝ ↦ (psi y : ℂ) * (y : ℂ) ^ (-(s + 1))) 0
  rw [Real.exp_zero] at hc
  rw [← hc]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  dsimp only
  rw [Complex.real_smul, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'),
    ← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp, Complex.ofReal_exp,
    mul_left_comm, ← Complex.exp_add,
    show (t : ℂ) + t * -(s + 1) = -s * t by ring, mul_comm]

private def A (t : ℝ) : ℝ := psi (Real.exp t) / Real.exp t
private def B : ℝ := Real.log 4 + 5
private def f : ℝ → ℝ := (Ioi 0).indicator (fun t ↦ A t - 1)

private lemma B_pos : 0 < B := by
  unfold B
  positivity

private lemma A_bounds (t : ℝ) : 0 ≤ A t ∧ A t ≤ Real.log 4 + 4 :=
  ⟨div_nonneg (psi_nonneg _) (Real.exp_pos _).le,
    (div_le_iff₀ (Real.exp_pos _)).mpr (psi_le_const_mul_self (Real.exp_pos _).le)⟩

private lemma A_meas : Measurable A :=
  (psi_mono.measurable.comp Real.measurable_exp).div Real.measurable_exp

private lemma f_meas : Measurable f :=
  (A_meas.sub measurable_const).indicator measurableSet_Ioi

private lemma f_bound (t : ℝ) : |f t| ≤ B := by
  by_cases ht : t ∈ Ioi (0 : ℝ)
  · rw [f, indicator_of_mem ht]
    obtain ⟨h₁, h₂⟩ := A_bounds t
    unfold B
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [f, indicator_of_notMem ht, abs_zero]
  exact B_pos.le

private def damp (z : ℂ) (t : ℝ) : ℂ := Complex.exp (-z * t) * (f t : ℂ)

private lemma damp_meas (z : ℂ) : Measurable (damp z) := by
  unfold damp
  have := f_meas
  fun_prop

private lemma damp_le {σ : ℝ} (hσ : 0 ≤ σ) (t : ℝ) : ‖damp σ t‖ ≤ B := by
  by_cases ht : t ∈ Ioi (0 : ℝ)
  · change 0 < t at ht
    rw [damp, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr ?_)).trans (f_bound t)
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσ) ht.le
  rw [damp, f, indicator_of_notMem ht, Complex.ofReal_zero, mul_zero, norm_zero]
  exact B_pos.le

private lemma damp_integrable {z : ℂ} (hz : 0 < z.re) : Integrable (damp z) := by
  have hi := integrableOn_exp_mul_complex_Ioi (a := -z) (by simpa using hz) 0
  have hd : IntegrableOn (damp z) (Ioi 0) := by
    unfold damp
    refine Integrable.mul_bdd (c := B) hi ?_ ?_
    · exact (Complex.continuous_ofReal.measurable.comp f_meas).aestronglyMeasurable
    · exact Eventually.of_forall fun t ↦ by
        simpa only [Complex.norm_real, Real.norm_eq_abs] using f_bound t
  have he : (Ioi 0).indicator (damp z) = damp z := by
    ext1 t
    by_cases ht : 0 < t <;> simp [damp, f, Set.indicator, ht]
  simpa only [he] using hd.integrable_indicator measurableSet_Ioi

private lemma laplace {z : ℂ} (hz : 0 < z.re) : (∫ t, damp z t) = G z := by
  have hs : 1 < (z + 1).re := by rw [Complex.add_re, Complex.one_re]; linarith
  have hn : (-z).re < 0 := by simpa using hz
  have hi := integrableOn_exp_mul_complex_Ioi hn 0
  have hA : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * t) * (A t : ℂ)) (Ioi 0) := by
    apply Integrable.mul_bdd (c := Real.log 4 + 4) hi
    · exact (Complex.continuous_ofReal.measurable.comp A_meas).aestronglyMeasurable
    · exact Eventually.of_forall fun t ↦ by
        rw [Complex.norm_of_nonneg (A_bounds t).1]
        exact (A_bounds t).2
  have he : damp z = (Ioi 0).indicator (fun t : ℝ ↦
      Complex.exp (-z * t) * (A t : ℂ) - Complex.exp (-z * t)) := by
    ext1 t
    by_cases ht : 0 < t <;> simp [damp, f, Set.indicator, ht, mul_sub]
  rw [he, integral_indicator measurableSet_Ioi, integral_sub hA hi,
    integral_exp_mul_complex_Ioi hn, G_eq hz, ← psi_integral hs]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  dsimp only [A]
  rw [Complex.ofReal_div, Complex.ofReal_exp, div_eq_mul_inv, ← Complex.exp_neg,
    mul_left_comm, ← Complex.exp_add,
    show -z * (t : ℂ) + -(t : ℂ) = -(z + 1) * t by ring, mul_comm]

-- A compactly supported frequency test whose Fourier transform is
-- nonnegative. Squaring the transform of an even real bump ensures this.
open scoped Convolution

private lemma kernel_exists :
    ∃ (φ : ℝ → ℂ) (K : ℝ → ℝ), Continuous φ ∧ HasCompactSupport φ ∧
      Continuous K ∧ Integrable K ∧ (∀ u, 0 ≤ K u) ∧
      0 < (∫ u, K u) ∧ ∀ u, 𝓕 φ u = (K u : ℂ) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let q : ℝ → ℂ := fun t ↦ b t
  have hq : HasCompactSupport q := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have dq : ContDiff ℝ ∞ q := Complex.ofRealCLM.contDiff.comp b.contDiff
  have iq : Integrable q := dq.continuous.integrable_of_hasCompactSupport hq
  let φ := q ⋆[ContinuousLinearMap.mul ℝ ℂ] q
  have hφ : HasCompactSupport φ := hq.convolution (ContinuousLinearMap.mul ℝ ℂ) hq
  have dφ : ContDiff ℝ ∞ φ :=
    hq.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ) iq.locallyIntegrable dq
  have iφ : Integrable (𝓕 φ) := (𝓕 (hφ.toSchwartzMap dφ)).integrable
  have cq : Continuous (𝓕 q) := (𝓕 (hq.toSchwartzMap dq)).continuous
  let K : ℝ → ℝ := fun u ↦ ‖𝓕 q u‖ ^ 2
  have hK (u : ℝ) : 𝓕 φ u = (K u : ℂ) := by
    have hr : conj (𝓕 q u) = 𝓕 q u := by
      rw [Real.fourier_real_eq_integral_exp_smul, ← integral_conj]
      conv_rhs => rw [← integral_neg_eq_self]
      apply integral_congr_ae
      filter_upwards with v
      simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal,
        Complex.conj_I, q, b.neg]
      push_cast
      congr 2
      ring
    have hconv : φ = q ⋆[ContinuousLinearMap.mul ℂ ℂ] q := by
      ext u
      simp only [φ, MeasureTheory.convolution, ContinuousLinearMap.mul_apply']
    have hp : 𝓕 φ u = 𝓕 q u * 𝓕 q u := by
      rw [hconv]
      exact Real.fourier_mul_convolution_eq iq iq u
    rw [hp]
    unfold K
    simpa only [hr, Complex.ofReal_pow] using Complex.mul_conj' (𝓕 q u)
  have cK : Continuous K := cq.norm.pow 2
  have iK : Integrable K := by
    have hh : (fun u ↦ ‖𝓕 φ u‖) = K := by
      ext1 u
      rw [hK, Complex.norm_of_nonneg (sq_nonneg _ : 0 ≤ K u)]
    rw [← hh]
    exact iφ.norm
  have kp (u : ℝ) : 0 ≤ K u := sq_nonneg _
  have hz : 𝓕 q 0 ≠ 0 := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    simpa [q, integral_complex_ofReal] using
      (show (↑(∫ t, b t) : ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr
        (b.integral_pos (μ := volume)).ne')
  exact ⟨φ, K, dφ.continuous, hφ, cK, iK, kp,
    integral_pos_of_integrable_nonneg_nonzero cK iK kp
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz) : K 0 ≠ 0), hK⟩

private def phase (x y : ℝ) : ℂ := Complex.exp (↑(-2 * π * x * y) * Complex.I)

private lemma fourier_eq (h : ℝ → ℂ) (y : ℝ) :
    𝓕 h y = ∫ x, phase x y * h x := by
  simp only [Real.fourier_real_eq_integral_exp_smul, phase, smul_eq_mul]

private def freq (R σ w : ℝ) : ℂ := σ + ↑(2 * π * R * w) * Complex.I

private lemma freq_re (R σ w : ℝ) : (freq R σ w).re = σ := by
  simp [freq]

private lemma affine_integral (h : ℝ → ℂ) {R : ℝ} (hR : 0 < R) (T : ℝ) :
    (∫ u, h (T + R⁻¹ * u)) = (R : ℂ) * ∫ t, h t := by
  rw [Measure.integral_comp_inv_mul_left (fun v ↦ h (T + v)) R,
    integral_add_left_eq_self, abs_of_pos hR, Complex.real_smul]

private lemma shifted_transform {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R) (T w : ℝ) :
    𝓕 (fun u ↦ damp σ (T + R⁻¹ * u)) w =
      phase w (-(T * R)) * (R * G (freq R σ w)) := by
  have hz : 0 < (freq R σ w).re := by rwa [freq_re]
  rw [fourier_eq, ← laplace hz, ← affine_integral _ hR T, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  simp only [damp, phase, freq, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  have hr : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  field_simp
  ring

private def spec (φ : ℝ → ℂ) (R σ : ℝ) (w : ℝ) : ℂ :=
  φ w * (R * G (freq R σ w))

private lemma swap {φ : ℝ → ℂ} (hφ : Integrable φ) {σ R : ℝ} (hσ : 0 < σ)
    (hR : 0 < R) (T : ℝ) :
    (∫ u, 𝓕 φ u * damp σ (T + R⁻¹ * u)) = 𝓕 (spec φ R σ) (-(T * R)) := by
  let h := fun u ↦ damp σ (T + R⁻¹ * u)
  have hi : Integrable h :=
    ((damp_integrable (z := σ) hσ).comp_add_left T).comp_mul_left' (inv_ne_zero hR.ne')
  have he : (∫ u, 𝓕 φ u * h u) = ∫ w, φ w * 𝓕 h w := by
    simpa only [flip_innerₗ, smul_eq_mul] using!
      VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
        Real.continuous_fourierChar continuous_inner hφ hi
  change (∫ u, 𝓕 φ u * h u) = _
  rw [he, fourier_eq]
  apply integral_congr_ae
  filter_upwards with w
  dsimp only [h, spec]
  rw [shifted_transform hσ hR, mul_left_comm]

-- Compact support lets us take the boundary value before invoking
-- Riemann–Lebesgue. No uniform bound for the zeta function at infinity is needed.
private lemma spec_cont {φ : ℝ → ℂ} (hc : Continuous φ) (hs : HasCompactSupport φ)
    (R T : ℝ) :
    ContinuousWithinAt (fun σ ↦ 𝓕 (spec φ R σ) (-(T * R))) (Ici 0) 0 := by
  simp_rw [fourier_eq]
  refine ContinuousOn.continuousWithinAt ?_ (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl)
  apply continuousOn_integral_of_compact_support (f := fun σ w ↦
    phase w (-(T * R)) * spec φ R σ w) hs.isCompact
  · rintro ⟨σ, w⟩ hp
    have hσ : 0 ≤ σ := hp.1
    have hg := G_cont (z := freq R σ w) (by rwa [freq_re])
    have hf : ContinuousAt (fun p : ℝ × ℝ ↦ freq R p.1 p.2) (σ, w) := by
      unfold freq
      fun_prop
    have hG : ContinuousAt (fun p : ℝ × ℝ ↦ G (freq R p.1 p.2)) (σ, w) :=
      ContinuousAt.comp (g := G) (f := fun p : ℝ × ℝ ↦ freq R p.1 p.2) hg hf
    apply ContinuousAt.continuousWithinAt
    exact (show ContinuousAt (fun p : ℝ × ℝ ↦ phase p.2 (-(T * R))) (σ, w) by
      unfold phase
      fun_prop).mul ((hc.continuousAt.comp continuousAt_snd).mul
        (continuousAt_const.mul hG))
  · intro σ w _ hw
    simp [spec, image_eq_zero_of_notMem_tsupport hw]

private lemma smooth_identity {φ : ℝ → ℂ} (hc : Continuous φ) (hs : HasCompactSupport φ)
    (hi : Integrable (𝓕 φ)) {R : ℝ} (hR : 0 < R) (T : ℝ) :
    (∫ u, 𝓕 φ u * (f (T + R⁻¹ * u) : ℂ)) = 𝓕 (spec φ R 0) (-(T * R)) := by
  let H := fun σ : ℝ ↦ fun u : ℝ ↦ 𝓕 φ u * damp σ (T + R⁻¹ * u)
  have hl : Tendsto (fun σ ↦ ∫ u, H σ u) (𝓝[>] 0)
      (𝓝 (∫ u, 𝓕 φ u * (f (T + R⁻¹ * u) : ℂ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun u ↦ ‖𝓕 φ u‖ * B)
    · filter_upwards with σ
      exact hi.aestronglyMeasurable.mul ((damp_meas σ).comp
        (show Measurable (fun u : ℝ ↦ T + R⁻¹ * u) by fun_prop)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      exact Eventually.of_forall fun u ↦ by
        dsimp only [H]
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (damp_le (le_of_lt hσ) _) (norm_nonneg _)
    · exact hi.norm.mul_const B
    · filter_upwards with u
      have hh : Continuous (fun σ : ℝ ↦ H σ u) := by
        unfold H damp
        fun_prop
      simpa [H, damp] using (hh.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hr : Tendsto (fun σ ↦ ∫ u, H σ u) (𝓝[>] 0)
      (𝓝 (𝓕 (spec φ R 0) (-(T * R)))) := by
    apply ((spec_cont hc hs R T).mono Ioi_subset_Ici_self).tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact (swap (hc.integrable_of_hasCompactSupport hs) hσ hR T).symm
  exact tendsto_nhds_unique hl hr

private lemma smooth_limit {φ : ℝ → ℂ} {K : ℝ → ℝ}
    (hc : Continuous φ) (hs : HasCompactSupport φ) (hi : Integrable K)
    (he : ∀ u, 𝓕 φ u = (K u : ℂ)) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun T : ℝ ↦ ∫ u, K u * f (T + R⁻¹ * u)) atTop (𝓝 0) := by
  have hi' : Integrable (𝓕 φ) := by
    rw [show 𝓕 φ = fun u ↦ (K u : ℂ) from funext he]
    exact hi.ofReal
  have ht : Tendsto (fun T : ℝ ↦ -(T * R)) atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hR)).mono_right
      atBot_le_cocompact
  apply tendsto_ofReal_iff.mp
  rw [Complex.ofReal_zero]
  apply ((Real.zero_at_infty_fourier (spec φ R 0)).comp ht).congr'
  filter_upwards with T
  change 𝓕 (spec φ R 0) (-(T * R)) = _
  rw [← smooth_identity hc hs hi' hR T, ← integral_complex_ofReal]
  simp only [he, Complex.ofReal_mul]

-- An interval on which f stays below a fixed negative number forces
-- a negative smoothed average, once the kernel is concentrated enough.
private def cap (b ε R u : ℝ) : ℝ := if |R⁻¹ * u| < b then -ε else B

private lemma cap_meas (b ε R : ℝ) : Measurable (cap b ε R) := by
  unfold cap
  exact Measurable.ite (measurableSet_lt
    (show Measurable (fun u : ℝ ↦ |R⁻¹ * u|) by fun_prop) measurable_const)
    measurable_const measurable_const

private lemma cap_bound {ε : ℝ} (hε : 0 < ε) (b R u : ℝ) :
    ‖cap b ε R u‖ ≤ ε + B := by
  have hb := B_pos
  unfold cap
  split <;> simp only [Real.norm_eq_abs, abs_neg, abs_of_pos hε, abs_of_pos hb] <;> linarith

private lemma cap_negative {K : ℝ → ℝ} (hi : Integrable K) (hk : 0 < ∫ u, K u)
    {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ (∫ u, K u * cap b ε R u) < 0 := by
  have hl : Tendsto (fun R ↦ ∫ u, K u * cap b ε R u) atTop
      (𝓝 (∫ u, K u * -ε)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun u ↦ ‖K u‖ * (ε + B))
    · exact Eventually.of_forall fun R ↦
        hi.aestronglyMeasurable.mul (cap_meas b ε R).aestronglyMeasurable
    · exact Eventually.of_forall fun R ↦ Eventually.of_forall fun u ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (cap_bound hε b R u) (norm_nonneg _)
    · exact hi.norm.mul_const _
    · filter_upwards with u
      have hu : Tendsto (fun R : ℝ ↦ |R⁻¹ * u|) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.mul_const u).abs
      apply tendsto_const_nhds.congr'
      filter_upwards [hu.eventually (gt_mem_nhds hb)] with R h
      rw [cap, if_pos h]
  rw [integral_mul_const] at hl
  exact ((eventually_gt_atTop (0 : ℝ)).and
    (hl.eventually (gt_mem_nhds (mul_neg_of_pos_of_neg hk (neg_neg_of_pos hε))))).exists

private lemma no_shortfall {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ¬ ∀ v : ℝ, |v| < b → f (T + v) ≤ -ε := by
  obtain ⟨φ, K, hc, hs, _, hi, hp, hk, he⟩ := kernel_exists
  obtain ⟨R, hR, hneg⟩ := cap_negative hi hk hb hε
  have hl := smooth_limit hc hs hi he hR
  filter_upwards [hl.eventually (lt_mem_nhds hneg)] with T ht
  intro h
  apply (not_le_of_gt ht)
  apply integral_mono
  · apply hi.mul_bdd (c := B)
    · exact (f_meas.comp (show Measurable (fun u : ℝ ↦ T + R⁻¹ * u) by
        fun_prop)).aestronglyMeasurable
    · exact Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs]
        exact f_bound _
  · exact hi.mul_bdd (cap_meas b ε R).aestronglyMeasurable
      (Eventually.of_forall (cap_bound hε b R))
  · intro u
    apply mul_le_mul_of_nonneg_left _ (hp u)
    unfold cap
    split
    · exact h _ (by assumption)
    · exact (le_abs_self _).trans (f_bound _)

private lemma psi_lower {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, (1 - δ) * x ≤ psi x := by
  by_cases hd : δ < 1
  · have hc : Continuous (fun b : ℝ ↦ (1 - δ / 2) * Real.exp (-(2 * b))) := by fun_prop
    have hzero : 1 - δ < (1 - δ / 2) * Real.exp (-(2 * (0 : ℝ))) := by
      rw [mul_zero, neg_zero, Real.exp_zero, mul_one]
      linarith
    have he : ∀ᶠ b : ℝ in 𝓝[>] 0, 1 - δ < (1 - δ / 2) * Real.exp (-(2 * b)) :=
      ((hc.tendsto 0).eventually (lt_mem_nhds hzero)).filter_mono nhdsWithin_le_nhds
    obtain ⟨b, hb, hgap⟩ := (eventually_mem_nhdsWithin.and he).exists
    change 0 < b at hb
    have ht : Tendsto (fun x ↦ Real.log x - b) atTop atTop := by
      simpa only [sub_eq_add_neg] using
        tendsto_atTop_add_const_right atTop (-b) Real.tendsto_log_atTop
    filter_upwards [ht.eventually (no_shortfall hb (half_pos hδ)),
      ht.eventually (eventually_gt_atTop b), eventually_gt_atTop 0] with x hx hxb hx₀
    by_contra! hbad
    apply hx
    intro v hv
    obtain ⟨hv₁, hv₂⟩ := abs_lt.mp hv
    let t := Real.log x - b + v
    have ht₀ : 0 < t := by dsimp [t]; linarith
    have hx₁ : Real.exp t ≤ x := by
      apply (Real.le_log_iff_exp_le hx₀).mp
      dsimp [t]
      linarith
    have hx₂ : x * Real.exp (-(2 * b)) ≤ Real.exp t := by
      rw [← Real.exp_log hx₀, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by dsimp [t]; linarith)
    have hA : A t ≤ 1 - δ / 2 := by
      apply (div_le_iff₀ (Real.exp_pos t)).mpr
      calc
        psi (Real.exp t) ≤ psi x := psi_mono hx₁
        _ ≤ (1 - δ) * x := hbad.le
        _ ≤ ((1 - δ / 2) * Real.exp (-(2 * b))) * x :=
          mul_le_mul_of_nonneg_right hgap.le hx₀.le
        _ = (1 - δ / 2) * (x * Real.exp (-(2 * b))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hx₂ (by linarith)
    change f t ≤ _
    rw [f, indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht₀)]
    linarith
  filter_upwards [eventually_ge_atTop 0] with x hx
  exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hx).trans (psi_nonneg _)

private lemma theta_lower {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, (1 - δ) * x ≤ theta x := by
  obtain ⟨C, hC⟩ := psi_sub_theta_le_mul_sqrt
  have ht := Real.tendsto_sqrt_atTop.const_mul_atTop (half_pos hδ)
  filter_upwards [psi_lower (half_pos hδ), ht.eventually (eventually_ge_atTop C),
    eventually_ge_atTop 0] with x hx hc hx₀
  have herr : C * Real.sqrt x ≤ δ / 2 * x := by
    calc
      _ ≤ δ / 2 * Real.sqrt x * Real.sqrt x :=
        mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)
      _ = _ := by rw [mul_assoc, Real.mul_self_sqrt hx₀]
  linarith [hC x]

private lemma theta_cutoff {x : ℝ} (hx : 1 ≤ x) :
    theta (x - 1) ≤ ∑ p ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, Real.log (p : ℝ) := by
  unfold Chebyshev.theta
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hp, hprime⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr ?_), hprime⟩
    have h := (Nat.le_floor_iff (sub_nonneg.mpr hx)).mp (Finset.mem_Ioc.mp hp).2
    linarith
  · intro p _ _
    exact Real.log_natCast_nonneg _

private lemma lower : OMA.R_erdos_1181_R1.H1 := by
  intro δ hδ
  have ht : Tendsto (fun x : ℝ ↦ x - 1) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using
      tendsto_atTop_add_const_right atTop (-1 : ℝ) (tendsto_id (x := atTop))
  have hu : Tendsto (fun x : ℝ ↦ δ / 2 * x) atTop atTop :=
    tendsto_id.const_mul_atTop (half_pos hδ)
  filter_upwards [ht.eventually (theta_lower (half_pos hδ)),
    hu.eventually (eventually_ge_atTop 1), eventually_ge_atTop 1] with x hx hlarge hx₁
  exact le_trans (by linarith : (1 - δ) * x ≤ (1 - δ / 2) * (x - 1))
    (hx.trans (theta_cutoff hx₁))

end

end ZagierPNT

theorem OMA.solution : OMA.R_erdos_1181_R1.H1 := by
  exact ZagierPNT.lower
