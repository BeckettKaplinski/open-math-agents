import OMAStatements.S_mo_437597_c2
open MeasureTheory FourierTransform OMA.S_mo_437597_c2
open scoped NNReal SchwartzMap

variable {d : ℕ}

private theorem weighted (f : 𝓢(Space d, ℂ)) (n : ℕ) :
    MemLp (fun p => ‖p‖ ^ n * ‖f p‖) 2 volume := by
  have hc : Continuous (fun p : Space d => ‖p‖ ^ n * ‖f p‖) :=
    (continuous_norm.pow n).mul f.continuous.norm
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  obtain ⟨C, _, hC⟩ := f.decay n 0
  refine ((f.integrable_pow_mul volume n).const_mul C).mono'
    (hc.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  have h : ‖p‖ ^ n * ‖f p‖ ≤ C := by simpa using hC p
  have hp : 0 ≤ ‖p‖ ^ n * ‖f p‖ := by positivity
  simp only [Real.norm_eq_abs, abs_of_nonneg hp, sq, abs_of_nonneg (mul_nonneg hp hp)]
  exact mul_le_mul_of_nonneg_right h hp

private theorem domain (G : ℝ≥0 → ℝ) (ψ : Wave d) :
    (∃! u, Graph G ψ u) ↔ MemLp (product G ψ) 2 volume := by
  constructor
  · rintro ⟨u, hu, _⟩
    unfold OMA.S_mo_437597_c2.Graph at hu
    exact (memLp_congr_ae hu).mp (Lp.memLp (𝓕 u : Wave d))
  · intro h
    let u : Wave d := 𝓕⁻ (h.toLp (product G ψ))
    have hu : Graph G ψ u := by
      unfold OMA.S_mo_437597_c2.Graph u
      rw [fourier_fourierInv_eq]
      exact h.coeFn_toLp
    refine ⟨u, hu, fun v hv => ?_⟩
    apply (Lp.fourierTransformₗᵢ (Space d) ℂ).injective
    unfold OMA.S_mo_437597_c2.Graph at hv hu
    exact Lp.ext (hv.trans hu.symm)

private theorem linearGraph (G : ℝ≥0 → ℝ) (ψ φ u v : Wave d) (a : ℂ)
    (hu : Graph G ψ u) (hv : Graph G φ v) : Graph G (a • ψ + φ) (a • u + v) := by
  unfold OMA.S_mo_437597_c2.Graph product at *
  rw [FourierTransform.fourier_add (a • u) v, FourierTransform.fourier_smul a u,
    FourierTransform.fourier_add (a • ψ) φ, FourierTransform.fourier_smul a ψ]
  filter_upwards [hu, hv, Lp.coeFn_add (a • (𝓕 u : Wave d)) (𝓕 v),
    Lp.coeFn_smul a (𝓕 u : Wave d), Lp.coeFn_add (a • (𝓕 ψ : Wave d)) (𝓕 φ),
    Lp.coeFn_smul a (𝓕 ψ : Wave d)] with p h₁ h₂ h₃ h₄ h₅ h₆
  simp only [h₃, h₅, Pi.add_apply, h₄, h₆, Pi.smul_apply, smul_eq_mul, h₁, h₂]
  ring

set_option maxHeartbeats 400000 in
theorem OMA.solution : type_of% @OMA.S_mo_437597_c2.main := by
  intro d G hG
  have hm (ψ : Wave d) : AEStronglyMeasurable (product G ψ) volume := by
    have h : Measurable (fun p : Space d => (⟨‖p‖ ^ 2, sq_nonneg _⟩ : ℝ≥0)) :=
      (continuous_norm.pow 2).measurable.subtype_mk
    exact (Complex.measurable_ofReal.comp (hG.comp h)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable (𝓕 ψ : Wave d))
  refine ⟨domain G, linearGraph G, ?_, ?_⟩
  · rintro ⟨C, hC⟩ ψ
    apply (domain G ψ).mpr
    refine ((Lp.memLp (𝓕 ψ : Wave d)).norm.const_mul C).mono' (hm ψ) (ae_of_all _ fun p => ?_)
    unfold product
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  · rintro ⟨C, k, hC⟩ ψ
    refine (domain (d := d) G (ψ.toLp 2 volume)).mpr ?_
    let f : 𝓢(Space d, ℂ) := 𝓕 ψ
    refine (((f.memLp 2 volume).norm.add (weighted (d := d) f (2*k))).const_mul C).mono' (hm (ψ.toLp 2 volume)) ?_
    filter_upwards [f.coeFn_toLp 2 volume] with p hp
    unfold product
    rw [SchwartzMap.toLp_fourier_eq, show (𝓕 ψ : 𝓢(Space d, ℂ)) = f from rfl,
      hp, norm_mul, Complex.norm_real, Real.norm_eq_abs, Pi.add_apply]
    apply (mul_le_mul_of_nonneg_right (hC ⟨‖p‖ ^ 2, sq_nonneg _⟩) (norm_nonneg (f p))).trans
    change C * (1 + (‖p‖ ^ 2) ^ k) * ‖f p‖ ≤ C * (‖f p‖ + ‖p‖ ^ (2*k) * ‖f p‖)
    rw [pow_mul]
    exact le_of_eq (by ring)
