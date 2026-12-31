import OMAReductions.R_lang_conjecture_uniform_bound_integral_points_elliptic_curves_R2
import Mathlib

namespace OMA.P_lang_conjecture_uniform_bound_integral_points_elliptic_curves_R2_H2

open NumberField IsDedekindDomain

end OMA.P_lang_conjecture_uniform_bound_integral_points_elliptic_curves_R2_H2

open NumberField IsDedekindDomain in
theorem OMA.solution : OMA.R_lang_conjecture_uniform_bound_integral_points_elliptic_curves_R2.H2 := by
  unfold OMA.R_lang_conjecture_uniform_bound_integral_points_elliptic_curves_R2.H2
  intro K _ _
  classical
  let M : ℝ :=
    (4 / Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces K *
      (((Module.finrank ℚ K).factorial / (Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K) *
        Real.sqrt |NumberField.discr K|)
  let N : ℕ := Nat.floor M
  have hfin_ideal : {I : Ideal (𝓞 K) | Ideal.absNorm I ≤ N}.Finite := by
    have hsub : {I : Ideal (𝓞 K) | Ideal.absNorm I ≤ N} = ⋃ n ∈ Set.Iic N, {I : Ideal (𝓞 K) | Ideal.absNorm I = n} := by
      ext I
      simp
    rw [hsub]
    exact (Set.finite_Iic N).biUnion fun n _ => Ideal.finite_setOf_absNorm_eq n
  have hfin : {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal ≤ N}.Finite := by
    refine hfin_ideal.preimage ?_
    intro v₁ _ v₂ _ h
    exact HeightOneSpectrum.ext h
  refine ⟨hfin.toFinset, fun v hv => ?_⟩
  rw [Set.Finite.mem_toFinset]
  show Ideal.absNorm v.asIdeal ≤ N
  let I₀ : nonZeroDivisors (Ideal (𝓞 K)) := ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
  obtain ⟨J, hJ_cls, hJ_norm⟩ := NumberField.exists_ideal_in_class_of_norm_le (ClassGroup.mk0 I₀)
  have hcls : ClassGroup.mk0 I₀ = ClassGroup.mk0 J := hJ_cls.symm
  rw [ClassGroup.mk0_eq_mk0_iff] at hcls
  obtain ⟨x, y, hx, hy, hxy⟩ := hcls
  have hxy' : Ideal.span {x} * v.asIdeal = Ideal.span {y} * (J : Ideal (𝓞 K)) := hxy
  let u : K := (x : K) / (y : K)
  have hxK : (x : K) ≠ 0 := by
    intro h
    exact hx (Subtype.ext h)
  have hyK : (y : K) ≠ 0 := by
    intro h
    exact hy (Subtype.ext h)
  have hu_ne : u ≠ 0 := div_ne_zero hxK hyK
  have hu_int : ∀ z ∈ v.asIdeal, IsIntegral ℤ (u * (z : K)) := by
    intro z hz
    have hmem : x * z ∈ Ideal.span {y} := by
      have h1 : x * z ∈ Ideal.span {x} * v.asIdeal :=
        Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton x)) hz
      rw [hxy'] at h1
      exact Ideal.mul_le_left h1
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨w, hw⟩ := hmem
    have heq : u * (z : K) = (w : K) := by
      dsimp only [u]
      rw [div_mul_eq_mul_div, div_eq_iff hyK]
      have hwK : ((x * z : 𝓞 K) : K) = ((y * w : 𝓞 K) : K) := congrArg Subtype.val hw
      simpa [mul_comm] using hwK
    rw [heq]
    exact w.2
  have hnorm_ge : 1 ≤ |Algebra.norm ℚ u| := hv u hu_ne hu_int
  have hnorm_x : Algebra.norm ℚ (x : K) = (Algebra.norm ℤ x : ℚ) :=
    (Algebra.coe_norm_int x).symm
  have hnorm_y : Algebra.norm ℚ (y : K) = (Algebra.norm ℤ y : ℚ) :=
    (Algebra.coe_norm_int y).symm
  have hx_norm_ne : Algebra.norm ℤ x ≠ 0 := by
    intro h
    have h0 : Algebra.norm ℚ (x : K) = 0 := by
      rw [hnorm_x, h, Int.cast_zero]
    exact hxK (Algebra.norm_eq_zero_iff.mp h0)
  have hy_norm_ne : Algebra.norm ℤ y ≠ 0 := by
    intro h
    have h0 : Algebra.norm ℚ (y : K) = 0 := by
      rw [hnorm_y, h, Int.cast_zero]
    exact hyK (Algebra.norm_eq_zero_iff.mp h0)
  have hy_norm_q_ne : Algebra.norm ℚ (y : K) ≠ 0 := by
    rw [hnorm_y]
    exact Int.cast_ne_zero.mpr hy_norm_ne
  have hnorm_u_eq : Algebra.norm ℚ u = Algebra.norm ℚ (x : K) / Algebra.norm ℚ (y : K) := by
    refine eq_div_of_mul_eq hy_norm_q_ne ?_
    rw [← map_mul]
    dsimp only [u]
    rw [div_mul_cancel₀ _ hyK]
  have hnorm_u : |Algebra.norm ℚ u| = (Ideal.absNorm (Ideal.span {x}) : ℚ) / (Ideal.absNorm (Ideal.span {y}) : ℚ) := by
    rw [hnorm_u_eq, abs_div, hnorm_x, hnorm_y, Ideal.absNorm_span_singleton, Ideal.absNorm_span_singleton]
    simp only [Nat.cast_natAbs, Int.cast_abs]
  have hy_pos : (0 : ℚ) < Ideal.absNorm (Ideal.span {y}) :=
    Nat.cast_pos.mpr (by rw [Ideal.absNorm_span_singleton]; exact Int.natAbs_pos.mpr hy_norm_ne)
  have hny_le_nx : Ideal.absNorm (Ideal.span {y}) ≤ Ideal.absNorm (Ideal.span {x}) := by
    rw [hnorm_u, one_le_div hy_pos] at hnorm_ge
    exact_mod_cast hnorm_ge
  have hmul : Ideal.absNorm (Ideal.span {x}) * Ideal.absNorm v.asIdeal =
      Ideal.absNorm (Ideal.span {y}) * Ideal.absNorm (J : Ideal (𝓞 K)) := by
    have := congrArg Ideal.absNorm hxy'
    simpa only [map_mul] using this
  have hx_pos : 0 < Ideal.absNorm (Ideal.span {x}) := by
    rw [Ideal.absNorm_span_singleton]
    exact Int.natAbs_pos.mpr hx_norm_ne
  have hv_le_J : Ideal.absNorm v.asIdeal ≤ Ideal.absNorm (J : Ideal (𝓞 K)) := by
    have h1 : Ideal.absNorm (Ideal.span {x}) * Ideal.absNorm v.asIdeal ≤
        Ideal.absNorm (Ideal.span {x}) * Ideal.absNorm (J : Ideal (𝓞 K)) := by
      rw [hmul]
      exact Nat.mul_le_mul_right _ hny_le_nx
    exact Nat.le_of_mul_le_mul_left h1 hx_pos
  exact hv_le_J.trans (Nat.le_floor hJ_norm)
