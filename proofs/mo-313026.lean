import OMAStatements.S_mo_313026
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_313026.main := by
  intro Ω V G B T _ μ _ _ _ _ _ _ _ _ val grad D N S _ g gh f h u uh
    hu hSuh huhD hu_sol huh_sol mesh C K hmesh hC hK hreg w hwS hwD lift hlift
  have horth : ∀ v ∈ S, D v = 0 → inner ℝ (grad (u - uh)) (grad v) = 0 := by
    intro v hvS hvD
    have h1 := hu_sol v hvD
    have h2 := huh_sol v hvS hvD
    rw [map_sub, inner_sub_left, h1, h2, sub_self]
  have hwuh_mem : w - uh ∈ S := S.sub_mem hwS hSuh
  have hwuh_D : D (w - uh) = 0 := by
    rw [map_sub, hwD, huhD, sub_self]
  have horth_w : inner ℝ (grad (u - uh)) (grad (w - uh)) = 0 :=
    horth (w - uh) hwuh_mem hwuh_D
  have hfirst : ‖grad (u - uh)‖ ≤ ‖grad (u - w)‖ := by
    have hgrad_eq : grad (u - w) = grad (u - uh) - grad (w - uh) := by
      simp only [map_sub]
      abel
    have hsq : ‖grad (u - uh)‖ ^ 2 ≤ ‖grad (u - w)‖ ^ 2 := by
      rw [hgrad_eq, norm_sub_sq_real, horth_w]
      nlinarith [sq_nonneg ‖grad (w - uh)‖]
    have habs : |‖grad (u - uh)‖| ≤ |‖grad (u - w)‖| := (sq_le_sq).mp hsq
    simpa [abs_of_nonneg (norm_nonneg (grad (u - uh))),
      abs_of_nonneg (norm_nonneg (grad (u - w)))] using habs
  obtain ⟨z, hzD, hzadj, hzK, zh, hzhS, hzhD, hzhApprox⟩ :=
    hreg (val (u - uh))
  have hvD : D (u - uh - lift) = 0 := by
    simp only [map_sub, hu, huhD, hlift]
    abel
  have hadj := hzadj (u - uh - lift) hvD
  have hRHS : inner ℝ (val (u - uh - lift)) (val (u - uh)) =
      ‖val (u - uh)‖ ^ 2 - inner ℝ (val lift) (val (u - uh)) := by
    rw [map_sub, inner_sub_left, real_inner_self_eq_norm_sq]
  have hEq : ‖val (u - uh)‖ ^ 2 - inner ℝ (val lift) (val (u - uh)) =
      inner ℝ (grad (u - uh - lift)) (grad z) :=
    hRHS.symm.trans hadj.symm
  have horth_zh : inner ℝ (grad (u - uh)) (grad zh) = 0 :=
    horth zh hzhS hzhD
  have hgradz : grad z = grad (z - zh) + grad zh := by
    simpa using (map_add grad (z - zh) zh)
  have hinner_e_z : inner ℝ (grad (u - uh)) (grad z) =
      inner ℝ (grad (u - uh)) (grad (z - zh)) := by
    calc
      inner ℝ (grad (u - uh)) (grad z)
          = inner ℝ (grad (u - uh)) (grad (z - zh) + grad zh) := by
              rw [hgradz]
      _ = inner ℝ (grad (u - uh)) (grad (z - zh)) +
            inner ℝ (grad (u - uh)) (grad zh) := by
              rw [inner_add_right]
      _ = inner ℝ (grad (u - uh)) (grad (z - zh)) := by
              rw [horth_zh, add_zero]
  have hinner_decomp : inner ℝ (grad (u - uh - lift)) (grad z) =
      inner ℝ (grad (u - uh)) (grad (z - zh)) -
        inner ℝ (grad lift) (grad z) := by
    rw [map_sub, inner_sub_left, hinner_e_z]
  have hA_bound : inner ℝ (grad (u - uh)) (grad (z - zh)) ≤
      ‖grad (u - uh)‖ * ‖grad (z - zh)‖ := by
    have hA_abs : |inner ℝ (grad (u - uh)) (grad (z - zh))| ≤
        ‖grad (u - uh)‖ * ‖grad (z - zh)‖ :=
      abs_real_inner_le_norm _ _
    exact le_trans (le_abs_self _) hA_abs
  have hB_neg : -inner ℝ (grad lift) (grad z) ≤
      ‖grad lift‖ * ‖grad z‖ := by
    have hB_abs : |inner ℝ (grad lift) (grad z)| ≤
        ‖grad lift‖ * ‖grad z‖ :=
      abs_real_inner_le_norm _ _
    have hlow := (abs_le.mp hB_abs).1
    linarith
  have hinner_le_sum : inner ℝ (grad (u - uh - lift)) (grad z) ≤
      ‖grad (u - uh)‖ * ‖grad (z - zh)‖ + ‖grad lift‖ * ‖grad z‖ := by
    rw [hinner_decomp]
    linarith [hA_bound, hB_neg]
  have hP1_le : ‖grad (u - uh)‖ * ‖grad (z - zh)‖ ≤
      ‖grad (u - uh)‖ * (C * mesh * ‖val (u - uh)‖) :=
    mul_le_mul_of_nonneg_left hzhApprox (norm_nonneg (grad (u - uh)))
  have hP2_le : ‖grad lift‖ * ‖grad z‖ ≤
      ‖grad lift‖ * (K * ‖val (u - uh)‖) :=
    mul_le_mul_of_nonneg_left hzK (norm_nonneg (grad lift))
  have hinner_raw : inner ℝ (grad (u - uh - lift)) (grad z) ≤
      ‖grad (u - uh)‖ * (C * mesh * ‖val (u - uh)‖) +
        ‖grad lift‖ * (K * ‖val (u - uh)‖) := by
    linarith [hinner_le_sum, hP1_le, hP2_le]
  have hinner_factored : inner ℝ (grad (u - uh - lift)) (grad z) ≤
      (C * mesh * ‖grad (u - uh)‖ + K * ‖grad lift‖) *
        ‖val (u - uh)‖ := by
    calc
      inner ℝ (grad (u - uh - lift)) (grad z)
          ≤ ‖grad (u - uh)‖ * (C * mesh * ‖val (u - uh)‖) +
              ‖grad lift‖ * (K * ‖val (u - uh)‖) := hinner_raw
      _ = (C * mesh * ‖grad (u - uh)‖ + K * ‖grad lift‖) *
              ‖val (u - uh)‖ := by ring
  have hlift_inner_le : inner ℝ (val lift) (val (u - uh)) ≤
      ‖val lift‖ * ‖val (u - uh)‖ := by
    have hlift_abs : |inner ℝ (val lift) (val (u - uh))| ≤
        ‖val lift‖ * ‖val (u - uh)‖ :=
      abs_real_inner_le_norm _ _
    exact le_trans (le_abs_self _) hlift_abs
  have hnorm_sq_le : ‖val (u - uh)‖ ^ 2 ≤
      (C * mesh * ‖grad (u - uh)‖ + ‖val lift‖ + K * ‖grad lift‖) *
        ‖val (u - uh)‖ := by
    nlinarith [hEq, hinner_factored, hlift_inner_le]
  have hsecond_eh : ‖val (u - uh)‖ ≤
      C * mesh * ‖grad (u - uh)‖ + ‖val lift‖ + K * ‖grad lift‖ := by
    have hCm0 : 0 ≤ C * mesh := mul_nonneg hC hmesh.le
    have hterm1 : 0 ≤ C * mesh * ‖grad (u - uh)‖ :=
      mul_nonneg hCm0 (norm_nonneg (grad (u - uh)))
    have hterm2 : 0 ≤ ‖val lift‖ := norm_nonneg (val lift)
    have hterm3 : 0 ≤ K * ‖grad lift‖ :=
      mul_nonneg hK (norm_nonneg (grad lift))
    have hR_nonneg : 0 ≤
        C * mesh * ‖grad (u - uh)‖ + ‖val lift‖ + K * ‖grad lift‖ := by
      linarith
    have hq_nonneg : 0 ≤ ‖val (u - uh)‖ := norm_nonneg (val (u - uh))
    by_cases hzero : ‖val (u - uh)‖ = 0
    · rw [hzero]
      exact hR_nonneg
    · have hpos : 0 < ‖val (u - uh)‖ :=
        lt_of_le_of_ne hq_nonneg (Ne.symm hzero)
      have hsq : ‖val (u - uh)‖ * ‖val (u - uh)‖ ≤
          (C * mesh * ‖grad (u - uh)‖ + ‖val lift‖ + K * ‖grad lift‖) *
            ‖val (u - uh)‖ := by
        simpa [pow_two] using hnorm_sq_le
      exact le_of_mul_le_mul_right hsq hpos
  have hCm : 0 ≤ C * mesh := mul_nonneg hC hmesh.le
  have hgrad_le : C * mesh * ‖grad (u - uh)‖ ≤
      C * mesh * ‖grad (u - w)‖ :=
    mul_le_mul_of_nonneg_left hfirst hCm
  have hsecond : ‖val (u - uh)‖ ≤
      C * mesh * ‖grad (u - w)‖ + ‖val lift‖ + K * ‖grad lift‖ := by
    linarith [hsecond_eh, hgrad_le]
  exact ⟨hfirst, hsecond⟩
