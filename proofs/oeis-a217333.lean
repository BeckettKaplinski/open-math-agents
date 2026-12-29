import OMAStatements.S_oeis_a217333
import Mathlib
open PowerSeries OMA.S_oeis_a217333

-- Credit: @Genbox (first proof), @jacksundaynature (#39955), @czm111111 (shorter proof).
-- Source: https://oeis.org/A217333, recurrence by R. J. Mathar.

-- Use the root identity from #39955. Above degree one, only -S/2 contributes.
theorem OMA.solution : type_of% @OMA.S_oeis_a217333.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, sq, ← subst_mul u, ← binomialSeries_add, add_halves, ← Nat.cast_one (R := ℚ), binomialSeries_nat]
    simp [← coe_substAlgHom u, substAlgHom_X]
  have h : 2 * (R * d⁄dX ℚ S) = d⁄dX ℚ R * S := by
    rw [← s]
    simp
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  have c := congr(coeff (k + 6) $h)
  simp (disch := omega) [R, a, coeff_X, ← map_ofNat C, C_inv, add_mul, sub_mul, pow_succ,
    mul_assoc, coeff_derivative] at c ⊢
  linear_combination -1/4 * c
