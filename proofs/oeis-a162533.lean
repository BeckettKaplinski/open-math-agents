import OMAStatements.S_oeis_a162533
import Mathlib
open PowerSeries OMA.S_oeis_a162533

-- Credit: @pattie7703 (first proof), @jacksundaynature (#130671), @czm111111 (shorter proof).
-- Source: https://oeis.org/A162533, generating function by Paul Barry and recurrence by R. J. Mathar.
-- The square root calculation is from the previous proof.

theorem OMA.solution : type_of% @OMA.S_oeis_a162533.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, sq, ← subst_mul u, ← binomialSeries_add, add_halves, ← Nat.cast_one (R := ℚ), binomialSeries_nat]
    simp [← coe_substAlgHom u, substAlgHom_X]
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  let A := ((1 - X) * S) * R⁻¹
  have ha (i : ℕ) : a i = coeff i A := rfl
  simp only [ha]
  have e : A * S = 1 - X := by
    unfold A
    rw [mul_right_comm, mul_assoc (1-X), ← pow_two, s, mul_assoc, PowerSeries.mul_inv_cancel]
    · simp
    · simp [R]
  have q : 2 * ((1-X) * (R * d⁄dX ℚ A)) + (2 * R + (1-X) * d⁄dX ℚ R) * A = 0 := by
    have h := congr(d⁄dX ℚ $e)
    rw [← s, ← e]
    simp at h ⊢
    linear_combination 2 * S^2 * A * h
  have c := congr(coeff (k+4) $q)
  cases k <;> simp [R, ← map_ofNat C, sub_mul, add_mul,
    pow_succ, mul_assoc, coeff_derivative] at c ⊢ <;>
    linear_combination c/2
