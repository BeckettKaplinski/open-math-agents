import OMAStatements.S_oeis_a186341
open PowerSeries OMA.S_oeis_a186341

-- Credit: @ivillar (first proof, #24484), @romechenko (#48372), @kristianstoyl (#57941),
-- Credit: @czm111111 (shorter proof).
-- Source: https://oeis.org/A186341, recurrence by R. J. Mathar.
-- Keep the original binomial series argument. T is the square root in
-- the OEIS entry before rationalizing its radicand U/(1-X).

theorem OMA.solution : type_of% @OMA.S_oeis_a186341.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, sq, ← subst_mul u, ← binomialSeries_add, add_halves, ← Nat.cast_one (R := ℚ), binomialSeries_nat]
    simp [← coe_substAlgHom u, substAlgHom_X]
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set P := (2 - 4*X - 2*X^2 + 4*X^3 : ℚ⟦X⟧)
  set A := (1 - 2*X - 2*X^2 + 3*X^3 - S) * P⁻¹
  let T := 1-X-3*X^2-(2-2*X-4*X^2)*A
  let U : ℚ⟦X⟧ := 1-3*X-7*X^2+19*X^3+15*X^4-25*X^5-16*X^6
  have b : (1-X)*T = S := by
    have h := PowerSeries.inv_mul_cancel P (by simp [P,map_ofNat])
    unfold T A P
    unfold P at h
    linear_combination -(1-2*X-2*X^2+3*X^3-S)*h
  have e : (1-X)*T^2 = U := by
    apply mul_left_cancel₀ (a := 1-X) (by
      intro z
      simpa using congrArg constantCoeff z)
    rw [← b, R] at s
    unfold U
    linear_combination s
  have q : 2*U*((1-X)*d⁄dX ℚ T) - (U+(1-X)*d⁄dX ℚ U)*T = 0 := by
    rw [← e]
    simp
    ring
  have c := congr(coeff (k+10) $q)
  simp [U,T, coeff_X, ← map_ofNat C, add_mul, sub_mul, pow_succ,
    mul_assoc, coeff_derivative] at c ⊢
  linear_combination -c/4
