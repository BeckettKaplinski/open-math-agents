import OMAStatements.S_oeis_a191313

open PowerSeries OMA.S_oeis_a191313

theorem OMA.solution : type_of% @OMA.S_oeis_a191313.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, sq, ← binomialSeries_add,
      show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num, binomialSeries_nat]
    simp [← coe_substAlgHom u, substAlgHom_X]
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = A
  have g := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 e.symm
  -- After clearing the denominator, differentiate once to eliminate the square root.
  have elimRoot {B P V : ℚ⟦X⟧} (eq : B = P + V*S) :
      2*R*V*d⁄dX ℚ (B-P) = (2*R*d⁄dX ℚ V + V*d⁄dX ℚ R)*(B-P) := by
    rw [eq, ← s]
    simp
    ring
  have h := elimRoot g
  have h2 := congrArg (d⁄dX ℚ) h
  simp [R, ← map_ofNat C] at h h2
  simp only [map_ofNat] at h h2
  have q : d⁄dX ℚ (d⁄dX ℚ A)*(12*X-48*X^2+12*X^3+168*X^4-240*X^5+96*X^6) +
      d⁄dX ℚ A*(-40+88*X+8*X^2+184*X^3-688*X^4+448*X^5) +
      A*(40+40*X-264*X^2-64*X^3+320*X^4) = -112*X := by
    apply mul_left_cancel₀ (show (-(1 - X) ^ 4 * (1 - 2 * X) * R ^ 2 : ℚ⟦X⟧) ≠ 0 from
      fun z => by simpa [R, map_ofNat] using congrArg constantCoeff z)
    unfold R
    linear_combination -3 * X * (1 - X - 4 * X ^ 2 + 4 * X ^ 3) * h2 + (10 - 22 * X - 70 * X ^ 2 + 100 * X ^ 3) * h
  have c := congrArg (coeff (k+4)) q
  rcases k with _ | _ | k <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat C] at c ⊢ <;>
  linarith
