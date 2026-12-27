import OMAStatements.S_oeis_a191782

open PowerSeries OMA.S_oeis_a191782

theorem OMA.solution : type_of% @OMA.S_oeis_a191782.main := by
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
  have q : d⁄dX ℚ (d⁄dX ℚ A)*(-24*X^2+48*X^3+72*X^4-192*X^5+96*X^6) +
      d⁄dX ℚ A*(260*X-448*X^2-708*X^3+1648*X^4-752*X^5) +
      A*(-636+824*X+2292*X^2-4392*X^3+1840*X^4) = 176*X^7+4*X^8 := by
    apply mul_left_cancel₀ (show (C 1 * X ^ 2 - C 5 * X ^ 3 + C 7 * X ^ 4 + C 1 * X ^ 5 - C 8 * X ^ 6 + C 4 * X ^ 7 : ℚ⟦X⟧) ≠ 0 from
      fun z => by simpa [coeff_C_mul, coeff_X_pow] using congrArg (coeff 2) z)
    simp only [map_ofNat, map_one]
    linear_combination (-6 * X + 18 * X ^ 2 - 12 * X ^ 3) * h2 + (65 - 213 * X + 154 * X ^ 2) * h
  have c := congrArg (coeff (k+11)) q
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat C] at c ⊢
  linarith
