import OMAStatements.S_oeis_a191786

open PowerSeries OMA.S_oeis_a191786

theorem OMA.solution : type_of% @OMA.S_oeis_a191786.main := by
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
  have q : d⁄dX ℚ (d⁄dX ℚ A)*(-52*X-52*X^2+260*X^3+260*X^4-52*X^5-156*X^6-676*X^7-468*X^8-312*X^9) +
      d⁄dX ℚ A*(384+232*X-1144*X^2-528*X^3-80*X^4-360*X^5+72*X^6-432*X^7-960*X^8) +
      A*(-768-920*X+1152*X^2+2352*X^3-624*X^4-504*X^5+432*X^6+960*X^7) = 840*X^2+528*X^3-1496*X^4-1056*X^5+1224*X^6+1712*X^7+1368*X^8+1584*X^9 := by
    apply mul_left_cancel₀ (show (1 + X + X ^ 2 : ℚ⟦X⟧) ≠ 0 from
      fun z => by simpa [map_ofNat] using congrArg constantCoeff z)
    linear_combination (-13 * X - 26 * X ^ 2) * h2 + (96 + 128 * X) * h
  have c := congrArg (coeff (k+10)) q
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat C] at c ⊢
  linarith
