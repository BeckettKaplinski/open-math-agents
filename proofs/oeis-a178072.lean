import OMAStatements.S_oeis_a178072

open PowerSeries OMA.S_oeis_a178072

theorem OMA.solution : type_of% @OMA.S_oeis_a178072.main := by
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
  rw [sub_eq_add_neg _ S, ← neg_one_mul S] at g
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
  have q : d⁄dX ℚ (d⁄dX ℚ A)*(8+8*X-108*X^2+244*X^3-48*X^4+160*X^5+4*X^6+20*X^7) +
      d⁄dX ℚ A*(16-144*X+456*X^2-288*X^3+808*X^4+24*X^5+136*X^6) +
      A*(24-408*X-312*X^2+152*X^3) = 16-168*X-144*X^2+136*X^3-96*X^4 := by
    linear_combination (-1 - 5 * X) * h2 + (-4) * h
  have c := congrArg (coeff (k+6)) q
  rcases k with _ | k <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat C] at c ⊢ <;>
  linarith
