import OMAStatements.S_oeis_a135334

open PowerSeries OMA.S_oeis_a135334

theorem OMA.solution : type_of% @OMA.S_oeis_a135334.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, sq, ← binomialSeries_add,
      show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num, binomialSeries_nat]
    simp [← coe_substAlgHom u, substAlgHom_X]
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have g := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 e.symm
  have elimRoot {B P : ℚ⟦X⟧} (eq : B = P-S) :
      2*R*d⁄dX ℚ (P-B) = d⁄dX ℚ R*(P-B) := by
    rw [eq, ← s]
    simp
    ring
  have h := elimRoot g
  simp [R, ← map_ofNat C] at h
  simp only [map_ofNat] at h
  have key : (8*X - 40*X^2 + 36*X^3 - 16*X^4)*d⁄dX ℚ G + (8*X + 24*X^2 - 24*X^3)*G = 8*X - 16*X^2 + 36*X^3 - 40*X^4 := by
    linear_combination -X*h
  have c := congrArg (coeff (k+5)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_derivative, coeff_X_pow_mul', add_assoc] at c ⊢
  linarith
