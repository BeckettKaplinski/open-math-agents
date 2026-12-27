import OMAStatements.S_oeis_a157003

open PowerSeries OMA.S_oeis_a157003

theorem OMA.solution : type_of% @OMA.S_oeis_a157003.main := by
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
  have key : (4*X + 4*X^2 - 84*X^3 + 12*X^4 + 160*X^5 - 16*X^6 - 80*X^7)*d⁄dX ℚ G + (8*X + 32*X^2 - 40*X^3 - 8*X^5 - 40*X^6)*G = 4*X + 20*X^2 - 12*X^3 - 60*X^4 := by
    linear_combination -(X+5*X^2)*h
  have c := congrArg (coeff (k+7)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_derivative, coeff_X_pow_mul', add_assoc] at c ⊢
  linarith
