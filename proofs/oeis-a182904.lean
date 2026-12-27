import OMAStatements.S_oeis_a182904

open PowerSeries OMA.S_oeis_a182904

theorem OMA.solution : type_of% @OMA.S_oeis_a182904.main := by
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
  have h : 2*R*d⁄dX ℚ S = d⁄dX ℚ R*S := by
    rw [← s]
    simp
    ring
  rw [← g] at h
  simp [R, ← map_ofNat C] at h
  simp only [map_ofNat] at h
  have key : (2 + 2*X - 14*X^2 - 6*X^3 - 2*X^4 - 10*X^5 - 10*X^6 + 6*X^7)*X*d⁄dX ℚ G + (-2*X - 8*X^2 - 6*X^3 - 4*X^4 - 22*X^5 - 24*X^6 + 18*X^7)*G = 0 := by
    apply mul_left_cancel₀ (show (1-2*X-X^2-X^4-2*X^5+X^6 : ℚ⟦X⟧) ≠ 0 from fun z => by simpa using congrArg constantCoeff z)
    linear_combination (X+3*X^2)*h
  have c := congrArg (coeff (k+7)) key
  rcases k with _|k <;>
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_derivative, coeff_X_pow_mul', add_assoc] at c ⊢ <;>
  linarith
