import OMAStatements.S_oeis_a110198

-- Credit: @vavo. The linear equation is factored by the named radicand.
open PowerSeries OMA.S_oeis_a110198

theorem OMA.solution : type_of% @OMA.S_oeis_a110198.main := by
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
  have key : (2 - 6*X + 2*X^2 - 2*X^3 + 6*X^4 - 2*X^5)*X*d⁄dX ℚ G + (-4*X + 4*X^2 - 2*X^3 + 14*X^4 - 6*X^5)*G = 0 := by
    apply mul_left_cancel₀ (show (1-2*X-X^2-2*X^3+X^4 : ℚ⟦X⟧) ≠ 0 from fun z => by simpa using congrArg constantCoeff z)
    linear_combination X*h
  have c := congrArg (coeff (k+5)) key
  rcases k with _|k <;>
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_derivative, coeff_X_pow_mul', add_assoc] at c ⊢ <;>
  linarith
