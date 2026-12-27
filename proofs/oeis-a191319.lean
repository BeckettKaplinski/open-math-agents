import OMAStatements.S_oeis_a191319

open PowerSeries OMA.S_oeis_a191319

theorem OMA.solution : type_of% @OMA.S_oeis_a191319.main := by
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
  rw [← zero_add (X^2*S)] at g
  have elimRoot {B P V : ℚ⟦X⟧} (eq : B = P + V*S) :
      2*R*V*d⁄dX ℚ (B-P) = (2*R*d⁄dX ℚ V + V*d⁄dX ℚ R)*(B-P) := by
    rw [eq, ← s]
    simp
    ring
  have h := elimRoot g
  simp [R, ← map_ofNat C] at h
  simp only [map_ofNat] at h
  have key : (-2 + 10*X^2 - 8*X^4)*X*d⁄dX ℚ G + (4 + 4*X - 4*X^3 - 16*X^4)*G = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero X_ne_zero (show (1-2*X-4*X^2+8*X^3 : ℚ⟦X⟧) ≠ 0 from fun z => by simpa using congrArg constantCoeff z))
    linear_combination -1*h
  have c := congrArg (coeff (k+4)) key
  rcases k with _|k <;>
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_derivative, coeff_X_pow_mul', add_assoc] at c ⊢ <;>
  linarith
