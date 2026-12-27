import OMAStatements.S_oeis_a116383

open PowerSeries OMA.S_oeis_a116383

theorem OMA.solution : type_of% @OMA.S_oeis_a116383.main := by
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
  have elimRoot {B P V : ℚ⟦X⟧} (eq : B = P + V*S) :
      2*R*V*d⁄dX ℚ (B-P) = (2*R*d⁄dX ℚ V + V*d⁄dX ℚ R)*(B-P) := by
    rw [eq, ← s]
    simp
    ring
  have h := elimRoot g
  simp [R, ← map_ofNat C] at h
  simp only [map_ofNat] at h
  have key : (4 + 4*X - 52*X^2 - 36*X^3 + 224*X^4 + 80*X^5 - 320*X^6)*X*d⁄dX ℚ G + (-4*X - 24*X^2 - 20*X^3 + 176*X^4 + 160*X^5 - 320*X^6)*G = 8*X^2 - 8*X^3 - 40*X^4 := by
    apply mul_left_cancel₀ (show (1-4*X^2 : ℚ⟦X⟧) ≠ 0 from fun z => by simpa using congrArg constantCoeff z)
    linear_combination X*h
  have c := congrArg (coeff (k+6)) key
  rcases k with _|k <;>
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_derivative, coeff_X_pow_mul', add_assoc] at c ⊢ <;>
  linarith
