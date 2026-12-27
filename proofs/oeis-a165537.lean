import OMAStatements.S_oeis_a165537

open PowerSeries OMA.S_oeis_a165537

theorem OMA.solution : type_of% @OMA.S_oeis_a165537.main := by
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
  have key : (2 - 36*X + 242*X^2 - 784*X^3 + 1344*X^4 - 1224*X^5 + 536*X^6 - 80*X^7)*X*d⁄dX ℚ G + (-8*X + 76*X^2 - 280*X^3 + 544*X^4 - 568*X^5 + 304*X^6 - 80*X^7)*G = -6*X + 40*X^2 - 86*X^3 + 80*X^4 - 28*X^5 := by
    apply mul_left_cancel₀ (show (1-X : ℚ⟦X⟧) ≠ 0 from fun z => by simpa using congrArg constantCoeff z)
    linear_combination X*h
  have c := congrArg (coeff (k+7)) key
  rcases k with _|k <;>
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_derivative, coeff_X_pow_mul', add_assoc] at c ⊢ <;>
  linarith
