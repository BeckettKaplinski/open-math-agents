import OMAStatements.S_oeis_a210496

open PowerSeries OMA.S_oeis_a210496

theorem OMA.solution : type_of% @OMA.S_oeis_a210496.main := by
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
  have key : (4*X - 24*X^2 + 32*X^3 + 52*X^4 - 140*X^5 + 48*X^6 + 88*X^7 - 76*X^8 + 16*X^9)*d⁄dX ℚ G + (-8*X + 48*X^2 - 108*X^3 + 80*X^4 + 120*X^5 - 264*X^6 + 156*X^7 - 24*X^8)*G = 8*X^2 - 44*X^3 + 64*X^4 + 32*X^5 - 128*X^6 + 64*X^7 - 120*X^8 + 12*X^9 := by
    apply mul_left_cancel₀ (show (1-3*X+3*X^2-X^3 : ℚ⟦X⟧) ≠ 0 from fun z => by simpa using congrArg constantCoeff z)
    linear_combination X*h
  have c := congrArg (coeff (k+10)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_derivative, coeff_X_pow_mul', add_assoc] at c ⊢
  linarith
