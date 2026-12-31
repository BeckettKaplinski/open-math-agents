import OMAStatements.S_oeis_a174016

open PowerSeries OMA.S_oeis_a174016

theorem OMA.solution : type_of% @OMA.S_oeis_a174016.main := by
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
  have h : 2*R*d⁄dX ℚ S = d⁄dX ℚ R*S := by
    rw [← s]
    simp
    ring
  rw [show S = A*(2-4*X)+1-4*X by rw [g]; ring] at h
  simp [R, ← map_ofNat C] at h
  simp only [map_ofNat] at h
  have q : d⁄dX ℚ A*(4-24*X+48*X^2-64*X^4) +
      A*(-48*X^2+32*X^3) = 4-8*X+24*X^2-32*X^3 := by
    linear_combination h
  have c := congrArg (coeff (k+4)) q
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat C] at c ⊢
  linarith
