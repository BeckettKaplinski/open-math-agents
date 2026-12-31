import OMAStatements.S_mo_250310_c2

open MeasureTheory ProbabilityTheory Matrix Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_250310_c2.main := by
  intro n r hr α γ μ
  have cancel : ∀ (A : Matrix (Fin n) (Fin r) ℂ) (B : Matrix (Fin r) (Fin n) ℂ),
      (A * B).charpoly = (X : ℂ[X]) ^ (n - r) * (B * A).charpoly := by
    intro A B
    have h := Matrix.charpoly_mul_comm' A B
    simp only [Fintype.card_fin] at h
    have hX : (X : ℂ[X]) ^ r ≠ 0 := pow_ne_zero _ X_ne_zero
    apply mul_left_cancel₀ hX
    rw [h, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hr]
  have hW : ∀ h : Fin n → Fin r → ℂ,
      (∑ i : Fin r, α i • Matrix.vecMulVec (fun j => h j i) (fun j => star (h j i)))
        = Matrix.of h * Matrix.diagonal α * (Matrix.of h).conjTranspose := by
    intro h
    ext a b
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.diagonal, Matrix.sum_apply,
      Finset.sum_apply, mul_comm, mul_left_comm, mul_assoc]
  constructor
  · congr 1
    funext h
    funext k
    rw [hW h, Matrix.mul_assoc, cancel]
    rw [Matrix.mul_assoc (Matrix.diagonal α)]
  · congr 1
    funext h
    funext k
    rw [cancel]
