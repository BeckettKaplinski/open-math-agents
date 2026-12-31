import OMAStatements.S_mo_270592_c2

open OMA.S_mo_270592_c2
open Matrix

private theorem eval_transpose_fixed
    (A B : Matrix (Fin 2) (Fin 2) ℝ) (hA : Aᵀ = A) (hB : Bᵀ = B)
    {n : ℕ} (p : Expr n) : (eval A B p)ᵀ = eval A B p := by
  induction p with
  | x => exact hA
  | y => exact hB
  | zero => simp [eval]
  | add p q hp hq => simp [eval, hp, hq]
  | scale c p hp => simp [eval, hp]
  | anti p q hp hq => simp [eval, Matrix.transpose_mul, hp, hq, add_comm]

private theorem degree_two {S : Type} [Ring S] [Algebra ℝ S]
    (C : ∀ n, Expr n) (A B : S) :
    productCoeffs C A B 1 2 =
      (2 : ℝ)⁻¹ • B ^ 2 + A * B + (2 : ℝ)⁻¹ • A ^ 2 + eval A B (C 2) := by
  norm_num [productCoeffs, conv, Finset.sum_range_succ, factor, Nat.factorial]
  <;> abel

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_270592_c2.main) := by
  rintro ⟨C, h⟩
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  have hA : Aᵀ = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hB : Bᵀ = B := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  let E := eval A B (C 2)
  have hE : E 1 0 = E 0 1 :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1)
      (eval_transpose_fixed A B hA hB (C 2))
  have h₂ := h (Matrix (Fin 2) (Fin 2) ℝ) A B 2
  change factor 1 (A + B) 2 = productCoeffs C A B 1 2 at h₂
  rw [degree_two] at h₂
  change factor 1 (A + B) 2 =
    (2 : ℝ)⁻¹ • B ^ 2 + A * B + (2 : ℝ)⁻¹ • A ^ 2 + E at h₂
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h₂
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 0) h₂
  norm_num [A, B, factor, Nat.factorial, pow_two, Matrix.add_apply,
    Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two] at h01 h10
  linarith
