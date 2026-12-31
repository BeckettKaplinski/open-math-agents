import OMAStatements.S_mo_87099_c2

open Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_87099_c2.main) := by
  intro h
  obtain ⟨recover, hr⟩ := h 3 2 1 (by decide)
  let A : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 0; 0, 0]
  let I : Matrix (Fin 3) (Fin 1) ℝ := !![1; 0; 0]
  have hf : A * Aᵀ = I * (Matrix.diagonal (fun _ : Fin 1 => (1 : ℝ)) : Matrix (Fin 1) (Fin 1) ℝ) * Iᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, I, Matrix.mul_apply, Fin.sum_univ_two]
  have hp := hr A A I Iᵀ (fun _ => 1) hf
  have hn := hr (-A) (-A) I Iᵀ (fun _ => 1) (by rw [transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, hf])
  rw [transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg] at hn
  obtain ⟨U, V, P, Q, he⟩ := show ∃ U V P Q,
      recover (Aᵀ * A) (Aᵀ * A) (Aᵀ * A) = (U, V, P, Q) from
    ⟨_, _, _, _, rfl⟩
  rw [he] at hp hn
  obtain ⟨hu, _, hpos, _⟩ := hp
  obtain ⟨_, _, hneg, _⟩ := hn
  have eq := congrArg (fun M : Matrix (Fin 1) (Fin 2) ℝ => M 0 0)
    (hpos.trans hneg.symm)
  simp [Matrix.mul_apply, Fin.sum_univ_three, A] at eq
  apply hu.ne_zero
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, Fin.sum_univ_three, I]
  linarith
