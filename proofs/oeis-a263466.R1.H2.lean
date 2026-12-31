import OMAReductions.R_oeis_a263466_R1

-- Step oeis-a263466.R1.H2: hypothesis H2 of reduction oeis-a263466.R1
-- Credit: @PythonProgrammer77
-- H2 := ∀ (k : ℕ), k % 2 ≠ 0 → 0 < k → Even k → ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (k ^ 2 + p ^ 2)

theorem OMA.solution : OMA.R_oeis_a263466_R1.H2 := by
  intro k h _ he
  exact (h (Nat.even_iff.mp he)).elim
