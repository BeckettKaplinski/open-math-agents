import OMAReductions.R_oeis_a285549_R1_H1_R1_H1_R1_H2_R1

-- Step oeis-a285549.R1.H1.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a285549.R1.H1.R1.H1.R1.H2.R1
-- Credit: @op200
-- H2 := ∀ n : ℕ, 304 < n → n ≤ 302 → ∃ k : ℕ, isTerm k n

/-- The bounds 304 < n and n ≤ 302 contradict each other; the implication is vacuous. -/
theorem OMA.solution : OMA.R_oeis_a285549_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro n hn hle
  omega
