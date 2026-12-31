import OMAReductions.R_LebesgueNagell_lebesgue_nagell_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Step LebesgueNagell.lebesgue_nagell.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction LebesgueNagell.lebesgue_nagell.R1.H1.R1.H2.R1.H1.R1.H2.R1
-- Credit: @op200
-- H2 := ∀ p : ℕ, 300 < p → p ≤ 300 → p.Prime → Odd p → ∀ (j : ℕ), 1 < j → 2 * j < p → ∀ (a b : ℤ),
--   (∑ l ∈ Finset.range (j + 1), ...) * (∑ k ∈ Finset.range (p + 1), ...) + ... = 1 → False

/-- The bounds 300 < p and p ≤ 300 contradict each other; the implication is vacuous. -/
theorem OMA.solution : OMA.R_LebesgueNagell_lebesgue_nagell_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro p h1 h2
  omega
