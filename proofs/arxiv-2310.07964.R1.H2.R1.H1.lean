import OMAReductions.R_arxiv_2310_07964_R1_H2_R1

-- Step arxiv-2310.07964.R1.H2.R1.H1: hypothesis H1 of reduction arxiv-2310.07964.R1.H2.R1
-- Credit: @yidakra
-- H1 := ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ε ≤ 2 / 3 → ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℤ, A.Nonempty → (∀ a ∈ A, 0 < a) →     c * (A.card : ℝ) ^ (2 - ε) ≤ ((A + A).card : ℝ) + (A * A).card

theorem OMA.solution : OMA.R_arxiv_2310_07964_R1_H2_R1.H1 := by
  intro ε h1 h2
  exfalso
  linarith
