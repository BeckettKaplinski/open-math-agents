import OMAReductions.R_arxiv_1809_08324_R3_H2_R1_H2_R1_H1_R1_H2_R1

-- Step arxiv-1809.08324.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction arxiv-1809.08324.R3.H2.R1.H2.R1.H1.R1.H2.R1
-- Credit: @op200
-- H2 := ∀ k : ℕ, 300 < k → k ≤ 300 → 3 ≤ k → ∀ α : ℝ, 0 < α → k * α < 1 → ...
-- The bounds 300 < k and k ≤ 300 are incompatible.

theorem OMA.solution : OMA.R_arxiv_1809_08324_R3_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro k h1 h2
  omega
