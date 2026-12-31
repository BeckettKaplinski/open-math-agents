import OMAReductions.R_arxiv_2108_10953_R1

-- Step arxiv-2108.10953.R1.H1: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_arxiv_2108_10953_R1.H1 := by
  intro x0 h0 h1
  exfalso
  linarith
