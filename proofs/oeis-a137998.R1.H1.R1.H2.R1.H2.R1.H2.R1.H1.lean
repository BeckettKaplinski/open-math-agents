import OMAReductions.R_oeis_a137998_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Adapted from the preceding interval by @huurou.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/030d1953f755f1daccfa6c02346d5bd29b87fe18/proofs/oeis-a137998.R1.H1.R1.H2.R1.H2.R1.H1.lean
-- A remainder cannot exceed the dividend, irrespective of the digit filter.
theorem OMA.solution : OMA.R_oeis_a137998_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n _ hle _ hmem _
  exfalso
  have h : n % 15625 ≤ 1200 := (Nat.mod_le n 15625).trans hle
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  omega
