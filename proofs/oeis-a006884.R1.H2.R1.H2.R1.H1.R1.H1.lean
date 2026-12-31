import OMAReductions.R_oeis_a006884_R1_H2_R1_H2_R1_H1_R1

-- Step oeis-a006884.R1.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a006884.R1.H2.R1.H2.R1.H1.R1
-- Credit: @op200
-- H1 := ∀ j : ℕ, 250 ≤ j → j ≤ 349 → ∃ t : ℕ, collatz^[t] (729 * j + 161) = 1
-- H1 is already proved unconditionally inside the merged reduction as H1_holds; this proof re-exports it.

theorem OMA.solution : OMA.R_oeis_a006884_R1_H2_R1_H2_R1_H1_R1.H1 := OMA.R_oeis_a006884_R1_H2_R1_H2_R1_H1_R1.H1_holds
