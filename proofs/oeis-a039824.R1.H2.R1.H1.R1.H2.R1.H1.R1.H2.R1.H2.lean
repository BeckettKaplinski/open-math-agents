import OMAReductions.R_oeis_a039824_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Step oeis-a039824.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a039824.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1
-- Credit: @op200
-- VACUOUS: H2 quantifies over n : N with both 900 < n and n <= 600, so the hypotheses already contradict.
-- H2 := forall n i m j : N, 900 < n -> n <= 600 -> 65 <= n -> 13 <= i -> 25 <= n^2-j -> i < m -> m < j ->
--         j <= n^2-5 -> ... -> (P n).coeff i != (P n).coeff j

theorem OMA.solution : OMA.R_oeis_a039824_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro n i m j hn hle
  omega
