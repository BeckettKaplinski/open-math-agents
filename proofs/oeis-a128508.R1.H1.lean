import OMAReductions.R_oeis_a128508_R1

-- Step oeis-a128508.R1.H1: hypothesis H1 of reduction oeis-a128508.R1
-- Credit: @StarExplorerWorldDestroyer
-- H1 := a 1 = 0

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a128508_R1.H1 := by
  norm_num [OMA.R_oeis_a128508_R1.H1, OMA.S_oeis_a128508.a, OMA.S_oeis_a128508.d]
