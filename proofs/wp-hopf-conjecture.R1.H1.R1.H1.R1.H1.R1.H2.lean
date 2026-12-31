import OMAReductions.R_wp_hopf_conjecture_R1_H1_R1_H1_R1_H1_R1

-- Step wp-hopf-conjecture.R1.H1.R1.H1.R1.H1.R1: hypothesis H2 of reduction wp-hopf-conjecture.R1.H1.R1.H1.R1.H1.R1
-- Credit: @op200

theorem OMA.solution : OMA.R_wp_hopf_conjecture_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro d h1 h2 hd
  rcases hd with rfl | rfl
  · exfalso
    omega
  · exfalso
    omega
