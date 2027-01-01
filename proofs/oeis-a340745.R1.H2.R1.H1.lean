import OMAReductions.R_oeis_a340745_R1_H2_R1
import Mathlib

open OMA.S_oeis_a340745

theorem OMA.solution :
    OMA.R_oeis_a340745_R1_H2_R1.H1 := by
  intro _ _ n k hn hle
  dsimp only
  intro _ _
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hinv_le : 1 / (n : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hn2
  interval_cases k
  · have h0 : inverseOrbit 0 = 1 := rfl
    linarith
  · have h0 : inverseOrbit 0 = 1 := rfl
    have hstep := OMA.R_oeis_a340745_R1.orbit_step 0
    have hpos := OMA.R_oeis_a340745_R1.orbit_pos 1
    nlinarith
