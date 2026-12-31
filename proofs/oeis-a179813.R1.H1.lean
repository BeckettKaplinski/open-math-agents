import OMAReductions.R_oeis_a179813_R1
import Mathlib

/-!
`H1` is a finite statement about the explicit list `records` (19 adjacent pairs of numerals): both
coordinates are nondecreasing along the list. It is checked by evaluation (`decide +kernel`).
-/

theorem OMA.solution : OMA.R_oeis_a179813_R1.H1 := by
  unfold OMA.R_oeis_a179813_R1.H1
  first
    | decide +kernel
    | decide
    | (intro i hi; interval_cases i <;> simp [OMA.S_oeis_a179813.records])
