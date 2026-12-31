import OMAStatements.S_mo_381308
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_381308.main := by
  intro n m hnm
  have h1 : ((n : ℝ) + Real.sqrt n) + 1 ≤ (m : ℝ) + Real.sqrt m := by
    have hm : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hnm
    have hs : Real.sqrt n ≤ Real.sqrt m := Real.sqrt_le_sqrt (by exact_mod_cast hnm.le)
    linarith
  have hx : 0 ≤ (n : ℝ) + Real.sqrt n := by positivity
  rw [Nat.floor_lt hx]
  have := Nat.lt_floor_add_one ((m : ℝ) + Real.sqrt m)
  linarith
