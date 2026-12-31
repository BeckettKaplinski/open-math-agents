import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R3

-- Credit: @DPS0340
-- Shorter proof sent by @s618392, adapted from the merged proof of the same statement at Erdos101.erdos_101.R1.H1.R1.H1.R2.H2.R2.H1.

/-! Pair-counting bound for Erdős Problem 101 `R1.H1.R1.H1.R2.H2.R2.H1`. -/

open EuclideanGeometry Finset
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R3.H1 := by
  intro S A hA
  have h := OMA.R_Erdos101_erdos_101_R1.pair_bound hA
  simpa [Nat.mul_sub_left_distrib, mul_one] using h
