import OMAReductions.R_oeis_a213980_R1_H2_R1
import Mathlib

open ArithmeticFunction OMA.S_oeis_a213980

theorem OMA.solution : OMA.R_oeis_a213980_R1_H2_R1.H1 := by
  intro n _ hn
  subst n
  have h : f 2 = 2 := by
    unfold f
    rw [cardFactors_apply_prime Nat.prime_two]
  refine ⟨1, fun i => ?_⟩
  rw [Function.iterate_fixed h, cardFactors_apply_prime Nat.prime_two]
