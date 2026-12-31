import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R3_H1_R1
import Mathlib
-- Step Erdos1052.erdos_1052.R2.H2.R10.H2.R3.H1.R1.H1: a prime divisor p of 2^a + 1 has 2-adic valuation of
-- p + 1 at most 2.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R3_H1_R1.H1 := fun a p pp hd => by
  by_contra h
  have := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1 + p ≠ 0)).2
    (by omega : 3 ≤ (1 + p).factorization 2)
  haveI := Fact.mk pp
  have e : (2 : ZMod p) ^ a = -1 := by
    have := (CharP.cast_eq_zero_iff (ZMod p) p (2 ^ a + 1)).2 hd
    push_cast at this
    exact eq_neg_of_add_eq_zero_left this
  exact ZMod.exists_sq_eq_neg_one_iff.1
    (e ▸ ((ZMod.exists_sq_eq_two_iff (by omega)).2 (by omega)).pow a) (by omega)
