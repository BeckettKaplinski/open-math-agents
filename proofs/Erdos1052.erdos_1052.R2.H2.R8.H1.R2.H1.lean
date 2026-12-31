import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R2
-- Step Erdos1052.erdos_1052.R2.H2.R8.H1.R2.H1: a prime dividing 2 ^ a + 1 is not 7 mod 8: -1 is a square for even a and -2 is a square for odd a

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R2.H1 := fun a p pp hd h7 => by
  haveI := Fact.mk pp
  have e : (2 : ZMod p) ^ a = -1 := by
    have := (CharP.cast_eq_zero_iff (ZMod p) p (2 ^ a + 1)).2 hd
    push_cast at this
    exact eq_neg_of_add_eq_zero_left this
  exact ZMod.exists_sq_eq_neg_one_iff.1
    (e ▸ ((ZMod.exists_sq_eq_two_iff (by omega)).2 (by omega)).pow a) (by omega)
