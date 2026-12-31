import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R47
-- Step Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R47.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R47
-- Credit: @quenzburn

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R47.H2 := fun D x S hD hx hS he => by
  have o := Finset.prod_induction (fun p => p) Odd (fun _ _ => Odd.mul) odd_one
    fun p hp => (hS p hp).1.odd_of_ne_two (hS p hp).2.ne'
  have h := congrArg (fun m => m.factorization 2) he
  simp only [Nat.factorization_mul hx (by positivity : ∏ p ∈ S, (p + 1) ≠ 0),
    Nat.factorization_mul hD o.pos.ne', Nat.factorization_prod fun p _ => (by omega : p + 1 ≠ 0),
    Finsupp.add_apply, Finsupp.finset_sum_apply,
    Nat.factorization_eq_zero_of_not_dvd o.not_two_dvd_nat] at h
  have := Finset.card_nsmul_le_sum S (fun p => (p + 1).factorization 2) 1 fun p hp =>
    Nat.prime_two.factorization_pos_of_dvd (by omega)
      ((hS p hp).1.odd_of_ne_two (hS p hp).2.ne').add_one.two_dvd
  simp only [smul_eq_mul, mul_one] at this
  omega
