import OMAReductions.R_Erdos1052_erdos_1052_R11_H2_R3_H3_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R11_H2_R3_H3_R1.H2 := fun n hn0 F => by
  have hn := hn0.ne'
  have d : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← F, ← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd (s := n.primeFactors.erase 2) (fun _ => 2)
      (fun p => p ^ n.factorization p + 1) fun p hp => (
        ((Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).odd_of_ne_two
          (Finset.ne_of_mem_erase hp)).pow).add_one.two_dvd).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _))
  have l := (Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero two_ne_zero hn)).1 d
  rw [Nat.factorization_mul two_ne_zero hn, Finsupp.add_apply, Nat.prime_two.factorization_self,
    Nat.factorization_def n Nat.prime_two] at l
  have := Finset.pred_card_le_card_erase (s := n.primeFactors) (a := 2)
  omega
