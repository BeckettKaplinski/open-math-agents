import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R3
-- Replaces the current merged proof by @parker-spec with a new, shorter argument. AI-assisted (Claude Code).
-- Shorter proof (AI-assisted). New argument: weight each odd prime factor p by 2^(1 + [e_p = 1 and p % 4 = 3]); this divides 1 + p^e_p, so 2^(sum) divides prod (1 + p^e) = 2n and, coprime to the odd part, 2^(v+1); this extends the weight-1 counting in card_odd_primeFactors_le of the R1 reduction. Uses prod_eq_two_mul from the R1 reduction.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R3.H3 := fun n h => by
  have := congrArg (fun m => m.factorization 2) (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h)
  simp only [Nat.factorization_mul two_ne_zero h.2.ne',
    Nat.factorization_prod fun p _ => (by positivity : 1 + p ^ n.factorization p ≠ 0),
    Finsupp.add_apply, Finsupp.finset_sum_apply, Nat.prime_two.factorization_self] at this
  rw [add_comm (n.factorization 2), ← this, ← Finset.filter_ne', Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp => ?_
  split_ifs with h1 h2 h2
  · exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).1
      (by rw [h1.2.1, pow_one]; exact Nat.dvd_of_mod_eq_zero (by omega))
  · exact absurd h1.1 h2
  · exact Nat.prime_two.factorization_pos_of_dvd (by positivity)
      (odd_one.add_odd ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two h2).pow).two_dvd
  · exact Nat.zero_le _
