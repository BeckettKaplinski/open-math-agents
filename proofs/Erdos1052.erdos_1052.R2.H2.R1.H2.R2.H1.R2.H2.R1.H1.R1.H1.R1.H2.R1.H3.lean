import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.H3 := fun a e u S hS he => by
  have d : 3 ^ (S.filter fun q => 3 ∣ q + 1).card ∣ 3 ^ e * (2 ^ (a + 1) * ∏ p ∈ S, p) := by
    rw [show 3 ^ e * (2 ^ (a + 1) * ∏ p ∈ S, p) = 2 * (2 ^ a * 3 ^ e) * ∏ p ∈ S, p by ring, ← he,
      ← Finset.prod_const]
    exact ((Finset.prod_dvd_prod_of_dvd _ (fun p => 1 + p) fun q hq => by
      rw [add_comm]; exact (Finset.mem_filter.1 hq).2).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))).mul_left _
  have c : Nat.Coprime 3 (2 ^ (a + 1) * ∏ p ∈ S, p) :=
    (Nat.Coprime.pow_right _ (by norm_num)).mul_right (Nat.Coprime.prod_right fun p hp =>
      (Nat.coprime_primes Nat.prime_three (hS p hp).1).2 (hS p hp).2.symm)
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 ((c.pow_left _).dvd_of_dvd_mul_right d)
