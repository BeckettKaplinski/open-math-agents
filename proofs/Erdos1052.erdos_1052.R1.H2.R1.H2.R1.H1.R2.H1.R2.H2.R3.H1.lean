import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R2.H1.R2.H2.R3.H1
-- unitary perfect number は偶数で、奇素因数の個数は 2 の指数 + 1 以下。

open OMA.R_Erdos1052_erdos_1052_R1

-- 奇数の unitary perfect number は存在しない：奇素因数の個数が 1 以下になり、n = q^e で 1 + q^e = 2 q^e となって矛盾。
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R3.H1 := by
  intro n hn
  have hc := card_odd_primeFactors_le hn
  refine ⟨Nat.mem_primeFactors.2 ⟨Nat.prime_two, ?_, hn.2.ne'⟩, by
    rwa [← Finset.filter_ne', Nat.factorization_def n Nat.prime_two]⟩
  by_contra h
  rw [Finset.filter_true_of_mem (p := (· ≠ 2)) fun p hp e => h (e ▸ Nat.dvd_of_mem_primeFactors hp),
    padicValNat.eq_zero_of_not_dvd h] at hc
  have hb := prod_eq_two_mul hn
  have hs := prod_primeFactors_pow_self hn.2.ne'
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc with h0 | h1
  · rw [Finset.card_eq_zero.1 h0, Finset.prod_empty] at hb
    omega
  · obtain ⟨q, hq⟩ := Finset.card_eq_one.1 h1
    have hq' : q ∈ n.primeFactors := hq ▸ Finset.mem_singleton_self q
    rw [hq, Finset.prod_singleton] at hb hs
    have := (Nat.prime_of_mem_primeFactors hq').one_lt
    have := Nat.le_of_dvd hn.2 (Nat.dvd_of_mem_primeFactors hq')
    omega
