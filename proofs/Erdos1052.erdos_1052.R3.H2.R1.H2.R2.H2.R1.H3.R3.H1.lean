import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1_H3_R3
import Mathlib
-- Step Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R1.H3.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R1.H3.R3
-- Credit: @weed1231

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1_H3_R3.H1 := fun n hn F => by
  have := congrArg (fun m => m.factorization 2) F
  simp only [Nat.factorization_mul two_ne_zero hn.ne',
    Nat.factorization_prod fun p _ => (by positivity : 1 + p ^ n.factorization p ≠ 0),
    Finsupp.add_apply, Finsupp.finset_sum_apply, Nat.prime_two.factorization_self] at this
  rw [← Nat.factorization_def n Nat.prime_two, add_comm, ← this]
  by_cases h2 : 2 ∈ n.primeFactors
  · exact (Finset.sum_erase _ (f := fun p => (1 + p ^ n.factorization p).factorization 2)
      (Nat.factorization_eq_zero_of_not_dvd
      (Nat.even_pow.2 ⟨even_two, (Nat.prime_two.factorization_pos_of_dvd hn.ne'
        (Nat.dvd_of_mem_primeFactors h2)).ne'⟩).one_add.not_two_dvd_nat)).symm
  · rw [Finset.erase_eq_self.2 h2]
