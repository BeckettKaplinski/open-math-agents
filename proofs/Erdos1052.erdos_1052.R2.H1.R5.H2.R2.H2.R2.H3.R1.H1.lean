import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H2_R2_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H2_R2_H3_R1.H1 := fun p q e pp pq p2 q2 he hd => by
  have qp : q ≠ p := by
    rintro rfl
    rcases Nat.eq_zero_or_pos (e % (q - 1)) with h | h
    · rw [h] at hd
      exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 hd)
    · rw [add_comm] at hd
      exact pp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_pow_self q h.ne')).1 hd))
  have fl := Nat.ModEq.pow_totient ((Nat.coprime_primes pq pp).2 qp)
  rw [Nat.totient_prime pp] at fl
  have : q ^ e ≡ q ^ (e % (p - 1)) [MOD p] := by
    conv_lhs => rw [← Nat.div_add_mod e (p - 1), pow_add, pow_mul]
    simpa using (fl.pow _).mul_right _
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes Nat.prime_two pp).2 p2.symm)
    (odd_one.add_odd (pq.odd_of_ne_two q2).pow).two_dvd
    (Nat.modEq_zero_iff_dvd.1 ((this.add_left 1).trans (Nat.modEq_zero_iff_dvd.2 hd)))
