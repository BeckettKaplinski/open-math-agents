import OMAReductions.R_mo_516513_R3_H1_R1_H2_R1_H2_R1

/- MO 516513. Instead of testing abundance of n as in bigdegenenergy's
   preceding interval (PR 407892), test perfection of the smaller divisor.
   Its odd complementary factor is at least three. -/
open ArithmeticFunction

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem smallOdd : ∀ k : Fin 200, sigma 1 (2 * k.val + 1) ≠ 2 * (2 * k.val + 1) := by
  decide +kernel

private theorem noPerfect {n d : ℕ} (ho : Odd n) (hn : n ≤ 1200)
    (hd : d ∈ n.properDivisors) : sigma 1 d ≠ 2 * d := by
  have hodd := ho.of_dvd_nat (Nat.mem_properDivisors.mp hd).1
  have hn0 : n ≠ 0 := by have := Nat.one_lt_of_mem_properDivisors hd; omega
  obtain ⟨j, hj, he⟩ := (Nat.mem_properDivisors_iff_exists hn0).mp hd
  have hjodd := ho.of_dvd_nat (show j ∣ n by rw [he]; exact dvd_mul_left _ _)
  have hj3 : 3 ≤ j := by rw [Nat.odd_iff] at hjodd; omega
  have hd400 : d ≤ 400 := by
    have : d * 3 ≤ n := by rw [he]; exact Nat.mul_le_mul_left d hj3
    omega
  obtain ⟨k, rfl⟩ := hodd
  exact smallOdd ⟨k, by omega⟩

theorem OMA.solution : OMA.R_mo_516513_R3_H1_R1_H2_R1_H2_R1.H1 := by
  intro n _ hn ho _ _ hp
  obtain ⟨d, hd, heq⟩ := hp
  exact (noPerfect ho hn hd heq).elim
