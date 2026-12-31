import OMAReductions.R_oeis_a224487_R2_H1_R1_H1_R1

/-!
Refine H2 at n = 302.
-/

namespace OMA.R_oeis_a224487_R2_H1_R1_H1_R1_H2_R1

open OMA.S_oeis_a224487

def H1 : Prop :=
  ∀ n : ℕ, 151 < n → n ≤ 302 → n ≤ 301 → Even n →
    (∃ b : ℕ, Nat.fib n < b ∧ b < Nat.fib (n + 4) ∧ (S n b).Prime) ∧
      {b : ℕ | Nat.fib n < b ∧ (S n b).Prime}.Infinite

def H2 : Prop :=
  ∀ n : ℕ, 302 < n → n ≤ 301 → Even n →
    (∃ b : ℕ, Nat.fib n < b ∧ b < Nat.fib (n + 4) ∧ (S n b).Prime) ∧
      {b : ℕ | Nat.fib n < b ∧ (S n b).Prime}.Infinite

theorem main : H1 → H2 → OMA.R_oeis_a224487_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 302
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a224487_R2_H1_R1_H1_R1_H2_R1
