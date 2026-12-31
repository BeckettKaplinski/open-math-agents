import OMAReductions.R_oeis_a092356_R1_H2_R1_H1_R1

/-!
Refine H2 at k = 306.
-/

namespace OMA.R_oeis_a092356_R1_H2_R1_H1_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 153 < k → k ≤ 306 → k ≤ 303 → k % 2 = 1 →
    (∃ m : ℕ, 1 ≤ m ∧ m % 2 = 1 ∧ (∑ d ∈ m.divisors, d) = k * m) ∨
    (∃ a m : ℕ, 1 ≤ a ∧ 1 ≤ m ∧ m % 2 = 1 ∧
      (2 ^ a + 1) * (∑ d ∈ m.divisors, d) = k * 2 ^ a * m)

def H2 : Prop :=
  ∀ k : ℕ, 306 < k → k ≤ 303 → k % 2 = 1 →
    (∃ m : ℕ, 1 ≤ m ∧ m % 2 = 1 ∧ (∑ d ∈ m.divisors, d) = k * m) ∨
    (∃ a m : ℕ, 1 ≤ a ∧ 1 ≤ m ∧ m % 2 = 1 ∧
      (2 ^ a + 1) * (∑ d ∈ m.divisors, d) = k * 2 ^ a * m)

theorem main : H1 → H2 → OMA.R_oeis_a092356_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 306
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a092356_R1_H2_R1_H1_R1_H2_R1
