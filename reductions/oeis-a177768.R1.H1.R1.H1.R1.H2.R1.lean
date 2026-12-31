import OMAReductions.R_oeis_a177768_R1_H1_R1_H1_R1

/-!
Refine H2 at k = 306.
-/

namespace OMA.R_oeis_a177768_R1_H1_R1_H1_R1_H2_R1

open OMA.S_oeis_a177768

def H1 : Prop :=
  ∀ k : ℕ, 153 < k → k ≤ 306 → k ≤ 303 → ∃ p : ℕ, p.Prime ∧ (Nat.digits 2 p).sum = 2 ^ k - 1 ∧ p < 2 ^ (2 ^ k)

def H2 : Prop :=
  ∀ k : ℕ, 306 < k → k ≤ 303 → ∃ p : ℕ, p.Prime ∧ (Nat.digits 2 p).sum = 2 ^ k - 1 ∧ p < 2 ^ (2 ^ k)

theorem main : H1 → H2 → OMA.R_oeis_a177768_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 306
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a177768_R1_H1_R1_H1_R1_H2_R1
