import OMAReductions.R_oeis_a177768_R1_H1_R1_H1_R1

/-!
Bisect H1 band [3, 153] at k = 78.
-/

namespace OMA.R_oeis_a177768_R1_H1_R1_H1_R1_H1_R1

open OMA.S_oeis_a177768

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 78 → ∃ p : ℕ, p.Prime ∧ (Nat.digits 2 p).sum = 2 ^ k - 1 ∧ p < 2 ^ (2 ^ k)

def H2 : Prop :=
  ∀ k : ℕ, 78 < k → k ≤ 153 → ∃ p : ℕ, p.Prime ∧ (Nat.digits 2 p).sum = 2 ^ k - 1 ∧ p < 2 ^ (2 ^ k)

theorem main : H1 → H2 → OMA.R_oeis_a177768_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 78
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a177768_R1_H1_R1_H1_R1_H1_R1
