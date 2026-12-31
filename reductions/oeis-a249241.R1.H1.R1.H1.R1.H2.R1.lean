import OMAReductions.R_oeis_a249241_R1_H1_R1_H1_R1

/-!
Refine H2 at n = 60.
-/

namespace OMA.R_oeis_a249241_R1_H1_R1_H1_R1_H2_R1

open OMA.S_oeis_a249241

def H1 : Prop :=
  ∀ n : ℕ, 30 < n → n ≤ 60 → n ≤ 53 → n ≤ 100 →
    (¬ ∃ p : ℕ, p.Prime ∧ x n + 1 < p ∧ p < x n + (prime n / 2 + 1) ^ 2) →
    (a n).Prime

def H2 : Prop :=
  ∀ n : ℕ, 60 < n → n ≤ 53 → n ≤ 100 →
    (¬ ∃ p : ℕ, p.Prime ∧ x n + 1 < p ∧ p < x n + (prime n / 2 + 1) ^ 2) →
    (a n).Prime

theorem main : H1 → H2 → OMA.R_oeis_a249241_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 60
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a249241_R1_H1_R1_H1_R1_H2_R1
