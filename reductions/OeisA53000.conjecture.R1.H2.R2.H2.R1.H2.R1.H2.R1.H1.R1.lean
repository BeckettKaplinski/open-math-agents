import OMAReductions.R_OeisA53000_conjecture_R1_H2_R2_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (200600, 5744662946] at n = 2872431773.
-/

namespace OMA.R_OeisA53000_conjecture_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, 200600 < n → n ≤ 2872431773 → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p ≤ n ^ 2 + 1854

def H2 : Prop :=
  ∀ n : ℕ, 2872431773 < n → n ≤ 5744662946 → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p ≤ n ^ 2 + 1854

theorem main : H1 → H2 → OMA.R_OeisA53000_conjecture_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 2872431773
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA53000_conjecture_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1
