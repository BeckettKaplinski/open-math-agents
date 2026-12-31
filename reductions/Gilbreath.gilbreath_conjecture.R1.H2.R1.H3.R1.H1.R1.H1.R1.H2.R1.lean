import OMAReductions.R_Gilbreath_gilbreath_conjecture_R1_H2_R1_H3_R1_H1_R1_H1_R1

/-!
Refine H2 at n = 316.
-/

namespace OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1

open Gilbreath

def H1 : Prop :=
  ∀ n : ℕ, 158 < n → n ≤ 316 → n ≤ 308 → ∀ j : ℕ, 2 ≤ j → j ≤ 2 ^ (n + 1) →
    Gilbreath.d 1 j ≤ 4 + 2 * ((2 ^ n - 1) / (2 * n))

def H2 : Prop :=
  ∀ n : ℕ, 316 < n → n ≤ 308 → ∀ j : ℕ, 2 ≤ j → j ≤ 2 ^ (n + 1) →
    Gilbreath.d 1 j ≤ 4 + 2 * ((2 ^ n - 1) / (2 * n))

theorem main : H1 → H2 → OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 316
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
