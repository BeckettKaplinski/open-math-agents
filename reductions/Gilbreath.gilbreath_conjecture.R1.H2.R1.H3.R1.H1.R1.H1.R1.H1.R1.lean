import OMAReductions.R_Gilbreath_gilbreath_conjecture_R1_H2_R1_H3_R1_H1_R1_H1_R1

/-!
Bisect H1 band [8, 158] at n = 83.
-/

namespace OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1

open Gilbreath

def H1 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n ≤ 83 → ∀ j : ℕ, 2 ≤ j → j ≤ 2 ^ (n + 1) →
    Gilbreath.d 1 j ≤ 4 + 2 * ((2 ^ n - 1) / (2 * n))

def H2 : Prop :=
  ∀ n : ℕ, 83 < n → n ≤ 158 → ∀ j : ℕ, 2 ≤ j → j ≤ 2 ^ (n + 1) →
    Gilbreath.d 1 j ≤ 4 + 2 * ((2 ^ n - 1) / (2 * n))

theorem main : H1 → H2 → OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 83
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
