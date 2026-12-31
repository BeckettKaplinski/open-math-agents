import OMAReductions.R_OeisA217785_conjecture_2_R1_H2_R1_H1_R1

/-!
Refine H2 at n = 300.
-/

namespace OMA.R_OeisA217785_conjecture_2_R1_H2_R1_H1_R1_H2_R1

open OeisA217785

def H1 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → n ≤ 300 → 2 ≤ n →
    ∃ s : ℕ, n < s ∧ s < 12 * n ^ 2 ∧ Nat.Prime (polyP n s)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 300 → 2 ≤ n →
    ∃ s : ℕ, n < s ∧ s < 12 * n ^ 2 ∧ Nat.Prime (polyP n s)

theorem main : H1 → H2 → OMA.R_OeisA217785_conjecture_2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 300
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA217785_conjecture_2_R1_H2_R1_H1_R1_H2_R1
