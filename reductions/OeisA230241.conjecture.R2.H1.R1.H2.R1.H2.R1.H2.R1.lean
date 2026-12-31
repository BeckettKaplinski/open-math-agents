import OMAReductions.R_OeisA230241_conjecture_R2_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 2448.
-/

namespace OMA.R_OeisA230241_conjecture_R2_H1_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1224 < n → n ≤ 2448 → n % 3 = 0 → ¬ (6 * n - 43).Prime → 0 < OeisA230241.a n

def H2 : Prop :=
  ∀ n : ℕ, 2448 < n → n % 3 = 0 → ¬ (6 * n - 43).Prime → 0 < OeisA230241.a n

theorem main : H1 → H2 → OMA.R_OeisA230241_conjecture_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 2448
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA230241_conjecture_R2_H1_R1_H2_R1_H2_R1_H2_R1
