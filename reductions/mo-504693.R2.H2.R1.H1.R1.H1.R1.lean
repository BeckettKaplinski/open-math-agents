import OMAReductions.R_mo_504693_R2_H2_R1_H1_R1

/-!
Bisect H1 band [4, 154] at k = 79.
-/

namespace OMA.R_mo_504693_R2_H2_R1_H1_R1_H1_R1

open OMA.S_mo_504693 (IsCototient)

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 79 → ∃ x : ℕ, ∀ i : ℕ, i < k → ¬ IsCototient (2 * (x + i + 1))

def H2 : Prop :=
  ∀ k : ℕ, 79 < k → k ≤ 154 → ∃ x : ℕ, ∀ i : ℕ, i < k → ¬ IsCototient (2 * (x + i + 1))

theorem main : H1 → H2 → OMA.R_mo_504693_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 79
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_504693_R2_H2_R1_H1_R1_H1_R1
