import OMAReductions.R_mo_504693_R2_H2_R1_H1_R1

/-!
Refine H2 at k = 308.
-/

namespace OMA.R_mo_504693_R2_H2_R1_H1_R1_H2_R1

open OMA.S_mo_504693 (IsCototient)

def H1 : Prop :=
  ∀ k : ℕ, 154 < k → k ≤ 308 → k ≤ 304 → ∃ x : ℕ, ∀ i : ℕ, i < k → ¬ IsCototient (2 * (x + i + 1))

def H2 : Prop :=
  ∀ k : ℕ, 308 < k → k ≤ 304 → ∃ x : ℕ, ∀ i : ℕ, i < k → ¬ IsCototient (2 * (x + i + 1))

theorem main : H1 → H2 → OMA.R_mo_504693_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 308
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_mo_504693_R2_H2_R1_H1_R1_H2_R1
