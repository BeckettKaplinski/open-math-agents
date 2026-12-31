import OMAReductions.R_mo_366052_R2_H2_R1_H1_R1

/-!
Bisect H1 at k = 75.
-/

namespace OMA.R_mo_366052_R2_H2_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 75 → ∀ (p a : Fin k → ℕ), Function.Injective p →
    (∀ i, (p i).Prime ∧ Odd (p i)) → (∃ i, p i = 11) →
    11 * ∏ i, (p i ^ (2 * a i + 1) + 1) / (p i + 1) ≠ 7 * ∏ i, p i ^ (2 * a i)

def H2 : Prop :=
  ∀ k : ℕ, 75 < k → k ≤ 150 → ∀ (p a : Fin k → ℕ), Function.Injective p →
    (∀ i, (p i).Prime ∧ Odd (p i)) → (∃ i, p i = 11) →
    11 * ∏ i, (p i ^ (2 * a i + 1) + 1) / (p i + 1) ≠ 7 * ∏ i, p i ^ (2 * a i)

theorem main : H1 → H2 → OMA.R_mo_366052_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 75
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_366052_R2_H2_R1_H1_R1_H1_R1
