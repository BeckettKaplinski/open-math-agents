import OMAReductions.R_wp_margulis_R2_H2_R1_H2_R1_H1_R1

/-!
Refine H2 at k = 300.
-/

namespace OMA.R_wp_margulis_R2_H2_R1_H2_R1_H1_R1_H2_R1

open MeasureTheory OMA.S_wp_margulis Set

def H1 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → k ≤ 300 → 4 ≤ k → ∀ μ : @Measure (LatticeSpace k) (borel _),
    IsProbabilityMeasure μ →
    (∀ a : SL k, IsPositiveDiagonal a → LeftInvariant μ a) →
    CartanErgodic μ →
    (∀ x : LatticeSpace k, μ {y | ∃ a : SL k, IsPositiveDiagonal a ∧ a • x = y} = 0) →
    IsHomogeneous μ

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 300 → 4 ≤ k → ∀ μ : @Measure (LatticeSpace k) (borel _),
    IsProbabilityMeasure μ →
    (∀ a : SL k, IsPositiveDiagonal a → LeftInvariant μ a) →
    CartanErgodic μ →
    (∀ x : LatticeSpace k, μ {y | ∃ a : SL k, IsPositiveDiagonal a ∧ a • x = y} = 0) →
    IsHomogeneous μ

theorem main : H1 → H2 → OMA.R_wp_margulis_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 300
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_wp_margulis_R2_H2_R1_H2_R1_H1_R1_H2_R1
