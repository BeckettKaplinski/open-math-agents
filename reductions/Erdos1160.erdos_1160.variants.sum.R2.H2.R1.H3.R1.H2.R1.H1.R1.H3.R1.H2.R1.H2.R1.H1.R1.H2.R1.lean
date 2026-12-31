import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1

/-!
Refine H2 at s = 300.
-/

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1

open CategoryTheory

def H1 : Prop :=
  ∀ s : ℕ, 150 < s → s ≤ 300 → s ≤ 300 → Even s → (∀ k : ℕ, s ≠ 2 ^ k) →
    ∀ (G₁ G₂ G₃ : Type) [Group G₁] [Group G₂] [Group G₃]
      [Finite G₁] [Finite G₂] [Finite G₃]
      [IsSimpleGroup G₁] [IsSimpleGroup G₂] [IsSimpleGroup G₃],
      Nat.card G₁ = s → Nat.card G₂ = s → Nat.card G₃ = s →
      ¬ IsMulCommutative G₁ → ¬ IsMulCommutative G₂ → ¬ IsMulCommutative G₃ →
      Nonempty (G₁ ≃* G₂) ∨ Nonempty (G₁ ≃* G₃) ∨ Nonempty (G₂ ≃* G₃)

def H2 : Prop :=
  ∀ s : ℕ, 300 < s → s ≤ 300 → Even s → (∀ k : ℕ, s ≠ 2 ^ k) →
    ∀ (G₁ G₂ G₃ : Type) [Group G₁] [Group G₂] [Group G₃]
      [Finite G₁] [Finite G₂] [Finite G₃]
      [IsSimpleGroup G₁] [IsSimpleGroup G₂] [IsSimpleGroup G₃],
      Nat.card G₁ = s → Nat.card G₂ = s → Nat.card G₃ = s →
      ¬ IsMulCommutative G₁ → ¬ IsMulCommutative G₂ → ¬ IsMulCommutative G₃ →
      Nonempty (G₁ ≃* G₂) ∨ Nonempty (G₁ ≃* G₃) ∨ Nonempty (G₂ ≃* G₃)

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 s hlo
  by_cases h : s ≤ 300
  · exact h1 s hlo h
  · exact h2 s (Nat.lt_of_not_ge h)

end OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
