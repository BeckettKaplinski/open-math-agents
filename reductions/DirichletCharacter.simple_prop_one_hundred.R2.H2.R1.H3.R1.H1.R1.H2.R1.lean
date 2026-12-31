import OMAReductions.R_DirichletCharacter_simple_prop_one_hundred_R2_H2_R1_H3_R1_H1_R1

/-!
Refine H2 at M = 300.
-/

namespace OMA.R_DirichletCharacter_simple_prop_one_hundred_R2_H2_R1_H3_R1_H1_R1_H2_R1

open ZetaZeros

def H1 : Prop :=
  ∀ M : ℕ, 150 < M → M ≤ 300 → M ≤ 300 → ∀ [NeZero M], 3 ≤ M → ∀ (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
    χ ≠ 1 → Differentiable ℂ χ.LFunction →
    ∀ k : ℕ, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ T : ℝ, (N₀ : ℝ) ≤ T →
      (k + 1) * N χ.LFunction T (2 * T) ≤ (k + 2) * Ns χ.LFunction T (2 * T)

def H2 : Prop :=
  ∀ M : ℕ, 300 < M → M ≤ 300 → ∀ [NeZero M], 3 ≤ M → ∀ (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
    χ ≠ 1 → Differentiable ℂ χ.LFunction →
    ∀ k : ℕ, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ T : ℝ, (N₀ : ℝ) ≤ T →
      (k + 1) * N χ.LFunction T (2 * T) ≤ (k + 2) * Ns χ.LFunction T (2 * T)

theorem main : H1 → H2 → OMA.R_DirichletCharacter_simple_prop_one_hundred_R2_H2_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 M hlo
  by_cases h : M ≤ 300
  · exact h1 M hlo h
  · exact h2 M (Nat.lt_of_not_ge h)

end OMA.R_DirichletCharacter_simple_prop_one_hundred_R2_H2_R1_H3_R1_H1_R1_H2_R1
