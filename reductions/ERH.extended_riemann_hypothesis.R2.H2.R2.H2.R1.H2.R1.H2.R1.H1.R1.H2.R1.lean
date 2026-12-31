import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1

/-!
Refine H2 at q = 300.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ q : ℕ, 150 < q → q ≤ 300 → q ≤ 300 → ∀ [NeZero q], 3 ≤ q → ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 0 ≤ s.im → χ.LFunction s ≠ 0

def H2 : Prop :=
  ∀ q : ℕ, 300 < q → q ≤ 300 → ∀ [NeZero q], 3 ≤ q → ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 0 ≤ s.im → χ.LFunction s ≠ 0

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 q hlo
  by_cases h : q ≤ 300
  · exact h1 q hlo h
  · exact h2 q (Nat.lt_of_not_ge h)

end OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
