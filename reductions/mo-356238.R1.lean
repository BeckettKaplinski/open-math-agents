import OMAStatements.S_mo_356238

-- Reduction mo-356238.R1 of Another generalization of the Gauss circle problem
-- Credit: @adavidzh

namespace OMA.R_mo_356238_R1
open OMA.S_mo_356238

/-- First half. -/
def H1 : Prop :=
  ∀ (a b c d : ℝ), a < 0 → |a * d - b * c| = 1 →
    ∀ ε : ℝ, 0 < ε → ∃ C R : ℝ, 0 < C ∧ ∀ X : ℝ, R ≤ X →
      |(latticeCount a b c d X : ℝ) - Real.pi * X| ≤ C * X ^ (1 / 4 + ε)

/-- Second half. -/
def H2 : Prop :=
  ∀ (a b c d : ℝ), ¬ (a < 0) → |a * d - b * c| = 1 →
    ∀ ε : ℝ, 0 < ε → ∃ C R : ℝ, 0 < C ∧ ∀ X : ℝ, R ≤ X →
      |(latticeCount a b c d X : ℝ) - Real.pi * X| ≤ C * X ^ (1 / 4 + ε)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_356238.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro a b c d
  by_cases hc : a < 0
  · exact @h1 a b c d hc
  · exact @h2 a b c d hc

end OMA.R_mo_356238_R1
