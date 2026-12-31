import OMAStatements.S_oeis_a283204

-- Reduction oeis-a283204.R1 of A283204: Numbers of the form x^2 + y^2 with x and y integers such that x + 2*y is a square.
-- Credit: @adavidzh

namespace OMA.R_oeis_a283204_R1
open OMA.S_oeis_a283204

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → ∃ u v : ℕ, InSeq u ∧ InSeq v ∧ n = u + v

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → ∃ u v : ℕ, InSeq u ∧ InSeq v ∧ n = u + v

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a283204.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a283204_R1
