import OMAStatements.S_oeis_a273217

-- Reduction oeis-a273217.R1 of A273217: Initial members of prime 10-tuplets (p, p + 4, p + 6, p + 10, p + 16, p + 18, p + 24, p + 28, p + 30, p + 34).
-- Credit: @adavidzh

namespace OMA.R_oeis_a273217_R1
open OMA.S_oeis_a273217

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (∀ d ∈ offsets, (p + d).Prime) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (∀ d ∈ offsets, (p + d).Prime) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a273217.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a273217_R1
