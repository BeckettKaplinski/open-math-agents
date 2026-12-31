import OMAStatements.S_oeis_a355323

-- Reduction oeis-a355323.R1 of A355323: Numbers k such that A007063(k) = A356026(k).
-- Credit: @adavidzh

namespace OMA.R_oeis_a355323_R1
open OMA.S_oeis_a355323

/-- First half. -/
def H1 : Prop :=
  { n : ℕ | (row false n n = row true n n) ∧ n % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { n : ℕ | (row false n n = row true n n) ∧ n % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a355323.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a355323_R1
