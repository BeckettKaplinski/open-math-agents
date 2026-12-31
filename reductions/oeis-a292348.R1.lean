import OMAStatements.S_oeis_a292348

-- Reduction oeis-a292348.R1 of A292348: "Pri-most" numbers: the majority of bits in the binary representation of these numbers satisfy the following: complementing this b
-- Credit: @adavidzh

namespace OMA.R_oeis_a292348_R1
open OMA.S_oeis_a292348

/-- First half. -/
def H1 : Prop :=
  { n : ℕ | (IsPriMost n) ∧ n % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { n : ℕ | (IsPriMost n) ∧ n % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a292348.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a292348_R1
