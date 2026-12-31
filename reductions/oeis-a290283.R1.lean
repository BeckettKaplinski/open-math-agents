import OMAStatements.S_oeis_a290283

-- Reduction oeis-a290283.R1 of A290283: Primes p such that A215458(p) is prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a290283_R1
open OMA.S_oeis_a290283

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (p.Prime ∧ Prime (b p)) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (p.Prime ∧ Prime (b p)) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a290283.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a290283_R1
