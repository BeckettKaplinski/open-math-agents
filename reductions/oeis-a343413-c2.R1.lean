import OMAStatements.S_oeis_a343413_c2

-- Reduction oeis-a343413-c2.R1 of A343413: Primes p such that 2*p+1+A001414(p+1) is prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a343413_c2_R1
open OMA.S_oeis_a343413_c2

/-- First half. -/
def H1 : Prop :=
  { q : ℕ | (q.Prime ∧ (6 * q - 1).Prime ∧ (13 * q + 4).Prime) ∧ q % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { q : ℕ | (q.Prime ∧ (6 * q - 1).Prime ∧ (13 * q + 4).Prime) ∧ q % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a343413_c2.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a343413_c2_R1
