import OMAStatements.S_oeis_a108219

-- Reduction oeis-a108219.R1 of A108219: Numbers n such that A001414(n) is a golden semiprime, where A001414 is the sum of primes dividing n (with repetition).
-- Credit: @adavidzh

namespace OMA.R_oeis_a108219_R1
open OMA.S_oeis_a108219

/-- First half. -/
def H1 : Prop :=
  { n : ℕ | (IsGoldenSemiprime (sopfr n) ∧ IsGoldenSemiprime (sopfr (n + 1))) ∧ n % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { n : ℕ | (IsGoldenSemiprime (sopfr n) ∧ IsGoldenSemiprime (sopfr (n + 1))) ∧ n % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a108219.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a108219_R1
