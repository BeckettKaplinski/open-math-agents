import OMAStatements.S_oeis_a289258

-- Reduction oeis-a289258.R1 of A289258: Prime factors of numbers in A289257.
-- Credit: @adavidzh

namespace OMA.R_oeis_a289258_R1
open OMA.S_oeis_a289258

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (p.Prime ∧ ∃ k, InA289257 k ∧ p ∣ k) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (p.Prime ∧ ∃ k, InA289257 k ∧ p ∣ k) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a289258.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a289258_R1
