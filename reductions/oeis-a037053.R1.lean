import OMAStatements.S_oeis_a037053

-- Reduction oeis-a037053.R1 of A037053: Smallest prime containing exactly n 0's.
-- Credit: @adavidzh

namespace OMA.R_oeis_a037053_R1
open OMA.S_oeis_a037053

/-- First half. -/
def H1 : Prop :=
  ∀ (n p : ℕ), n % 2 = 0 → IsLeastPrimeWithNZeros n p → nonzeroDigits p ≤ 3

/-- Second half. -/
def H2 : Prop :=
  ∀ (n p : ℕ), n % 2 ≠ 0 → IsLeastPrimeWithNZeros n p → nonzeroDigits p ≤ 3

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a037053.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n p
  by_cases hc : n % 2 = 0
  · exact @h1 n p hc
  · exact @h2 n p hc

end OMA.R_oeis_a037053_R1
