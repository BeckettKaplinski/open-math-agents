import OMAStatements.S_oeis_a230227

-- Reduction oeis-a230227.R1 of A230227: Primes p with 3*p - 10 also prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a230227_R1
open OMA.S_oeis_a230227

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 4 < n → n ≠ 76 → ∃ p q : ℕ, IsTerm p ∧ IsTerm q ∧ 2 * n = p + q

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 4 < n → n ≠ 76 → ∃ p q : ℕ, IsTerm p ∧ IsTerm q ∧ 2 * n = p + q

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a230227.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a230227_R1
