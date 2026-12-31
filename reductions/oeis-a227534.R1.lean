import OMAStatements.S_oeis_a227534

-- Reduction oeis-a227534.R1 of A227534: Even numbers n such that the least e with n^e a totient is a new record.
-- Credit: @adavidzh

namespace OMA.R_oeis_a227534_R1
open OMA.S_oeis_a227534

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → IsTerm n → n ≠ 2 → ∃ p : ℕ, p.Prime ∧ n = 2 * p

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → IsTerm n → n ≠ 2 → ∃ p : ℕ, p.Prime ∧ n = 2 * p

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a227534.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a227534_R1
