import OMAStatements.S_oeis_a084727

-- Reduction oeis-a084727.R1 of A084727: Primes arising in A084726.
-- Credit: @adavidzh

namespace OMA.R_oeis_a084727_R1
open OMA.S_oeis_a084727
open Classical in

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → ∃ p : ℕ, a n = some p

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → ∃ p : ℕ, a n = some p

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a084727.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a084727_R1
