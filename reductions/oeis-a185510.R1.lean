import OMAStatements.S_oeis_a185510

-- Reduction oeis-a185510.R1 of A185510: Array of primes in the natural number array A000027, by antidiagonals.
-- Credit: @adavidzh

namespace OMA.R_oeis_a185510_R1
open OMA.S_oeis_a185510

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → {k : ℕ | 1 ≤ k ∧ (T n k).Prime}.Infinite

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → {k : ℕ | 1 ≤ k ∧ (T n k).Prime}.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a185510.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a185510_R1
