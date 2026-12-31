import OMAStatements.S_oeis_a338274_c2

-- Reduction oeis-a338274-c2.R1 of A338274: Number of decompositions of 2*n >= 4 into an unordered sum of two primes, n - d and n + d, such that d < sqrt(2*n - 1).
-- Credit: @adavidzh

namespace OMA.R_oeis_a338274_c2_R1
open OMA.S_oeis_a338274_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1353559 < n → 0 < a n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1353559 < n → 0 < a n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a338274_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a338274_c2_R1
