import OMAStatements.S_oeis_a365078

-- Reduction oeis-a365078.R1 of A365078: a(n) is the least divisor (d) of prime(n)# such that prime(n)# / d + 1 is prime where p# denotes the product of all primes <= p.
-- Credit: @adavidzh

namespace OMA.R_oeis_a365078_R1
open OMA.S_oeis_a365078

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → (∃ d : ℕ, goodDiv d n) →
      a365078 n < 2 * nthPrime n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → (∃ d : ℕ, goodDiv d n) →
      a365078 n < 2 * nthPrime n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a365078.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a365078_R1
