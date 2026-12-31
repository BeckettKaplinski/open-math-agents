import OMAStatements.S_oeis_a372524

-- Reduction oeis-a372524.R1 of A372524: The smallest composite number k that shares exactly n distinct prime factors with sopfr(k), the sum of the primes dividing k, with
-- Credit: @adavidzh

namespace OMA.R_oeis_a372524_R1
open OMA.S_oeis_a372524

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 2 ≤ n → (a n).primeFactors.card = n + 1

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 2 ≤ n → (a n).primeFactors.card = n + 1

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a372524.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a372524_R1
