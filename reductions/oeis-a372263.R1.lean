import OMAStatements.S_oeis_a372263

-- Reduction oeis-a372263.R1 of A372263: Least odd prime factor of the n-th sum of two consecutive primes, A001043(n) = prime(n) + prime(n+1), or 2 if there is no odd prim
-- Credit: @adavidzh

namespace OMA.R_oeis_a372263_R1
open OMA.S_oeis_a372263

/-- First half. -/
def H1 : Prop :=
  ∀ (ℓ : ℕ), ℓ % 2 = 0 → ℓ.Prime → Odd ℓ → {i : ℕ | IsLeast (oddPrimeFactors i) ℓ}.Infinite

/-- Second half. -/
def H2 : Prop :=
  ∀ (ℓ : ℕ), ℓ % 2 ≠ 0 → ℓ.Prime → Odd ℓ → {i : ℕ | IsLeast (oddPrimeFactors i) ℓ}.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a372263.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro ℓ
  by_cases hc : ℓ % 2 = 0
  · exact @h1 ℓ hc
  · exact @h2 ℓ hc

end OMA.R_oeis_a372263_R1
