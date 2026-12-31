import OMAStatements.S_oeis_a389676

-- Reduction oeis-a389676.R1 of A389676: a(n) = Min_{0<i<n} (prime(n-i) + prime(n+i)).
-- Credit: @adavidzh

namespace OMA.R_oeis_a389676_R1
open OMA.S_oeis_a389676

/-- First half. -/
def H1 : Prop :=
  ∀ (N : ℕ), N % 2 = 0 → ∃ n : ℕ, 2 ≤ n ∧
      ∀ i : ℕ, 0 < i → i < n →
        2 * nthPrime n + N < nthPrime (n - i) + nthPrime (n + i)

/-- Second half. -/
def H2 : Prop :=
  ∀ (N : ℕ), N % 2 ≠ 0 → ∃ n : ℕ, 2 ≤ n ∧
      ∀ i : ℕ, 0 < i → i < n →
        2 * nthPrime n + N < nthPrime (n - i) + nthPrime (n + i)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a389676.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro N
  by_cases hc : N % 2 = 0
  · exact @h1 N hc
  · exact @h2 N hc

end OMA.R_oeis_a389676_R1
