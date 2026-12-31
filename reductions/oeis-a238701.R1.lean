import OMAStatements.S_oeis_a238701

-- Reduction oeis-a238701.R1 of A238701: Number of primes p < n with q = floor((n-p)/4) and q^2 - 2 both prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a238701_R1
open OMA.S_oeis_a238701

/-- First half. -/
def H1 : Prop :=
  ∀ (m n : ℕ), m % 2 = 0 → 0 < m → 2 * m + 1 < n → ((m = 1 ∧ 2 ∣ n) ∨ (m = 3 ∧ n % 6 ≠ 1) ∨ m = 2 ∨ 4 ≤ m) →
    ∃ p q : ℕ, p.Prime ∧ p < n ∧ q = (n - p) / m ∧ q.Prime ∧ (q ^ 2 - 2).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (m n : ℕ), m % 2 ≠ 0 → 0 < m → 2 * m + 1 < n → ((m = 1 ∧ 2 ∣ n) ∨ (m = 3 ∧ n % 6 ≠ 1) ∨ m = 2 ∨ 4 ≤ m) →
    ∃ p q : ℕ, p.Prime ∧ p < n ∧ q = (n - p) / m ∧ q.Prime ∧ (q ^ 2 - 2).Prime

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a238701.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m n
  by_cases hc : m % 2 = 0
  · exact @h1 m n hc
  · exact @h2 m n hc

end OMA.R_oeis_a238701_R1
