import OMAStatements.S_oeis_a218333

-- Reduction oeis-a218333.R1 of A218333: The index of the smallest n-isolated prime p such that p/n is not between 2 and 3 and not between the smaller and greater primes o
-- Credit: @adavidzh

namespace OMA.R_oeis_a218333_R1
open OMA.S_oeis_a218333

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 2 ≤ n → ∃ p : ℕ,
    IsLeast {r : ℕ | Qualifies n r} p ∧ ∃ q < p, Isolated n q

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 2 ≤ n → ∃ p : ℕ,
    IsLeast {r : ℕ | Qualifies n r} p ∧ ∃ q < p, Isolated n q

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a218333.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a218333_R1
