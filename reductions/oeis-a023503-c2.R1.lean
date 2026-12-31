import OMAStatements.S_oeis_a023503_c2

-- Reduction oeis-a023503-c2.R1 of A023503: Greatest prime divisor of prime(n) - 1.
-- Credit: @adavidzh

namespace OMA.R_oeis_a023503_c2_R1
open OMA.S_oeis_a023503_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (q : ℕ), q % 2 = 0 → q.Prime → ∃ p : ℕ, p.Prime ∧ IsGpf q (p - 1)

/-- Second half. -/
def H2 : Prop :=
  ∀ (q : ℕ), q % 2 ≠ 0 → q.Prime → ∃ p : ℕ, p.Prime ∧ IsGpf q (p - 1)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a023503_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro q
  by_cases hc : q % 2 = 0
  · exact @h1 q hc
  · exact @h2 q hc

end OMA.R_oeis_a023503_c2_R1
