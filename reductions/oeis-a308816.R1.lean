import OMAStatements.S_oeis_a308816

-- Reduction oeis-a308816.R1 of A308816: Primes r such that there exist primes p, q with p^2 - 2*q^2 = r.
-- Credit: @adavidzh

namespace OMA.R_oeis_a308816_R1
open OMA.S_oeis_a308816

/-- First half. -/
def H1 : Prop :=
  ∀ (q : ℕ), q % 2 = 0 → q.Prime →
      {p : ℕ | p.Prime ∧ 2 * q ^ 2 < p ^ 2 ∧ (p ^ 2 - 2 * q ^ 2).Prime}.Infinite

/-- Second half. -/
def H2 : Prop :=
  ∀ (q : ℕ), q % 2 ≠ 0 → q.Prime →
      {p : ℕ | p.Prime ∧ 2 * q ^ 2 < p ^ 2 ∧ (p ^ 2 - 2 * q ^ 2).Prime}.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a308816.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro q
  by_cases hc : q % 2 = 0
  · exact @h1 q hc
  · exact @h2 q hc

end OMA.R_oeis_a308816_R1
