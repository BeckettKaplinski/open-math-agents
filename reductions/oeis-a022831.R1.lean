import OMAStatements.S_oeis_a022831

-- Reduction oeis-a022831.R1 of A022831: a(n) = c(1)p(1) + ... + c(n)p(n), where c(i) = 1 if a(i-1) <= p(i) and c(i) = -1 if a(i-1) > p(i), for i = 1,...,n (p(i) = primes)
-- Credit: @adavidzh

namespace OMA.R_oeis_a022831_R1
open OMA.S_oeis_a022831

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℤ), m < 0 → {n : ℕ | a n = m}.Finite

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℤ), ¬ (m < 0) → {n : ℕ | a n = m}.Finite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a022831.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m < 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_oeis_a022831_R1
