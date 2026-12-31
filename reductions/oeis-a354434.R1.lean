import OMAStatements.S_oeis_a354434

-- Reduction oeis-a354434.R1 of A354434: a(1) = 1; for n > 1, a(n) is the smallest unused square spiral number such that a(n) shares a factor with all existing numbers in 
-- Credit: @adavidzh

namespace OMA.R_oeis_a354434_R1
open OMA.S_oeis_a354434

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → 0 < m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → 0 < m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a354434.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_oeis_a354434_R1
