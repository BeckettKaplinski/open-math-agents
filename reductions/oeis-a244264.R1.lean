import OMAStatements.S_oeis_a244264

-- Reduction oeis-a244264.R1 of A244264: Positive integers n such that all the gaps prime(n+i+1) - prime(n+i) (i = 0..7) are powers of two.
-- Credit: @adavidzh

namespace OMA.R_oeis_a244264_R1
open OMA.S_oeis_a244264

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → 0 < m →
    Set.Infinite {n : ℕ | 0 < n ∧ ∀ i < m, ∃ k : ℕ, primeGapAt (n + i) = 2 ^ k}

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → 0 < m →
    Set.Infinite {n : ℕ | 0 < n ∧ ∀ i < m, ∃ k : ℕ, primeGapAt (n + i) = 2 ^ k}

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a244264.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_oeis_a244264_R1
