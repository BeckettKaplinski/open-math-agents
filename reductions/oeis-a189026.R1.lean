import OMAStatements.S_oeis_a189026

-- Reduction oeis-a189026.R1 of A189026: There appear to be at least n primes in the range (x-sqrt(x), x] for all x >= a(n).
-- Credit: @adavidzh

namespace OMA.R_oeis_a189026_R1
open OMA.S_oeis_a189026

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → ∃ X : ℕ, ∀ x : ℕ, X ≤ x → n ≤ primesNear x

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → ∃ X : ℕ, ∀ x : ℕ, X ≤ x → n ≤ primesNear x

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a189026.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a189026_R1
