import OMAStatements.S_oeis_a263466

-- Reduction oeis-a263466.R1 of A263466: Least k such that prime(n) is the smallest prime p for which k^2 + p^2 is also prime, or 0 if none.
-- Credit: @adavidzh

namespace OMA.R_oeis_a263466_R1
open OMA.S_oeis_a263466

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → 0 < k → Even k → ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (k ^ 2 + p ^ 2)

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → 0 < k → Even k → ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (k ^ 2 + p ^ 2)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a263466.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_oeis_a263466_R1
