import OMAStatements.S_oeis_a274123

-- Reduction oeis-a274123.R1 of A274123: Let F(g,p) be the frequency of g up to the prime nextprime(p+1). F(g,pi) is a record for some prime pi and F(g, p(i+1)) is a new r
-- Credit: @adavidzh

namespace OMA.R_oeis_a274123_R1
open OMA.S_oeis_a274123

/-- First half. -/
def H1 : Prop :=
  ∃ (N : ℕ), N % 2 = 0 ∧ ∀ p : ℕ, N ≤ p → p.Prime → ∀ g : ℕ, gapCount g p ≤ gapCount 6 p

/-- Second half. -/
def H2 : Prop :=
  ∃ (N : ℕ), N % 2 ≠ 0 ∧ ∀ p : ℕ, N ≤ p → p.Prime → ∀ g : ℕ, gapCount g p ≤ gapCount 6 p

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a274123.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨N, _hc, hrest⟩
  exact ⟨N, hrest⟩

end OMA.R_oeis_a274123_R1
