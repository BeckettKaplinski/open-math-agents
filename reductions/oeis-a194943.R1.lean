import OMAStatements.S_oeis_a194943

-- Reduction oeis-a194943.R1 of A194943: Greatest d such that d*n+b is the least prime in the arithmetic progression k*n+b for some 0 < b < n with gcd(b, n) = 1.
-- Credit: @adavidzh

namespace OMA.R_oeis_a194943_R1
open OMA.S_oeis_a194943
open Filter Real

/-- First half. -/
def H1 : Prop :=
  ∃ (c : ℝ), c ≤ 1 ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * log n ^ 2 * (n.totient : ℝ) / n ≤ a n

/-- Second half. -/
def H2 : Prop :=
  ∃ (c : ℝ), ¬ c ≤ 1 ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * log n ^ 2 * (n.totient : ℝ) / n ≤ a n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a194943.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨c, _hc, hrest⟩
  exact ⟨c, hrest⟩

end OMA.R_oeis_a194943_R1
