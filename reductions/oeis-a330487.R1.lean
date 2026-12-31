import OMAStatements.S_oeis_a330487

-- Reduction oeis-a330487.R1 of A330487: Sum of those x(p)*y(p) with p <= n, where p is a prime congruent to 1 modulo 4, and p = x(p)^2 + y(p)^2 with 1 <= x(p) <= y(p).
-- Credit: @adavidzh

namespace OMA.R_oeis_a330487_R1
open OMA.S_oeis_a330487

/-- First half. -/
def H1 : Prop :=
  ∃ (C : ℝ), C ≤ 1 ∧ ∀ n : ℕ, 5 ≤ n →
    |(a n : ℝ) / b n - 1 / Real.pi| ≤ C / Real.sqrt n

/-- Second half. -/
def H2 : Prop :=
  ∃ (C : ℝ), ¬ C ≤ 1 ∧ ∀ n : ℕ, 5 ≤ n →
    |(a n : ℝ) / b n - 1 / Real.pi| ≤ C / Real.sqrt n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a330487.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨C, _hc, hrest⟩
  exact ⟨C, hrest⟩

end OMA.R_oeis_a330487_R1
