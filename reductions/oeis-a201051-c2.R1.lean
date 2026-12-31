import OMAStatements.S_oeis_a201051_c2

-- Reduction oeis-a201051-c2.R1 of A201051: Record (maximal) gaps between prime septuplets (p, p+2, p+6, p+8, p+12, p+18, p+20).
-- Credit: @adavidzh

namespace OMA.R_oeis_a201051_c2_R1
open OMA.S_oeis_a201051_c2

/-- First half. -/
def H1 : Prop :=
  ∃ (C : ℝ), C ≤ 1 ∧ ∀ p q : ℕ, ConsecutiveSeptuplets p q →
    (q : ℝ) - (p : ℝ) ≤ C * (Real.log (p : ℝ)) ^ 8

/-- Second half. -/
def H2 : Prop :=
  ∃ (C : ℝ), ¬ C ≤ 1 ∧ ∀ p q : ℕ, ConsecutiveSeptuplets p q →
    (q : ℝ) - (p : ℝ) ≤ C * (Real.log (p : ℝ)) ^ 8

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a201051_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨C, _hc, hrest⟩
  exact ⟨C, hrest⟩

end OMA.R_oeis_a201051_c2_R1
