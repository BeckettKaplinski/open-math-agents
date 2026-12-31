import OMAStatements.S_oeis_a078797

-- Reduction oeis-a078797.R1 of A078797: Sum of square displacements over all self-avoiding n-step walks on a square lattice with the first step specified. Numerator of me
-- Credit: @adavidzh

namespace OMA.R_oeis_a078797_R1
open OMA.S_oeis_a078797

/-- First half. -/
def H1 : Prop :=
  ∃ (A : ℝ), A ≤ 1 ∧ 0 < A ∧ Filter.Tendsto
      (fun n : ℕ => (total n : ℝ) / ((endpoints n).length * (n : ℝ) ^ (3 / 2 : ℝ)))
      Filter.atTop (nhds A)

/-- Second half. -/
def H2 : Prop :=
  ∃ (A : ℝ), ¬ A ≤ 1 ∧ 0 < A ∧ Filter.Tendsto
      (fun n : ℕ => (total n : ℝ) / ((endpoints n).length * (n : ℝ) ^ (3 / 2 : ℝ)))
      Filter.atTop (nhds A)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a078797.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨A, _hc, hrest⟩
  exact ⟨A, hrest⟩

end OMA.R_oeis_a078797_R1
