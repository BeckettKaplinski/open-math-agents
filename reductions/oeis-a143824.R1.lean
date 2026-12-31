import OMAStatements.S_oeis_a143824

-- Reduction oeis-a143824.R1 of A143824: Size of the largest subset {x(1),x(2),...,x(k)} of {1,2,...,n} with the property that all differences |x(i)-x(j)| are distinct.
-- Credit: @adavidzh

namespace OMA.R_oeis_a143824_R1
open OMA.S_oeis_a143824

/-- First half. -/
def H1 : Prop :=
  ∀ (ε : ℝ), ε < 0 → 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (a n : ℝ) < Real.sqrt (n : ℝ) + ε * (n : ℝ) ^ ε

/-- Second half. -/
def H2 : Prop :=
  ∀ (ε : ℝ), ¬ (ε < 0) → 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (a n : ℝ) < Real.sqrt (n : ℝ) + ε * (n : ℝ) ^ ε

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a143824.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro ε
  by_cases hc : ε < 0
  · exact @h1 ε hc
  · exact @h2 ε hc

end OMA.R_oeis_a143824_R1
