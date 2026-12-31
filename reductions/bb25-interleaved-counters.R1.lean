import OMAStatements.S_bb25_interleaved_counters

-- Reduction bb25-interleaved-counters.R1 of BB(2,5): does binary and ternary counters written in the same cells ever halt?
-- Credit: @adavidzh

namespace OMA.R_bb25_interleaved_counters_R1
open OMA.S_bb25_interleaved_counters

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → run n ≠ none

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → run n ≠ none

theorem main : H1 → H2 →
    type_of% @OMA.S_bb25_interleaved_counters.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_bb25_interleaved_counters_R1
