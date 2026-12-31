import OMAStatements.S_arxiv_2108_10953

-- Reduction arxiv-2108.10953.R1 of Heights of Rational Points on Mordell Curves
-- Credit: @adavidzh

namespace OMA.R_arxiv_2108_10953_R1
open OMA.S_arxiv_2108_10953
open Filter

/-- First half. -/
def H1 : Prop :=
  ∀ (ε : ℝ), ε < 0 → 0 < ε →
      Tendsto (fun B : ℕ => ((boundedTwists B ∩ {d | HasHeightBound d ε}).ncard : ℝ) /
        ((boundedTwists B).ncard : ℝ)) atTop (nhds 1)

/-- Second half. -/
def H2 : Prop :=
  ∀ (ε : ℝ), ¬ (ε < 0) → 0 < ε →
      Tendsto (fun B : ℕ => ((boundedTwists B ∩ {d | HasHeightBound d ε}).ncard : ℝ) /
        ((boundedTwists B).ncard : ℝ)) atTop (nhds 1)

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2108_10953.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro ε
  by_cases hc : ε < 0
  · exact @h1 ε hc
  · exact @h2 ε hc

end OMA.R_arxiv_2108_10953_R1
