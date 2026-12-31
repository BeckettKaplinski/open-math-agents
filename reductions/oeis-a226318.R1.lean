import OMAStatements.S_oeis_a226318

-- Reduction oeis-a226318.R1 of A226318: Positive integers n with p{n+1}-pn = 2 and p{n+3}-p{n+2} = 2, where p_k denotes the k-th prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a226318_R1
open OMA.S_oeis_a226318

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ) (d : ℕ → ℕ), k % 2 = 0 → (∀ j : ℕ, 1 ≤ j → j ≤ k → 0 < d j ∧ Even (d j)) →
    Set.Infinite {n : ℕ | 0 < n ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ k → pr (n + 2 * j - 1) = pr (n + 2 * j - 2) + d j}

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ) (d : ℕ → ℕ), k % 2 ≠ 0 → (∀ j : ℕ, 1 ≤ j → j ≤ k → 0 < d j ∧ Even (d j)) →
    Set.Infinite {n : ℕ | 0 < n ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ k → pr (n + 2 * j - 1) = pr (n + 2 * j - 2) + d j}

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a226318.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k d
  by_cases hc : k % 2 = 0
  · exact @h1 k d hc
  · exact @h2 k d hc

end OMA.R_oeis_a226318_R1
