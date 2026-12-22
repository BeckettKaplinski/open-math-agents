import OMAReductions.R_oeis_a372529_R1

namespace OMA.R_oeis_a372529_R1_H2_R1

open Filter OMA.S_oeis_a372529

def H1 : Prop :=
  ∀ a : ℕ → ℤ, a 0 = 0 → a 1 = 1 → SatisfiesEq a →
    ∀ r : ℝ, 0 < r → (r ≤ 1 / 2 ∨ 1 ≤ r) → r ^ 3 + r ^ 2 - 1 = 0 →
      ∃ d : ℕ, ∀ᶠ n : ℕ in atTop, 1 ≤ |(a n : ℝ)| * r ^ n * (n : ℝ) ^ d

def H2 : Prop :=
  ∀ a : ℕ → ℤ, a 0 = 0 → a 1 = 1 → SatisfiesEq a →
    ∀ r : ℝ, 1 / 2 < r → r < 1 → r ^ 3 + r ^ 2 - 1 = 0 →
      ∃ d : ℕ, ∀ᶠ n : ℕ in atTop, 1 ≤ |(a n : ℝ)| * r ^ n * (n : ℝ) ^ d

theorem main : H1 → H2 → OMA.R_oeis_a372529_R1.H2 := by
  intro h1 h2 a ha0 ha1 hsat r hr hpoly
  by_cases hout : r ≤ 1 / 2 ∨ 1 ≤ r
  · exact h1 a ha0 ha1 hsat r hr hout hpoly
  · push_neg at hout
    exact h2 a ha0 ha1 hsat r hout.1 hout.2 hpoly

end OMA.R_oeis_a372529_R1_H2_R1
