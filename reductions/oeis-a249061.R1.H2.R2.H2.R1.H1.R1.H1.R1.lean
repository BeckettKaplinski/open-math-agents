import OMAReductions.R_oeis_a249061_R1_H2_R2_H2_R1_H1_R1

/-!
Bisect H1 band (999, 1149] at n = 1074.
-/

namespace OMA.R_oeis_a249061_R1_H2_R2_H2_R1_H1_R1_H1_R1

open Filter Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def H1 : Prop :=
  ∀ n : ℕ, 999 < n → n ≤ 1074 → ∃ r ∈ Icc 1 8, (n + r * (r+1) / 2) % 4 = 3 ∧
    ∀ ε : ℝ, 0 < ε → ∃ᶠ t : ℕ in atTop,
      (∑ j ∈ range (t^10), ∑ d ∈ (32*j^2 + (8*r+4)*j + (n + r*(r+1)/2)).divisors
        with t < d, (μ d : ℝ) * Real.log d) ≤ ε * (t : ℝ)^10

def H2 : Prop :=
  ∀ n : ℕ, 1074 < n → n ≤ 1149 → ∃ r ∈ Icc 1 8, (n + r * (r+1) / 2) % 4 = 3 ∧
    ∀ ε : ℝ, 0 < ε → ∃ᶠ t : ℕ in atTop,
      (∑ j ∈ range (t^10), ∑ d ∈ (32*j^2 + (8*r+4)*j + (n + r*(r+1)/2)).divisors
        with t < d, (μ d : ℝ) * Real.log d) ≤ ε * (t : ℝ)^10

theorem main : H1 → H2 → OMA.R_oeis_a249061_R1_H2_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 1074
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a249061_R1_H2_R2_H2_R1_H1_R1_H1_R1
