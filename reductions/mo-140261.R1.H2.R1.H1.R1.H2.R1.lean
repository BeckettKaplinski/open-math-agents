import OMAReductions.R_mo_140261_R1_H2_R1_H1_R1

/-!
Refine H2 at n = 300.
-/

namespace OMA.R_mo_140261_R1_H2_R1_H1_R1_H2_R1

open OMA.S_mo_140261
open scoped BigOperators

def H1 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → n ≤ 300 → ∀ (a : ℤ), 6 ≤ n → a < 0 →
    0 < (a : ℝ) + ∑ i ∈ Finset.range n, f i 0 →
    ¬ ∃ m : ℤ, f (n + 1) (a : ℝ) = (m : ℝ)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 300 → ∀ (a : ℤ), 6 ≤ n → a < 0 →
    0 < (a : ℝ) + ∑ i ∈ Finset.range n, f i 0 →
    ¬ ∃ m : ℤ, f (n + 1) (a : ℝ) = (m : ℝ)

theorem main : H1 → H2 → OMA.R_mo_140261_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 300
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_140261_R1_H2_R1_H1_R1_H2_R1
