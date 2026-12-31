import OMAReductions.R_Erdos950_erdos_950_parts_i_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-!
Bisect H1 band [1, 151] at m = 76.
-/

namespace OMA.R_Erdos950_erdos_950_parts_i_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ 76 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ d : ℕ, 1 ≤ d → d < n →
    d ^ 3 < n ^ 2 → Real.log (n : ℝ) ≤ (4 * (m : ℝ)) * Real.log ((d : ℝ) + 1) →
    (1 - (4 * (m : ℝ))⁻¹) * (d : ℝ) ≤
      Real.log (n : ℝ) * (((Ico (n - d) n).filter Nat.Prime).card : ℝ)

def H2 : Prop :=
  ∀ m : ℕ, 76 < m → m ≤ 151 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ d : ℕ, 1 ≤ d → d < n →
    d ^ 3 < n ^ 2 → Real.log (n : ℝ) ≤ (4 * (m : ℝ)) * Real.log ((d : ℝ) + 1) →
    (1 - (4 * (m : ℝ))⁻¹) * (d : ℝ) ≤
      Real.log (n : ℝ) * (((Ico (n - d) n).filter Nat.Prime).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos950_erdos_950_parts_i_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 76
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos950_erdos_950_parts_i_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
