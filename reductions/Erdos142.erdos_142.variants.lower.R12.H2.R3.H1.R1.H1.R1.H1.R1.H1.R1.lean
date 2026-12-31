import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R1_H1_R1_H1_R1

/-!
Bisect H1 band [4, 154] at k = 79.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R1_H1_R1_H1_R1_H1_R1

open Erdos142 Real

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 79 → ¬ Nat.Prime k →
    Summable (fun j : ℕ ↦ ((j : ℝ) + 1) ^ 2 * (r k (2 ^ (j + 1)) : ℝ) / 2 ^ j)

def H2 : Prop :=
  ∀ k : ℕ, 79 < k → k ≤ 154 → ¬ Nat.Prime k →
    Summable (fun j : ℕ ↦ ((j : ℝ) + 1) ^ 2 * (r k (2 ^ (j + 1)) : ℝ) / 2 ^ j)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 79
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R1_H1_R1_H1_R1_H1_R1
