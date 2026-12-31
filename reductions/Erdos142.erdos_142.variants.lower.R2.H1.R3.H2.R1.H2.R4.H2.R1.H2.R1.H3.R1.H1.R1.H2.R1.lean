import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H2_R4_H2_R1_H2_R1_H3_R1_H1_R1

/-!
Refine H2 at k = 312.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H2_R4_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1

open Filter Real Finset

def H1 : Prop :=
  ∀ k : ℕ, 156 < k → k ≤ 312 → k ≤ 306 → ∃ A c C : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ j : ℕ in Filter.atTop,
    (Erdos142.r k (2 ^ j) : ℝ) ≤ C * (2 : ℝ) ^ j * Real.exp (-c * Real.log (j : ℝ) ^ A)

def H2 : Prop :=
  ∀ k : ℕ, 312 < k → k ≤ 306 → ∃ A c C : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ j : ℕ in Filter.atTop,
    (Erdos142.r k (2 ^ j) : ℝ) ≤ C * (2 : ℝ) ^ j * Real.exp (-c * Real.log (j : ℝ) ^ A)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H2_R4_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 312
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H2_R4_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
