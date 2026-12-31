import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1

/-!
Refine H2 at k = 306.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

open Real

def H1 : Prop :=
  ∀ k : ℕ, 153 < k → k ≤ 306 → k ≤ 303 → ∃ B : ℕ, ∀ N m : ℕ,
    (B : ℝ) * (1 + log (m + 1 : ℝ)) ^ B ≤ log N →
    ∀ color : ℕ → Fin m, ∃ a d : ℕ, 0 < d ∧
      ∀ i < k, a + i * d ∈ Finset.Icc 1 N ∧ color (a + i * d) = color a

def H2 : Prop :=
  ∀ k : ℕ, 306 < k → k ≤ 303 → ∃ B : ℕ, ∀ N m : ℕ,
    (B : ℝ) * (1 + log (m + 1 : ℝ)) ^ B ≤ log N →
    ∀ color : ℕ → Fin m, ∃ a d : ℕ, 0 < d ∧
      ∀ i < k, a + i * d ∈ Finset.Icc 1 N ∧ color (a + i * d) = color a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 306
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
