import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1

/-!
Refine H2 at k = 300.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1

open Filter Real

def H1 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → k ≤ 300 → ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N → (N : ℝ) ≤ A.card * (log (N : ℝ)) ^ 4 →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 300 → ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N → (N : ℝ) ≤ A.card * (log (N : ℝ)) ^ 4 →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 300
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1
