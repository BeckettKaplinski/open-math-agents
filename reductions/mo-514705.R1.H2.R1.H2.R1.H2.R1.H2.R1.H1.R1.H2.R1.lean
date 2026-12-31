import OMAReductions.R_mo_514705_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-!
Refine H2 at n = 300.
-/

namespace OMA.R_mo_514705_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ n m : ℕ, 150 < n → n ≤ 300 → n ≤ 300 → ∀ (F : Finset (Finset (Fin n))) (x : Fin n → ℝ), 2 ≤ m →
    (∃ U ∈ F, m + 5 ≤ U.card ∧ (∀ A ∈ F, A ⊆ U) ∧
      ∃ C ⊆ U, C ∉ F ∧ m + 2 * (U \ C).card < U.card) → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) → (∀ T ∈ F, ∀ k ∈ T, ¬ (∀ A ∈ F, k ∉ A → ∀ B ∈ F, k ∉ B → A ∪ T = B ∪ T → A = B)) →
    (∃ A ∈ F, ∃ B ∈ F, A ∩ B ∉ F) → (∀ i, 0 ≤ x i) → ∃ k : Fin n,
      (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
        ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i

def H2 : Prop :=
  ∀ n m : ℕ, 300 < n → n ≤ 300 → ∀ (F : Finset (Finset (Fin n))) (x : Fin n → ℝ), 2 ≤ m →
    (∃ U ∈ F, m + 5 ≤ U.card ∧ (∀ A ∈ F, A ⊆ U) ∧
      ∃ C ⊆ U, C ∉ F ∧ m + 2 * (U \ C).card < U.card) → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) → (∀ T ∈ F, ∀ k ∈ T, ¬ (∀ A ∈ F, k ∉ A → ∀ B ∈ F, k ∉ B → A ∪ T = B ∪ T → A = B)) →
    (∃ A ∈ F, ∃ B ∈ F, A ∩ B ∉ F) → (∀ i, 0 ≤ x i) → ∃ k : Fin n,
      (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
        ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i

theorem main : H1 → H2 → OMA.R_mo_514705_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n m hlo
  by_cases h : n ≤ 300
  · exact h1 n m hlo h
  · exact h2 n m (Nat.lt_of_not_ge h)

end OMA.R_mo_514705_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
