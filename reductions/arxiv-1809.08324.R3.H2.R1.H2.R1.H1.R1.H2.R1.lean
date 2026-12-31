import OMAReductions.R_arxiv_1809_08324_R3_H2_R1_H2_R1_H1_R1

/-!
Refine H2 at k = 300.
-/

namespace OMA.R_arxiv_1809_08324_R3_H2_R1_H2_R1_H1_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → k ≤ 300 → 3 ≤ k → ∀ α : ℝ, 0 < α → k * α < 1 →
    ∀ (A : Type) [Fintype A] [Nonempty A] (D : A → A → Prop),
    (¬ ∀ x, ∃ S : Finset A, Fintype.card A ≤ k * S.card ∧ ∀ y ∈ S, D x y) →
    (¬ ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ ∃ a : ℕ → A, a j = a 0 ∧ ∀ i < j, D (a i) (a (i + 1))) →
    ∃ w : A → ℝ, (∀ x, 0 ≤ w x) ∧ (∑ x, w x) = 1 ∧
      ∀ S T : Finset A, α * Fintype.card A ≤ S.card →
        (∀ x ∈ T, ∀ y ∈ S, D x y) → (∑ x ∈ T, w x) ≤ 1 - k * α

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 300 → 3 ≤ k → ∀ α : ℝ, 0 < α → k * α < 1 →
    ∀ (A : Type) [Fintype A] [Nonempty A] (D : A → A → Prop),
    (¬ ∀ x, ∃ S : Finset A, Fintype.card A ≤ k * S.card ∧ ∀ y ∈ S, D x y) →
    (¬ ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ ∃ a : ℕ → A, a j = a 0 ∧ ∀ i < j, D (a i) (a (i + 1))) →
    ∃ w : A → ℝ, (∀ x, 0 ≤ w x) ∧ (∑ x, w x) = 1 ∧
      ∀ S T : Finset A, α * Fintype.card A ≤ S.card →
        (∀ x ∈ T, ∀ y ∈ S, D x y) → (∑ x ∈ T, w x) ≤ 1 - k * α

theorem main : H1 → H2 → OMA.R_arxiv_1809_08324_R3_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 300
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_arxiv_1809_08324_R3_H2_R1_H2_R1_H1_R1_H2_R1
