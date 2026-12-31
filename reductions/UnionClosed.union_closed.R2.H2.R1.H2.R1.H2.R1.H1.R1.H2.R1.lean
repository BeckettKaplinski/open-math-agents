import OMAReductions.R_UnionClosed_union_closed_R2_H2_R1_H2_R1_H2_R1_H1_R1

/-!
Refine H2 at m = 300.
-/

namespace OMA.R_UnionClosed_union_closed_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 150 < m → m ≤ 300 → m ≤ 300 → 6 ≤ m → ∀ (A : Finset (Finset (Fin m))), A ≠ {∅} →
    UnionClosed.IsUnionClosed A → (∃ X ∈ A, X ≠ ∅) →
    (∀ X ∈ A, X.card ≠ 1 ∧ X.card ≠ 2) →
    (¬ ∃ c : Fin m → Fin 3, ∀ X Y : Finset (Fin m),
      (∀ r : Fin 3, (X.filter (fun i => c i = r)).card = (Y.filter (fun i => c i = r)).card) →
      (X ∈ A ↔ Y ∈ A)) →
    (∃ X ∈ A, ∃ Y ∈ A, X ∩ Y ∉ A) →
    ∃ i : Fin m, A.card ≤ 2 * (A.filter (fun X => i ∈ X)).card

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → m ≤ 300 → 6 ≤ m → ∀ (A : Finset (Finset (Fin m))), A ≠ {∅} →
    UnionClosed.IsUnionClosed A → (∃ X ∈ A, X ≠ ∅) →
    (∀ X ∈ A, X.card ≠ 1 ∧ X.card ≠ 2) →
    (¬ ∃ c : Fin m → Fin 3, ∀ X Y : Finset (Fin m),
      (∀ r : Fin 3, (X.filter (fun i => c i = r)).card = (Y.filter (fun i => c i = r)).card) →
      (X ∈ A ↔ Y ∈ A)) →
    (∃ X ∈ A, ∃ Y ∈ A, X ∩ Y ∉ A) →
    ∃ i : Fin m, A.card ≤ 2 * (A.filter (fun X => i ∈ X)).card

theorem main : H1 → H2 → OMA.R_UnionClosed_union_closed_R2_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 300
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_UnionClosed_union_closed_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
