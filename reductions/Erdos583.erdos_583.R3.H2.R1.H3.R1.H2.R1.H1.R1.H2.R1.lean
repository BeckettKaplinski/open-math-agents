import OMAReductions.R_Erdos583_erdos_583_R3_H2_R1_H3_R1_H2_R1_H1_R1

/-!
Refine H2 at n = 300.
-/

namespace OMA.R_Erdos583_erdos_583_R3_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1

open SimpleGraph Erdos583
open Classical in

def H1 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → n ≤ 300 → 6 < n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected → Even n →
      (∀ (m : ℕ), 0 < m → ∀ e : Fin n ≃ Fin (2 * m), ∃ x y : Fin n,
        x ≠ y ∧ ¬ ((e x).val + 1 = (e y).val ∨ (e y).val + 1 = (e x).val ∨
        (e x).val + (2 * m - 1) = (e y).val ∨ (e y).val + (2 * m - 1) = (e x).val) ∧ ¬ G.Adj x y) →
      (∃ v : Fin n, 3 ≤ G.degree v) →
      ¬ G.IsAcyclic →
      (∃ v : Fin n, Even (G.degree v)) →
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, IsPathSubgraph H) ∧
        IsDecomposition G D ∧
        D.card ≤ ⌈(n : ℚ) / 2⌉₊

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 300 → 6 < n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected → Even n →
      (∀ (m : ℕ), 0 < m → ∀ e : Fin n ≃ Fin (2 * m), ∃ x y : Fin n,
        x ≠ y ∧ ¬ ((e x).val + 1 = (e y).val ∨ (e y).val + 1 = (e x).val ∨
        (e x).val + (2 * m - 1) = (e y).val ∨ (e y).val + (2 * m - 1) = (e x).val) ∧ ¬ G.Adj x y) →
      (∃ v : Fin n, 3 ≤ G.degree v) →
      ¬ G.IsAcyclic →
      (∃ v : Fin n, Even (G.degree v)) →
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, IsPathSubgraph H) ∧
        IsDecomposition G D ∧
        D.card ≤ ⌈(n : ℚ) / 2⌉₊

theorem main : H1 → H2 → OMA.R_Erdos583_erdos_583_R3_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 300
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Erdos583_erdos_583_R3_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
