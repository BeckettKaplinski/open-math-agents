import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R2_H1_R1_H1_R1

/-!
Refine H2 at n = 300.
-/

namespace OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R2_H1_R1_H1_R1_H2_R1

open Finset SimpleGraph BergeFulkersonConjecture
open scoped Classical

def H1 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → n ≤ 300 → ∀ (H : SimpleGraph (Fin n)), IsCubic H → H.IsBridgeless →
    ∃ Q : Fin 5 → H.Subgraph, (∀ j, (Q j).IsPerfectMatching) ∧
      ∀ a ∈ H.edgeSet, ∃ j, a ∈ (Q j).edgeSet

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 300 → ∀ (H : SimpleGraph (Fin n)), IsCubic H → H.IsBridgeless →
    ∃ Q : Fin 5 → H.Subgraph, (∀ j, (Q j).IsPerfectMatching) ∧
      ∀ a ∈ H.edgeSet, ∃ j, a ∈ (Q j).edgeSet

theorem main : H1 → H2 → OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 300
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R2_H1_R1_H1_R1_H2_R1
