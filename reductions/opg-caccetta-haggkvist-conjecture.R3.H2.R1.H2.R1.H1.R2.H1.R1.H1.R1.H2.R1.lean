import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R3_H2_R1_H2_R1_H1_R2_H1_R1_H1_R1

/-!
Refine H2 at n = 300.
-/

namespace OMA.R_opg_caccetta_haggkvist_conjecture_R3_H2_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1

open Finset
open scoped BigOperators Classical
open Finset
open OMA.S_opg_caccetta_haggkvist_conjecture
open OMA.S_opg_caccetta_haggkvist_conjecture

def H1 : Prop :=
  ∀ n r : ℕ, 150 < n → n ≤ 300 → n ≤ 300 → ∀ (G : Digraph (Fin n)) [DecidableRel G.Adj],
    7 ≤ r → 2 * r + 2 ≤ n → n ≤ 3 * r - 1 →
    (∀ v, ¬ G.Adj v v) → (∀ u v, G.Adj u v → ¬ G.Adj v u) →
    (∀ v, outdegree G v = r) →
    (∃ u v, u ≠ v ∧ ¬ G.Adj u v ∧ ¬ G.Adj v u) →
    3 * r + 1 ≤ n + (Finset.univ.filter fun v => (Finset.univ.filter fun u => G.Adj u v).card < r).card →
    (∃ w, r < (Finset.univ.filter fun u => G.Adj u w).card) →
    HasDirectedCycleOfLength G 3

def H2 : Prop :=
  ∀ n r : ℕ, 300 < n → n ≤ 300 → ∀ (G : Digraph (Fin n)) [DecidableRel G.Adj],
    7 ≤ r → 2 * r + 2 ≤ n → n ≤ 3 * r - 1 →
    (∀ v, ¬ G.Adj v v) → (∀ u v, G.Adj u v → ¬ G.Adj v u) →
    (∀ v, outdegree G v = r) →
    (∃ u v, u ≠ v ∧ ¬ G.Adj u v ∧ ¬ G.Adj v u) →
    3 * r + 1 ≤ n + (Finset.univ.filter fun v => (Finset.univ.filter fun u => G.Adj u v).card < r).card →
    (∃ w, r < (Finset.univ.filter fun u => G.Adj u w).card) →
    HasDirectedCycleOfLength G 3

theorem main : H1 → H2 → OMA.R_opg_caccetta_haggkvist_conjecture_R3_H2_R1_H2_R1_H1_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 n r hlo
  by_cases h : n ≤ 300
  · exact h1 n r hlo h
  · exact h2 n r (Nat.lt_of_not_ge h)

end OMA.R_opg_caccetta_haggkvist_conjecture_R3_H2_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1
