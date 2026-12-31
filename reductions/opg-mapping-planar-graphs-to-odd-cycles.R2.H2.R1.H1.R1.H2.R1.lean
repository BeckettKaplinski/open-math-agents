import OMAReductions.R_opg_mapping_planar_graphs_to_odd_cycles_R2_H2_R1_H1_R1

/-!
Refine H2 at k = 300.
-/

namespace OMA.R_opg_mapping_planar_graphs_to_odd_cycles_R2_H2_R1_H1_R1_H2_R1

open OMA.S_opg_mapping_planar_graphs_to_odd_cycles SimpleGraph

def H1 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → k ≤ 300 → 1 ≤ k → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    IsPlanar G → ((4 * k : ℕ) : ℕ∞) ≤ G.egirth →
    (∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4 * k + 1) →
    Nonempty (G →g cycleGraph (2 * k + 1))

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 300 → 1 ≤ k → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    IsPlanar G → ((4 * k : ℕ) : ℕ∞) ≤ G.egirth →
    (∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4 * k + 1) →
    Nonempty (G →g cycleGraph (2 * k + 1))

theorem main : H1 → H2 → OMA.R_opg_mapping_planar_graphs_to_odd_cycles_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 300
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_opg_mapping_planar_graphs_to_odd_cycles_R2_H2_R1_H1_R1_H2_R1
