-- corrects: mo-194567
import Mathlib

/-!
MathOverflow 194567. For the first question we extend an induced five-leaf
star by a vertex joined to the centre and exactly one leaf. For the second
we use Conway's missing (99,14,1,2) graph. Its closed neighbourhood is
the friendship graph of seven triangles, and a further vertex attaches
to exactly two noncentral vertices in distinct triangles.
-/

namespace OMA.S_mo_194567_c2

open SimpleGraph

theorem main :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsSRGWith 76 30 8 14 → ∀ v : V,
      ∃ (s : Finset V) (x : V), s.card = 5 ∧ s ⊆ G.neighborFinset v ∧
        (∀ a ∈ s, ∀ b ∈ s, ¬ G.Adj a b) ∧ G.Adj v x ∧ x ∉ s ∧
        (s ∩ G.neighborFinset x).card = 1) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsSRGWith 99 14 1 2 → ∀ v : V,
      ∃ (s : Finset V) (x : V), s.card = 14 ∧ s ⊆ G.neighborFinset v ∧
        (∀ a ∈ s, (s ∩ G.neighborFinset a).card = 1) ∧
        x ≠ v ∧ ¬ G.Adj v x ∧ (s ∩ G.neighborFinset x).card = 2 ∧
        (∀ a ∈ s ∩ G.neighborFinset x, ∀ b ∈ s ∩ G.neighborFinset x, ¬ G.Adj a b)) := by sorry

end OMA.S_mo_194567_c2
