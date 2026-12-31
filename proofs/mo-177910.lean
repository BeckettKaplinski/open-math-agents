import OMAStatements.S_mo_177910
import Mathlib

-- Disproof: on the 7-vertex spider (hub 1 with leaves 2, 3, 4 and the path 1 - 0 - 5 - 6) the
-- centrality B is maximal only at 0 (value 48), but the total distance is 10 at 0 and 9 at 1.
-- Credit: @t1c1
-- Author: Thomas Ciszek
-- Source: https://mathoverflow.net/questions/177910
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/155f268d7286aa4e9e993b764c62586e53c7dfff/proofs/mo-177910.lean

namespace OMA.P_mo_177910
open OMA.S_mo_177910

/-- Edges of the spider: hub `1` with leaves `2, 3, 4` and the path `1 - 0 - 5 - 6`. -/
def E : List (ℕ × ℕ) := [(0, 1), (0, 5), (1, 2), (1, 3), (1, 4), (5, 6)]

/-- The seven-vertex tree used as the counterexample. -/
def T : SimpleGraph (Fin 7) where
  Adj a b := (a.val, b.val) ∈ E ∨ (b.val, a.val) ∈ E
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun a => by fin_cases a <;> decide⟩

instance : DecidableRel T.Adj := fun a b =>
  inferInstanceAs (Decidable ((a.val, b.val) ∈ E ∨ (b.val, a.val) ∈ E))

/-- The distance table of `T`. -/
def dT : Fin 7 → Fin 7 → ℕ :=
  ![![0, 1, 2, 2, 2, 1, 2], ![1, 0, 1, 1, 1, 2, 3], ![2, 1, 0, 2, 2, 3, 4],
    ![2, 1, 2, 0, 2, 3, 4], ![2, 1, 2, 2, 0, 3, 4], ![1, 2, 3, 3, 3, 0, 1],
    ![2, 3, 4, 4, 4, 1, 0]]

lemma distT (u w : Fin 7) : T.Reachable u w ∧ T.dist u w = dT u w := by
  have hz : ∀ u w, dT u w = 0 ↔ w = u := by decide
  have hs : ∀ u w, dT u w ≠ 0 → ∃ y, T.Adj w y ∧ dT u y + 1 = dT u w := by decide
  have hlip : ∀ u x y, T.Adj x y → dT u y ≤ dT u x + 1 := by decide
  -- The table supplies one descending edge at each positive entry.
  have build : ∀ n w, dT u w = n → ∃ p : T.Walk u w, p.length = n := by
    intro n
    induction n with
    | zero =>
      intro v hv
      obtain rfl := (hz u v).1 hv
      exact ⟨.nil, rfl⟩
    | succ n ih =>
      intro v hv
      obtain ⟨y, hy, h⟩ := hs u v (by omega)
      obtain ⟨p, hp⟩ := ih y (by omega)
      exact ⟨p.concat hy.symm, by simp [hp]⟩
  -- Along any walk the entries rise by at most one per edge.
  have bound {x y : Fin 7} (p : T.Walk x y) : dT u y ≤ dT u x + p.length := by
    induction p with
    | nil => simp
    | cons h p ih =>
      have := hlip u _ _ h
      rw [SimpleGraph.Walk.length_cons]
      omega
  obtain ⟨p, hp⟩ := build _ w rfl
  have hr : T.Reachable u w := ⟨p⟩
  obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_dist
  have lower := bound q
  rw [(hz u u).2 rfl] at lower
  exact ⟨hr, le_antisymm ((SimpleGraph.dist_le p).trans_eq hp) (by omega)⟩

lemma T_isTree : T.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨?_, ?_⟩
  · exact SimpleGraph.Connected.mk (fun u w => (distT u w).1)
  · have hdeg : ∑ v, T.degree v = 12 := by decide
    rw [SimpleGraph.sum_degrees_eq_twice_card_edges] at hdeg
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card,
      Fintype.card_fin]
    omega

end OMA.P_mo_177910

open OMA.P_mo_177910 OMA.S_mo_177910 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_177910.main) := by
  intro h
  have hd (u w : Fin 7) : T.dist u w = dT u w := (distT u w).2
  have scores : (∀ w, bfsCentrality T w ≤ bfsCentrality T 0) ∧
      ¬ totalDist T 0 ≤ totalDist T 1 := by
    simp only [bfsCentrality, layer, totalDist, hd, Fintype.card_fin]
    constructor <;> decide
  exact scores.2 (h (Fin 7) T T_isTree 0 scores.1 1)
