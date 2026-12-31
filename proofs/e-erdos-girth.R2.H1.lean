import OMAReductions.R_e_erdos_girth_R2
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.Choose
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

-- Problem: e-erdos-girth.R2.H1
-- Credit: @parton69
-- Uses: @granaria for the cut and even-cycle reduction in #423604,
-- @thatoneguy006 for the statement, @isaiahadams7 for the cut observation
-- on the root board (note 3080242).
-- Source: A. Zinovyev, Space-Stretch Tradeoff in Routing Revisited,
-- DISC 2022, discussion after Definition 7, doi:10.4230/LIPIcs.DISC.2022.37.

open SimpleGraph

namespace GirthCut

/- Pair the colourings separately for each edge by changing just one endpoint. -/
set_option maxHeartbeats 600000 in
lemma half {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ B : SimpleGraph (Fin n), B ≤ G ∧ B.IsBipartite ∧
      G.edgeSet.ncard ≤ 2 * B.edgeSet.ncard := by
  classical
  let side (c : Fin n → Bool) : Set (Fin n) := {i | c i = true}
  let cut (c : Fin n → Bool) := G.between (side c) (side c)ᶜ
  let es := G.edgeSet.toFinset
  let hit (c : Fin n → Bool) (e : Sym2 (Fin n)) : ℕ :=
    if e ∈ (cut c).edgeSet then 1 else 0
  have sub (c) : cut c ≤ G := SimpleGraph.between_le
  have count (c) : (cut c).edgeSet.ncard = ∑ e ∈ es, hit c e := by
    have eq : es.filter (fun e => e ∈ (cut c).edgeSet) = (cut c).edgeSet.toFinset := by
      ext e
      simp only [es, Finset.mem_filter, Set.mem_toFinset]
      exact ⟨fun h => h.2, fun h => ⟨SimpleGraph.edgeSet_mono (sub c) h, h⟩⟩
    rw [Set.ncard_eq_toFinset_card', ← eq]
    calc
      _ = ∑ _e ∈ es.filter (fun e => e ∈ (cut c).edgeSet), (1 : ℕ) := by simp
      _ = _ := by simp only [Finset.sum_filter, hit]
  have pair (e) (he : e ∈ es) :
      (∑ _c : Fin n → Bool, (1 : ℕ)) = 2 * ∑ c, hit c e := by
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hxy : G.Adj x y := (Set.mem_toFinset.mp he : s(x,y) ∈ G.edgeSet)
      have hyx : y ≠ x := hxy.ne.symm
      let f (c : Fin n → Bool) (i : Fin n) := if i = x then !(c i) else c i
      have inv : Function.Involutive f := by
        intro c
        funext i
        by_cases h : i = x <;> simp [f, h]
      let E : (Fin n → Bool) ≃ (Fin n → Bool) := ⟨f, f, inv, inv⟩
      calc
        _ = ∑ c, (hit (E c) s(x,y) + hit c s(x,y)) := by
          apply Finset.sum_congr rfl
          intro c _
          change 1 = hit (f c) s(x,y) + hit c s(x,y)
          cases hx : c x <;> cases hy : c y <;>
            simp [hit, cut, side, SimpleGraph.mem_edgeSet, SimpleGraph.between_adj,
              f, hyx, hx, hy, hxy]
        _ = _ := by
          rw [Finset.sum_add_distrib, E.sum_comp (fun c => hit c s(x,y)), two_mul]
  have avg : (∑ _c : Fin n → Bool, G.edgeSet.ncard) =
      ∑ c : Fin n → Bool, 2 * (cut c).edgeSet.ncard := by
    calc
      _ = ∑ _e ∈ es, ∑ _c : Fin n → Bool, (1 : ℕ) := by
        rw [Finset.sum_comm]
        simp [es, Set.ncard_eq_toFinset_card']
      _ = ∑ e ∈ es, 2 * ∑ c, hit c e := Finset.sum_congr rfl pair
      _ = 2 * ∑ c, ∑ e ∈ es, hit c e := by
        rw [← Finset.mul_sum, Finset.sum_comm]
      _ = _ := by simp only [count, Finset.mul_sum]
  obtain ⟨c, _, hc⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty avg.le
  exact ⟨cut c, sub c, SimpleGraph.between_isBipartite disjoint_compl_right, hc⟩

end GirthCut

/-- Delete one chosen edge for each distinct short even cycle edge set of G.
The same edge may serve several sets, and may already lie outside the cut. -/
theorem OMA.solution : OMA.R_e_erdos_girth_R2.H1 := by
  classical
  intro n k G
  obtain ⟨B, hBG, hB, hsize⟩ := GirthCut.half G
  let bad : Set (Finset (Sym2 (Fin n))) := {F | ∃ (a : Fin n) (w : G.Walk a a),
    w.IsCycle ∧ Even w.length ∧ w.length ≤ 2 * k ∧ w.edges.toFinset = F}
  have selects : ∀ F : ↥bad, ∃ e, e ∈ F.val := by
    intro F
    obtain ⟨a, w, hw, _, _, hF⟩ := F.property
    rw [← hF]
    apply Finset.card_pos.mp
    rw [List.toFinset_card_of_nodup hw.edges_nodup, SimpleGraph.Walk.length_edges]
    exact lt_of_lt_of_le (by decide : 0 < 3) hw.three_le_length
  choose pick hpick using selects
  let R := pick '' (Set.univ : Set ↥bad)
  let H := B.deleteEdges R
  have hHB : H ≤ B := SimpleGraph.deleteEdges_le R
  have hHG := hHB.trans hBG
  have hE : H.edgeSet = B.edgeSet \ R := SimpleGraph.edgeSet_deleteEdges R
  refine ⟨H, hHG, SimpleGraph.le_egirth.mpr ?_, ?_⟩
  · intro a w hw
    have he : Even w.length := by
      have hh := SimpleGraph.two_colorable_iff_forall_loop_even.mp hB a (w.mapLe hHB)
      rwa [SimpleGraph.Walk.length_mapLe] at hh
    have large : 2 * k + 2 ≤ w.length := by
      by_contra h
      have short : w.length ≤ 2 * k := by
        obtain ⟨m, hm⟩ := he
        omega
      have mem : w.edges.toFinset ∈ bad := by
        refine ⟨a, w.mapLe hHG, (SimpleGraph.Walk.isCycle_mapLe hHG).mpr hw, ?_, ?_, ?_⟩
        · rwa [SimpleGraph.Walk.length_mapLe]
        · rwa [SimpleGraph.Walk.length_mapLe]
        · rw [SimpleGraph.Walk.edges_mapLe_eq_edges]
      let F : ↥bad := ⟨w.edges.toFinset, mem⟩
      have hin : pick F ∈ w.edges.toFinset := hpick F
      have left := w.edges_subset_edgeSet (List.mem_toFinset.mp hin)
      rw [hE] at left
      exact left.2 ⟨F, Set.mem_univ _, rfl⟩
    exact_mod_cast large
  · have cost : R.ncard ≤ bad.ncard := by
      have h := Set.ncard_image_le (s := (Set.univ : Set ↥bad)) (f := pick)
      rw [Set.ncard_univ, Nat.card_coe_set_eq] at h
      exact h
    have lost : B.edgeSet.ncard ≤ H.edgeSet.ncard + R.ncard := by
      rw [hE]
      exact Set.ncard_le_ncard_sdiff_add_ncard _ _
    change G.edgeSet.ncard ≤ 2 * H.edgeSet.ncard + 2 * bad.ncard
    omega
