import OMAReductions.R_opg_decomposing_an_eulerian_graph_into_cycles_R1_H2_R3_H1_R1

-- Credit: @charlesbreeze with OpenAI GPT-6 (argument, Lean repairs and verification).
-- Credit: Gemini Neon for the initial complete Lean draft of the cycle partition.
-- Credit: @qixingyiguan for the reduction, @zxcipo753 and @kaitsbox37-pixel for the earlier splits.
-- Credit: @ishaanzee for the Hajós conjecture statement, Mathlib contributors for trees and trails.
-- Source: https://www.openproblemgarden.org/op/decomposing_an_eulerian_graph_into_cycles
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/3918
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/133760
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/286630#reductions/opg-decomposing-an-eulerian-graph-into-cycles.R1.H2.R3.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/422776
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/opg-decomposing-an-eulerian-graph-into-cycles.R1.H2.R3.H1.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3d86bdafe09c0a69382487559a871d3b081ae447/reductions/opg-decomposing-an-eulerian-graph-into-cycles.R1.H2.R3.H1.R1.lean
-- Source: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/SimpleGraph/Trails.lean
-- Source: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/SimpleGraph/Acyclic.lean

/- Deleting a cycle can disconnect the graph. Work with arbitrary even degrees
   throughout. A component containing an edge has a cycle, since a nontrivial
   finite tree has a leaf. Removing the cycle preserves parity at each vertex. -/

open OMA.S_opg_decomposing_an_eulerian_graph_into_cycles
namespace CyclePartition
open SimpleGraph

private lemma exists_cycle_of_even_degree_nonempty
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (heven : ∀ v, Even (G.degree v))
    (hne : G.edgeFinset.Nonempty) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle := by
  classical
  obtain ⟨u, w, hadj⟩ := ne_bot_iff_exists_adj.mp (edgeFinset_nonempty.mp hne)
  let C := G.connectedComponentMk u
  have hu : u ∈ C.supp := rfl
  have hw := C.mem_supp_of_adj_mem_supp hu hadj
  let _ : Nontrivial C.supp :=
    ⟨⟨u, hu⟩, ⟨w, hw⟩, fun h => hadj.ne (congrArg Subtype.val h)⟩
  by_contra! ha
  have hA : G.IsAcyclic := fun {_} c => ha _ c
  have htree : (G.induce C.supp).IsTree :=
    ⟨C.connected_toSimpleGraph, hA.induce C.supp⟩
  obtain ⟨x, hx⟩ := htree.exists_vert_degree_one_of_nontrivial
  have hsub : G.neighborSet x.val ⊆ C.supp :=
    fun _ hy => C.mem_supp_of_adj_mem_supp x.property hy
  rw [degree_induce_of_neighborSet_subset hsub] at hx
  exact Nat.not_even_one (hx ▸ heven x.val)

private lemma even_card_cycle_incident
    {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {v : V} {c : G.Walk v v}
    (hc : c.IsCycle) (w : V) :
    Even (c.edges.toFinset.filter (fun e => w ∈ e)).card := by
  have hnodup : c.edges.Nodup := hc.isTrail.edges_nodup
  have hcount : Even (c.edges.countP (fun e => decide (w ∈ e))) := by
    simpa using (hc.isTrail.even_countP_edges_iff w)
  have hcard :
      (c.edges.toFinset.filter (fun e => w ∈ e)).card =
        c.edges.countP (fun e => decide (w ∈ e)) := by
    rw [List.countP_eq_length_filter]
    have hnodup_f : (c.edges.filter (fun e => decide (w ∈ e))).Nodup :=
      hnodup.filter _
    rw [← List.toFinset_card_of_nodup hnodup_f]
    congr 1
    ext e
    simp
  rw [hcard]
  exact hcount

private lemma even_degree_deleteEdges_cycle
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (heven : ∀ w, Even (G.degree w))
    {v : V} {c : G.Walk v v} (hc : c.IsCycle) :
    ∀ w, Even ((G.deleteEdges (c.edges.toFinset : Set (Sym2 V))).degree w) := by
  intro w
  let S : Finset (Sym2 V) := c.edges.toFinset
  have hS_sub : S ⊆ G.edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset]
    exact c.edges_subset_edgeSet (List.mem_toFinset.mp he)
  have hinc_sub : S.filter (fun e => w ∈ e) ⊆ G.incidenceFinset w := by
    intro e he
    rw [Finset.mem_filter] at he
    rw [SimpleGraph.incidenceFinset_eq_filter, Finset.mem_filter]
    exact ⟨hS_sub he.1, he.2⟩
  have hinc_eq : (G.deleteEdges (c.edges.toFinset : Set (Sym2 V))).incidenceFinset w =
      G.incidenceFinset w \ S.filter (fun e => w ∈ e) := by
    ext e
    simp only [SimpleGraph.incidenceFinset_eq_filter, Finset.mem_filter, Finset.mem_sdiff,
      S, SimpleGraph.edgeFinset_deleteEdges]
    tauto
  rw [← SimpleGraph.card_incidenceFinset_eq_degree, hinc_eq,
    Finset.card_sdiff_of_subset hinc_sub, SimpleGraph.card_incidenceFinset_eq_degree]
  exact (heven w).tsub (even_card_cycle_incident hc w)

private lemma exists_cycle_partition_of_even_degree
    {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ (n : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card = n →
      (∀ v, Even (G.degree v)) →
      ∃ D : Finset (Finset (Sym2 V)),
        (∀ S ∈ D, IsCycleEdgeSet G S) ∧
        (D : Set (Finset (Sym2 V))).PairwiseDisjoint id ∧
        D.sup id = G.edgeFinset := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro G _ hn heven
    classical
    by_cases hne : G.edgeFinset.Nonempty
    · obtain ⟨v, c, hc⟩ := exists_cycle_of_even_degree_nonempty G heven hne
      set S : Finset (Sym2 V) := c.edges.toFinset
      set G' : SimpleGraph V := G.deleteEdges (S : Set (Sym2 V))
      have hS_sub : S ⊆ G.edgeFinset := by
        intro e he
        rw [SimpleGraph.mem_edgeFinset]
        exact c.edges_subset_edgeSet (List.mem_toFinset.mp he)
      have hS_ne : S.Nonempty := by
        rw [← Finset.card_pos, List.toFinset_card_of_nodup hc.isTrail.edges_nodup,
          SimpleGraph.Walk.length_edges]
        exact Nat.pos_of_ne_zero (mt Walk.length_eq_zero_iff.mp hc.not_nil)
      have hG'_edges : G'.edgeFinset = G.edgeFinset \ S := by
        ext e
        simp [G', SimpleGraph.edgeFinset_deleteEdges]
      have hcard_lt : G'.edgeFinset.card < n := by
        rw [← hn, hG'_edges]
        exact Finset.card_lt_card (Finset.sdiff_ssubset hS_sub hS_ne)
      have heven' : ∀ w, Even (G'.degree w) :=
        even_degree_deleteEdges_cycle G heven hc
      obtain ⟨D', hD'_cyc, hD'_disj, hD'_sup⟩ := ih G'.edgeFinset.card hcard_lt G' rfl heven'
      have hle : G' ≤ G := SimpleGraph.deleteEdges_le _
      have hS_disj : ∀ T ∈ D', Disjoint S T := by
        intro T hT
        have hT_sub : T ⊆ G'.edgeFinset := by
          rw [← hD'_sup]
          exact Finset.le_sup (f := id) hT
        rw [hG'_edges] at hT_sub
        exact Finset.disjoint_left.mpr fun e heS heT => (Finset.mem_sdiff.mp (hT_sub heT)).2 heS
      refine ⟨insert S D', ?_, ?_, ?_⟩
      · intro T hT
        rcases Finset.mem_insert.mp hT with rfl | hT'
        · exact ⟨v, c, hc, rfl⟩
        · obtain ⟨u, w, hw, hwT⟩ := hD'_cyc T hT'
          refine ⟨u, w.mapLe hle, hw.mapLe hle, ?_⟩
          rw [SimpleGraph.Walk.edges_mapLe_eq_edges]
          exact hwT
      · rw [Finset.coe_insert]
        refine hD'_disj.insert fun T hT _ => ?_
        exact hS_disj T hT
      · rw [Finset.sup_insert, id_eq, hD'_sup, hG'_edges]
        exact Finset.union_sdiff_of_subset hS_sub
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨∅, by simp, by simp, ?_⟩
      simp [hne]

end CyclePartition

theorem OMA.solution : OMA.R_opg_decomposing_an_eulerian_graph_into_cycles_R1_H2_R3_H1_R1.H1 := by
  intro V _ _ G _ _ heven _ _
  exact CyclePartition.exists_cycle_partition_of_even_degree
    G.edgeFinset.card G rfl heven
