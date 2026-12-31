import OMAReductions.R_opg_decomposing_an_eulerian_graph_into_cycles_R1_H2_R3

-- Reduction opg-decomposing-an-eulerian-graph-into-cycles.R1.H2.R3.H1.R1
-- Credit: @qixingyiguan

namespace OMA.R_opg_decomposing_an_eulerian_graph_into_cycles_R1_H2_R3_H1_R1
open OMA.S_opg_decomposing_an_eulerian_graph_into_cycles

/-- First find any cycle partition, with no restriction on its size. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → (∀ v, Even (G.degree v)) → 5 ≤ G.maxDegree → (∀ v, 4 ≤ G.degree v) →
      ∃ D : Finset (Finset (Sym2 V)), (∀ S ∈ D, IsCycleEdgeSet G S) ∧
        (D : Set (Finset (Sym2 V))).PairwiseDisjoint id ∧ D.sup id = G.edgeFinset

/-- Repack only inseparable cycle families: every proper two-part split
with disjoint edges has at least two common vertices. The ambient graph
can have extra edges and isolated vertices. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (D : Finset (Finset (Sym2 V))), D.Nonempty → (∀ S ∈ D, IsCycleEdgeSet G S) →
    (D : Set (Finset (Sym2 V))).PairwiseDisjoint id →
    (∀ A B : Finset (Finset (Sym2 V)), A ∪ B = D → A.Nonempty → B.Nonempty →
      A.card < D.card → B.card < D.card → Disjoint (A.sup id) (B.sup id) →
      2 ≤ (A.sup (fun S : Finset (Sym2 V) => S.sup Sym2.toFinset) ∩
        B.sup (fun S : Finset (Sym2 V) => S.sup Sym2.toFinset)).card) →
    ∃ E : Finset (Finset (Sym2 V)), (∀ S ∈ E, IsCycleEdgeSet G S) ∧
      (E : Set (Finset (Sym2 V))).PairwiseDisjoint id ∧ E.sup id = D.sup id ∧
      2 * E.card + 1 ≤ (D.sup (fun S : Finset (Sym2 V) => S.sup Sym2.toFinset)).card

theorem main : H1 → H2 → OMA.R_opg_decomposing_an_eulerian_graph_into_cycles_R1_H2_R3.H1 := by
  intro initial block V _ _ G _ hc he hd hm
  let vertices := (fun S : Finset (Sym2 V) => S.sup Sym2.toFinset)
  have repack (n : ℕ) (D : Finset (Finset (Sym2 V))) (size : D.card = n)
      (ne : D.Nonempty) (cyc : ∀ S ∈ D, IsCycleEdgeSet G S)
      (pw : (D : Set (Finset (Sym2 V))).PairwiseDisjoint id) :
      ∃ E : Finset (Finset (Sym2 V)), (∀ S ∈ E, IsCycleEdgeSet G S) ∧
        (E : Set (Finset (Sym2 V))).PairwiseDisjoint id ∧ E.sup id = D.sup id ∧
        2 * E.card + 1 ≤ (D.sup vertices).card := by
    induction n using Nat.strong_induction_on generalizing D with
    | h n ih =>
      by_cases sep : ∃ A B : Finset (Finset (Sym2 V)), A ∪ B = D ∧ A.Nonempty ∧ B.Nonempty ∧
          A.card < D.card ∧ B.card < D.card ∧ Disjoint (A.sup id) (B.sup id) ∧
          (A.sup vertices ∩ B.sup vertices).card < 2
      · obtain ⟨A,B,rfl,an,bn,sa,sb,dis,small⟩ := sep
        rw [Finset.coe_union, Set.pairwiseDisjoint_union] at pw
        obtain ⟨X,cx,px,ex,kx⟩ := ih _ (sa.trans_eq size) A rfl an
          (fun S h => cyc S (Finset.mem_union.mpr (.inl h))) pw.1
        obtain ⟨Y,cy,py,ey,ky⟩ := ih _ (sb.trans_eq size) B rfl bn
          (fun S h => cyc S (Finset.mem_union.mpr (.inr h))) pw.2.1
        refine ⟨X ∪ Y, ?_, ?_, ?_, ?_⟩
        · intro S hs
          exact (Finset.mem_union.mp hs).elim (cx S) (cy S)
        · rw [Finset.coe_union]
          apply px.union py
          rw [← ex, ← ey] at dis
          intro S hS T hT _
          exact dis.mono (Finset.le_sup (f := id) hS) (Finset.le_sup (f := id) hT)
        · rw [Finset.sup_union, Finset.sup_union, ex, ey]
        · rw [Finset.sup_union]
          change 2 * (X ∪ Y).card + 1 ≤ (A.sup vertices ∪ B.sup vertices).card
          have := Finset.card_union_add_card_inter (A.sup vertices) (B.sup vertices)
          have := Finset.card_union_le X Y
          omega
      · apply block V G D ne cyc pw
        intro A B ab an bn sa sb dis
        exact le_of_not_gt fun lt => sep ⟨A,B,ab,an,bn,sa,sb,dis,lt⟩
  obtain ⟨D,cyc,pw,ed⟩ := initial V G hc he hd hm
  rcases D.eq_empty_or_nonempty with h | ne
  · exact ⟨D,cyc,pw,ed,by simp [h]⟩
  obtain ⟨E,c,p,e,k⟩ := repack _ D rfl ne cyc pw
  exact ⟨E,c,p,e.trans ed,by have := Finset.card_le_univ (D.sup vertices); omega⟩

end OMA.R_opg_decomposing_an_eulerian_graph_into_cycles_R1_H2_R3_H1_R1
