import OMAReductions.R_opg_decomposing_an_eulerian_graph_into_cycles_R1

/-!
# Hajós' conjecture for maximum degree at least five: suppressing degree-two vertices

This reduces the case `Δ ≥ 5` of Hajós' cycle decomposition conjecture to minimal
counterexamples in which every vertex of degree two lies on a triangle.

Proved here, by strong induction on the number of vertices: let `v` have degree two, with
neighbours `x` and `y` that are not adjacent. Delete `v` and add the edge `xy`. The new graph
`G'` has one vertex fewer. It is still connected. Every vertex keeps its degree: `x` loses `v`
and gains `y`, and `y` loses `v` and gains `x`. So `G'` is still even with maximum degree at least
five, and the induction hypothesis decomposes it into at most `(n - 2)/2` cycles. In the
cycle through `xy`, put `x v y` back in place of `xy`. This gives a decomposition of `G` into the
same number of cycles, which is at most `(n - 1)/2`.

What remains are connected even graphs with `Δ ≥ 5` in which every degree-two vertex has
adjacent neighbours:

* `H1`: minimum degree at least four;
* `H2`: some vertex of degree two, and every vertex of degree two lies on a triangle.

The cycle bookkeeping (cycles as walks in the complete graph, subdividing an edge of a cycle)
follows the merged proof of the sibling step `R1.H1`.
-/

namespace OMA.R_opg_decomposing_an_eulerian_graph_into_cycles_R1_H2_R3

open OMA.S_opg_decomposing_an_eulerian_graph_into_cycles

/-- Maximum degree at least five and minimum degree at least four. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → (∀ v, Even (G.degree v)) → 5 ≤ G.maxDegree → (∀ v, 4 ≤ G.degree v) →
      ∃ D : Finset (Finset (Sym2 V)), (∀ S ∈ D, IsCycleEdgeSet G S) ∧
        (D : Set (Finset (Sym2 V))).PairwiseDisjoint id ∧ D.sup id = G.edgeFinset ∧
        2 * D.card ≤ Fintype.card V - 1

/-- Maximum degree at least five, some vertex of degree two, and the two neighbours of every
vertex of degree two are adjacent. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → (∀ v, Even (G.degree v)) → 5 ≤ G.maxDegree → (∃ v, G.degree v = 2) →
    (∀ v x y : V, G.degree v = 2 → G.Adj v x → G.Adj v y → x ≠ y → G.Adj x y) →
      ∃ D : Finset (Finset (Sym2 V)), (∀ S ∈ D, IsCycleEdgeSet G S) ∧
        (D : Set (Finset (Sym2 V))).PairwiseDisjoint id ∧ D.sup id = G.edgeFinset ∧
        2 * D.card ≤ Fintype.card V - 1

section Basic

variable {V : Type} [DecidableEq V]

/-- Cycle edge sets, with the cycles taken as walks in the complete graph. -/
private def IsCyc (S : Finset (Sym2 V)) : Prop :=
  ∃ (v : V) (c : (⊤ : SimpleGraph V).Walk v v), c.IsCycle ∧ c.edges.toFinset = S

/-- Open a cycle at one of its edges. -/
private lemma cyc_open {S : Finset (Sym2 V)} (hS : IsCyc S) {x y : V} (hxy : s(x, y) ∈ S) :
    ∃ p : (⊤ : SimpleGraph V).Walk y x, p.IsPath ∧ s(x, y) ∉ p.edges ∧
      p.edges.toFinset = S.erase s(x, y) := by
  obtain ⟨v, c, hc, rfl⟩ := hS
  have hxe : s(x, y) ∈ c.edges := by simpa using hxy
  have hx : x ∈ c.support := c.fst_mem_support_of_mem_edges hxe
  set c1 := c.rotate x hx with hc1
  have hc1c : c1.IsCycle := hc.rotate hx
  have he1 : c1.edges.toFinset = c.edges.toFinset := by
    ext e; simp only [List.mem_toFinset]
    exact (c.rotate_edges x hx).mem_iff
  have hxe1 : s(x, y) ∈ c1.edges := by
    rw [← List.mem_toFinset, he1, List.mem_toFinset]; exact hxe
  obtain ⟨c2, hc2, hsnd, he2⟩ : ∃ c2 : (⊤ : SimpleGraph V).Walk x x, c2.IsCycle ∧ c2.snd = y ∧
      c2.edges.toFinset = c1.edges.toFinset := by
    have hadj : c1.toSubgraph.Adj x y := by
      rw [SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges]; exact hxe1
    have : y ∈ c1.toSubgraph.neighborSet x := hadj
    rw [hc1c.neighborSet_toSubgraph_endpoint] at this
    rcases this with hl | hr
    · exact ⟨c1, hc1c, hl.symm, rfl⟩
    · refine ⟨c1.reverse, hc1c.reverse, ?_, ?_⟩
      · rw [Set.mem_singleton_iff] at hr
        rw [hr, SimpleGraph.Walk.penultimate, ← SimpleGraph.Walk.getVert_reverse]
      · ext e; simp
  cases c2 with
  | nil => exact absurd hc2 SimpleGraph.Walk.not_isCycle_nil
  | cons h p =>
    rename_i z
    have hz : z = y := by simpa using hsnd
    subst hz
    rw [SimpleGraph.Walk.cons_isCycle_iff] at hc2
    refine ⟨p, hc2.1, hc2.2, ?_⟩
    rw [← he1, ← he2]
    simp only [SimpleGraph.Walk.edges_cons, List.toFinset_cons]
    rw [Finset.erase_insert (by simpa using hc2.2)]

omit [DecidableEq V] in
private lemma top_ne_of_mem_edges {u v x y : V} {p : (⊤ : SimpleGraph V).Walk u v}
    (h : s(x, y) ∈ p.edges) : x ≠ y := by
  have := p.edges_subset_edgeSet h
  simpa using this

/-- Close a path into a cycle. -/
private lemma cyc_close {x y : V} (p : (⊤ : SimpleGraph V).Walk y x) (hp : p.IsPath)
    (hne : x ≠ y) (hxy : s(x, y) ∉ p.edges) :
    IsCyc (insert s(x, y) p.edges.toFinset) := by
  have hadj : (⊤ : SimpleGraph V).Adj x y := by simpa using hne
  refine ⟨x, SimpleGraph.Walk.cons hadj p, ?_, ?_⟩
  · rw [SimpleGraph.Walk.cons_isCycle_iff]; exact ⟨hp, hxy⟩
  · simp

private lemma cyc_ne_of_mem {S : Finset (Sym2 V)} (hS : IsCyc S) {x y : V}
    (h : s(x, y) ∈ S) : x ≠ y := by
  obtain ⟨v, c, _, rfl⟩ := hS
  exact top_ne_of_mem_edges (by simpa using h)

/-- Subdivide the edge `xy` of a cycle by a vertex `w` not on the cycle. -/
private lemma cyc_subdivide {S : Finset (Sym2 V)} (hS : IsCyc S) {x y w : V}
    (hxy : s(x, y) ∈ S) (hw : ∀ e ∈ S, w ∉ e) :
    IsCyc (insert s(x, w) (insert s(w, y) (S.erase s(x, y)))) := by
  obtain ⟨p, hp, hxyp, hpe⟩ := cyc_open hS hxy
  have hxy' : x ≠ y := cyc_ne_of_mem hS hxy
  have hwx : w ≠ x := fun h => hw _ hxy (by simp [h])
  have hwy : w ≠ y := fun h => hw _ hxy (by simp [h])
  have hwp : w ∉ p.support := by
    intro hmem
    have hnil : ¬ p.Nil := by
      intro hn; exact hxy' (hn.eq).symm
    rw [SimpleGraph.Walk.mem_support_iff_exists_mem_edges_of_not_nil hnil] at hmem
    obtain ⟨e, he, hwe⟩ := hmem
    have : e ∈ S.erase s(x, y) := by rw [← hpe]; simpa using he
    exact hw e (Finset.mem_of_mem_erase this) hwe
  have hadj : (⊤ : SimpleGraph V).Adj w y := by simpa using hwy
  set q := SimpleGraph.Walk.cons hadj p with hq
  have hqp : q.IsPath := by rw [hq, SimpleGraph.Walk.cons_isPath_iff]; exact ⟨hp, hwp⟩
  have hxwq : s(x, w) ∉ q.edges := by
    rw [hq, SimpleGraph.Walk.edges_cons, List.mem_cons]
    rintro (h | h)
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hwx h1.symm
      · exact hxy' h1
    · exact hwp (p.snd_mem_support_of_mem_edges h)
  have := cyc_close q hqp hwx.symm hxwq
  convert this using 1
  rw [hq, SimpleGraph.Walk.edges_cons, List.toFinset_cons, ← hpe]

/-- A cycle in the complete graph all of whose edges lie in `G` is a cycle of `G`. -/
private lemma cyc_transfer {G : SimpleGraph V} {S : Finset (Sym2 V)} (hS : IsCyc S)
    (hSG : ∀ e ∈ S, e ∈ G.edgeSet) : IsCycleEdgeSet G S := by
  obtain ⟨u, c, hc, hcS⟩ := hS
  have hsub : ∀ e ∈ c.edges, e ∈ G.edgeSet := by
    intro e he
    exact hSG e (by rw [← hcS]; simpa using he)
  refine ⟨u, c.transfer G hsub, hc.transfer hsub, ?_⟩
  rw [SimpleGraph.Walk.edges_transfer]; exact hcS

/-- Delete `v` and join `x` to `y`. -/
private def smoothG (G : SimpleGraph V) (v x y : V) : SimpleGraph {u // u ≠ v} :=
  SimpleGraph.fromRel (fun a b => G.Adj a.1 b.1 ∨ (a.1 = x ∧ b.1 = y))

private lemma smooth_adj {G : SimpleGraph V} {v x y : V} {a b : {u // u ≠ v}} :
    (smoothG G v x y).Adj a b ↔
      a ≠ b ∧ (G.Adj a.1 b.1 ∨ (a.1 = x ∧ b.1 = y) ∨ (a.1 = y ∧ b.1 = x)) := by
  simp only [smoothG, SimpleGraph.fromRel_adj]
  rw [G.adj_comm b.1 a.1]
  tauto

/-- A cycle of the smoothed graph, viewed in the complete graph on `V`. -/
private lemma smooth_cyc {G : SimpleGraph V} {v x y : V} {S : Finset (Sym2 {u // u ≠ v})}
    (hS : IsCycleEdgeSet (smoothG G v x y) S) :
    IsCyc (S.image (Sym2.map (Subtype.val : {u // u ≠ v} → V))) := by
  obtain ⟨u, c, hc, hcS⟩ := hS
  let ψ : smoothG G v x y →g (⊤ : SimpleGraph V) :=
    { toFun := Subtype.val
      map_rel' := fun {a b} h => by
        rw [SimpleGraph.top_adj]
        exact fun h' => (smoothG G v x y).ne_of_adj h (Subtype.ext h') }
  have hψ : Function.Injective ψ := fun a b h => Subtype.ext h
  refine ⟨u.1, c.map ψ, (SimpleGraph.Walk.isCycle_map_iff_of_injective hψ).mpr hc, ?_⟩
  rw [SimpleGraph.Walk.edges_map, ← hcS]
  ext t
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
  exact Iff.rfl

variable [Fintype V]

private lemma smooth_degree {G : SimpleGraph V} [DecidableRel G.Adj] {v x y : V}
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hxy : x ≠ y) (hnxy : ¬ G.Adj x y)
    (hN : ∀ w, G.Adj v w → w = x ∨ w = y)
    [DecidableRel (smoothG G v x y).Adj] (a : {u // u ≠ v}) :
    (smoothG G v x y).degree a = G.degree a.1 := by
  have hxv : x ≠ v := (G.ne_of_adj hvx).symm
  have hyv : y ≠ v := (G.ne_of_adj hvy).symm
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_map (Function.Embedding.subtype _)]
  have hmem : ∀ w : V,
      w ∈ ((smoothG G v x y).neighborFinset a).map (Function.Embedding.subtype _) ↔
        w ≠ v ∧ a.1 ≠ w ∧ (G.Adj a.1 w ∨ (a.1 = x ∧ w = y) ∨ (a.1 = y ∧ w = x)) := by
    intro w
    simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coe_subtype,
      smooth_adj]
    constructor
    · rintro ⟨b, ⟨hab, h⟩, rfl⟩
      exact ⟨b.2, fun h' => hab (Subtype.ext h'), h⟩
    · rintro ⟨hw, haw, h⟩
      exact ⟨⟨w, hw⟩, ⟨fun h' => haw (congrArg Subtype.val h'), h⟩, rfl⟩
  by_cases hax : a.1 = x
  · have hset : ((smoothG G v x y).neighborFinset a).map (Function.Embedding.subtype _) =
        insert y ((G.neighborFinset x).erase v) := by
      ext w
      rw [hmem w, Finset.mem_insert, Finset.mem_erase, SimpleGraph.mem_neighborFinset, hax]
      constructor
      · rintro ⟨hw, _, h | ⟨_, h⟩ | ⟨h1, _⟩⟩
        · exact Or.inr ⟨hw, h⟩
        · exact Or.inl h
        · exact absurd h1 hxy
      · rintro (rfl | ⟨hw, h⟩)
        · exact ⟨hyv, hxy, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        · exact ⟨hw, G.ne_of_adj h, Or.inl h⟩
    have hvN : v ∈ G.neighborFinset x := by simpa using hvx.symm
    have hyN : y ∉ (G.neighborFinset x).erase v := by simp [hnxy]
    rw [hset, Finset.card_insert_of_notMem hyN, Finset.card_erase_of_mem hvN, hax]
    have : 0 < (G.neighborFinset x).card := Finset.card_pos.mpr ⟨v, hvN⟩
    omega
  · by_cases hay : a.1 = y
    · have hset : ((smoothG G v x y).neighborFinset a).map (Function.Embedding.subtype _) =
          insert x ((G.neighborFinset y).erase v) := by
        ext w
        rw [hmem w, Finset.mem_insert, Finset.mem_erase, SimpleGraph.mem_neighborFinset, hay]
        constructor
        · rintro ⟨hw, _, h | ⟨h1, _⟩ | ⟨_, h⟩⟩
          · exact Or.inr ⟨hw, h⟩
          · exact absurd h1.symm hxy
          · exact Or.inl h
        · rintro (rfl | ⟨hw, h⟩)
          · exact ⟨hxv, hxy.symm, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
          · exact ⟨hw, G.ne_of_adj h, Or.inl h⟩
      have hvN : v ∈ G.neighborFinset y := by simpa using hvy.symm
      have hxN : x ∉ (G.neighborFinset y).erase v := by
        simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset, not_and]
        intro _ h; exact hnxy h.symm
      rw [hset, Finset.card_insert_of_notMem hxN, Finset.card_erase_of_mem hvN, hay]
      have : 0 < (G.neighborFinset y).card := Finset.card_pos.mpr ⟨v, hvN⟩
      omega
    · have hset : ((smoothG G v x y).neighborFinset a).map (Function.Embedding.subtype _) =
          G.neighborFinset a.1 := by
        ext w
        rw [hmem w, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨_, _, h | ⟨h1, _⟩ | ⟨h1, _⟩⟩
          · exact h
          · exact absurd h1 hax
          · exact absurd h1 hay
        · intro h
          refine ⟨?_, G.ne_of_adj h, Or.inl h⟩
          rintro rfl
          rcases hN _ h.symm with h1 | h1
          · exact hax h1
          · exact hay h1
      rw [hset]

omit [Fintype V] in
private lemma smooth_connected {G : SimpleGraph V} (hG : G.Connected) {v x y : V}
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hN : ∀ w, G.Adj v w → w = x ∨ w = y) :
    (smoothG G v x y).Connected := by
  have hxv : x ≠ v := (G.ne_of_adj hvx).symm
  have hyv : y ≠ v := (G.ne_of_adj hvy).symm
  let f : V → {u // u ≠ v} := fun u => if h : u = v then ⟨x, hxv⟩ else ⟨u, h⟩
  have hfa : ∀ a : {u // u ≠ v}, f a.1 = a := fun a => by simp [f, a.2]
  have hfv : f v = ⟨x, hxv⟩ := by simp [f]
  have hside : ∀ b, G.Adj v b → (smoothG G v x y).Reachable (f v) (f b) := by
    intro b hb
    have hbv : b ≠ v := (G.ne_of_adj hb).symm
    have hfb : f b = ⟨b, hbv⟩ := hfa ⟨b, hbv⟩
    rw [hfv, hfb]
    rcases hN b hb with rfl | rfl
    · rfl
    · by_cases hxb : x = b
      · subst hxb; rfl
      · apply SimpleGraph.Adj.reachable
        rw [smooth_adj]
        exact ⟨fun h => hxb (congrArg Subtype.val h), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have hf : ∀ a b, G.Adj a b → (smoothG G v x y).Reachable (f a) (f b) := by
    intro a b hab
    by_cases ha : a = v
    · subst ha; exact hside b hab
    · by_cases hb : b = v
      · subst hb; exact (hside a hab.symm).symm
      · rw [show f a = ⟨a, ha⟩ from hfa ⟨a, ha⟩, show f b = ⟨b, hb⟩ from hfa ⟨b, hb⟩]
        apply SimpleGraph.Adj.reachable
        rw [smooth_adj]
        exact ⟨fun h => G.ne_of_adj hab (congrArg Subtype.val h), Or.inl hab⟩
  have hreach : ∀ a b, G.Reachable a b → (smoothG G v x y).Reachable (f a) (f b) := by
    rintro a b ⟨p⟩
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hf _ _ h).trans ih
  rw [SimpleGraph.connected_iff]
  refine ⟨fun a b => ?_, ⟨⟨x, hxv⟩⟩⟩
  have := hreach a.1 b.1 (hG.preconnected a.1 b.1)
  rwa [hfa, hfa] at this

/-- Lift a cycle decomposition of the smoothed graph to `G`, without increasing its size. -/
private lemma lift_decomp {G : SimpleGraph V} [DecidableRel G.Adj] {v x y : V}
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hxy : x ≠ y) (hnxy : ¬ G.Adj x y)
    (hN : ∀ w, G.Adj v w → w = x ∨ w = y)
    [DecidableRel (smoothG G v x y).Adj]
    (D' : Finset (Finset (Sym2 {u // u ≠ v})))
    (h1 : ∀ S ∈ D', IsCycleEdgeSet (smoothG G v x y) S)
    (h2 : (D' : Set (Finset (Sym2 {u // u ≠ v}))).PairwiseDisjoint id)
    (h3 : D'.sup id = (smoothG G v x y).edgeFinset) :
    ∃ D : Finset (Finset (Sym2 V)), (∀ S ∈ D, IsCycleEdgeSet G S) ∧
      (D : Set (Finset (Sym2 V))).PairwiseDisjoint id ∧ D.sup id = G.edgeFinset ∧
      D.card ≤ D'.card := by
  have hxv : x ≠ v := (G.ne_of_adj hvx).symm
  have hyv : y ≠ v := (G.ne_of_adj hvy).symm
  set x' : {u // u ≠ v} := ⟨x, hxv⟩ with hx'
  set y' : {u // u ≠ v} := ⟨y, hyv⟩ with hy'
  set emb : Sym2 {u // u ≠ v} → Sym2 V := Sym2.map Subtype.val with hemb
  have emb_inj : Function.Injective emb := Sym2.map.injective Subtype.val_injective
  have emb_v : ∀ e, v ∉ emb e := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      rw [hemb, Sym2.map_mk, Sym2.mem_iff]
      rintro (h | h)
      · exact a.2 h.symm
      · exact b.2 h.symm
  have emb_xy : emb s(x', y') = s(x, y) := rfl
  have hS_edge : ∀ S ∈ D', ∀ e ∈ S, e ∈ (smoothG G v x y).edgeSet := by
    intro S hS e he
    have : e ∈ D'.sup id := Finset.le_sup (f := id) hS he
    rw [h3, SimpleGraph.mem_edgeFinset] at this
    exact this
  have emb_edge : ∀ e ∈ (smoothG G v x y).edgeSet, e ≠ s(x', y') → emb e ∈ G.edgeSet := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      intro he hne
      rw [SimpleGraph.mem_edgeSet, smooth_adj] at he
      rw [hemb, Sym2.map_mk, SimpleGraph.mem_edgeSet]
      rcases he.2 with h | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact h
      · have ha' : a = x' := Subtype.ext ha
        have hb' : b = y' := Subtype.ext hb
        exact absurd (by rw [ha', hb']) hne
      · have ha' : a = y' := Subtype.ext ha
        have hb' : b = x' := Subtype.ext hb
        exact absurd (by rw [ha', hb', Sym2.eq_swap]) hne
  let L : Finset (Sym2 {u // u ≠ v}) → Finset (Sym2 V) := fun S =>
    if s(x', y') ∈ S then insert s(x, v) (insert s(v, y) ((S.erase s(x', y')).image emb))
    else S.image emb
  have L_cases : ∀ S t, t ∈ L S →
      (s(x', y') ∈ S ∧ (t = s(x, v) ∨ t = s(v, y))) ∨
        ∃ e ∈ S, e ≠ s(x', y') ∧ emb e = t := by
    intro S t ht
    simp only [L] at ht
    split_ifs at ht with hS
    · rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_image] at ht
      rcases ht with h | h | ⟨e, he, rfl⟩
      · exact Or.inl ⟨hS, Or.inl h⟩
      · exact Or.inl ⟨hS, Or.inr h⟩
      · rw [Finset.mem_erase] at he
        exact Or.inr ⟨e, he.2, he.1, rfl⟩
    · rw [Finset.mem_image] at ht
      obtain ⟨e, he, rfl⟩ := ht
      exact Or.inr ⟨e, he, fun h => hS (h ▸ he), rfl⟩
  have L_emb : ∀ S e, e ∈ S → e ≠ s(x', y') → emb e ∈ L S := by
    intro S e he hne
    simp only [L]
    split_ifs
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hne, he⟩)))
    · exact Finset.mem_image_of_mem _ he
  have L_new : ∀ S, s(x', y') ∈ S → s(x, v) ∈ L S ∧ s(v, y) ∈ L S := by
    intro S hS
    simp only [L, if_pos hS]
    exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  have L_of_emb : ∀ S e, emb e ∈ L S → e ∈ S := by
    intro S e he
    rcases L_cases S _ he with ⟨_, h | h⟩ | ⟨e', he', _, h⟩
    · exact absurd (h ▸ Sym2.mem_mk_right x v) (emb_v e)
    · exact absurd (h ▸ Sym2.mem_mk_left v y) (emb_v e)
    · rw [emb_inj h] at he'; exact he'
  have L_of_new : ∀ S t, t ∈ L S → v ∈ t → s(x', y') ∈ S := by
    intro S t ht hvt
    rcases L_cases S t ht with ⟨hS, _⟩ | ⟨e, _, _, rfl⟩
    · exact hS
    · exact absurd hvt (emb_v e)
  have L_sub : ∀ S ∈ D', ∀ t ∈ L S, t ∈ G.edgeSet := by
    intro S hS t ht
    rcases L_cases S t ht with ⟨_, rfl | rfl⟩ | ⟨e, he, hne, rfl⟩
    · exact hvx.symm
    · exact hvy
    · exact emb_edge e (hS_edge S hS e he) hne
  have L_cyc : ∀ S ∈ D', IsCyc (L S) := by
    intro S hS
    have hc := smooth_cyc (h1 S hS)
    by_cases hin : s(x', y') ∈ S
    · have hxyS : s(x, y) ∈ S.image emb := emb_xy ▸ Finset.mem_image_of_mem _ hin
      have hw : ∀ e ∈ S.image emb, v ∉ e := by
        intro e he
        obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he
        exact emb_v e'
      have := cyc_subdivide hc hxyS hw
      simp only [L, if_pos hin]
      rwa [Finset.image_erase emb_inj, emb_xy]
    · simp only [L, if_neg hin]
      exact hc
  refine ⟨D'.image L, ?_, ?_, ?_, Finset.card_image_le⟩
  · intro T hT
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hT
    exact cyc_transfer (L_cyc S hS) (L_sub S hS)
  · intro A hA B hB hAB
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA)
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB)
    have hST : S ≠ T := fun h => hAB (h ▸ rfl)
    have hdis : Disjoint S T := h2 (Finset.mem_coe.mpr hS) (Finset.mem_coe.mpr hT) hST
    rw [Function.onFun, id, id, Finset.disjoint_left]
    intro t htS htT
    rcases L_cases S t htS with ⟨hxyS, h⟩ | ⟨e, he, _, rfl⟩
    · have hvt : v ∈ t := by
        rcases h with rfl | rfl
        · exact Sym2.mem_mk_right x v
        · exact Sym2.mem_mk_left v y
      exact Finset.disjoint_left.mp hdis hxyS (L_of_new T t htT hvt)
    · exact Finset.disjoint_left.mp hdis he (L_of_emb T e htT)
  · have hxy'E : s(x', y') ∈ (smoothG G v x y).edgeSet := by
      rw [SimpleGraph.mem_edgeSet, smooth_adj]
      exact ⟨fun h => hxy (congrArg Subtype.val h), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    obtain ⟨S0, hS0, hxyS0⟩ : ∃ S ∈ D', s(x', y') ∈ id S := by
      rw [← Finset.mem_sup, h3, SimpleGraph.mem_edgeFinset]; exact hxy'E
    ext t
    rw [Finset.mem_sup, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨A, hA, htA⟩
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hA
      exact L_sub S hS t htA
    · intro ht
      induction t using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet] at ht
        by_cases ha : a = v
        · subst ha
          refine ⟨L S0, Finset.mem_image_of_mem _ hS0, ?_⟩
          rcases hN b ht with rfl | rfl
          · rw [Sym2.eq_swap]; exact (L_new S0 hxyS0).1
          · exact (L_new S0 hxyS0).2
        · by_cases hb : b = v
          · subst hb
            refine ⟨L S0, Finset.mem_image_of_mem _ hS0, ?_⟩
            rcases hN a ht.symm with rfl | rfl
            · exact (L_new S0 hxyS0).1
            · rw [Sym2.eq_swap]; exact (L_new S0 hxyS0).2
          · set e : Sym2 {u // u ≠ v} := s(⟨a, ha⟩, ⟨b, hb⟩) with he_def
            have heE : e ∈ (smoothG G v x y).edgeSet := by
              rw [he_def, SimpleGraph.mem_edgeSet, smooth_adj]
              exact ⟨fun h => G.ne_of_adj ht (congrArg Subtype.val h), Or.inl ht⟩
            have hne : e ≠ s(x', y') := by
              intro h
              rw [he_def, Sym2.eq_iff] at h
              rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have h1' := congrArg Subtype.val h1
                have h2' := congrArg Subtype.val h2
                simp only [hx', hy'] at h1' h2'
                rw [h1', h2'] at ht; exact hnxy ht
              · have h1' := congrArg Subtype.val h1
                have h2' := congrArg Subtype.val h2
                simp only [hx', hy'] at h1' h2'
                rw [h1', h2'] at ht; exact hnxy ht.symm
            obtain ⟨S, hS, heS⟩ : ∃ S ∈ D', e ∈ id S := by
              rw [← Finset.mem_sup, h3, SimpleGraph.mem_edgeFinset]; exact heE
            exact ⟨L S, Finset.mem_image_of_mem _ hS, L_emb S e heS hne⟩

end Basic

private theorem key (h1 : H1) (h2 : H2) : ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V = n →
    G.Connected → (∀ v, Even (G.degree v)) → 5 ≤ G.maxDegree →
      ∃ D : Finset (Finset (Sym2 V)), (∀ S ∈ D, IsCycleEdgeSet G S) ∧
        (D : Set (Finset (Sym2 V))).PairwiseDisjoint id ∧ D.sup id = G.edgeFinset ∧
        2 * D.card ≤ Fintype.card V - 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ G _ hn hconn heven hmax
  by_cases hred : ∃ v x y : V, G.degree v = 2 ∧ G.Adj v x ∧ G.Adj v y ∧ x ≠ y ∧ ¬ G.Adj x y
  · obtain ⟨v, x, y, hdeg, hvx, hvy, hxy, hnxy⟩ := hred
    have hN : ∀ w, G.Adj v w → w = x ∨ w = y := by
      intro w hw
      by_contra hc
      push Not at hc
      have hsub : ({x, y, w} : Finset V) ⊆ G.neighborFinset v := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> simpa
      have h3 : ({x, y, w} : Finset V).card = 3 := by
        rw [Finset.card_eq_three]; exact ⟨x, y, w, hxy, Ne.symm hc.1, Ne.symm hc.2, rfl⟩
      have := Finset.card_le_card hsub
      rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg, h3] at this
      omega
    classical
    have hcard : Fintype.card {u // u ≠ v} = n - 1 := by
      rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, hn]
    have hpos : 0 < n := hn ▸ Fintype.card_pos_iff.mpr ⟨v⟩
    have : Nonempty V := ⟨v⟩
    obtain ⟨w, hw⟩ := G.exists_maximal_degree_vertex
    have hwv : w ≠ v := by
      rintro rfl; omega
    have hmax' : 5 ≤ (smoothG G v x y).maxDegree := by
      have := (smoothG G v x y).degree_le_maxDegree ⟨w, hwv⟩
      rw [smooth_degree hvx hvy hxy hnxy hN] at this
      have h' : G.degree w ≤ (smoothG G v x y).maxDegree := this
      omega
    obtain ⟨D', hD1, hD2, hD3, hD4⟩ := ih (n - 1) (by omega) {u // u ≠ v} (smoothG G v x y)
      hcard (smooth_connected hconn hvx hvy hN)
      (fun a => by rw [smooth_degree hvx hvy hxy hnxy hN]; exact heven a.1) hmax'
    obtain ⟨D, hE1, hE2, hE3, hE4⟩ := lift_decomp hvx hvy hxy hnxy hN D' hD1 hD2 hD3
    refine ⟨D, hE1, hE2, hE3, ?_⟩
    rw [hcard] at hD4
    omega
  · push Not at hred
    by_cases hmin : ∀ v, 4 ≤ G.degree v
    · exact h1 V G hconn heven hmax hmin
    · push Not at hmin
      obtain ⟨v, hv⟩ := hmin
      have : Nonempty V := ⟨v⟩
      obtain ⟨w, hw⟩ := G.exists_maximal_degree_vertex
      have hpos : 0 < G.degree v := by
        by_cases hvw : v = w
        · subst hvw; omega
        · obtain ⟨p⟩ := hconn.preconnected v w
          cases p with
          | nil => exact absurd rfl hvw
          | cons h _ => exact (G.degree_pos_iff_exists_adj v).mpr ⟨_, h⟩
      have h2v : G.degree v = 2 := by
        obtain ⟨k, hk⟩ := heven v
        omega
      exact h2 V G hconn heven hmax ⟨v, h2v⟩ hred

theorem main : H1 → H2 → OMA.R_opg_decomposing_an_eulerian_graph_into_cycles_R1.H2 := by
  intro h1 h2 V _ _ G _ hconn heven hmax
  exact key h1 h2 _ V G rfl hconn heven hmax

end OMA.R_opg_decomposing_an_eulerian_graph_into_cycles_R1_H2_R3
