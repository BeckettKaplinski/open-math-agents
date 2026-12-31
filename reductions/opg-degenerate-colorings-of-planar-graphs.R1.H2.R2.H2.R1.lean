import OMAReductions.R_opg_degenerate_colorings_of_planar_graphs_R1_H2_R2

/-!
# Structural reduction of `opg-degenerate-colorings-of-planar-graphs.R1.H2.R2.H2`

From the non-reducibility hypothesis in `R1.H2.R2.H2` (no locally injective homomorphism into a
smaller planar graph, a graph with a width-4 chordal completion, or a forest-path product
subgraph), we establish four unconditional structural lower bounds:

1. **No isolated vertices (`δ(G) ≥ 1`)**: an isolated vertex folds onto a smaller planar subgraph
   on `Fin (n - 1)` via a strictly monotone embedding, contradicting the planar-folding clause.
2. **Vertex cover number `≥ 5`**: any vertex cover `S` of size `≤ 4` yields a split chordal
   supergraph `J ≥ G` of width `≤ 4`, contradicting the chordal-completion clause. Consequently,
   every independent set satisfies `|I| + 5 ≤ n`.
3. **Feedback vertex number `≥ 4`**: if deleting a set `S` of size `≤ 3` leaves an acyclic graph
   `G - S`, peeling leaves produces an ordering of `V \ S` with at most one earlier neighbor per
   vertex; prepending `S` as a universal clique yields an explicit width-4 chordal completion
   `J ≥ G`, contradicting the chordal-completion clause.
4. **Order bound `7 ≤ n` for `K_4`-free graphs**: on `n = 6`, vertex cover number `≥ 5` forces
   every pair of distinct vertices to be adjacent (`K_6`), which contains a `K_4`.

The remaining core splits structurally by clique number into:
* `H1`: `K_4`-free (`G.CliqueFree 4`, hence `7 ≤ n`) planar graphs carrying `δ(G) ≥ 1`,
  vertex cover `≥ 5`, feedback vertex number `≥ 4`, and the non-reducibility hypothesis.
* `H2`: `K_4`-containing (`¬ G.CliqueFree 4`, `6 ≤ n`) planar graphs carrying `δ(G) ≥ 1`,
  vertex cover `≥ 5`, feedback vertex number `≥ 4`, and the non-reducibility hypothesis.
-/

namespace OMA.R_opg_degenerate_colorings_of_planar_graphs_R1_H2_R2_H2_R1

open OMA.S_opg_degenerate_colorings_of_planar_graphs
open OMA.R_opg_degenerate_colorings_of_planar_graphs_R1
open OMA.R_opg_degenerate_colorings_of_planar_graphs_R1_H2_R2
open SimpleGraph

open Classical in
/-- Non-reducibility hypothesis carried by `R1.H2.R2.H2`: no locally injective homomorphism
into a smaller planar graph, a width-4 chordal completion, or a forest-path product subgraph. -/
private abbrev NotReducible {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ¬ ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (f : G →g H),
    (∀ v a b, G.Adj v a → G.Adj v b → f a = f b → a = b) ∧
    ((m < n ∧ Planar H) ∨ (∃ (J : SimpleGraph (Fin m)) (rank : Fin m → ℕ), H ≤ J ∧ Function.Injective rank ∧
    (∀ v, (Finset.univ.filter (fun w => J.Adj v w ∧ rank w < rank v)).card ≤ 4) ∧
    ∀ v a b, J.Adj v a → J.Adj v b → rank a < rank v → rank b < rank v → a ≠ b → J.Adj a b) ∨ (∃ (row col : Fin m → ℕ) (parent depth : ℕ → ℕ),
    Function.Injective (fun v => (row v, col v)) ∧
    ∀ v w, H.Adj v w →
      (row v = row w ∧ (col v + 1 = col w ∨ col w + 1 = col v)) ∨
      (parent (row v) = row w ∧ depth (row v) = depth (row w) + 1 ∧
        col v ≤ col w + 1 ∧ col w ≤ col v + 1) ∨
      (parent (row w) = row v ∧ depth (row w) = depth (row v) + 1 ∧
        col v ≤ col w + 1 ∧ col w ≤ col v + 1)))

/-! ### Part 1: Planarity of vertex-deleted subgraphs and elimination of isolated vertices -/

/-- Pulling back a planar graph along a strictly monotone map `emb : Fin m → Fin n` preserves
`Planar`. -/
private lemma planar_comap_strictMono {m n : ℕ} {G : SimpleGraph (Fin n)} (hP : Planar G)
    (emb : Fin m → Fin n) (hmono : StrictMono emb) :
    Planar (G.comap emb) := by
  obtain ⟨pos, hpos_inj, arc, harc1, harc2, harc3⟩ := hP
  let liftEdge : Edge (G.comap emb) → Edge G := fun e =>
    ⟨(emb e.1.1, emb e.1.2), hmono e.2.1, e.2.2⟩
  have hlift_inj : Function.Injective liftEdge := by
    intro e1 e2 heq
    have h1 : emb e1.1.1 = emb e2.1.1 := congrArg (fun x => x.1.1) heq
    have h2 : emb e1.1.2 = emb e2.1.2 := congrArg (fun x => x.1.2) heq
    exact Subtype.ext (Prod.ext (hmono.injective h1) (hmono.injective h2))
  refine ⟨pos ∘ emb, hpos_inj.comp hmono.injective, fun e => arc (liftEdge e), ?_, ?_, ?_⟩
  · intro e
    exact harc1 (liftEdge e)
  · intro e v
    exact harc2 (liftEdge e) (emb v)
  · intro e f hef
    exact harc3 (liftEdge e) (liftEdge f) (fun h => hef (hlift_inj h))

/-- Every graph satisfying `NotReducible` (`2 ≤ n`, `Planar G`) has no isolated vertex. -/
lemma no_isolated_vertex {n : ℕ} {G : SimpleGraph (Fin n)} (hn : 2 ≤ n)
    (hP : Planar G) (hnr : NotReducible G) :
    ∀ v : Fin n, ∃ w : Fin n, G.Adj v w := by
  intro v0
  by_contra hiso
  push Not at hiso
  let emb : Fin (n - 1) → Fin n := fun i =>
    if i.1 < v0.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩
  have hmono : StrictMono emb := by
    intro a b hab
    change (emb a).1 < (emb b).1
    dsimp [emb]
    split_ifs <;> (dsimp; omega)
  have hemb_ne : ∀ i : Fin (n - 1), emb i ≠ v0 := by
    intro i heq
    have hval : (emb i).1 = v0.1 := congrArg Fin.val heq
    dsimp [emb] at hval
    split_ifs at hval <;> (dsimp at hval; omega)
  let H : SimpleGraph (Fin (n - 1)) := G.comap emb
  have hPH : Planar H := planar_comap_strictMono hP emb hmono
  let fFun : Fin n → Fin (n - 1) := fun x =>
    if hx : x.1 < v0.1 then ⟨x.1, by omega⟩
    else if hx2 : x.1 = v0.1 then ⟨0, by omega⟩
    else ⟨x.1 - 1, by omega⟩
  have hemb_f : ∀ x : Fin n, x ≠ v0 → emb (fFun x) = x := by
    intro x hxv
    have hne : x.1 ≠ v0.1 := fun h => hxv (Fin.ext h)
    apply Fin.ext
    dsimp [emb, fFun]
    by_cases hlt : x.1 < v0.1
    · rw [dif_pos hlt]
      dsimp
      rw [if_pos hlt]
    · rw [dif_neg hlt, if_neg hne]
      dsimp
      rw [if_neg (by omega)]
      dsimp
      omega
  let f : G →g H :=
    { toFun := fFun
      map_rel' := by
        intro a b hab
        have hav : a ≠ v0 := fun h => hiso b (h ▸ hab)
        have hbv : b ≠ v0 := fun h => hiso a (h ▸ hab.symm)
        change G.Adj (emb (fFun a)) (emb (fFun b))
        rw [hemb_f a hav, hemb_f b hbv]
        exact hab }
  apply hnr
  refine ⟨n - 1, H, f, ?_, Or.inl ⟨by omega, hPH⟩⟩
  intro v a b hva hvb hfab
  have hav : a ≠ v0 := fun h => hiso v (h ▸ hva.symm)
  have hbv : b ≠ v0 := fun h => hiso v (h ▸ hvb.symm)
  calc a = emb (fFun a) := (hemb_f a hav).symm
    _ = emb (fFun b) := congrArg emb hfab
    _ = b := hemb_f b hbv

/-! ### Part 2: Vertex cover lower bound (`≥ 5`) and independence upper bound -/

/-- Every graph satisfying `NotReducible` has no vertex cover of size `≤ 4`. -/
lemma five_le_vertex_cover {n : ℕ} {G : SimpleGraph (Fin n)} (hnr : NotReducible G)
    (S : Finset (Fin n)) (hcov : ∀ u v : Fin n, G.Adj u v → u ∈ S ∨ v ∈ S) :
    5 ≤ S.card := by
  classical
  by_contra hlt
  have hS4 : S.card ≤ 4 := by omega
  let J : SimpleGraph (Fin n) :=
    { Adj := fun x y => x ≠ y ∧ (x ∈ S ∨ y ∈ S)
      symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩ }
  have hGJ : G ≤ J := fun u v huv => ⟨G.ne_of_adj huv, hcov u v huv⟩
  let rank : Fin n → ℕ := fun v => if v ∈ S then v.1 else n + v.1
  have hrank_inj : Function.Injective rank := by
    intro a b hab
    dsimp [rank] at hab
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · rw [if_pos ha, if_pos hb] at hab; exact Fin.ext hab
    · rw [if_pos ha, if_neg hb] at hab; omega
    · rw [if_neg ha, if_pos hb] at hab; omega
    · rw [if_neg ha, if_neg hb] at hab; exact Fin.ext (by omega)
  have hwidth : ∀ v : Fin n,
      (Finset.univ.filter (fun w => J.Adj v w ∧ rank w < rank v)).card ≤ 4 := by
    intro v
    have hsub : Finset.univ.filter (fun w => J.Adj v w ∧ rank w < rank v) ⊆ S := by
      intro w hw
      rcases (Finset.mem_filter.mp hw).2 with ⟨⟨-, hvw⟩, hrlt⟩
      by_cases hwS : w ∈ S
      · exact hwS
      · exfalso
        have hvS : v ∈ S := hvw.resolve_right hwS
        dsimp [rank] at hrlt
        rw [if_neg hwS, if_pos hvS] at hrlt
        omega
    exact (Finset.card_le_card hsub).trans hS4
  have hclique : ∀ v a b : Fin n,
      J.Adj v a → J.Adj v b → rank a < rank v → rank b < rank v → a ≠ b → J.Adj a b := by
    intro v a b hva _ hra _ hab
    have haS : a ∈ S := by
      by_contra haS
      have hvS : v ∈ S := hva.2.resolve_right haS
      dsimp [rank] at hra
      rw [if_neg haS, if_pos hvS] at hra
      omega
    exact ⟨hab, Or.inl haS⟩
  apply hnr
  refine ⟨n, G, SimpleGraph.Hom.id, fun _ _ _ _ _ h => h,
    Or.inr (Or.inl ⟨J, rank, hGJ, hrank_inj, fun v => by convert hwidth v, hclique⟩)⟩

/-- Consequently, every independent set `I` satisfies `I.card + 5 ≤ n`. -/
lemma indep_add_five_le {n : ℕ} {G : SimpleGraph (Fin n)} (hnr : NotReducible G)
    (I : Finset (Fin n)) (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) :
    I.card + 5 ≤ n := by
  classical
  let S : Finset (Fin n) := Finset.univ \ I
  have hcov : ∀ u v : Fin n, G.Adj u v → u ∈ S ∨ v ∈ S := by
    intro u v huv
    by_cases hu : u ∈ I
    · right
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hv => hI u hu v hv huv⟩
    · left
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩
  have h5 := five_le_vertex_cover hnr S hcov
  have hsum : I.card + S.card = n := by
    have hdisj : Disjoint I S := Finset.disjoint_sdiff
    have hunion : I ∪ S = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ I)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  omega

/-! ### Part 3: Forest leaf-peeling and feedback vertex number lower bound (`≥ 4`) -/

/-- In any finite acyclic graph `F`, every nonempty finset `A` has a vertex with at most one
neighbour in `A`. -/
private lemma acyclic_finset_exists_leaf {W : Type} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) [DecidableRel F.Adj] (hF : F.IsAcyclic) :
    ∀ A : Finset W, A.Nonempty →
      ∃ v ∈ A, (A.filter (F.Adj v)).card ≤ 1 := by
  classical
  intro A hAne
  -- Consider all simple paths contained in `A` and pick one of maximum length.
  have hlen_bound : ∀ {u v : W} (p : F.Walk u v), p.IsPath →
      (∀ x ∈ p.support, x ∈ A) → p.length ≤ A.card := by
    intro u v p hp hsub
    have hnd := hp.support_nodup
    have hcard : p.support.toFinset.card ≤ A.card :=
      Finset.card_le_card (fun x hx => hsub x (List.mem_toFinset.mp hx))
    rw [List.toFinset_card_of_nodup hnd] at hcard
    have := p.length_support
    omega
  let Lens : Finset ℕ := (Finset.range (A.card + 1)).filter (fun L =>
    ∃ (u v : W) (p : F.Walk u v), p.IsPath ∧ (∀ x ∈ p.support, x ∈ A) ∧ p.length = L)
  have hLens_ne : Lens.Nonempty := by
    obtain ⟨u0, hu0⟩ := hAne
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
      u0, u0, Walk.nil, Walk.IsPath.nil, ?_, rfl⟩⟩
    intro x hx
    simp only [Walk.support_nil, List.mem_singleton] at hx
    rwa [hx]
  let Lmax := Lens.max' hLens_ne
  have hLmax_mem := Finset.max'_mem Lens hLens_ne
  obtain ⟨u, v, p, hp, hpA, hplen⟩ := (Finset.mem_filter.mp hLmax_mem).2
  have huA : u ∈ A := hpA u (Walk.start_mem_support p)
  refine ⟨u, huA, ?_⟩
  -- Every neighbour `w ∈ A` of `u` must lie in `p.support` (else `Walk.cons` would give a longer path).
  have hmem_sup : ∀ w ∈ A, F.Adj u w → w ∈ p.support := by
    intro w hwA huw
    by_contra hnot
    let p' : F.Walk w v := Walk.cons huw.symm p
    have hp' : p'.IsPath := (Walk.cons_isPath_iff huw.symm p).mpr ⟨hp, hnot⟩
    have hp'A : ∀ x ∈ p'.support, x ∈ A := by
      intro x hx
      rw [Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact hwA
      · exact hpA x hx'
    have hlen' : p'.length = Lmax + 1 := by
      rw [Walk.length_cons, hplen]
    have hlt' : Lmax + 1 < A.card + 1 := by
      have := hlen_bound p' hp' hp'A
      omega
    have hmem' : Lmax + 1 ∈ Lens :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt', w, v, p', hp', hp'A, hlen'⟩
    have hle := Finset.le_max' Lens (Lmax + 1) hmem'
    omega
  -- Moreover, in an acyclic graph `F`, any neighbour `w` of `u` in `p.support` must be `p.snd`.
  have huniq : ∀ w1 ∈ A.filter (F.Adj u), ∀ w2 ∈ A.filter (F.Adj u), w1 = w2 := by
    intro w1 hw1 w2 hw2
    have hw1A : w1 ∈ A := (Finset.mem_filter.mp hw1).1
    have huw1 : F.Adj u w1 := (Finset.mem_filter.mp hw1).2
    have hw2A : w2 ∈ A := (Finset.mem_filter.mp hw2).1
    have huw2 : F.Adj u w2 := (Finset.mem_filter.mp hw2).2
    have hs1 : w1 ∈ p.support := hmem_sup w1 hw1A huw1
    have hs2 : w2 ∈ p.support := hmem_sup w2 hw2A huw2
    have h1 := hF.eq_snd_of_adj_start hp huw1 hs1
    have h2 := hF.eq_snd_of_adj_start hp huw2 hs2
    exact h1.trans h2.symm
  exact Finset.card_le_one.mpr huniq

/-- Every finite acyclic graph `F` admits an injective ranking where every vertex has at most one
earlier neighbour. -/
private lemma exists_forest_rank {W : Type} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) [DecidableRel F.Adj] (hF : F.IsAcyclic) :
    ∃ r : W → ℕ, Function.Injective r ∧
      ∀ v : W, (Finset.univ.filter (fun w => F.Adj v w ∧ r w < r v)).card ≤ 1 := by
  have key : ∀ A : Finset W,
      ∃ r : W → ℕ,
        (∀ x ∈ A, r x < A.card) ∧
        (∀ x ∈ A, ∀ y ∈ A, r x = r y → x = y) ∧
        (∀ v ∈ A, (A.filter (fun w => F.Adj v w ∧ r w < r v)).card ≤ 1) := by
    intro A
    induction A using Finset.strongInduction with
    | H A ih =>
      rcases A.eq_empty_or_nonempty with rfl | hne
      · exact ⟨fun _ => 0, by simp, by simp, by simp⟩
      obtain ⟨v0, hv0A, hv0_deg⟩ := acyclic_finset_exists_leaf F hF A hne
      obtain ⟨r, hr_lt, hr_inj, hr_deg⟩ := ih (A.erase v0) (Finset.erase_ssubset hv0A)
      have hcard_er : (A.erase v0).card = A.card - 1 := Finset.card_erase_of_mem hv0A
      have hpos : 0 < A.card := hne.card_pos
      refine ⟨Function.update r v0 (A.card - 1), ?_, ?_, ?_⟩
      · intro x hx
        by_cases hxv : x = v0
        · subst hxv; rw [Function.update_self]; omega
        · rw [Function.update_of_ne hxv]
          have := hr_lt x (Finset.mem_erase.mpr ⟨hxv, hx⟩)
          omega
      · intro x hx y hy hxy
        by_cases hxv : x = v0 <;> by_cases hyv : y = v0
        · exact hxv.trans hyv.symm
        · subst hxv
          rw [Function.update_self, Function.update_of_ne hyv] at hxy
          have := hr_lt y (Finset.mem_erase.mpr ⟨hyv, hy⟩)
          omega
        · subst hyv
          rw [Function.update_of_ne hxv, Function.update_self] at hxy
          have := hr_lt x (Finset.mem_erase.mpr ⟨hxv, hx⟩)
          omega
        · rw [Function.update_of_ne hxv, Function.update_of_ne hyv] at hxy
          exact hr_inj x (Finset.mem_erase.mpr ⟨hxv, hx⟩) y (Finset.mem_erase.mpr ⟨hyv, hy⟩) hxy
      · intro v hv
        by_cases hvv0 : v = v0
        · subst hvv0
          calc (A.filter (fun w => F.Adj v w ∧ Function.update r v (A.card - 1) w <
                Function.update r v (A.card - 1) v)).card
              ≤ (A.filter (F.Adj v)).card :=
                Finset.card_le_card (fun w hw =>
                  Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2.1⟩)
            _ ≤ 1 := hv0_deg
        · have hsub : A.filter (fun w => F.Adj v w ∧ Function.update r v0 (A.card - 1) w <
              Function.update r v0 (A.card - 1) v) ⊆
              (A.erase v0).filter (fun w => F.Adj v w ∧ r w < r v) := by
            intro w hw
            rcases Finset.mem_filter.mp hw with ⟨hwA, hvw, hrlt⟩
            rw [Function.update_of_ne hvv0] at hrlt
            have hwv0 : w ≠ v0 := by
              rintro rfl
              rw [Function.update_self] at hrlt
              have := hr_lt v (Finset.mem_erase.mpr ⟨hvv0, hv⟩)
              omega
            rw [Function.update_of_ne hwv0] at hrlt
            exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwv0, hwA⟩, hvw, hrlt⟩
          exact (Finset.card_le_card hsub).trans (hr_deg v (Finset.mem_erase.mpr ⟨hvv0, hv⟩))
  obtain ⟨r, -, hr_inj, hr_deg⟩ := key Finset.univ
  exact ⟨r, fun a b h => hr_inj a (Finset.mem_univ a) b (Finset.mem_univ b) h,
    fun v => hr_deg v (Finset.mem_univ v)⟩

/-- **Feedback vertex number `≥ 4`**: no set `S` of at most `3` vertices hits all cycles of a
graph satisfying `NotReducible`. -/
lemma not_acyclic_delete_le_three {n : ℕ} {G : SimpleGraph (Fin n)} (hnr : NotReducible G)
    (S : Finset (Fin n)) (hS3 : S.card ≤ 3) :
    ¬ (G.induce {v : Fin n | v ∉ S}).IsAcyclic := by
  classical
  intro hacyc
  let F := G.induce {v : Fin n | v ∉ S}
  obtain ⟨rF, hrF_inj, hrF_deg⟩ := exists_forest_rank F hacyc
  let J : SimpleGraph (Fin n) :=
    { Adj := fun x y => x ≠ y ∧ (x ∈ S ∨ y ∈ S ∨ G.Adj x y)
      symm := ⟨by
        intro x y ⟨hne, h⟩
        refine ⟨hne.symm, ?_⟩
        rcases h with h1 | h2 | h3
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h2
        · exact Or.inr (Or.inr h3.symm)⟩
      loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩ }
  have hGJ : G ≤ J := fun u v huv => ⟨G.ne_of_adj huv, Or.inr (Or.inr huv)⟩
  let rank : Fin n → ℕ := fun v =>
    if hv : v ∈ S then v.1 else n + rF ⟨v, hv⟩
  have hrank_inj : Function.Injective rank := by
    intro a b hab
    dsimp [rank] at hab
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · rw [dif_pos ha, dif_pos hb] at hab; exact Fin.ext hab
    · rw [dif_pos ha, dif_neg hb] at hab; omega
    · rw [dif_neg ha, dif_pos hb] at hab; omega
    · rw [dif_neg ha, dif_neg hb] at hab
      have hrf : rF ⟨a, ha⟩ = rF ⟨b, hb⟩ := by omega
      exact congrArg Subtype.val (hrF_inj hrf)
  have hwidth : ∀ v : Fin n,
      (Finset.univ.filter (fun w => J.Adj v w ∧ rank w < rank v)).card ≤ 4 := by
    intro v
    by_cases hv : v ∈ S
    · have hsub : Finset.univ.filter (fun w => J.Adj v w ∧ rank w < rank v) ⊆ S := by
        intro w hw
        have hrlt := (Finset.mem_filter.mp hw).2.2
        by_contra hwS
        dsimp [rank] at hrlt
        rw [dif_neg hwS, dif_pos hv] at hrlt
        omega
      exact (Finset.card_le_card hsub).trans (by omega)
    · let E1 : Finset (Fin n) :=
        Finset.univ.filter (fun w => J.Adj v w ∧ rank w < rank v ∧ w ∈ S)
      let E2 : Finset (Fin n) :=
        Finset.univ.filter (fun w => J.Adj v w ∧ rank w < rank v ∧ w ∉ S)
      have hE1 : E1.card ≤ 3 :=
        (Finset.card_le_card (fun w hw => (Finset.mem_filter.mp hw).2.2.2)).trans hS3
      have hE2 : E2.card ≤ 1 := by
        let F_earl : Finset ↥{x : Fin n | x ∉ S} :=
          Finset.univ.filter (fun w => F.Adj ⟨v, hv⟩ w ∧ rF w < rF ⟨v, hv⟩)
        have hsub_img : E2 ⊆ F_earl.image Subtype.val := by
          intro w hw
          rcases (Finset.mem_filter.mp hw).2 with ⟨⟨-, hJ⟩, hrlt, hwS⟩
          have hvw : G.Adj v w := by
            rcases hJ with h1 | h2 | h3
            · exact absurd h1 hv
            · exact absurd h2 hwS
            · exact h3
          have hrF_lt : rF ⟨w, hwS⟩ < rF ⟨v, hv⟩ := by
            dsimp [rank] at hrlt
            rw [dif_neg hwS, dif_neg hv] at hrlt
            omega
          exact Finset.mem_image.mpr
            ⟨⟨w, hwS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw, hrF_lt⟩, rfl⟩
        calc E2.card ≤ (F_earl.image Subtype.val).card := Finset.card_le_card hsub_img
          _ ≤ F_earl.card := Finset.card_image_le
          _ ≤ 1 := hrF_deg ⟨v, hv⟩
      have hunion : Finset.univ.filter (fun w => J.Adj v w ∧ rank w < rank v) ⊆ E1 ∪ E2 := by
        intro w hw
        rcases (Finset.mem_filter.mp hw).2 with ⟨hJ, hrlt⟩
        by_cases hwS : w ∈ S
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hJ, hrlt, hwS⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hJ, hrlt, hwS⟩)
      calc (Finset.univ.filter (fun w => J.Adj v w ∧ rank w < rank v)).card
          ≤ (E1 ∪ E2).card := Finset.card_le_card hunion
        _ ≤ E1.card + E2.card := Finset.card_union_le E1 E2
        _ ≤ 4 := by omega
  have hclique : ∀ v a b : Fin n,
      J.Adj v a → J.Adj v b → rank a < rank v → rank b < rank v → a ≠ b → J.Adj a b := by
    intro v a b hva hvb hra hrb hab
    by_cases haS : a ∈ S
    · exact ⟨hab, Or.inl haS⟩
    · by_cases hbS : b ∈ S
      · exact ⟨hab, Or.inr (Or.inl hbS)⟩
      · -- Neither `a` nor `b` lies in `S`, so `v ∉ S` and both `a, b` are earlier `F`-neighbours of `v`.
        exfalso
        have hvS : v ∉ S := by
          intro hvS
          dsimp [rank] at hra
          rw [dif_neg haS, dif_pos hvS] at hra
          omega
        have hGva : G.Adj v a := by
          rcases hva.2 with h1 | h2 | h3
          · exact absurd h1 hvS
          · exact absurd h2 haS
          · exact h3
        have hGvb : G.Adj v b := by
          rcases hvb.2 with h1 | h2 | h3
          · exact absurd h1 hvS
          · exact absurd h2 hbS
          · exact h3
        have hraF : rF ⟨a, haS⟩ < rF ⟨v, hvS⟩ := by
          dsimp [rank] at hra; rw [dif_neg haS, dif_neg hvS] at hra; omega
        have hrbF : rF ⟨b, hbS⟩ < rF ⟨v, hvS⟩ := by
          dsimp [rank] at hrb; rw [dif_neg hbS, dif_neg hvS] at hrb; omega
        have ha_mem : (⟨a, haS⟩ : ↥{x : Fin n | x ∉ S}) ∈
            Finset.univ.filter (fun w => F.Adj ⟨v, hvS⟩ w ∧ rF w < rF ⟨v, hvS⟩) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGva, hraF⟩
        have hb_mem : (⟨b, hbS⟩ : ↥{x : Fin n | x ∉ S}) ∈
            Finset.univ.filter (fun w => F.Adj ⟨v, hvS⟩ w ∧ rF w < rF ⟨v, hvS⟩) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGvb, hrbF⟩
        have heq := Finset.card_le_one.mp (hrF_deg ⟨v, hvS⟩) _ ha_mem _ hb_mem
        exact hab (congrArg Subtype.val heq)
  apply hnr
  refine ⟨n, G, SimpleGraph.Hom.id, fun _ _ _ _ _ h => h,
    Or.inr (Or.inl ⟨J, rank, hGJ, hrank_inj, fun v => by convert hwidth v, hclique⟩)⟩

/-- Any `K_4`-free graph on `Fin n` (`6 ≤ n`) satisfying `NotReducible` must have `7 ≤ n`. -/
lemma seven_le_of_cliqueFree_four {n : ℕ} {G : SimpleGraph (Fin n)} (hn : 6 ≤ n)
    (hcf4 : G.CliqueFree 4) (hnr : NotReducible G) :
    7 ≤ n := by
  by_contra hlt
  have hn6 : n = 6 := by omega
  subst hn6
  have hall : ∀ a b : Fin 6, a ≠ b → G.Adj a b := by
    intro a b hab
    by_contra hnot
    have hI : ∀ u ∈ ({a, b} : Finset (Fin 6)), ∀ v ∈ ({a, b} : Finset (Fin 6)), ¬ G.Adj u v := by
      intro u hu v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact G.loopless.irrefl _
      · exact hnot
      · exact fun h => hnot h.symm
      · exact G.loopless.irrefl _
    have hle := indep_add_five_le hnr ({a, b} : Finset (Fin 6)) hI
    rw [Finset.card_pair hab] at hle
    omega
  let K : Finset (Fin 6) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩}
  have hK : G.IsNClique 4 K := by
    refine ⟨fun a _ b _ hab => hall a b hab, by decide⟩
  exact hcf4 K hK

/-! ### Part 4: Reduced hypotheses and main theorem -/

open Classical in
/-- `H1`: `K_4`-free triangle-containing planar graphs on `7 ≤ n` vertices with no isolated
vertex, vertex cover number `≥ 5`, feedback vertex number `≥ 4`, and non-reducibility. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    7 ≤ n → ¬ G.IsAcyclic → ¬ G.CliqueFree 3 → G.CliqueFree 4 → Planar G →
    (∀ v : Fin n, ∃ w : Fin n, G.Adj v w) →
    (∀ S : Finset (Fin n), (∀ u v : Fin n, G.Adj u v → u ∈ S ∨ v ∈ S) → 5 ≤ S.card) →
    (∀ S : Finset (Fin n), S.card ≤ 3 → ¬ (G.induce {v : Fin n | v ∉ S}).IsAcyclic) →
    (¬ ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (f : G →g H),
      (∀ v a b, G.Adj v a → G.Adj v b → f a = f b → a = b) ∧
      ((m < n ∧ Planar H) ∨ (∃ (J : SimpleGraph (Fin m)) (rank : Fin m → ℕ), H ≤ J ∧ Function.Injective rank ∧
      (∀ v, (Finset.univ.filter (fun w => J.Adj v w ∧ rank w < rank v)).card ≤ 4) ∧
      ∀ v a b, J.Adj v a → J.Adj v b → rank a < rank v → rank b < rank v → a ≠ b → J.Adj a b) ∨ (∃ (row col : Fin m → ℕ) (parent depth : ℕ → ℕ),
      Function.Injective (fun v => (row v, col v)) ∧
      ∀ v w, H.Adj v w →
        (row v = row w ∧ (col v + 1 = col w ∨ col w + 1 = col v)) ∨
        (parent (row v) = row w ∧ depth (row v) = depth (row w) + 1 ∧
          col v ≤ col w + 1 ∧ col w ≤ col v + 1) ∨
        (parent (row w) = row v ∧ depth (row w) = depth (row v) + 1 ∧
          col v ≤ col w + 1 ∧ col w ≤ col v + 1)))) →
    ∃ C : G.Coloring (Fin 5), ∀ K : Finset (Fin 5), 1 ≤ K.card → K.card ≤ 4 →
      DegenerateOn G {v | C v ∈ K} (K.card - 1)

open Classical in
/-- `H2`: `K_4`-containing planar graphs on `6 ≤ n` vertices with no isolated vertex, vertex cover
number `≥ 5`, feedback vertex number `≥ 4`, and non-reducibility. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    6 ≤ n → ¬ G.IsAcyclic → ¬ G.CliqueFree 4 → Planar G →
    (∀ v : Fin n, ∃ w : Fin n, G.Adj v w) →
    (∀ S : Finset (Fin n), (∀ u v : Fin n, G.Adj u v → u ∈ S ∨ v ∈ S) → 5 ≤ S.card) →
    (∀ S : Finset (Fin n), S.card ≤ 3 → ¬ (G.induce {v : Fin n | v ∉ S}).IsAcyclic) →
    (¬ ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (f : G →g H),
      (∀ v a b, G.Adj v a → G.Adj v b → f a = f b → a = b) ∧
      ((m < n ∧ Planar H) ∨ (∃ (J : SimpleGraph (Fin m)) (rank : Fin m → ℕ), H ≤ J ∧ Function.Injective rank ∧
      (∀ v, (Finset.univ.filter (fun w => J.Adj v w ∧ rank w < rank v)).card ≤ 4) ∧
      ∀ v a b, J.Adj v a → J.Adj v b → rank a < rank v → rank b < rank v → a ≠ b → J.Adj a b) ∨ (∃ (row col : Fin m → ℕ) (parent depth : ℕ → ℕ),
      Function.Injective (fun v => (row v, col v)) ∧
      ∀ v w, H.Adj v w →
        (row v = row w ∧ (col v + 1 = col w ∨ col w + 1 = col v)) ∨
        (parent (row v) = row w ∧ depth (row v) = depth (row w) + 1 ∧
          col v ≤ col w + 1 ∧ col w ≤ col v + 1) ∨
        (parent (row w) = row v ∧ depth (row w) = depth (row v) + 1 ∧
          col v ≤ col w + 1 ∧ col w ≤ col v + 1)))) →
    ∃ C : G.Coloring (Fin 5), ∀ K : Finset (Fin 5), 1 ≤ K.card → K.card ≤ 4 →
      DegenerateOn G {v | C v ∈ K} (K.card - 1)

theorem main :
    H1 → H2 → OMA.R_opg_degenerate_colorings_of_planar_graphs_R1_H2_R2.H2 := by
  intro h1 h2 n G hn hacyc htri hplan hnr
  have hdeg1 := no_isolated_vertex (by omega) hplan hnr
  have hvc5 := five_le_vertex_cover hnr
  have hfvs4 := not_acyclic_delete_le_three hnr
  by_cases hcf4 : G.CliqueFree 4
  · exact h1 n G (seven_le_of_cliqueFree_four hn hcf4 hnr) hacyc htri hcf4 hplan
      hdeg1 hvc5 hfvs4 hnr
  · exact h2 n G hn hacyc hcf4 hplan hdeg1 hvc5 hfvs4 hnr

end OMA.R_opg_degenerate_colorings_of_planar_graphs_R1_H2_R2_H2_R1
