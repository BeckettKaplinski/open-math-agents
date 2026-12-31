import OMAStatements.S_mo_82501_c2
open OMA.S_mo_82501_c2 Polynomial SimpleGraph
open scoped Classical

namespace CutProof
variable {n : ℕ} {G : SimpleGraph (Fin n)} (h : G.IsTree)

private def covers (G : SimpleGraph (Fin n)) (A : Finset (Sym2 (Fin n))) (x y : (Fin n)) : Prop :=
  ∀ f ∈ A, ¬ (G.deleteEdges {f}).Reachable x y

private lemma path_cut (x y : (Fin n)) (f : (Sym2 (Fin n))) :
    f ∈ pathEdges h (x,y) ↔ ¬ (G.deleteEdges {f}).Reachable x y := by
  induction f using Sym2.inductionOn with
  | _ a b =>
    let p := (h.existsUnique_path x y).exists.choose
    have hp : p.IsPath := (h.existsUnique_path x y).exists.choose_spec
    change s(a,b) ∈ p.edges.toFinset ↔ _
    rw [List.mem_toFinset, reachable_deleteEdges_iff_exists_walk]
    constructor
    · rintro hm ⟨q,hq⟩
      have eq : p = (q.toPath : G.Walk x y) :=
        (h.existsUnique_path x y).unique hp q.toPath.property
      rw [eq] at hm
      exact hq (q.edges_toPath_subset_edges hm)
    · exact fun hn => by_contra fun hm => hn ⟨p,hm⟩

private lemma out_pair (e : (Sym2 (Fin n))) : s(e.out.1,e.out.2) = e := by
  exact Quot.out_eq e

private lemma across {e : (Sym2 (Fin n))} {x y : (Fin n)} (hx : x ∈ side G e) (hy : y ∉ side G e) :
    ¬ (G.deleteEdges {e}).Reachable x y := by
  simp only [side, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  exact fun r => hy (hx.trans r)

include h in
private lemma same {e : (Sym2 (Fin n))} {x y : (Fin n)} (hs : x ∈ side G e ↔ y ∈ side G e) :
    (G.deleteEdges {e}).Reachable x y := by
  simp only [side, Finset.mem_filter, Finset.mem_univ, true_and] at hs
  by_cases hx : (G.deleteEdges {e}).Reachable e.out.1 x
  · exact hx.symm.trans (hs.mp hx)
  have hy := mt hs.mpr hx
  have he : s(e.out.2,e.out.1) = e := (Sym2.eq_swap).trans (out_pair e)
  let p := (h.existsUnique_path x y).exists.choose
  have hp : p.IsPath := (h.existsUnique_path x y).exists.choose_spec
  by_contra hn
  have hm := p.mem_edges_of_not_reachable_deleteEdges hn
  exact hp.isTrail.not_mem_edges_of_not_reachable (x := e.out.2) (y := e.out.1)
    (by rw [he]; exact fun r => hx r.symm) (by rw [he]; exact fun r => hy r.symm)
    (by rw [he]; exact hm)

-- 若 f 分开同岸的两点，则 f 的端点也在该岸。
include h in
private lemma internal {e f : (Sym2 (Fin n))} {x y : (Fin n)} (hs : x ∈ side G e ↔ y ∈ side G e)
    (hn : ¬ (G.deleteEdges {f}).Reachable x y) :
    f.out.1 ∈ side G e ↔ x ∈ side G e := by
  let p := (h.existsUnique_path x y).exists.choose
  have hf : s(f.out.1,f.out.2) ∈ p.edges := by
    rw [out_pair]
    exact p.mem_edges_of_not_reachable_deleteEdges hn
  have hu := p.fst_mem_support_of_mem_edges hf
  have r : (G.deleteEdges {e}).Reachable x f.out.1 := by
    by_contra hr
    have hm := p.edges_takeUntil_subset_edges hu
      ((p.takeUntil _ hu).mem_edges_of_not_reachable_deleteEdges hr)
    exact (path_cut h x y e).mp (List.mem_toFinset.mpr hm) (same h hs)
  simp only [side, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun t => t.trans r.symm, fun t => t.trans r⟩

private lemma project {A : Finset (Sym2 (Fin n))} {S : Finset (Fin n)} {x y : (Fin n)}
    (hx : x ∈ S) (hy : y ∉ S) (hc : covers G A x y) : x ∈ bank G A S := by
  refine Finset.mem_filter.mpr ⟨hx, fun f hf mono z hz r => ?_⟩
  exact hc f hf (r.trans (mono z hz y (Finset.mem_compl.mpr hy)))

include h in
private lemma rectangle {A : Finset (Sym2 (Fin n))} {e : (Sym2 (Fin n))} {x y : (Fin n)} (he : e ∈ A) :
    (x,y) ∈ bank G A (side G e) ×ˢ bank G A (side G e)ᶜ ↔
      x ∈ side G e ∧ covers G A x y := by
  rw [Finset.mem_product]
  constructor
  · rintro ⟨hx,hy⟩
    obtain ⟨hx,hL⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy,hR⟩ := Finset.mem_filter.mp hy
    rw [compl_compl] at hR
    refine ⟨hx, fun f hf r => ?_⟩
    by_cases t : f.out.1 ∈ side G e
    · refine hL f hf ?_ y hy r
      intro u hu v hv
      simp only [Finset.mem_compl] at hu hv
      by_contra hn
      exact hu ((internal h (iff_of_false hu hv) hn).mp t)
    · refine hR f hf ?_ x hx r.symm
      intro u hu v hv
      by_contra hn
      exact t ((internal h (iff_of_true hu hv) hn).mpr hu)
  · rintro ⟨hx,hc⟩
    have hy : y ∉ side G e := fun hy => hc e he (same h (iff_of_true hx hy))
    exact ⟨project hx hy hc, project (Finset.mem_compl.mpr hy)
      (by simpa using hx) (fun f hf r => hc f hf r.symm)⟩

private lemma full (G : SimpleGraph (Fin n)) (e : (Sym2 (Fin n))) :
    bank G {e} (side G e) = side G e ∧ bank G {e} (side G e)ᶜ = (side G e)ᶜ := by
  constructor
  · refine Finset.Subset.antisymm (Finset.filter_subset _ _) ?_
    intro x hx
    refine Finset.mem_filter.mpr ⟨hx, ?_⟩
    intro f hf _ y hy
    obtain rfl := Finset.mem_singleton.mp hf
    exact across hx (Finset.mem_compl.mp hy)
  · refine Finset.Subset.antisymm (Finset.filter_subset _ _) ?_
    intro x hx
    refine Finset.mem_filter.mpr ⟨hx, ?_⟩
    intro f hf _ y hy r
    obtain rfl := Finset.mem_singleton.mp hf
    rw [compl_compl] at hy
    exact across hy (Finset.mem_compl.mp hx) r.symm

lemma single (G : SimpleGraph (Fin n)) (e : (Sym2 (Fin n))) : cutCount G {e} = singleCount G e := by
  have hn := Finset.singleton_nonempty e
  rw [cutCount, dif_pos hn]
  have eq := Finset.mem_singleton.mp hn.choose_spec
  simp [eq, (full G e).1, (full G e).2, Finset.card_compl, singleCount]

include h in
private lemma adjacent_count {A : Finset (Sym2 (Fin n))} {e : (Sym2 (Fin n))} (he : e ∈ A) (hg : e ∈ G.edgeFinset) :
    ((bank G A (side G e) ×ˢ bank G A (side G e)ᶜ).filter
      (fun t => G.Adj t.1 t.2)).card = if A.card = 1 then 1 else 0 := by
  have edge {x y : (Fin n)} (hc : covers G A x y) (ha : G.Adj x y) :
      A = {s(x,y)} := by
    have sub : ∀ f ∈ A, s(x,y) = f := by
      intro f hf
      by_contra hn
      exact hc f hf (deleteEdges_adj.mpr ⟨ha,by simpa using hn⟩).reachable
    ext f
    rw [Finset.mem_singleton]
    exact ⟨fun hf => (sub f hf).symm, fun hf => (hf.trans (sub e he)) ▸ he⟩
  split
  next one =>
    obtain ⟨u,hu⟩ := Finset.card_eq_one.mp one
    have eq : A = {e} := by simpa [Finset.mem_singleton.mp (hu ▸ he : e ∈ ({u} : Finset (Sym2 (Fin n))))] using hu
    have adj : G.Adj e.out.1 e.out.2 := by
      rw [← mem_edgeSet, out_pair]
      exact mem_edgeFinset.mp hg
    have hl : e.out.1 ∈ side G e := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl _⟩
    have hr : e.out.2 ∉ side G e := by
      have hb := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp h.isAcyclic adj)
      rw [out_pair] at hb
      exact fun hm => hb (Finset.mem_filter.mp hm).2
    apply Finset.card_eq_one.mpr
    refine ⟨(e.out.1,e.out.2), ?_⟩
    ext ⟨x,y⟩
    rw [Finset.mem_filter, Finset.mem_singleton, rectangle h he]
    constructor
    · rintro ⟨⟨hx,hc⟩,ha⟩
      have es : s(x,y) = s(e.out.1,e.out.2) := by
        rw [out_pair]
        exact Finset.singleton_inj.mp ((edge hc ha).symm.trans eq)
      rw [Sym2.eq, Sym2.rel_iff] at es
      rcases es with ⟨rfl,rfl⟩ | ⟨h1,h2⟩
      · rfl
      · exact False.elim (hr (h1 ▸ hx))
    · intro hh
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
      exact ⟨⟨hl, fun f hf => by
        have ef : f = e := Finset.mem_singleton.mp (eq ▸ hf)
        rw [ef]
        exact across hl hr⟩,adj⟩
  next many =>
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨x,y⟩ hm
    rw [Finset.mem_filter, rectangle h he] at hm
    exact many (by rw [edge hm.1.2 hm.2, Finset.card_singleton])

noncomputable def covering (A : Finset (Sym2 (Fin n))) :=
  (chords G).filter fun e => A ⊆ pathEdges h e

private def orderPair (t : Chord n) := if t.1 < t.2 then t else t.swap

include h in
lemma reduction (A : Finset (Sym2 (Fin n))) (ha : A ⊆ G.edgeFinset) :
    (covering h A).card = cutCount G A := by
  by_cases hn : A.Nonempty
  · rw [cutCount, dif_pos hn]
    let e := hn.choose
    have he : e ∈ A := hn.choose_spec
    let S := side G e
    let P := bank G A S ×ˢ bank G A Sᶜ
    let Q := P.filter fun t => ¬ G.Adj t.1 t.2
    have size : (P.filter fun t => G.Adj t.1 t.2).card + Q.card = P.card :=
      Finset.card_filter_add_card_filter_not _
    rw [adjacent_count h he (ha he), Finset.card_product] at size
    change _ = (bank G A S).card * (bank G A Sᶜ).card - _
    rw [← size, Nat.add_sub_cancel_left]
    have mem (x y : (Fin n)) : (x,y) ∈ covering h A ↔
        x < y ∧ ¬G.Adj x y ∧ covers G A x y := by
      simp only [covering, chords, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.subset_iff, path_cut, covers, and_assoc]
    have mq (x y : (Fin n)) : (x,y) ∈ Q ↔ (x ∈ S ∧ covers G A x y) ∧ ¬G.Adj x y :=
      (Finset.mem_filter.trans (and_congr_left' (rectangle h he)))
    have opp {x y : (Fin n)} (hc : covers G A x y) : ¬ (x ∈ S ↔ y ∈ S) :=
      fun hs => hc e he (same h hs)
    have rev {x y : (Fin n)} (hc : covers G A x y) : covers G A y x :=
      fun f hf r => hc f hf r.symm
    symm
    apply Finset.card_bij (fun t _ => orderPair t)
    · rintro ⟨x,y⟩ ht
      obtain ⟨⟨hx,hc⟩,had⟩ := (mq x y).mp ht
      have ne : x ≠ y := by rintro rfl; exact opp hc Iff.rfl
      unfold orderPair
      split
      · exact (mem x y).mpr ⟨by assumption,had,hc⟩
      · exact (mem y x).mpr ⟨lt_of_le_of_ne (le_of_not_gt (by assumption)) ne.symm,fun r => had r.symm,rev hc⟩
    · rintro ⟨x,y⟩ ht ⟨u,v⟩ hu eq
      obtain ⟨⟨hx,hc⟩,_⟩ := (mq x y).mp ht
      obtain ⟨⟨hu,hd⟩,_⟩ := (mq u v).mp hu
      have hy : y ∉ S := fun hy => opp hc (iff_of_true hx hy)
      simp only [orderPair, Prod.swap_prod_mk] at eq
      split_ifs at eq <;> simp only [Prod.mk.injEq] at eq <;> grind
    · rintro ⟨x,y⟩ ht
      obtain ⟨lt,had,hc⟩ := (mem x y).mp ht
      by_cases hx : x ∈ S
      · exact ⟨(x,y),(mq x y).mpr ⟨⟨hx,hc⟩,had⟩,by simp [orderPair,lt]⟩
      · have hy : y ∈ S := by_contra fun hy => opp hc (iff_of_false hx hy)
        exact ⟨(y,x),(mq y x).mpr ⟨⟨hy,rev hc⟩,fun r => had r.symm⟩,
          by simp [orderPair,not_lt_of_ge lt.le]⟩
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn, covering, cutCount]

end CutProof

open CutProof

theorem OMA.solution : type_of% @OMA.S_mo_82501_c2.main := by
  intro n G h p _ _
  let E := G.edgeFinset
  let Ω := (chords G).powersetCard p
  have count (A : Finset (Sym2 (Fin n))) (ha : A ⊆ E) :
      (Ω.filter (fun B => A ⊆ common h B)).card = (cutCount G A).choose p := by
    rw [← reduction h A ha, ← Finset.card_powersetCard]
    congr 1
    ext B
    simp only [Ω, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hb, hn⟩, hall⟩
      refine ⟨fun e he => Finset.mem_filter.mpr ⟨hb he, ?_⟩, hn⟩
      intro u hu
      exact (Finset.mem_filter.mp (hall hu)).2 e he
    · rintro ⟨hb, hn⟩
      refine ⟨⟨fun e he => (Finset.mem_filter.mp (hb he)).1, hn⟩, ?_⟩
      intro u hu
      exact Finset.mem_filter.mpr ⟨ha hu, fun e he => (Finset.mem_filter.mp (hb he)).2 hu⟩
  have expand (B : Finset (Chord n)) :
      (X : Polynomial ℚ) ^ (common h B).card =
      ∑ A ∈ E.powerset, if A ⊆ common h B then (X - 1) ^ A.card else 0 := by
    rw [← Finset.sum_filter]
    have hs : E.powerset.filter (fun A => A ⊆ common h B) = (common h B).powerset := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨And.right, fun ha => ⟨ha.trans (Finset.filter_subset _ _), ha⟩⟩
    rw [hs]
    simpa using (Finset.prod_add_one (f := fun _ : Sym2 (Fin n) => (X : Polynomial ℚ) - 1)
      (common h B))
  have gen : (∑ B ∈ Ω, (X : Polynomial ℚ) ^ (common h B).card) =
      ∑ A ∈ E.powerset, C ((cutCount G A).choose p : ℚ) * (X - 1) ^ A.card := by
    simp_rw [expand]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro A ha
    rw [← Finset.sum_filter, Finset.sum_const, count A (Finset.mem_powerset.mp ha)]
    simp [nsmul_eq_mul]
  constructor
  · intro k
    congr 1
    have hc := congrArg (fun q : Polynomial ℚ => q.coeff k) gen
    simpa [Polynomial.finset_sum_coeff, Polynomial.coeff_X_pow, eq_comm] using hc
  · congr 1
    change (∑ B ∈ Ω, ((common h B).card : ℚ)) = _
    have hs (B : Finset (Chord n)) : ((common h B).card : ℚ) =
        ∑ u ∈ E, if {u} ⊆ common h B then (1:ℚ) else 0 := by
      simp only [Finset.singleton_subset_iff, Finset.sum_boole]
      have heq : E.filter (fun u => u ∈ common h B) = common h B := by
        ext u
        simp only [Finset.mem_filter]
        exact ⟨And.right, fun hu => ⟨Finset.filter_subset _ _ hu, hu⟩⟩
      rw [heq]
    simp_rw [hs]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.sum_boole, count {u} (Finset.singleton_subset_iff.mpr hu), single]
