import OMAReductions.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2

open OMA.S_mo_196319 Metric Finset SimpleGraph
open scoped RealInnerProductSpace Classical

open OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1

private def ShortGraph (Y : Finset (Space 8)) : SimpleGraph Y where
  Adj x y := x ≠ y ∧ dist x.1 y.1 < 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [_root_.dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private abbrev Remainder {Y : Finset (Space 8)} (S : Set Y) :=
  ((⊤ : (ShortGraph Y).Subgraph).deleteVerts S).coe

private noncomputable def BlockCost {Y : Finset (Space 8)} (S : Set Y) : ℕ :=
  letI := Fintype.ofFinite (Remainder S).ConnectedComponent
  ∑ C : (Remainder S).ConnectedComponent, min 3 C.supp.ncard

private lemma across_components {Y : Finset (Space 8)} {S : Set Y}
    (hdiam : ∀ a ∈ Y, ∀ b ∈ Y, dist a b ≤ 1)
    {C D : (Remainder S).ConnectedComponent} (hCD : C ≠ D)
    {x y} (hx : x ∈ C.supp) (hy : y ∈ D.supp) :
    dist x.val.val y.val.val = 1 := by
  have hxy : x.val ≠ y.val := fun h =>
    hCD (SimpleGraph.ConnectedComponent.eq_of_common_vertex hx (by rw [Subtype.ext h]; exact hy))
  refine le_antisymm (hdiam x.val.val x.val.prop y.val.val y.val.prop) (le_of_not_gt ?_)
  intro hd
  have hsx : x.val ∉ S := x.prop.2
  have hsy : y.val ∉ S := y.prop.2
  have hadj : (Remainder S).Adj x y :=
    SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
      ⟨x.prop.1, hsx, y.prop.1, hsy, hxy, hd⟩)
  exact hCD (SimpleGraph.ConnectedComponent.eq_of_common_vertex hx
    ((D.mem_supp_congr_adj hadj).mpr hy))

private lemma components_le_seven {X Y : Finset (Space 8)} (hYX : Y ⊆ X)
    (hdiam : ∀ a ∈ X, ∀ b ∈ X, dist a b ≤ 1)
    (hcl : ∀ K ⊆ X, (∀ a ∈ K, ∀ b ∈ K, a ≠ b → dist a b = 1) → K.card < 8)
    (S : Set Y) : Nat.card (Remainder S).ConnectedComponent ≤ 7 := by
  let G := Remainder S
  letI := Fintype.ofFinite G.ConnectedComponent
  let v (C : G.ConnectedComponent) := C.nonempty_supp.choose
  have hv (C : G.ConnectedComponent) : v C ∈ C.supp := C.nonempty_supp.choose_spec
  let f (C : G.ConnectedComponent) : Space 8 := (v C).val.val
  have hfinj : Function.Injective f := fun C D h =>
    SimpleGraph.ConnectedComponent.eq_of_common_vertex (hv C)
      (by rw [show v C = v D from Subtype.ext (Subtype.ext h)]; exact hv D)
  let K := Finset.univ.image f
  have hK : K ⊆ X := by
    intro a ha
    obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp ha
    exact hYX (v C).val.prop
  have hk := hcl K hK (by
    intro a ha b hb hab
    obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨D, _, rfl⟩ := Finset.mem_image.mp hb
    exact across_components (fun x hx y hy => hdiam x (hYX hx) y (hYX hy))
      (fun h => hab (congrArg f h)) (hv C) (hv D))
  rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ] at hk
  change Nat.card G.ConnectedComponent ≤ 7
  rw [Nat.card_eq_fintype_card]
  omega

private lemma remainder_card {Y : Finset (Space 8)} (hY : Y.card = 16) (S : Set Y) :
    Nat.card ↥(((⊤ : (ShortGraph Y).Subgraph).deleteVerts S).verts) = 16 - S.ncard := by
  change ((⊤ : (ShortGraph Y).Subgraph).deleteVerts S).verts.ncard = _
  rw [Subgraph.deleteVerts_verts]
  rw [show (⊤ : (ShortGraph Y).Subgraph).verts = Set.univ from rfl]
  rw [← Set.compl_eq_univ_sdiff]
  rw [Set.ncard_compl]
  simp [Nat.card_eq_fintype_card, hY]

private lemma support_sum {V : Type} [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] :
    (∑ C : G.ConnectedComponent, C.supp.ncard) = Fintype.card V := by
  let blocks (C : G.ConnectedComponent) := (Set.toFinite C.supp).toFinset
  have hblocks : (Finset.univ.biUnion blocks : Finset V) = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact ⟨G.connectedComponentMk v, by simpa [blocks] using (ConnectedComponent.connectedComponentMk_mem (G := G)) (v := v)⟩
  have hdis : ∀ a ∈ (Finset.univ : Finset G.ConnectedComponent),
      ∀ b ∈ (Finset.univ : Finset G.ConnectedComponent), a ≠ b → Disjoint (blocks a) (blocks b) := by
    intro a _ b _ hab
    rw [Finset.disjoint_left]
    intro v hva hvb
    exact hab (ConnectedComponent.eq_of_common_vertex
      (by simpa [blocks] using hva) (by simpa [blocks] using hvb))
  rw [← Finset.card_univ (α := V), ← hblocks, Finset.card_biUnion hdis]
  exact Finset.sum_congr rfl (fun C _ => Set.ncard_eq_toFinset_card _)

set_option maxHeartbeats 1000000 in

private abbrev Del {V : Type*} (G : SimpleGraph V) (S : Set V) :=
  ((⊤ : G.Subgraph).deleteVerts S).coe

private def IsolatedOutside {V : Type*} (G : SimpleGraph V) (S : Set V) : Set V :=
  {v | v ∉ S ∧ ∀ w, w ∉ S → ¬ G.Adj v w}

private lemma isolated_component {V : Type*} (G : SimpleGraph V) (S : Set V)
    {v : V} (hv : v ∈ IsolatedOutside G S) :
    let z : ((⊤ : G.Subgraph).deleteVerts S).verts := ⟨v, ⟨by trivial, hv.1⟩⟩
    ((Del G S).connectedComponentMk z).supp = {z} := by
  intro z
  ext w
  constructor
  · intro hw
    apply Set.mem_singleton_iff.mpr
    have hreach := ((Del G S).connectedComponentMk z).reachable_of_mem_supp hw
      (ConnectedComponent.connectedComponentMk_mem (v := z))
    refine by_contra fun hne => ?_
    apply not_reachable_of_neighborSet_left_eq_empty (Ne.symm hne) ?_ hreach.symm
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro a ha
    have hadj := Subgraph.coe_adj_sub _ z a ha
    exact hv.2 a.val a.prop.2 hadj
  · rintro rfl
    exact ConnectedComponent.connectedComponentMk_mem

private lemma isolated_le_odd {V : Type*} [Finite V] (G : SimpleGraph V) (S : Set V) :
    (IsolatedOutside G S).ncard ≤ (Del G S).oddComponents.ncard := by
  let f (v : IsolatedOutside G S) : (Del G S).ConnectedComponent :=
    (Del G S).connectedComponentMk ⟨v.val, ⟨by trivial, v.prop.1⟩⟩
  have hodd (v) : f v ∈ (Del G S).oddComponents := by
    change Odd (f v).supp.ncard
    rw [isolated_component G S v.prop, Set.ncard_singleton]
    decide +kernel
  have hf : Function.Injective f := by
    intro v w h
    have hh := congrArg ConnectedComponent.supp h
    change (f v).supp = (f w).supp at hh
    rw [isolated_component G S v.prop, isolated_component G S w.prop,
      Set.singleton_eq_singleton_iff] at hh
    exact Subtype.ext (congrArg (fun a : ((⊤ : G.Subgraph).deleteVerts S).verts => a.val) hh)
  have hr : (Set.range f).ncard = (IsolatedOutside G S).ncard := by
    rw [Set.ncard_range_of_injective hf, Nat.card_coe_set_eq]
  rw [← hr]
  exact Set.ncard_le_ncard (by rintro _ ⟨v, rfl⟩; exact hodd v) (Set.toFinite _)

private lemma match_isolated {V : Type*} [Finite V] (G : SimpleGraph V) (S : Set V)
    (hm : ∀ S' : Set V, S'.ncard < S.ncard → ¬ G.IsTutteViolator S')
    (hs : S.ncard ≤ (IsolatedOutside G S).ncard) :
    ∃ f : S → IsolatedOutside G S, Function.Injective f ∧ ∀ a : S, G.Adj a.val (f a).val := by
  let L := IsolatedOutside G S
  let : Fintype L := Fintype.ofFinite L
  let N (a : S) : Finset L := univ.filter fun b => G.Adj a.val b.val
  have hHall : ∀ U : Finset S, U.card ≤ (U.biUnion N).card := by
    intro U
    by_contra! h
    let T : Set V := Subtype.val '' (U : Set S)
    have hTS : T ⊆ S := by
      rintro _ ⟨a, _, rfl⟩
      exact a.prop
    have hT : T.ncard = U.card := by
      rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
    let S' := S \ T
    have hS' : S'.ncard = S.ncard - U.card := by
      rw [Set.ncard_sdiff hTS (Set.toFinite T), hT]
    have hsub (b : L) (hb : b ∈ univ \ U.biUnion N) : b.val ∈ IsolatedOutside G S' := by
      refine ⟨fun hh => b.prop.1 hh.1, ?_⟩
      intro v hv
      by_cases hvS : v ∈ S
      · have hvT : v ∈ T := by
          by_contra hvT
          exact hv ⟨hvS, hvT⟩
        obtain ⟨a, ha, rfl⟩ := hvT
        intro hadj
        exact (mem_sdiff.mp hb).2 (mem_biUnion.mpr ⟨a, ha, mem_filter.mpr ⟨mem_univ _, hadj.symm⟩⟩)
      · exact b.prop.2 v hvS
    have hL : (univ : Finset L).card = L.ncard := by
      simp [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have hleft : (univ \ U.biUnion N).card ≤ (IsolatedOutside G S').ncard := by
      let f : L → V := Subtype.val
      have hi := Set.ncard_le_ncard_of_injOn f
        (s := (↑(univ \ U.biUnion N) : Set L)) (t := IsolatedOutside G S')
        (fun a ha => hsub a ha) Subtype.val_injective.injOn
      rwa [Set.ncard_coe_finset] at hi
    rw [Finset.card_sdiff_of_subset (subset_univ _), hL] at hleft
    have hle := isolated_le_odd G S'
    have hUle : U.card ≤ S.ncard := by
      calc
        U.card = T.ncard := hT.symm
        _ ≤ S.ncard := Set.ncard_le_ncard hTS (Set.toFinite S)
    have hNle : (U.biUnion N).card ≤ L.ncard := by
      rw [← hL]
      exact card_le_card (subset_univ _)
    have hbad : G.IsTutteViolator S' := by
      change S'.ncard < (Del G S').oddComponents.ncard
      change S.ncard ≤ L.ncard at hs
      omega
    exact hm S' (by omega) hbad
  simpa only [N, mem_filter, mem_univ, true_and] using
    (Finset.all_card_le_biUnion_card_iff_exists_injective N).mp hHall


private lemma isolated_iff_singleton {V : Type*} [Finite V] (G : SimpleGraph V) (S : Set V)
    (z : ((⊤ : G.Subgraph).deleteVerts S).verts) :
    z.val ∈ IsolatedOutside G S ↔ ((Del G S).connectedComponentMk z).supp.ncard = 1 := by
  constructor
  · intro hz
    rw [isolated_component G S hz, Set.ncard_singleton]
  · intro hz
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hz
    have he : z = a := Set.mem_singleton_iff.mp (ha ▸ ConnectedComponent.connectedComponentMk_mem)
    subst a
    refine ⟨z.prop.2, ?_⟩
    intro w hw hed
    let y : ((⊤ : G.Subgraph).deleteVerts S).verts := ⟨w, ⟨by trivial, hw⟩⟩
    have hn : (Del G S).Adj z y := by
      apply Subgraph.Adj.coe
      exact Subgraph.deleteVerts_adj.mpr ⟨z.prop.1, z.prop.2, y.prop.1, y.prop.2, hed⟩
    have hm := (((Del G S).connectedComponentMk z).mem_supp_congr_adj hn).mp
      ConnectedComponent.connectedComponentMk_mem
    rw [ha] at hm
    have he' : w = z.val := congrArg Subtype.val (Set.mem_singleton_iff.mp hm)
    rw [he'] at hed
    exact G.loopless.irrefl _ hed

private lemma isolated_count {V : Type*} [Finite V] (G : SimpleGraph V) (S : Set V) :
    (IsolatedOutside G S).ncard =
      {C : (Del G S).ConnectedComponent | C.supp.ncard = 1}.ncard := by
  let f (v : IsolatedOutside G S) : (Del G S).ConnectedComponent :=
    (Del G S).connectedComponentMk ⟨v.val, ⟨by trivial, v.prop.1⟩⟩
  have hf : Function.Injective f := by
    intro v w h
    have hh := congrArg ConnectedComponent.supp h
    change (f v).supp = (f w).supp at hh
    rw [isolated_component G S v.prop, isolated_component G S w.prop,
      Set.singleton_eq_singleton_iff] at hh
    exact Subtype.ext (congrArg (fun a : ((⊤ : G.Subgraph).deleteVerts S).verts => a.val) hh)
  have hr : Set.range f = {C | C.supp.ncard = 1} := by
    ext C
    constructor
    · rintro ⟨v, rfl⟩
      exact (isolated_iff_singleton G S _).mp v.prop
    · intro hC
      obtain ⟨z, hz⟩ := C.nonempty_supp
      have he := (ConnectedComponent.mem_supp_iff C z).mp hz
      have hz' := (isolated_iff_singleton G S z).mpr (he.symm ▸ hC)
      exact ⟨⟨z.val, hz'⟩, he⟩
  rw [← hr, Set.ncard_range_of_injective hf, Nat.card_coe_set_eq]

private lemma color_of_component_colors {V : Type*} [Finite V]
    (G : SimpleGraph V) (S : Set V) (H : SimpleGraph V) (hGH : ∀ x y, G.Adj x y → ¬ H.Adj x y)
    (hm : ∀ S' : Set V, S'.ncard < S.ncard → ¬ G.IsTutteViolator S')
    (hs : S.ncard ≤ (IsolatedOutside G S).ncard)
    (k : (Del G S).ConnectedComponent → ℕ)
    (hcol : ∀ C, ∃ c : V → Fin (k C),
      ∀ u v : ((⊤ : G.Subgraph).deleteVerts S).verts, u ∈ C.supp → v ∈ C.supp →
        H.Adj u.val v.val → c u.val ≠ c v.val) :
    ∃ c : V → (Σ C, Fin (k C)), ∀ x y, H.Adj x y → c x ≠ c y := by
  obtain ⟨f, hf, hadj⟩ := match_isolated G S hm hs
  choose c hc using hcol
  let e (v : V) : ((⊤ : G.Subgraph).deleteVerts S).verts :=
    if h : v ∈ S then ⟨(f ⟨v, h⟩).val, ⟨by trivial, (f ⟨v, h⟩).prop.1⟩⟩
    else ⟨v, ⟨by trivial, h⟩⟩
  let b (v : V) := (Del G S).connectedComponentMk (e v)
  have he (v) (hv : v ∉ S) : (e v).val = v := by simp [e, hv]
  have hi (v) (hv : v ∈ S) : (e v).val = (f ⟨v, hv⟩).val := by simp [e, hv]
  have hk (v) (hv : v ∈ S) : (b v).supp = {e v} := by
    have hmem' : (e v).val ∈ IsolatedOutside G S := by
      rw [hi v hv]
      exact (f ⟨v, hv⟩).prop
    exact isolated_component G S hmem' 
  have hmem (v) : e v ∈ (b v).supp := ConnectedComponent.connectedComponentMk_mem
  have same (x y) (hx : x ∈ S) (hb : b x = b y) : e y = e x := by
    have hh := hmem y
    rwa [← hb, hk x hx, Set.mem_singleton_iff] at hh
  refine ⟨fun v => ⟨b v, c (b v) (e v).val⟩, ?_⟩
  intro x y hxy h
  have hb : b x = b y := congrArg Sigma.fst h
  by_cases hx : x ∈ S
  · have ev := congrArg Subtype.val (same x y hx hb)
    by_cases hy : y ∈ S
    · rw [hi x hx, hi y hy] at ev
      have hxy' : x = y := congrArg Subtype.val (hf (Subtype.ext ev.symm))
      exact H.loopless.irrefl _ (hxy' ▸ hxy)
    · have eqv : y = (f ⟨x, hx⟩).val := by simpa only [hi x hx, he y hy] using ev
      exact hGH x y (eqv.symm ▸ hadj ⟨x, hx⟩) hxy
  · by_cases hy : y ∈ S
    · have ev := congrArg Subtype.val (same y x hy hb.symm)
      have eqv : x = (f ⟨y, hy⟩).val := by simpa only [hi y hy, he x hx] using ev
      exact hGH y x (eqv.symm ▸ hadj ⟨y, hy⟩) hxy.symm
    · have hy' : e y ∈ (b x).supp := hb ▸ hmem y
      have hh : H.Adj (e x).val (e y).val := by rwa [he x hx, he y hy]
      apply hc (b x) (e x) (e y) (hmem x) hy' hh
      have hh' (A B : (Del G S).ConnectedComponent) (u v : V)
          (heq : (⟨A, c A u⟩ : Σ C, Fin (k C)) = ⟨B, c B v⟩) : c A u = c A v := by
        have eq : A = B := congrArg Sigma.fst heq
        subst B
        exact Sigma.mk.inj_iff.mp heq |>.2 |> eq_of_heq
      exact hh' _ _ _ _ h

private def SubColorable {d : ℕ} (F : Finset (Space d)) (k : ℕ) : Prop :=
  ∃ c : F → Fin k, ∀ x y : F, dist x.1 y.1 = 1 → c x ≠ c y

private def IsCrit {d : ℕ} (F : Finset (Space d)) (k : ℕ) : Prop :=
  1 ≤ k ∧ ¬ SubColorable F (k - 1) ∧ ∀ F' ⊂ F, SubColorable F' (k - 1)

private lemma subColorable_iff_ext {d : ℕ} {F : Finset (Space d)} {k : ℕ} (hk : 1 ≤ k) :
    SubColorable F k ↔ ∃ c : Space d → Fin k, ∀ x ∈ F, ∀ y ∈ F, dist x y = 1 → c x ≠ c y := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun x => if hx : x ∈ F then c ⟨x, hx⟩ else ⟨0, by omega⟩, ?_⟩
    intro x hx y hy hd
    simp only [dif_pos hx, dif_pos hy]
    exact hc ⟨x, hx⟩ ⟨y, hy⟩ hd
  · rintro ⟨c, hc⟩
    exact ⟨fun x => c x.1, fun x y hd => hc x.1 x.2 y.1 y.2 hd⟩

private lemma subColorable_le {d : ℕ} {F : Finset (Space d)} {m n : ℕ}
    (hmn : m ≤ n) (h : SubColorable F m) : SubColorable F n := by
  rcases h with ⟨c, hc⟩
  refine ⟨fun x => ⟨(c x).1, lt_of_lt_of_le (c x).2 hmn⟩, ?_⟩
  intro x y hd heq
  exact hc x y hd (Fin.ext (Fin.mk.inj heq))

private lemma subColorable_of_card_le {d : ℕ} {F : Finset (Space d)} {k : ℕ}
    (hk : F.card ≤ k) : SubColorable F k := by
  let e : F ≃ Fin F.card := F.equivFin
  refine ⟨fun x => ⟨(e x).1, lt_of_lt_of_le (e x).2 hk⟩, ?_⟩
  intro x y hd heq
  have hne : x ≠ y := by
    intro h; rw [h] at hd; simp at hd
  exact hne (e.injective (Fin.ext (Fin.mk.inj heq)))

private lemma subColorable_join {d : ℕ} {A B F : Finset (Space d)} {kA kB : ℕ}
    (hU : A ∪ B = F) (hA : SubColorable A kA) (hB : SubColorable B kB) :
    SubColorable F (kA + kB) := by
  rcases hA with ⟨cA, hcA⟩
  rcases hB with ⟨cB, hcB⟩
  refine ⟨fun x => if hx : x.1 ∈ A then Fin.castAdd kB (cA ⟨x.1, hx⟩)
    else Fin.natAdd kA (cB ⟨x.1, (Finset.mem_union.mp (hU.symm ▸ x.2)).resolve_left hx⟩), ?_⟩
  intro x y hd
  by_cases hx : x.1 ∈ A <;> by_cases hy : y.1 ∈ A
  · simp only [dif_pos hx, dif_pos hy]
    intro heq
    exact hcA ⟨x.1, hx⟩ ⟨y.1, hy⟩ hd (Fin.ext (by simpa [Fin.ext_iff] using heq))
  · simp only [dif_pos hx, dif_neg hy]
    intro heq
    have h1 := congrArg Fin.val heq
    simp only [Fin.val_castAdd, Fin.val_natAdd] at h1
    omega
  · simp only [dif_neg hx, dif_pos hy]
    intro heq
    have h1 := congrArg Fin.val heq
    simp only [Fin.val_castAdd, Fin.val_natAdd] at h1
    omega
  · simp only [dif_neg hx, dif_neg hy]
    intro heq
    have h1 := congrArg Fin.val heq
    simp only [Fin.val_natAdd] at h1
    exact hcB ⟨x.1, (Finset.mem_union.mp (hU.symm ▸ x.2)).resolve_left hx⟩
      ⟨y.1, (Finset.mem_union.mp (hU.symm ▸ y.2)).resolve_left hy⟩ hd (Fin.ext (by omega))

private lemma exists_minimal_noncolorable {d : ℕ} (F : Finset (Space d)) (k : ℕ)
    (hnot : ¬ SubColorable F k) :
    ∃ F0 ⊆ F, ¬ SubColorable F0 k ∧ ∀ F' ⊂ F0, SubColorable F' k := by
  let bad : Finset (Finset (Space d)) := F.powerset.filter (fun S => ¬ SubColorable S k)
  have hF_mem : F ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl F), hnot⟩
  obtain ⟨F0, hF0_mem, hF0_min⟩ := Finset.exists_min_image bad Finset.card ⟨F, hF_mem⟩
  refine ⟨F0, Finset.mem_powerset.mp (Finset.mem_filter.mp hF0_mem).1,
    (Finset.mem_filter.mp hF0_mem).2, ?_⟩
  intro F' hss
  by_contra hnc
  have hmem : F' ∈ bad := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (hss.subset.trans (Finset.mem_powerset.mp (Finset.mem_filter.mp hF0_mem).1)), hnc⟩
  have hle := hF0_min F' hmem
  have hlt := Finset.card_lt_card hss
  omega

private lemma subColorable_of_deg_le {d : ℕ} (m : ℕ) (F : Finset (Space d))
    (hdeg : ∀ x ∈ F, (F.filter (fun y => dist x y = 1)).card ≤ m) :
    SubColorable F (m + 1) := by
  induction hN : F.card using Nat.strong_induction_on generalizing F with
  | _ n ih =>
    by_cases hne : F.Nonempty
    · obtain ⟨x, hx⟩ := hne
      have hlt : (F.erase x).card < n := by rw [← hN]; exact Finset.card_erase_lt_of_mem hx
      have hdeg' : ∀ u ∈ F.erase x, ((F.erase x).filter (fun y => dist u y = 1)).card ≤ m := by
        intro u hu
        have hsub : (F.erase x).filter (fun y => dist u y = 1) ⊆ F.filter (fun y => dist u y = 1) :=
          Finset.filter_subset_filter _ (Finset.erase_subset x F)
        exact (Finset.card_le_card hsub).trans (hdeg u (Finset.mem_of_mem_erase hu))
      obtain ⟨c', hc'⟩ := ih (F.erase x).card hlt (F.erase x) hdeg' rfl
      let Nx : Finset (Space d) := F.filter (fun y => dist x y = 1)
      have hNx_sub : Nx ⊆ F.erase x := by
        intro y hy
        have hy1 := Finset.mem_filter.mp hy
        refine Finset.mem_erase.mpr ⟨?_, hy1.1⟩
        intro heq; rw [heq] at hy1; simp at hy1
      let used : Finset (Fin (m + 1)) :=
        Nx.attach.image (fun y => c' ⟨y.1, hNx_sub y.2⟩)
      have hused_lt : used.card < (Finset.univ : Finset (Fin (m + 1))).card := by
        calc
          used.card ≤ Nx.attach.card := Finset.card_image_le
          _ = Nx.card := Finset.card_attach
          _ ≤ m := hdeg x hx
          _ < m + 1 := by omega
          _ = (Finset.univ : Finset (Fin (m + 1))).card := by simp
      obtain ⟨col, -, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
      refine ⟨fun u => if hu : u.1 = x then col else c' ⟨u.1, Finset.mem_erase.mpr ⟨hu, u.2⟩⟩, ?_⟩
      intro u v hd
      by_cases hux : u.1 = x <;> by_cases hvx : v.1 = x
      · rw [hux, hvx] at hd; simp at hd
      · simp only [dif_pos hux, dif_neg hvx]
        intro heq
        apply hcol
        have hvNx : v.1 ∈ Nx := Finset.mem_filter.mpr ⟨v.2, by rwa [← hux]⟩
        rw [heq]
        exact Finset.mem_image_of_mem _ (Finset.mem_attach Nx ⟨v.1, hvNx⟩)
      · simp only [dif_neg hux, dif_pos hvx]
        intro heq
        apply hcol
        have huNx : u.1 ∈ Nx := Finset.mem_filter.mpr ⟨u.2, by rw [_root_.dist_comm, ← hvx]; exact hd⟩
        rw [← heq]
        exact Finset.mem_image_of_mem _ (Finset.mem_attach Nx ⟨u.1, huNx⟩)
      · simp only [dif_neg hux, dif_neg hvx]
        exact hc' ⟨u.1, Finset.mem_erase.mpr ⟨hux, u.2⟩⟩ ⟨v.1, Finset.mem_erase.mpr ⟨hvx, v.2⟩⟩ hd
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact subColorable_of_card_le (by simp)

private lemma crit_deg_ge {d : ℕ} {F : Finset (Space d)} {k : ℕ}
    (hk : 2 ≤ k) (hF : IsCrit F k) :
    ∀ x ∈ F, k - 1 ≤ (F.filter (fun y => dist x y = 1)).card := by
  intro x hx
  by_contra hlt
  obtain ⟨c', hc'⟩ := hF.2.2 (F.erase x) (Finset.erase_ssubset hx)
  let Nx : Finset (Space d) := F.filter (fun y => dist x y = 1)
  have hNx_sub : Nx ⊆ F.erase x := by
    intro y hy
    have hy1 := Finset.mem_filter.mp hy
    refine Finset.mem_erase.mpr ⟨?_, hy1.1⟩
    intro heq; rw [heq] at hy1; simp at hy1
  let used : Finset (Fin (k - 1)) := Nx.attach.image (fun y => c' ⟨y.1, hNx_sub y.2⟩)
  have hused_lt : used.card < (Finset.univ : Finset (Fin (k - 1))).card := by
    calc
      used.card ≤ Nx.attach.card := Finset.card_image_le
      _ = Nx.card := Finset.card_attach
      _ < k - 1 := by dsimp only [Nx]; omega
      _ = (Finset.univ : Finset (Fin (k - 1))).card := by simp
  obtain ⟨col, -, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
  apply hF.2.1
  refine ⟨fun u => if hu : u.1 = x then col else c' ⟨u.1, Finset.mem_erase.mpr ⟨hu, u.2⟩⟩, ?_⟩
  intro u v hd
  by_cases hux : u.1 = x <;> by_cases hvx : v.1 = x
  · rw [hux, hvx] at hd; simp at hd
  · simp only [dif_pos hux, dif_neg hvx]
    intro heq
    apply hcol
    rw [heq]
    exact Finset.mem_image_of_mem _ (Finset.mem_attach Nx ⟨v.1, Finset.mem_filter.mpr ⟨v.2, by rwa [← hux]⟩⟩)
  · simp only [dif_neg hux, dif_pos hvx]
    intro heq
    apply hcol
    rw [← heq]
    exact Finset.mem_image_of_mem _
      (Finset.mem_attach Nx ⟨u.1, Finset.mem_filter.mpr ⟨u.2, by rw [_root_.dist_comm, ← hvx]; exact hd⟩⟩)
  · simp only [dif_neg hux, dif_neg hvx]
    exact hc' ⟨u.1, Finset.mem_erase.mpr ⟨hux, u.2⟩⟩ ⟨v.1, Finset.mem_erase.mpr ⟨hvx, v.2⟩⟩ hd

private lemma crit_card_ge {d : ℕ} {F : Finset (Space d)} {k : ℕ} (hF : IsCrit F k) :
    k ≤ F.card := by
  by_contra hlt
  exact hF.2.1 (subColorable_of_card_le (by omega))

private def UnitClique (K : Finset (Space 8)) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, a ≠ b → dist a b = 1

private lemma unitClique_union {A B : Finset (Space 8)}
    (hA : UnitClique A) (hB : UnitClique B)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, dist a b = 1) : UnitClique (A ∪ B) := by
  intro x hx y hy hxy
  rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
  · exact hA x hx y hy hxy
  · exact hAB x hx y hy
  · rw [_root_.dist_comm]
    exact hAB y hy x hx
  · exact hB x hx y hy hxy

private def UnitGraph (F : Finset (Space 8)) : SimpleGraph F where
  Adj x y := dist x.val y.val = 1
  symm := ⟨fun _ _ h => by rwa [_root_.dist_comm]⟩
  loopless := ⟨fun _ h => by simpa using h⟩

private lemma unitGraph_degree (F : Finset (Space 8)) (x : F) :
    (UnitGraph F).degree x = (F.filter (fun y => dist x.val y = 1)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_image_of_injective ((UnitGraph F).neighborFinset x) Subtype.val_injective]
  congr 1
  ext y
  constructor
  · intro hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_filter.mpr ⟨v.prop, (SimpleGraph.mem_neighborFinset _ _ _).mp hv⟩
  · intro hy
    obtain ⟨hyF, hd⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_image.mpr ⟨⟨y,hyF⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hd, rfl⟩

private lemma neighbor_split {F : Finset (Space 8)} {x : Space 8} (hx : x ∈ F)
    (htri : ∀ K ⊆ F, UnitClique K → K.card ≤ 2) {k : ℕ} (hk : 1 ≤ k)
    (hcol : SubColorable (F \ insert x (F.filter (fun y => dist x y = 1))) k) :
    SubColorable F (k + 1) := by
  let N := F.filter (fun y => dist x y = 1)
  let R := F \ insert x N
  have hN : N ⊆ F := Finset.filter_subset _ _
  have hNX : insert x N ⊆ F := Finset.insert_subset hx hN
  have hNcol : SubColorable N 1 := by
    refine ⟨fun _ => 0, ?_⟩
    intro a b hab
    have ha := (Finset.mem_filter.mp a.2).2
    have hb := (Finset.mem_filter.mp b.2).2
    have hxa : x ≠ a.val := by intro h; simpa [h] using ha
    have hxb : x ≠ b.val := by intro h; simpa [h] using hb
    have hab' : a.val ≠ b.val := by intro h; simpa [h] using hab
    let T : Finset (Space 8) := {a.val, b.val}
    have hT : UnitClique T := by
      intro u hu v hv hne
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (hne rfl).elim
      · exact hab
      · rwa [_root_.dist_comm]
      · exact (hne rfl).elim
    have hh : UnitClique (insert x T) := by
      rw [← Finset.singleton_union]
      apply unitClique_union (by simp [UnitClique]) hT
      intro u hu v hv
      rw [Finset.mem_singleton.mp hu]
      rcases Finset.mem_insert.mp hv with h | h
      · rwa [h]
      · rwa [Finset.mem_singleton.mp h]
    have hcard : (insert x T).card = 3 := Finset.card_eq_three.mpr ⟨x, a.val, b.val, hxa, hxb, hab', rfl⟩
    have hsub : insert x T ⊆ F := by simp [T, Finset.insert_subset_iff, hx, hN a.2, hN b.2]
    have := htri _ hsub hh
    omega
  obtain ⟨c, hc⟩ := (subColorable_iff_ext hk).mp hcol
  have hRcol : SubColorable (insert x R) k := by
    apply (subColorable_iff_ext hk).mpr
    refine ⟨c, ?_⟩
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | ha <;> rcases Finset.mem_insert.mp hb with rfl | hb
    · simp at hab
    · exact ((Finset.mem_sdiff.mp hb).2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp hb).1, hab⟩))).elim
    · rw [_root_.dist_comm] at hab
      exact ((Finset.mem_sdiff.mp ha).2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp ha).1, hab⟩))).elim
    · exact hc a ha b hb hab
  apply subColorable_join _ hRcol hNcol
  rw [Finset.insert_union, Finset.union_comm R N, ← Finset.insert_union,
    Finset.union_sdiff_of_subset hNX]

private lemma triangle_free_four {F : Finset (Space 8)} (hF : F.card ≤ 4)
    (htri : ∀ K ⊆ F, UnitClique K → K.card ≤ 2) : SubColorable F 2 := by
  by_cases hdeg : ∀ x ∈ F, (F.filter (fun y => dist x y = 1)).card ≤ 1
  · exact subColorable_of_deg_le 1 F hdeg
  push Not at hdeg
  obtain ⟨x, hx, hd⟩ := hdeg
  apply neighbor_split hx htri (k := 1) (by omega)
  apply subColorable_of_card_le
  rw [Finset.card_sdiff_of_subset (Finset.insert_subset hx (Finset.filter_subset _ _)),
    Finset.card_insert_of_notMem (by simp)]
  omega

private lemma triangle_free_nine {F : Finset (Space 8)} (hF : F.card ≤ 9)
    (htri : ∀ K ⊆ F, UnitClique K → K.card ≤ 2) : SubColorable F 3 := by
  by_contra hno
  obtain ⟨Q, hQ, hn, hc⟩ := exists_minimal_noncolorable F 3 hno
  have hcrit : IsCrit Q 4 := ⟨by omega, hn, hc⟩
  have hQcard : Q.card ≤ 9 := (Finset.card_le_card hQ).trans hF
  have hnon : Q.Nonempty := Finset.card_pos.mp (by have := crit_card_ge hcrit; omega)
  have hlo (x : Q) : 3 ≤ (UnitGraph Q).degree x := by
    rw [unitGraph_degree]
    exact crit_deg_ge (by decide +kernel : 2 ≤ 4) hcrit x.val x.prop
  have hx : ∃ x : Q, Q.card ≤ (Q.filter (fun y => dist x.val y = 1)).card + 5 := by
    by_contra! habs
    have h9 : Q.card = 9 := by
      obtain ⟨x, hx⟩ := hnon
      have hd := hlo ⟨x, hx⟩
      rw [unitGraph_degree] at hd
      specialize habs ⟨x, hx⟩
      omega
    have he (x : Q) : (UnitGraph Q).degree x = 3 := by
      have hd := hlo x
      rw [unitGraph_degree] at hd ⊢
      specialize habs x
      omega
    have hsum := (UnitGraph Q).sum_degrees_eq_twice_card_edges
    simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, h9] at hsum
    omega
  obtain ⟨x, hx⟩ := hx
  apply hn
  apply neighbor_split x.prop (fun K hK => htri K (hK.trans hQ)) (k := 2) (by omega)
  apply triangle_free_four _ (fun K hK => htri K (hK.trans (Finset.sdiff_subset.trans hQ)))
  rw [Finset.card_sdiff_of_subset (Finset.insert_subset x.prop (Finset.filter_subset _ _)),
    Finset.card_insert_of_notMem (by simp)]
  omega

private noncomputable def block {Y : Finset (Space 8)} {S : Set Y}
    (C : (Remainder S).ConnectedComponent) : Finset (Space 8) :=
  (Set.toFinite C.supp).toFinset.image (fun z => z.val.val)

private lemma block_mem {Y : Finset (Space 8)} {S : Set Y}
    {C : (Remainder S).ConnectedComponent} {x : Space 8} :
    x ∈ block C ↔ ∃ z ∈ C.supp, z.val.val = x := by
  simp only [block, mem_image, Set.Finite.mem_toFinset]

private lemma block_card {Y : Finset (Space 8)} {S : Set Y}
    (C : (Remainder S).ConnectedComponent) : (block C).card = C.supp.ncard := by
  rw [block, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (Subtype.ext h)),
    ← Set.ncard_eq_toFinset_card]

private lemma clique_in_block {X Y : Finset (Space 8)} (hYX : Y ⊆ X)
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 1)
    (hcl : ∀ K ⊆ X, UnitClique K → K.card < 8)
    (S : Set Y) (C : (Remainder S).ConnectedComponent)
    (Q : Finset (Space 8)) (hQ : Q ⊆ block C) (hq : UnitClique Q) :
    Q.card + Nat.card (Remainder S).ConnectedComponent ≤ 8 := by
  let G := Remainder S
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let v (D : G.ConnectedComponent) := D.nonempty_supp.choose
  have hv (D : G.ConnectedComponent) : v D ∈ D.supp := D.nonempty_supp.choose_spec
  let f (D : G.ConnectedComponent) : Space 8 := (v D).val.val
  have hf : Function.Injective f := fun D E h =>
    SimpleGraph.ConnectedComponent.eq_of_common_vertex (hv D)
      (by rw [show v D = v E from Subtype.ext (Subtype.ext h)]; exact hv E)
  let K := (univ.erase C).image f
  have hcross : ∀ a ∈ Q, ∀ b ∈ K, dist a b = 1 := by
    intro a ha b hb
    obtain ⟨u, hu, rfl⟩ := block_mem.mp (hQ ha)
    obtain ⟨D, hD, rfl⟩ := mem_image.mp hb
    exact across_components (fun x hx y hy => hdiam x (hYX hx) y (hYX hy))
      (mem_erase.mp hD).1.symm hu (hv D)
  have hK : UnitClique K := by
    intro a ha b hb hab
    obtain ⟨D, _, rfl⟩ := mem_image.mp ha
    obtain ⟨E, _, rfl⟩ := mem_image.mp hb
    exact across_components (fun x hx y hy => hdiam x (hYX hx) y (hYX hy))
      (fun he => hab (congrArg f he)) (hv D) (hv E)
  have hsub : Q ∪ K ⊆ X := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨u, _, rfl⟩ := block_mem.mp (hQ hx)
      exact hYX u.val.prop
    · obtain ⟨D, _, rfl⟩ := mem_image.mp hx
      exact hYX (v D).val.prop
  have hdisj : Disjoint Q K := by
    refine Finset.disjoint_left.mpr (fun x ha hb => ?_)
    simpa using hcross x ha x hb
  have hbound := hcl _ hsub (unitClique_union hq hK hcross)
  rw [Finset.card_union_of_disjoint hdisj] at hbound
  have hKcard : K.card = Nat.card G.ConnectedComponent - 1 := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_erase_of_mem (mem_univ _),
      Finset.card_univ, Nat.card_eq_fintype_card]
  have : Nonempty G.ConnectedComponent := ⟨C⟩
  have hpos : 0 < Nat.card G.ConnectedComponent := Nat.card_pos
  change Q.card + Nat.card G.ConnectedComponent ≤ 8
  rw [hKcard] at hbound
  omega

private lemma small_block_short {Y : Finset (Space 8)} {S : Set Y}
    (C : (Remainder S).ConnectedComponent) (hC : C.supp.ncard ≤ 2) :
    ∀ a ∈ block C, ∀ b ∈ block C, dist a b ≠ 1 := by
  intro a ha b hb hh
  obtain ⟨x, hx, rfl⟩ := block_mem.mp ha
  obtain ⟨y, hy, rfl⟩ := block_mem.mp hb
  have hxy : x ≠ y := by
    intro he
    rw [he, _root_.dist_self] at hh
    norm_num at hh
  have hsub : {x, y} ⊆ C.supp := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> assumption
  have he : C.supp = {x, y} := by
    apply (Set.eq_of_subset_of_ncard_le hsub _ (Set.toFinite _)).symm
    simpa [Set.ncard_pair hxy] using hC
  have hn : (Remainder S).neighborSet x = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    have hm := (C.mem_supp_congr_adj hz).mp hx
    rw [he] at hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with rfl | hm
    · exact (Remainder S).loopless.irrefl _ hz
    · have hadj : (ShortGraph Y).Adj x.val y.val := by
        apply Subgraph.coe_adj_sub ((⊤ : (ShortGraph Y).Subgraph).deleteVerts S) x y
        show (Remainder S).Adj x y
        rwa [← hm]
      exact hadj.2.ne hh
  exact not_reachable_of_neighborSet_left_eq_empty hxy hn (C.reachable_of_mem_supp hx hy)

private lemma partition_bounds {α : Type*} [Fintype α] (n : α → ℕ) (s : ℕ)
    (hp : ∀ i, 0 < n i) (hcard : 6 ≤ Fintype.card α ∧ Fintype.card α ≤ 7)
    (hs : s ≤ Fintype.card α - 2)
    (hcount : ∑ i, n i = 16 - s)
    (hcost : (∑ i, min 3 (n i)) ≤ 9) :
    s ≤ ({i : α | n i = 1} : Set α).ncard ∧
    (univ.filter (fun i => 2 < n i) : Finset α).card ≤ 1 := by
  let A : Finset α := univ.filter fun i => 1 < n i
  let B : Finset α := univ.filter fun i => 2 < n i
  have hsplit : (∑ i, min 3 (n i)) = Fintype.card α + A.card + B.card := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.card_univ]
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change min 3 (n i) = 1 + (if 1 < n i then 1 else 0) + (if 2 < n i then 1 else 0)
    have := hp i
    split <;> split <;> omega
  have hAB : B ⊆ A := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hi).2; omega⟩
  have hle := Finset.card_le_card hAB
  have hB : 0 < B.card := by
    by_contra! hz
    have hsmall (i) : n i ≤ 2 := by
      by_contra! he
      have hmem : i ∈ B := mem_filter.mpr ⟨mem_univ _, he⟩
      exact (Finset.card_pos.mpr ⟨i, hmem⟩).not_ge hz
    have he : (∑ i, min 3 (n i)) = ∑ i, n i :=
      Finset.sum_congr rfl (fun i _ => min_eq_right (by have := hsmall i; omega))
    omega
  have hL : ({i : α | n i = 1} : Set α).ncard = Fintype.card α - A.card := by
    have he : {i : α | n i = 1} = (↑A : Set α)ᶜ := by
      ext i
      simp [A]
      have := hp i
      omega
    rw [he, Set.ncard_compl, Set.ncard_coe_finset, Nat.card_eq_fintype_card]
  rw [hL]
  change s ≤ Fintype.card α - A.card ∧ B.card ≤ 1
  omega

private lemma high_component_coloring {X Y : Finset (Space 8)} (hYX : Y ⊆ X)
    (hY : Y.card = 16)
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 1)
    (hcl : ∀ K ⊆ X, UnitClique K → K.card < 8)
    (S : Set Y) (hS : (ShortGraph Y).IsTutteViolator S)
    (hmin : ∀ S' : Set Y, S'.ncard < S.ncard → ¬ (ShortGraph Y).IsTutteViolator S')
    (hcap : 2 ≤ S.ncard ∨ 7 ≤ Nat.card (Remainder S).ConnectedComponent ∨
      ∀ C : (Remainder S).ConnectedComponent, C.supp.ncard ≤ 9)
    (hK : 6 ≤ Nat.card (Remainder S).ConnectedComponent)
    (hcost : BlockCost S ≤ 9) : SubColorable Y 8 := by
  let G := Remainder S
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  letI : Fintype ↥(((⊤ : (ShortGraph Y).Subgraph).deleteVerts S).verts) := Fintype.ofFinite _
  let n (C : G.ConnectedComponent) := C.supp.ncard
  let N := Fintype.card G.ConnectedComponent
  have hN6 : 6 ≤ N := by simpa [N, Nat.card_eq_fintype_card] using hK
  have hN7 : N ≤ 7 := by
    simpa [N, Nat.card_eq_fintype_card] using components_le_seven hYX hdiam hcl S
  have hsum := support_sum G
  rw [← Nat.card_eq_fintype_card, remainder_card hY S] at hsum
  change (∑ C, n C) = 16 - S.ncard at hsum
  have hSle : S.ncard ≤ N - 2 := by
    have hodd := SimpleGraph.odd_ncard_oddComponents G
    rw [remainder_card hY S, Nat.odd_iff, Nat.odd_iff] at hodd
    have hlt : S.ncard < G.oddComponents.ncard := hS
    have hle : G.oddComponents.ncard ≤ N := by
      simpa [N, Nat.card_eq_fintype_card] using Set.ncard_le_card G.oddComponents
    omega
  obtain ⟨hiso, hbig⟩ := partition_bounds n S.ncard
    (fun C => C.nonempty_supp.ncard_pos) ⟨hN6, hN7⟩ hSle hsum hcost
  rw [← isolated_count (ShortGraph Y) S] at hiso
  let k (C : G.ConnectedComponent) := if N = 6 ∧ 2 < n C then 3 else 1
  have hbudget : (∑ C, k C) ≤ 8 := by
    have he (C) : k C = 1 + if N = 6 ∧ 2 < n C then 2 else 0 := by
      dsimp [k]
      split <;> rfl
    simp only [he, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_one, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    by_cases hn : N = 6
    · simp only [hn, true_and]
      change N + (univ.filter fun C => 2 < n C).card * 2 ≤ 8
      omega
    · simp [hn]
      exact hN7.trans (by omega)
  have hcol (C : G.ConnectedComponent) :
      ∃ c : Space 8 → Fin (k C), ∀ x ∈ block C, ∀ y ∈ block C, dist x y = 1 → c x ≠ c y := by
    have hbnd (Q : Finset (Space 8)) (hq : Q ⊆ block C) (hc : UnitClique Q) :
        Q.card + N ≤ 8 := by
      simpa [N, Nat.card_eq_fintype_card] using clique_in_block hYX hdiam hcl S C Q hq hc
    by_cases hn : N = 6
    · by_cases hC : 2 < n C
      · have hsize : (block C).card ≤ 9 := by
          have hcap' : 2 ≤ S.ncard ∨ 7 ≤ N ∨ ∀ C : G.ConnectedComponent, n C ≤ 9 := by
            simpa [N, Nat.card_eq_fintype_card, n] using hcap
          rcases hcap' with hs | he | ht
          · have hrest : (univ.erase C).card ≤ ∑ D ∈ univ.erase C, n D := by
              rw [Finset.card_eq_sum_ones]
              exact Finset.sum_le_sum (fun D _ => D.nonempty_supp.ncard_pos)
            rw [Finset.card_erase_of_mem (mem_univ C), Finset.card_univ] at hrest
            have htot := Finset.add_sum_erase univ n (mem_univ C)
            rw [hsum] at htot
            rw [block_card]
            change n C ≤ 9
            change N - 1 ≤ _ at hrest
            omega
          · omega
          · exact (block_card C).trans_le (ht C)
        have hc := triangle_free_nine hsize (fun Q hQ hq => by have := hbnd Q hQ hq; omega)
        rw [show k C = 3 by simp [k, hn, hC]]
        exact (subColorable_iff_ext (by decide +kernel)).mp hc
      · rw [show k C = 1 by simp [k, hC]]
        exact ⟨fun _ => 0, fun x hx y hy hd => (small_block_short C (show n C ≤ 2 by omega) x hx y hy hd).elim⟩
    · rw [show k C = 1 by simp [k, hn]]
      refine ⟨fun _ => 0, fun x hx y hy hd => ?_⟩
      have hne : x ≠ y := by
        intro he
        simpa [he] using hd
      have hpair := hbnd {x, y} (insert_subset hx (singleton_subset_iff.mpr hy)) (by
        intro a ha b hb hne'
        simp only [mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hne' rfl).elim
        · exact hd
        · rwa [_root_.dist_comm]
        · exact (hne' rfl).elim)
      rw [Finset.card_pair hne] at hpair
      omega
  obtain ⟨c, hc⟩ := color_of_component_colors (ShortGraph Y) S (UnitGraph Y)
    (fun x y hs hu => hs.2.ne hu) hmin hiso k (by
      intro C
      obtain ⟨f, hf⟩ := hcol C
      exact ⟨fun v => f v.val, fun u v hu hv hd =>
        hf _ (block_mem.mpr ⟨u, hu, rfl⟩) _ (block_mem.mpr ⟨v, hv, rfl⟩) hd⟩)
  let B := Σ C : G.ConnectedComponent, Fin (k C)
  let e := Fintype.equivFin B
  have hB : Fintype.card B ≤ 8 := by
    simpa only [B, Fintype.card_sigma, Fintype.card_fin] using hbudget
  exact subColorable_le hB ⟨fun x => e (c x), fun x y h he => hc x y h (e.injective he)⟩

theorem result : OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1.H2 := by
  intro X Y hYX hY hdiam hcl S hS hs hK hcost
  exact (subColorable_iff_ext (by decide +kernel)).mp
    (high_component_coloring hYX hY hdiam hcl S hS.1 hS.2 hs hK hcost)

end OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2

theorem OMA.solution : OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1.H2 :=
  OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2.result
