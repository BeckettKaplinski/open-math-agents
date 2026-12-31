import OMAReductions.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Metric Finset OMA.S_mo_196319
open scoped RealInnerProductSpace Classical


namespace OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1.LocalGallai

open SimpleGraph Finset
open scoped Classical

section MatchingHelpers

variable {W : Type*}

def HasMatchingOn (H : SimpleGraph W) (S : Finset W) : Prop :=
  ∃ M : H.Subgraph, M.IsMatching ∧ M.verts = (S : Set W)

lemma hasMatchingOn_empty (H : SimpleGraph W) : HasMatchingOn H ∅ := by
  refine ⟨⊥, ?_, by simp⟩
  intro v hv
  simp at hv

lemma hasMatchingOn_pair [DecidableEq W] {H : SimpleGraph W} {u v : W} (huv : H.Adj u v) :
    HasMatchingOn H {u, v} := by
  let M : H.Subgraph :=
    { verts := ({u, v} : Set W)
      Adj := fun x y => (x = u ∧ y = v) ∨ (x = v ∧ y = u)
      adj_sub := by
        rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact huv
        · exact huv.symm
      edge_vert := by
        rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
      symm := ⟨by
        rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩⟩ }
  refine ⟨M, ?_, by simp [M]⟩
  intro x hx
  simp only [M, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · refine ⟨v, Or.inl ⟨rfl, rfl⟩, ?_⟩
    rintro y (⟨_, rfl⟩ | ⟨hvu, _⟩)
    · rfl
    · exact False.elim (huv.ne hvu)
  · refine ⟨u, Or.inr ⟨rfl, rfl⟩, ?_⟩
    rintro y (⟨hvu, _⟩ | ⟨_, rfl⟩)
    · exact False.elim (huv.ne hvu.symm)
    · rfl

lemma hasMatchingOn_union [DecidableEq W] {H : SimpleGraph W} {S₁ S₂ : Finset W}
    (hd : Disjoint S₁ S₂) (h₁ : HasMatchingOn H S₁) (h₂ : HasMatchingOn H S₂) :
    HasMatchingOn H (S₁ ∪ S₂) := by
  rcases h₁ with ⟨M₁, hM₁, hv₁⟩
  rcases h₂ with ⟨M₂, hM₂, hv₂⟩
  have hds : Disjoint M₁.support M₂.support := by
    rw [hM₁.support_eq_verts, hM₂.support_eq_verts, hv₁, hv₂]
    exact Finset.disjoint_coe.mpr hd
  refine ⟨M₁ ⊔ M₂, hM₁.sup hM₂ hds, ?_⟩
  simp [Subgraph.verts_sup, hv₁, hv₂]

lemma hasMatchingOn_biUnion [DecidableEq W] {ι : Type*} [DecidableEq ι] {H : SimpleGraph W}
    (I : Finset ι) (S : ι → Finset W)
    (hdisj : (I : Set ι).PairwiseDisjoint S)
    (hmatch : ∀ i ∈ I, HasMatchingOn H (S i)) :
    HasMatchingOn H (I.biUnion S) := by
  induction I using Finset.induction_on with
  | empty =>
    simpa using hasMatchingOn_empty H
  | @insert a I ha ih =>
    rw [Finset.biUnion_insert]
    apply hasMatchingOn_union
    · rw [Finset.disjoint_biUnion_right]
      intro i hi
      exact hdisj (Finset.mem_insert_self a I) (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    · exact hmatch a (Finset.mem_insert_self a I)
    · apply ih
      · exact hdisj.subset (by intro x hx; exact Finset.mem_insert_of_mem hx)
      · intro i hi
        exact hmatch i (Finset.mem_insert_of_mem hi)

lemma hasMatchingOn_even [Fintype W] {H : SimpleGraph W} {S : Finset W} (h : HasMatchingOn H S) :
    Even S.card := by
  rcases h with ⟨M, hM, hv⟩
  have he := hM.even_card
  have hfin : M.verts.toFinset = S := by
    ext x
    simp [hv]
  rwa [hfin] at he

lemma hasMatchingOn_iff_induce_perfect {H : SimpleGraph W} (S : Finset W) :
    HasMatchingOn H S ↔
      ∃ M : (H.induce (S : Set W)).Subgraph, M.IsPerfectMatching := by
  constructor
  · rintro ⟨M, hM, hv⟩
    let M' : (H.induce (S : Set W)).Subgraph :=
      { verts := Set.univ
        Adj := fun x y => M.Adj x.1 y.1
        adj_sub := fun h => M.adj_sub h
        edge_vert := fun _ => Set.mem_univ _
        symm := ⟨fun _ _ h => h.symm⟩ }
    refine ⟨M', ?_, fun _ => Set.mem_univ _⟩
    intro x _
    have hxM : x.1 ∈ M.verts := hv.symm ▸ x.2
    obtain ⟨w, hw, huniq⟩ := hM hxM
    have hwS : w ∈ (S : Set W) := hv ▸ M.edge_vert hw.symm
    refine ⟨⟨w, hwS⟩, hw, ?_⟩
    intro y hy
    exact Subtype.ext (huniq y.1 hy)
  · rintro ⟨M', hM', hspan⟩
    let M : H.Subgraph :=
      { verts := (S : Set W)
        Adj := fun x y => ∃ (hx : x ∈ S) (hy : y ∈ S), M'.Adj ⟨x, hx⟩ ⟨y, hy⟩
        adj_sub := by
          rintro x y ⟨hx, hy, hadj⟩
          exact M'.adj_sub hadj
        edge_vert := by
          rintro x y ⟨hx, _, _⟩
          exact hx
        symm := ⟨by
          rintro x y ⟨hx, hy, hadj⟩
          exact ⟨hy, hx, hadj.symm⟩⟩ }
    refine ⟨M, ?_, rfl⟩
    intro x hx
    obtain ⟨w, hw, huniq⟩ := hM' (hspan ⟨x, hx⟩)
    refine ⟨w.1, ⟨hx, w.2, hw⟩, ?_⟩
    rintro y ⟨_, hy, hxy⟩
    exact congrArg Subtype.val (huniq ⟨y, hy⟩ hxy)

lemma card_coe_finset_set {α : Type*} [Fintype α] (S : Finset α) :
    Fintype.card (S : Set α) = S.card := by
  rw [Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => Finset.mem_coe)), Fintype.card_coe]

lemma hasMatchingOn_exists_coloring [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} {S : Finset W} (hM : HasMatchingOn H S) :
    ∃ (c : S → Fin (S.card / 2)),
      (∀ u v : S, c u = c v → u ≠ v → H.Adj u.1 v.1) ∧
      (∀ i : Fin (S.card / 2), (Finset.univ.filter (fun u : S => c u = i)).card = 2) := by
  rcases hM with ⟨M, hM, hv⟩
  have hmemM : ∀ u : S, u.1 ∈ M.verts := fun u => by rw [hv]; exact u.2
  have hcard_edge : 2 * Fintype.card M.edgeSet = S.card := by
    have hsum : Fintype.card M.verts = ∑ e : M.edgeSet,
        (Finset.univ.filter (fun v : M.verts => hM.toEdge v = e)).card := by
      rw [← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    have htwo : ∀ e : M.edgeSet,
        (Finset.univ.filter (fun v : M.verts => hM.toEdge v = e)).card = 2 := by
      rintro ⟨⟨x, y⟩, hxy⟩
      have hpre := hM.toEdge_preimage_singleton hxy
      have hne : x ≠ y := (M.adj_sub hxy).ne
      have hset : Finset.univ.filter (fun v : M.verts => hM.toEdge v = ⟨s(x, y), hxy⟩) =
          {⟨x, hxy.fst_mem⟩, ⟨y, hxy.snd_mem⟩} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        have hmem : v ∈ hM.toEdge ⁻¹' {⟨s(x, y), hxy⟩} ↔
            v ∈ ({⟨x, hxy.fst_mem⟩, ⟨y, hxy.snd_mem⟩} : Set M.verts) := by
          rw [hpre]
        simpa using hmem
      rw [hset, Finset.card_pair]
      intro hEq
      exact hne (congrArg Subtype.val hEq)
    have hcardV : Fintype.card M.verts = S.card := by
      rw [hv]
      convert card_coe_finset_set S
    rw [hcardV] at hsum
    simp only [htwo, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
    omega
  have hcard_eq : Fintype.card M.edgeSet = S.card / 2 := by omega
  let e : M.edgeSet ≃ Fin (S.card / 2) := Fintype.equivOfCardEq (by simp [hcard_eq])
  let castV : S → M.verts := fun u => ⟨u.1, hmemM u⟩
  let c : S → Fin (S.card / 2) := fun u => e (hM.toEdge (castV u))
  refine ⟨c, ?_, ?_⟩
  · intro u v hEq hne
    have hEdge : hM.toEdge (castV u) = hM.toEdge (castV v) := e.injective hEq
    rcases hM (hmemM u) with ⟨w, hw, _⟩
    have huE : hM.toEdge (castV u) = ⟨s(u.1, w), hw⟩ := hM.toEdge_eq_of_adj hw
    have hvE : hM.toEdge (castV v) = ⟨s(u.1, w), hw⟩ := hEdge.symm.trans huE
    have hmem : v.1 ∈ (hM.toEdge (castV v) : Sym2 W) := hM.mem_coe_toEdge (hmemM v)
    rw [hvE] at hmem
    simp only [Sym2.mem_iff] at hmem
    rcases hmem with hvu | hvw
    · exact False.elim (hne (Subtype.ext hvu.symm))
    · rw [hvw]
      exact M.adj_sub hw
  · intro i
    obtain ⟨⟨⟨x, y⟩, hxy⟩, rfl⟩ := e.surjective i
    have hpre := hM.toEdge_preimage_singleton hxy
    have hxS : x ∈ S := by
      have : x ∈ M.verts := hxy.fst_mem
      rwa [hv] at this
    have hyS : y ∈ S := by
      have : y ∈ M.verts := hxy.snd_mem
      rwa [hv] at this
    have hne : x ≠ y := (M.adj_sub hxy).ne
    have hset : Finset.univ.filter (fun u : S => c u = e ⟨s(x, y), hxy⟩) =
        {⟨x, hxS⟩, ⟨y, hyS⟩} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, c, e.injective.eq_iff]
      have hmem : castV u ∈ hM.toEdge ⁻¹' {⟨s(x, y), hxy⟩} ↔
          castV u ∈ ({⟨x, hxy.fst_mem⟩, ⟨y, hxy.snd_mem⟩} : Set M.verts) := by
        rw [hpre]
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff,
        Subtype.ext_iff, castV] at hmem ⊢
      exact hmem
    rw [hset, Finset.card_pair]
    intro hEq
    exact hne (congrArg Subtype.val hEq)

section FiniteGraph

variable [Fintype W] [DecidableEq W]

noncomputable def maxMatched (H : SimpleGraph W) : ℕ :=
  ((Finset.range (Fintype.card W + 1)).filter
    (fun m => ∃ S : Finset W, S.card = m ∧ HasMatchingOn H S)).max'
    (by
      refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
        ∅, Finset.card_empty, hasMatchingOn_empty H⟩⟩)

lemma exists_maxMatched (H : SimpleGraph W) :
    ∃ S : Finset W, S.card = maxMatched H ∧ HasMatchingOn H S := by
  have hmem := Finset.max'_mem
    ((Finset.range (Fintype.card W + 1)).filter
      (fun m => ∃ S : Finset W, S.card = m ∧ HasMatchingOn H S))
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
      ∅, Finset.card_empty, hasMatchingOn_empty H⟩⟩
  exact (Finset.mem_filter.mp hmem).2

lemma card_le_maxMatched {H : SimpleGraph W} {S : Finset W} (h : HasMatchingOn H S) :
    S.card ≤ maxMatched H := by
  apply Finset.le_max'
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, S, rfl, h⟩
  exact Nat.lt_succ_of_le (Finset.card_le_univ S)

lemma maxMatched_le_card (H : SimpleGraph W) : maxMatched H ≤ Fintype.card W := by
  obtain ⟨S, hS, _⟩ := exists_maxMatched H
  rw [← hS]
  exact Finset.card_le_univ S

lemma maxMatched_even (H : SimpleGraph W) : Even (maxMatched H) := by
  obtain ⟨S, hS, hM⟩ := exists_maxMatched H
  rw [← hS]
  exact hasMatchingOn_even hM

noncomputable def deficit (H : SimpleGraph W) : ℕ :=
  Fintype.card W - maxMatched H

abbrev delGraph (H : SimpleGraph W) (A : Set W) :=
  ((⊤ : H.Subgraph).deleteVerts A).coe

lemma delGraph_mem_verts_iff {H : SimpleGraph W} {A : Set W} {w : W} :
    w ∈ ((⊤ : H.Subgraph).deleteVerts A).verts ↔ w ∉ A := by
  simp

lemma delGraph_adj {H : SimpleGraph W} {A : Set W}
    {u v : ((⊤ : H.Subgraph).deleteVerts A).verts} :
    (delGraph H A).Adj u v ↔ H.Adj u.1 v.1 := by
  have hu : u.1 ∉ A := delGraph_mem_verts_iff.mp u.2
  have hv : v.1 ∉ A := delGraph_mem_verts_iff.mp v.2
  change ((⊤ : H.Subgraph).deleteVerts A).Adj u.1 v.1 ↔ H.Adj u.1 v.1
  simp [hu, hv]

noncomputable def compSet (H : SimpleGraph W) (A : Finset W)
    (c : (delGraph H (A : Set W)).ConnectedComponent) : Finset W :=
  Finset.univ.filter (fun w : W =>
    ∃ hw : w ∈ ((⊤ : H.Subgraph).deleteVerts (A : Set W)).verts,
      (delGraph H (A : Set W)).connectedComponentMk ⟨w, hw⟩ = c)

noncomputable def delComps (H : SimpleGraph W) (A : Finset W) : Finset (Finset W) :=
  Finset.univ.image (compSet H A)

noncomputable def oddDelComps (H : SimpleGraph W) (A : Finset W) : Finset (Finset W) :=
  (delComps H A).filter (fun K => Odd K.card)

lemma mem_compSet_iff {H : SimpleGraph W} {A : Finset W}
    {c : (delGraph H (A : Set W)).ConnectedComponent} {w : W} :
    w ∈ compSet H A c ↔
      ∃ hw : w ∈ ((⊤ : H.Subgraph).deleteVerts (A : Set W)).verts,
        (delGraph H (A : Set W)).connectedComponentMk ⟨w, hw⟩ = c := by
  simp [compSet]

lemma compSet_nonempty (H : SimpleGraph W) (A : Finset W)
    (c : (delGraph H (A : Set W)).ConnectedComponent) : (compSet H A c).Nonempty := by
  obtain ⟨v, hv⟩ := c.nonempty_supp
  refine ⟨v.1, mem_compSet_iff.mpr ⟨v.2, hv⟩⟩

lemma compSet_injective (H : SimpleGraph W) (A : Finset W) :
    Function.Injective (compSet H A) := by
  intro c₁ c₂ hEq
  obtain ⟨w, hw₁⟩ := compSet_nonempty H A c₁
  have hw₂ : w ∈ compSet H A c₂ := hEq ▸ hw₁
  rcases mem_compSet_iff.mp hw₁ with ⟨h1, rfl⟩
  rcases mem_compSet_iff.mp hw₂ with ⟨h2, hEq'⟩
  exact hEq'

lemma compSet_card_eq_supp_ncard (H : SimpleGraph W) (A : Finset W)
    (c : (delGraph H (A : Set W)).ConnectedComponent) :
    (compSet H A c).card = c.supp.ncard := by
  rw [Set.ncard_eq_toFinset_card']
  symm
  refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
  · intro v hv
    rw [Set.mem_toFinset] at hv
    exact mem_compSet_iff.mpr ⟨v.2, hv⟩
  · intro v₁ _ v₂ _ h
    exact Subtype.ext h
  · intro w hw
    rcases mem_compSet_iff.mp hw with ⟨hw', hc⟩
    exact ⟨⟨w, hw'⟩, Set.mem_toFinset.mpr hc, rfl⟩

lemma oddDelComps_card_eq_ncard (H : SimpleGraph W) (A : Finset W) :
    (oddDelComps H A).card = (delGraph H (A : Set W)).oddComponents.ncard := by
  rw [Set.ncard_eq_toFinset_card']
  symm
  refine Finset.card_bij (fun c _ => compSet H A c) ?_ ?_ ?_
  · intro c hc
    rw [Set.mem_toFinset] at hc
    rw [oddDelComps, Finset.mem_filter]
    refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ c), ?_⟩
    rw [compSet_card_eq_supp_ncard]
    exact hc
  · intro c₁ _ c₂ _ h
    exact compSet_injective H A h
  · intro K hK
    rw [oddDelComps, Finset.mem_filter] at hK
    rcases Finset.mem_image.mp hK.1 with ⟨c, -, rfl⟩
    refine ⟨c, ?_, rfl⟩
    rw [Set.mem_toFinset]
    change Odd c.supp.ncard
    rw [← compSet_card_eq_supp_ncard]
    exact hK.2

lemma delComps_nonempty {H : SimpleGraph W} {A K : Finset W} (hK : K ∈ delComps H A) :
    K.Nonempty := by
  rcases Finset.mem_image.mp hK with ⟨c, -, rfl⟩
  exact compSet_nonempty H A c

lemma delComps_disjoint_A {H : SimpleGraph W} {A K : Finset W} (hK : K ∈ delComps H A) :
    Disjoint K A := by
  rcases Finset.mem_image.mp hK with ⟨c, -, rfl⟩
  rw [Finset.disjoint_left]
  intro w hw
  rcases mem_compSet_iff.mp hw with ⟨hw', _⟩
  exact delGraph_mem_verts_iff.mp hw'

lemma delComps_pairwise_disjoint {H : SimpleGraph W} {A K₁ K₂ : Finset W}
    (hK₁ : K₁ ∈ delComps H A) (hK₂ : K₂ ∈ delComps H A) (hne : K₁ ≠ K₂) :
    Disjoint K₁ K₂ := by
  rcases Finset.mem_image.mp hK₁ with ⟨c₁, -, rfl⟩
  rcases Finset.mem_image.mp hK₂ with ⟨c₂, -, rfl⟩
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  rcases mem_compSet_iff.mp hw₁ with ⟨h1, rfl⟩
  rcases mem_compSet_iff.mp hw₂ with ⟨h2, hEq⟩
  exact hne (congrArg (compSet H A) hEq)

lemma delComps_closed {H : SimpleGraph W} {A K : Finset W} (hK : K ∈ delComps H A)
    {u v : W} (hu : u ∈ K) (hv : v ∉ A) (hadj : H.Adj u v) : v ∈ K := by
  rcases Finset.mem_image.mp hK with ⟨c, -, rfl⟩
  rcases mem_compSet_iff.mp hu with ⟨hu', rfl⟩
  have hv' : v ∈ ((⊤ : H.Subgraph).deleteVerts (A : Set W)).verts := delGraph_mem_verts_iff.mpr hv
  refine mem_compSet_iff.mpr ⟨hv', ?_⟩
  have hadj' : (delGraph H (A : Set W)).Adj ⟨v, hv'⟩ ⟨u, hu'⟩ := delGraph_adj.mpr hadj.symm
  exact ConnectedComponent.sound hadj'.reachable

lemma delComps_reachable {H : SimpleGraph W} {A K : Finset W} (hK : K ∈ delComps H A)
    {u v : W} (hu : u ∈ K) (hv : v ∈ K) :
    ∃ (hu' : u ∈ ((⊤ : H.Subgraph).deleteVerts (A : Set W)).verts)
      (hv' : v ∈ ((⊤ : H.Subgraph).deleteVerts (A : Set W)).verts),
      (delGraph H (A : Set W)).Reachable ⟨u, hu'⟩ ⟨v, hv'⟩ := by
  rcases Finset.mem_image.mp hK with ⟨c, -, rfl⟩
  rcases mem_compSet_iff.mp hu with ⟨hu', rfl⟩
  rcases mem_compSet_iff.mp hv with ⟨hv', hEq⟩
  exact ⟨hu', hv', ConnectedComponent.exact hEq.symm⟩

lemma delComps_biUnion_eq (H : SimpleGraph W) (A : Finset W) :
    (delComps H A).biUnion id = Finset.univ \ A := by
  ext w
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨K, hK, hw⟩
    exact Finset.disjoint_left.mp (delComps_disjoint_A hK) hw
  · intro hw
    have hw' : w ∈ ((⊤ : H.Subgraph).deleteVerts (A : Set W)).verts := delGraph_mem_verts_iff.mpr hw
    refine ⟨compSet H A ((delGraph H (A : Set W)).connectedComponentMk ⟨w, hw'⟩),
      Finset.mem_image_of_mem _ (Finset.mem_univ _),
      mem_compSet_iff.mpr ⟨hw', rfl⟩⟩

lemma walk_stays_in_closed {H : SimpleGraph W} {A K : Finset W}
    (hclosed : ∀ u ∈ K, ∀ v : W, v ∉ A → H.Adj u v → v ∈ K)
    {x y : ((⊤ : H.Subgraph).deleteVerts (A : Set W)).verts}
    (p : (delGraph H (A : Set W)).Walk x y) (hx : x.1 ∈ K) : y.1 ∈ K := by
  induction p with
  | nil => exact hx
  | @cons a b d hab p ih =>
    exact ih (hclosed a.1 hx b.1 (delGraph_mem_verts_iff.mp b.2) (delGraph_adj.mp hab))

lemma mem_delComps_of_closed {H : SimpleGraph W} {A K : Finset W}
    (hne : K.Nonempty) (hdisj : Disjoint K A)
    (hconn : ∀ u ∈ K, ∀ v ∈ K,
      ∃ (hu' : u ∈ ((⊤ : H.Subgraph).deleteVerts (A : Set W)).verts)
        (hv' : v ∈ ((⊤ : H.Subgraph).deleteVerts (A : Set W)).verts),
        (delGraph H (A : Set W)).Reachable ⟨u, hu'⟩ ⟨v, hv'⟩)
    (hclosed : ∀ u ∈ K, ∀ v : W, v ∉ A → H.Adj u v → v ∈ K) :
    K ∈ delComps H A := by
  obtain ⟨u₀, hu₀⟩ := hne
  have hu₀' : u₀ ∈ ((⊤ : H.Subgraph).deleteVerts (A : Set W)).verts :=
    delGraph_mem_verts_iff.mpr (Finset.disjoint_left.mp hdisj hu₀)
  let c := (delGraph H (A : Set W)).connectedComponentMk ⟨u₀, hu₀'⟩
  have hEq : K = compSet H A c := by
    ext v
    constructor
    · intro hv
      obtain ⟨hu1, hv1, hreach⟩ := hconn u₀ hu₀ v hv
      exact mem_compSet_iff.mpr ⟨hv1, (ConnectedComponent.sound hreach).symm⟩
    · intro hv
      rcases mem_compSet_iff.mp hv with ⟨hv', hceq⟩
      have hreach : (delGraph H (A : Set W)).Reachable ⟨u₀, hu₀'⟩ ⟨v, hv'⟩ :=
        ConnectedComponent.exact hceq.symm
      obtain ⟨p⟩ := hreach
      exact walk_stays_in_closed hclosed p hu₀
  rw [hEq]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ c)

lemma walk_lift_del {H : SimpleGraph W} {A₁ A₂ K : Finset W}
    (hclosed : ∀ u ∈ K, ∀ v : W, v ∉ A₁ → H.Adj u v → v ∈ K)
    (hdisj₂ : Disjoint K A₂)
    {x y : ((⊤ : H.Subgraph).deleteVerts (A₁ : Set W)).verts}
    (p : (delGraph H (A₁ : Set W)).Walk x y) (hx : x.1 ∈ K) :
    ∃ (hx₂ : x.1 ∈ ((⊤ : H.Subgraph).deleteVerts (A₂ : Set W)).verts)
      (hy₂ : y.1 ∈ ((⊤ : H.Subgraph).deleteVerts (A₂ : Set W)).verts),
      (delGraph H (A₂ : Set W)).Reachable ⟨x.1, hx₂⟩ ⟨y.1, hy₂⟩ := by
  induction p with
  | @nil a =>
    have ha₂ : a.1 ∈ ((⊤ : H.Subgraph).deleteVerts (A₂ : Set W)).verts :=
      delGraph_mem_verts_iff.mpr (Finset.disjoint_left.mp hdisj₂ hx)
    exact ⟨ha₂, ha₂, Reachable.refl _⟩
  | @cons a b d hab p ih =>
    have hH : H.Adj a.1 b.1 := delGraph_adj.mp hab
    have hbK : b.1 ∈ K := hclosed a.1 hx b.1 (delGraph_mem_verts_iff.mp b.2) hH
    obtain ⟨hb₂, hd₂, hreach⟩ := ih hbK
    have ha₂ : a.1 ∈ ((⊤ : H.Subgraph).deleteVerts (A₂ : Set W)).verts :=
      delGraph_mem_verts_iff.mpr (Finset.disjoint_left.mp hdisj₂ hx)
    have hab₂ : (delGraph H (A₂ : Set W)).Adj ⟨a.1, ha₂⟩ ⟨b.1, hb₂⟩ :=
      delGraph_adj.mpr hH
    exact ⟨ha₂, hd₂, hab₂.reachable.trans hreach⟩

lemma odd_comp_matching_escape {H : SimpleGraph W} {A K : Finset W}
    (hK : K ∈ oddDelComps H A) {M : H.Subgraph} (hM : M.IsMatching) :
    (∃ v ∈ K, v ∉ M.verts) ∨ (∃ v ∈ K, ∃ a ∈ A, M.Adj v a) := by
  by_contra h
  push Not at h
  rcases h with ⟨hcover, hnoA⟩
  have hKdel : K ∈ delComps H A := (Finset.mem_filter.mp hK).1
  have hKodd : Odd K.card := (Finset.mem_filter.mp hK).2
  have hmatchK : HasMatchingOn H K := by
    let MK : H.Subgraph :=
      { verts := (K : Set W)
        Adj := fun x y => x ∈ K ∧ y ∈ K ∧ M.Adj x y
        adj_sub := fun hxy => M.adj_sub hxy.2.2
        edge_vert := fun hxy => hxy.1
        symm := ⟨fun _ _ hxy => ⟨hxy.2.1, hxy.1, hxy.2.2.symm⟩⟩ }
    refine ⟨MK, ?_, rfl⟩
    intro v hv
    have hvM : v ∈ M.verts := hcover v hv
    obtain ⟨w, hw, huniq⟩ := hM hvM
    have hwA : w ∉ A := fun hwA => hnoA v hv w hwA hw
    have hwK : w ∈ K := delComps_closed hKdel hv hwA (M.adj_sub hw)
    refine ⟨w, ⟨hv, hwK, hw⟩, ?_⟩
    intro y hy
    exact huniq y hy.2.2
  exact (Nat.not_even_iff_odd.mpr hKodd) (hasMatchingOn_even hmatchK)

lemma oddDelComps_le_card_add_unmatched {H : SimpleGraph W} (A : Finset W)
    {M : H.Subgraph} (hM : M.IsMatching) :
    (oddDelComps H A).card ≤ A.card + (Finset.univ \ M.verts.toFinset).card := by
  let U := Finset.univ \ M.verts.toFinset
  have hex : ∀ K ∈ oddDelComps H A,
      ∃ x : A ⊕ U,
        match x with
        | Sum.inl a => ∃ v ∈ K, M.Adj v a.1
        | Sum.inr u => u.1 ∈ K := by
    intro K hK
    rcases odd_comp_matching_escape hK hM with ⟨v, hvK, hvM⟩ | ⟨v, hvK, a, haA, hadj⟩
    · have hvU : v ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, by simpa using hvM⟩
      exact ⟨Sum.inr ⟨v, hvU⟩, hvK⟩
    · exact ⟨Sum.inl ⟨a, haA⟩, v, hvK, hadj⟩
  let φ : oddDelComps H A → A ⊕ U := fun K => Classical.choose (hex K.1 K.2)
  have hφ : ∀ K : oddDelComps H A,
      match φ K with
      | Sum.inl a => ∃ v ∈ K.1, M.Adj v a.1
      | Sum.inr u => u.1 ∈ K.1 := fun K => Classical.choose_spec (hex K.1 K.2)
  have hinj : Function.Injective φ := by
    intro K₁ K₂ hEq
    have h1 := hφ K₁
    have h2 := hφ K₂
    rw [← hEq] at h2
    cases hφ1 : φ K₁ with
    | inl a =>
      rw [hφ1] at h1 h2
      rcases h1 with ⟨v₁, hv₁, hadj₁⟩
      rcases h2 with ⟨v₂, hv₂, hadj₂⟩
      have hv : v₁ = v₂ := hM.eq_of_adj_right hadj₁ hadj₂
      subst hv
      by_contra hne
      have hd := delComps_pairwise_disjoint (Finset.mem_filter.mp K₁.2).1
        (Finset.mem_filter.mp K₂.2).1 (fun h => hne (Subtype.ext h))
      exact Finset.disjoint_left.mp hd hv₁ hv₂
    | inr u =>
      rw [hφ1] at h1 h2
      by_contra hne
      have hd := delComps_pairwise_disjoint (Finset.mem_filter.mp K₁.2).1
        (Finset.mem_filter.mp K₂.2).1 (fun h => hne (Subtype.ext h))
      exact Finset.disjoint_left.mp hd h1 h2
  have hle := Fintype.card_le_of_injective φ hinj
  rw [Fintype.card_coe, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe] at hle
  exact hle

lemma oddDelComps_le_card_add_deficit (H : SimpleGraph W) (A : Finset W) :
    (oddDelComps H A).card ≤ A.card + deficit H := by
  obtain ⟨S, hS, M, hM, hv⟩ := exists_maxMatched H
  have h := oddDelComps_le_card_add_unmatched A hM
  have hfin : M.verts.toFinset = S := by ext x; simp [hv]
  rw [hfin, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hS] at h
  exact h

lemma barrier_even_comps_structure {H : SimpleGraph W} {A : Finset W}
    {M : H.Subgraph} (hM : M.IsMatching)
    (heq : (oddDelComps H A).card = A.card + (Finset.univ \ M.verts.toFinset).card) :
    let C : Finset W := ((delComps H A).filter (fun K => Even K.card)).biUnion id
    C ⊆ M.verts.toFinset ∧
    (∀ u v : W, M.Adj u v → (u ∈ C ↔ v ∈ C)) ∧
    HasMatchingOn H C := by
  intro C
  let U := Finset.univ \ M.verts.toFinset
  have hex : ∀ K ∈ oddDelComps H A,
      ∃ x : A ⊕ U,
        match x with
        | Sum.inl a => ∃ v ∈ K, M.Adj v a.1
        | Sum.inr u => u.1 ∈ K := by
    intro K hK
    rcases odd_comp_matching_escape hK hM with ⟨v, hvK, hvM⟩ | ⟨v, hvK, a, haA, hadj⟩
    · have hvU : v ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, by simpa using hvM⟩
      exact ⟨Sum.inr ⟨v, hvU⟩, hvK⟩
    · exact ⟨Sum.inl ⟨a, haA⟩, v, hvK, hadj⟩
  let φ : oddDelComps H A → A ⊕ U := fun K => Classical.choose (hex K.1 K.2)
  have hφ : ∀ K : oddDelComps H A,
      match φ K with
      | Sum.inl a => ∃ v ∈ K.1, M.Adj v a.1
      | Sum.inr u => u.1 ∈ K.1 := fun K => Classical.choose_spec (hex K.1 K.2)
  have hinj : Function.Injective φ := by
    intro K₁ K₂ hEq
    have h1 := hφ K₁
    have h2 := hφ K₂
    rw [← hEq] at h2
    cases hφ1 : φ K₁ with
    | inl a =>
      rw [hφ1] at h1 h2
      rcases h1 with ⟨v₁, hv₁, hadj₁⟩
      rcases h2 with ⟨v₂, hv₂, hadj₂⟩
      have hv : v₁ = v₂ := hM.eq_of_adj_right hadj₁ hadj₂
      subst hv
      by_contra hne
      have hd := delComps_pairwise_disjoint (Finset.mem_filter.mp K₁.2).1
        (Finset.mem_filter.mp K₂.2).1 (fun h => hne (Subtype.ext h))
      exact Finset.disjoint_left.mp hd hv₁ hv₂
    | inr u =>
      rw [hφ1] at h1 h2
      by_contra hne
      have hd := delComps_pairwise_disjoint (Finset.mem_filter.mp K₁.2).1
        (Finset.mem_filter.mp K₂.2).1 (fun h => hne (Subtype.ext h))
      exact Finset.disjoint_left.mp hd h1 h2
  have hcard_eq : Fintype.card (oddDelComps H A) = Fintype.card (A ⊕ U) := by
    rw [Fintype.card_coe, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    exact heq
  have hsurj : Function.Surjective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard_eq⟩ |>.2
  have hC_sub : C ⊆ M.verts.toFinset := by
    intro v hvC
    rw [Set.mem_toFinset]
    rcases Finset.mem_biUnion.mp hvC with ⟨K, hKev, hvK⟩
    have hKdel : K ∈ delComps H A := (Finset.mem_filter.mp hKev).1
    have hKe : Even K.card := (Finset.mem_filter.mp hKev).2
    by_contra hvnotM
    have hvU : v ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, by simpa using hvnotM⟩
    obtain ⟨K', hK'eq⟩ := hsurj (Sum.inr ⟨v, hvU⟩)
    have hvK' := hφ K'
    rw [hK'eq] at hvK'
    have hne : K ≠ K'.1 := by
      intro hEq
      have hK'odd : Odd K'.1.card := (Finset.mem_filter.mp K'.2).2
      rw [← hEq] at hK'odd
      exact (Nat.not_even_iff_odd.mpr hK'odd) hKe
    exact Finset.disjoint_left.mp
      (delComps_pairwise_disjoint hKdel (Finset.mem_filter.mp K'.2).1 hne) hvK hvK'
  have hC_dir : ∀ u v : W, M.Adj u v → u ∈ C → v ∈ C := by
    intro u v huv huC
    rcases Finset.mem_biUnion.mp huC with ⟨K, hKev, huK⟩
    have hKdel : K ∈ delComps H A := (Finset.mem_filter.mp hKev).1
    have hKe : Even K.card := (Finset.mem_filter.mp hKev).2
    have hvA : v ∉ A := by
      intro hvA
      obtain ⟨K', hK'eq⟩ := hsurj (Sum.inl ⟨v, hvA⟩)
      have hK'adj := hφ K'
      rw [hK'eq] at hK'adj
      rcases hK'adj with ⟨u', hu'K', hadj'⟩
      have huu' : u = u' := hM.eq_of_adj_right huv hadj'
      subst huu'
      have hne : K ≠ K'.1 := by
        intro hEq
        have hK'odd : Odd K'.1.card := (Finset.mem_filter.mp K'.2).2
        rw [← hEq] at hK'odd
        exact (Nat.not_even_iff_odd.mpr hK'odd) hKe
      exact Finset.disjoint_left.mp
        (delComps_pairwise_disjoint hKdel (Finset.mem_filter.mp K'.2).1 hne) huK hu'K'
    exact Finset.mem_biUnion.mpr ⟨K, hKev, delComps_closed hKdel huK hvA (M.adj_sub huv)⟩
  have hC_closed : ∀ u v : W, M.Adj u v → (u ∈ C ↔ v ∈ C) :=
    fun u v huv => ⟨hC_dir u v huv, hC_dir v u huv.symm⟩
  have hC_match : HasMatchingOn H C := by
    let MC : H.Subgraph :=
      { verts := (C : Set W)
        Adj := fun x y => x ∈ C ∧ y ∈ C ∧ M.Adj x y
        adj_sub := fun hxy => M.adj_sub hxy.2.2
        edge_vert := fun hxy => hxy.1
        symm := ⟨fun _ _ hxy => ⟨hxy.2.1, hxy.1, hxy.2.2.symm⟩⟩ }
    refine ⟨MC, ?_, rfl⟩
    intro v hvC
    have hvM : v ∈ M.verts := Set.mem_toFinset.mp (hC_sub hvC)
    obtain ⟨w, hw, huniq⟩ := hM hvM
    have hwC : w ∈ C := (hC_closed v w hw).mp hvC
    refine ⟨w, ⟨hvC, hwC, hw⟩, ?_⟩
    intro y hy
    exact huniq y hy.2.2
  exact ⟨hC_sub, hC_closed, hC_match⟩

lemma oddComponents_ncard_congr {α β : Type*} [Fintype α] [Fintype β]
    {G₁ : SimpleGraph α} {G₂ : SimpleGraph β} (e : G₁ ≃g G₂) :
    G₁.oddComponents.ncard = G₂.oddComponents.ncard := by
  let f : G₁.ConnectedComponent → G₂.ConnectedComponent := ConnectedComponent.map e.toHom
  let g : G₂.ConnectedComponent → G₁.ConnectedComponent := ConnectedComponent.map e.symm.toHom
  have hfg : ∀ c, g (f c) = c := by
    intro c
    induction c using ConnectedComponent.ind with
    | h v => simp [f, g]
  have hgf : ∀ c, f (g c) = c := by
    intro c
    induction c using ConnectedComponent.ind with
    | h v => simp [f, g]
  have hsupp : ∀ c : G₁.ConnectedComponent, (f c).supp = e '' c.supp := by
    intro c
    ext y
    constructor
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      change G₁.connectedComponentMk (e.symm y) = c
      have : g (f c) = c := hfg c
      rw [← this]
      have hy' : G₂.connectedComponentMk y = f c := hy
      rw [← hy']
      rfl
    · rintro ⟨x, hx, rfl⟩
      change G₂.connectedComponentMk (e x) = f c
      have hx' : G₁.connectedComponentMk x = c := hx
      rw [← hx']
      rfl
  have hcard_supp : ∀ c : G₁.ConnectedComponent, (f c).supp.ncard = c.supp.ncard := by
    intro c
    rw [hsupp c, Set.ncard_image_of_injective _ e.injective]
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  refine Finset.card_bij (fun c _ => f c) ?_ ?_ ?_
  · intro c hc
    rw [Set.mem_toFinset] at hc ⊢
    change Odd (f c).supp.ncard
    rw [hcard_supp]
    exact hc
  · intro c₁ _ c₂ _ h
    calc
      c₁ = g (f c₁) := (hfg c₁).symm
      _ = g (f c₂) := congrArg g h
      _ = c₂ := hfg c₂
  · intro c₂ hc₂
    rw [Set.mem_toFinset] at hc₂
    refine ⟨g c₂, ?_, hgf c₂⟩
    rw [Set.mem_toFinset]
    change Odd (g c₂).supp.ncard
    rw [← hcard_supp (g c₂), hgf c₂]
    exact hc₂

lemma exists_tutte_berge_barrier (H : SimpleGraph W) (hs : 2 ≤ deficit H) :
    ∃ A : Finset W, (oddDelComps H A).card = A.card + deficit H := by
  let s := deficit H
  let W' := W ⊕ Fin (s - 2)
  let H' : SimpleGraph W' :=
    { Adj := fun x y => match x, y with
        | Sum.inl u, Sum.inl v => H.Adj u v
        | Sum.inl _, Sum.inr _ => True
        | Sum.inr _, Sum.inl _ => True
        | Sum.inr i, Sum.inr j => i ≠ j
      symm := ⟨fun x y h => by
        cases x <;> cases y <;> simp_all [SimpleGraph.adj_comm, ne_comm]⟩
      loopless := ⟨fun x h => by
        cases x <;> simp_all⟩ }
  have hnoPM : ¬ ∃ M' : H'.Subgraph, M'.IsPerfectMatching := by
    rintro ⟨M', hM', hspan⟩
    let S : Finset W := Finset.univ.filter (fun u : W => ∃ v : W, M'.Adj (Sum.inl u) (Sum.inl v))
    have hmatchS : HasMatchingOn H S := by
      let MS : H.Subgraph :=
        { verts := (S : Set W)
          Adj := fun u v => M'.Adj (Sum.inl u) (Sum.inl v)
          adj_sub := fun h => M'.adj_sub h
          edge_vert := fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, h⟩
          symm := ⟨fun _ _ h => h.symm⟩ }
      refine ⟨MS, ?_, rfl⟩
      intro u hu
      rcases (Finset.mem_filter.mp hu).2 with ⟨v, hv⟩
      refine ⟨v, hv, ?_⟩
      intro w hw
      exact Sum.inl.inj (hM'.eq_of_adj_left (show M'.Adj (Sum.inl u) (Sum.inl w) from hw) hv)
    have hSle : S.card ≤ maxMatched H := card_le_maxMatched hmatchS
    have hex_inr : ∀ u ∈ Finset.univ \ S, ∃ i : Fin (s - 2), M'.Adj (Sum.inl u) (Sum.inr i) := by
      intro u hu
      have huS : u ∉ S := (Finset.mem_sdiff.mp hu).2
      obtain ⟨y, hy, _⟩ := hM' (hspan (Sum.inl u))
      cases y with
      | inl v =>
        exact False.elim (huS (Finset.mem_filter.mpr ⟨Finset.mem_univ u, v, hy⟩))
      | inr i =>
        exact ⟨i, hy⟩
    let g : (Finset.univ \ S : Finset W) → Fin (s - 2) := fun u => Classical.choose (hex_inr u.1 u.2)
    have hg_inj : Function.Injective g := by
      intro u₁ u₂ hEq
      have h1 : M'.Adj (Sum.inl u₁.1) (Sum.inr (g u₁)) := Classical.choose_spec (hex_inr u₁.1 u₁.2)
      have h2 : M'.Adj (Sum.inl u₂.1) (Sum.inr (g u₂)) := Classical.choose_spec (hex_inr u₂.1 u₂.2)
      rw [← hEq] at h2
      exact Subtype.ext (Sum.inl.inj (hM'.eq_of_adj_right h1 h2))
    have hdiff_le : (Finset.univ \ S).card ≤ s - 2 := by
      have := Fintype.card_le_of_injective g hg_inj
      rw [Fintype.card_coe, Fintype.card_fin] at this
      exact this
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ] at hdiff_le
    have hmax_le := maxMatched_le_card H
    dsimp [s, deficit] at hdiff_le hs
    omega
  have hviol : ∃ U : Set W', H'.IsTutteViolator U := by
    by_contra hall
    push Not at hall
    exact hnoPM (SimpleGraph.tutte.mpr hall)
  rcases hviol with ⟨U, hU⟩
  have hcardW'_even : Even (Fintype.card W') := by
    have hev := maxMatched_even H
    have hle := maxMatched_le_card H
    rcases hev with ⟨m, hm⟩
    refine ⟨m + (s - 1), ?_⟩
    simp only [W', Fintype.card_sum, Fintype.card_fin]
    dsimp [s, deficit] at hs ⊢
    omega
  have hinr_sub : ∀ i : Fin (s - 2), Sum.inr i ∈ U := by
    intro i
    by_contra hi
    have hi_vert : Sum.inr i ∈ ((⊤ : H'.Subgraph).deleteVerts U).verts :=
      delGraph_mem_verts_iff.mpr hi
    have hconn : ∀ x : ((⊤ : H'.Subgraph).deleteVerts U).verts,
        (delGraph H' U).Reachable ⟨Sum.inr i, hi_vert⟩ x := by
      intro x
      by_cases hxi : x.1 = Sum.inr i
      · have hEq : (⟨Sum.inr i, hi_vert⟩ : ((⊤ : H'.Subgraph).deleteVerts U).verts) = x :=
          Subtype.ext hxi.symm
        rw [hEq]
      · have hadj : H'.Adj (Sum.inr i) x.1 := by
          cases hx1 : x.1 with
          | inl u => trivial
          | inr j =>
            intro heq
            exact hxi (by rw [hx1, heq])
        exact (delGraph_adj.mpr hadj).reachable
    have hcomp_le : Fintype.card (delGraph H' U).ConnectedComponent ≤ 1 := by
      have : Subsingleton (delGraph H' U).ConnectedComponent := ⟨fun c₁ c₂ => by
        induction c₁ using ConnectedComponent.ind with
        | h x₁ =>
          induction c₂ using ConnectedComponent.ind with
          | h x₂ =>
            exact ConnectedComponent.sound ((hconn x₁).symm.trans (hconn x₂))⟩
      exact Fintype.card_le_one_iff_subsingleton.mpr this
    have hodd_le : (delGraph H' U).oddComponents.ncard ≤ 1 := by
      rw [Set.ncard_eq_toFinset_card']
      exact (Finset.card_le_univ _).trans hcomp_le
    change U.ncard < (delGraph H' U).oddComponents.ncard at hU
    have hU0 : U.ncard = 0 := by omega
    have hodd1 : (delGraph H' U).oddComponents.ncard = 1 := by omega
    have hUempty : U = ∅ := (Set.ncard_eq_zero (Set.toFinite U)).mp hU0
    have hodd_card : Odd (Nat.card ((⊤ : H'.Subgraph).deleteVerts U).verts) :=
      (SimpleGraph.odd_ncard_oddComponents _).mp (by rw [hodd1]; exact odd_one)
    have hnat_eq : Nat.card ((⊤ : H'.Subgraph).deleteVerts U).verts = Fintype.card W' := by
      rw [Nat.card_eq_fintype_card, hUempty]
      simp
    rw [hnat_eq] at hodd_card
    exact (Nat.not_even_iff_odd.mpr hodd_card) hcardW'_even
  let A : Finset W := Finset.univ.filter (fun w : W => Sum.inl w ∈ U)
  have hUncard : U.ncard = A.card + (s - 2) := by
    rw [Set.ncard_eq_toFinset_card']
    have hbij : U.toFinset.card = Fintype.card (A ⊕ Fin (s - 2)) := by
      refine Finset.card_bij (fun x hx => ?_) ?_ ?_ ?_
      · cases hx1 : x with
        | inl w =>
          refine Sum.inl ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩⟩
          rw [Set.mem_toFinset] at hx
          rwa [hx1] at hx
        | inr i =>
          exact Sum.inr i
      · intro _ _
        exact Finset.mem_univ _
      · intro x₁ hx₁ x₂ hx₂ hEq
        cases x₁ <;> cases x₂ <;> simp_all
      · intro y _
        cases y with
        | inl a =>
          exact ⟨Sum.inl a.1, Set.mem_toFinset.mpr (Finset.mem_filter.mp a.2).2, by simp⟩
        | inr i =>
          exact ⟨Sum.inr i, Set.mem_toFinset.mpr (hinr_sub i), by simp⟩
    rw [hbij, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
  have hiso : delGraph H' U ≃g delGraph H (A : Set W) :=
    { toFun := fun x =>
        match hx : x.1 with
        | Sum.inl w =>
          ⟨w, delGraph_mem_verts_iff.mpr (fun hwA =>
            (delGraph_mem_verts_iff.mp x.2) (by rw [hx]; exact (Finset.mem_filter.mp hwA).2))⟩
        | Sum.inr i =>
          False.elim ((delGraph_mem_verts_iff.mp x.2) (by rw [hx]; exact hinr_sub i))
      invFun := fun y =>
        ⟨Sum.inl y.1, delGraph_mem_verts_iff.mpr (fun hyU =>
          (delGraph_mem_verts_iff.mp y.2) (Finset.mem_filter.mpr ⟨Finset.mem_univ y.1, hyU⟩))⟩
      left_inv := by
        rintro ⟨val, prop⟩
        cases val with
        | inl w => rfl
        | inr i => exact False.elim ((delGraph_mem_verts_iff.mp prop) (hinr_sub i))
      right_inv := by
        rintro ⟨val, prop⟩
        rfl
      map_rel_iff' := by
        rintro ⟨v₁, p₁⟩ ⟨v₂, p₂⟩
        cases v₁ with
        | inr i => exact False.elim ((delGraph_mem_verts_iff.mp p₁) (hinr_sub i))
        | inl w₁ =>
          cases v₂ with
          | inr j => exact False.elim ((delGraph_mem_verts_iff.mp p₂) (hinr_sub j))
          | inl w₂ =>
            simp only [delGraph_adj]
            rfl }
  have hodd_gt : A.card + (s - 2) < (oddDelComps H A).card := by
    rw [oddDelComps_card_eq_ncard, ← oddComponents_ncard_congr hiso, ← hUncard]
    exact hU
  have hodd_le : (oddDelComps H A).card ≤ A.card + s := oddDelComps_le_card_add_deficit H A
  have hparity : Odd (oddDelComps H A).card ↔ Odd (A.card + s) := by
    rw [oddDelComps_card_eq_ncard, SimpleGraph.odd_ncard_oddComponents]
    have hnat : Nat.card ((⊤ : H.Subgraph).deleteVerts (A : Set W)).verts =
        Fintype.card W - A.card := by
      rw [Nat.card_eq_fintype_card]
      have hset : ((⊤ : H.Subgraph).deleteVerts (A : Set W)).verts = ((Finset.univ \ A : Finset W) : Set W) := by
        ext w
        simp
      rw [hset]
      trans (Finset.univ \ A).card
      · convert card_coe_finset_set (Finset.univ \ A)
      · rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    rw [hnat]
    rcases maxMatched_even H with ⟨m, hm⟩
    have hle := maxMatched_le_card H
    have hAle : A.card ≤ Fintype.card W := Finset.card_le_univ A
    simp only [Nat.odd_iff]
    dsimp [s, deficit] at hs ⊢
    omega
  refine ⟨A, ?_⟩
  simp only [Nat.odd_iff] at hparity
  dsimp [s] at hodd_gt hodd_le hparity hs
  omega

def IsFactorCritical (H : SimpleGraph W) (K : Finset W) : Prop :=
  ∀ x ∈ K, HasMatchingOn H (K.erase x)

lemma exists_fc_barrier (H : SimpleGraph W) (hs : 2 ≤ deficit H) :
    ∃ A : Finset W,
      (oddDelComps H A).card = A.card + deficit H ∧
      ∀ K ∈ oddDelComps H A, IsFactorCritical H K := by
  let bars : Finset (Finset W) :=
    Finset.univ.filter (fun A => (oddDelComps H A).card = A.card + deficit H)
  have hbars_ne : bars.Nonempty := by
    obtain ⟨A, hA⟩ := exists_tutte_berge_barrier H hs
    exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ A, hA⟩⟩
  obtain ⟨A, hA_mem, hA_max⟩ := Finset.exists_max_image bars Finset.card hbars_ne
  have hA_eq : (oddDelComps H A).card = A.card + deficit H := (Finset.mem_filter.mp hA_mem).2
  refine ⟨A, hA_eq, ?_⟩
  intro K₀ hK₀ x hxK₀
  by_contra hnoM
  have hK₀_del : K₀ ∈ delComps H A := (Finset.mem_filter.mp hK₀).1
  have hK₀_odd : Odd K₀.card := (Finset.mem_filter.mp hK₀).2
  let S₀ : Finset W := K₀.erase x
  let H₁ : SimpleGraph S₀ := H.induce (S₀ : Set W)
  have hnoPM₁ : ¬ ∃ M : H₁.Subgraph, M.IsPerfectMatching := by
    intro hPM
    exact hnoM ((hasMatchingOn_iff_induce_perfect S₀).mpr hPM)
  have hviol₁ : ∃ Tset : Set S₀, H₁.IsTutteViolator Tset := by
    by_contra hall
    push Not at hall
    exact hnoPM₁ (SimpleGraph.tutte.mpr hall)
  rcases hviol₁ with ⟨Tset, hTviol⟩
  let Tfin : Finset S₀ := Tset.toFinset
  have hTfin_coe : (Tfin : Set S₀) = Tset := Set.coe_toFinset Tset
  let T : Finset W := Tfin.map ⟨Subtype.val, Subtype.val_injective⟩
  have hT_sub_S₀ : T ⊆ S₀ := by
    intro w hw
    rcases Finset.mem_map.mp hw with ⟨u, -, rfl⟩
    exact u.2
  have hT_card : T.card = Tset.ncard := by
    rw [Finset.card_map, Set.ncard_eq_toFinset_card']
  have hT_odd_gt : T.card < (oddDelComps H₁ Tfin).card := by
    rw [hT_card, oddDelComps_card_eq_ncard, hTfin_coe]
    exact hTviol
  have hS₀_even : Even S₀.card := by
    rw [Finset.card_erase_of_mem hxK₀]
    rcases hK₀_odd with ⟨m, hm⟩
    exact ⟨m, by omega⟩
  have hT_odd_ge : T.card + 2 ≤ (oddDelComps H₁ Tfin).card := by
    have hpar : Odd (oddDelComps H₁ Tfin).card ↔ Odd (S₀.card - T.card) := by
      rw [oddDelComps_card_eq_ncard, SimpleGraph.odd_ncard_oddComponents]
      have hnat : Nat.card ((⊤ : H₁.Subgraph).deleteVerts (Tfin : Set S₀)).verts =
          S₀.card - T.card := by
        rw [Nat.card_eq_fintype_card]
        have hset : ((⊤ : H₁.Subgraph).deleteVerts (Tfin : Set S₀)).verts =
            ((Finset.univ \ Tfin : Finset S₀) : Set S₀) := by
          ext u
          simp
        rw [hset]
        trans (Finset.univ \ Tfin).card
        · convert card_coe_finset_set (Finset.univ \ Tfin)
        · rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
            Fintype.card_coe, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
      rw [hnat]
    have hTle : T.card ≤ S₀.card := Finset.card_le_card hT_sub_S₀
    rcases hS₀_even with ⟨m, hm⟩
    simp only [Nat.odd_iff] at hpar
    omega
  let A' : Finset W := A ∪ insert x T
  have hxnotT : x ∉ T := fun hxT => (Finset.mem_erase.mp (hT_sub_S₀ hxT)).1 rfl
  have hsubK₀ : insert x T ⊆ K₀ := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hwT
    · exact hxK₀
    · exact Finset.mem_of_mem_erase (hT_sub_S₀ hwT)
  have hdisj_A : Disjoint A (insert x T) :=
    (delComps_disjoint_A hK₀_del).symm.mono_right hsubK₀
  have hA'_card : A'.card = A.card + 1 + T.card := by
    rw [Finset.card_union_of_disjoint hdisj_A, Finset.card_insert_of_notMem hxnotT]
    omega
  let oldComps : Finset (Finset W) := (oddDelComps H A).erase K₀
  let newComps : Finset (Finset W) :=
    (oddDelComps H₁ Tfin).image (fun L => L.map ⟨Subtype.val, Subtype.val_injective⟩)
  have hold_sub : oldComps ⊆ oddDelComps H A' := by
    intro K hK
    have hKne : K ≠ K₀ := (Finset.mem_erase.mp hK).1
    have hKmem : K ∈ oddDelComps H A := (Finset.mem_erase.mp hK).2
    have hKdel : K ∈ delComps H A := (Finset.mem_filter.mp hKmem).1
    have hKodd : Odd K.card := (Finset.mem_filter.mp hKmem).2
    have hKdisjK₀ : Disjoint K K₀ := delComps_pairwise_disjoint hKdel hK₀_del hKne
    have hKdisjA' : Disjoint K A' :=
      Finset.disjoint_union_right.mpr ⟨delComps_disjoint_A hKdel, hKdisjK₀.mono_right hsubK₀⟩
    refine Finset.mem_filter.mpr ⟨?_, hKodd⟩
    refine mem_delComps_of_closed (delComps_nonempty hKdel) hKdisjA' ?_ ?_
    · intro u hu v hv
      obtain ⟨hu1, hv1, ⟨p⟩⟩ := delComps_reachable hKdel hu hv
      exact walk_lift_del (fun a ha b hb hadj => delComps_closed hKdel ha hb hadj) hKdisjA' p hu
    · intro u hu v hvA' hadj
      exact delComps_closed hKdel hu (fun hvA => hvA' (Finset.mem_union_left _ hvA)) hadj
  have hnew_sub : newComps ⊆ oddDelComps H A' := by
    intro L' hL'
    rcases Finset.mem_image.mp hL' with ⟨L, hL, rfl⟩
    have hLdel : L ∈ delComps H₁ Tfin := (Finset.mem_filter.mp hL).1
    have hLodd : Odd L.card := (Finset.mem_filter.mp hL).2
    have hL'_odd : Odd (L.map ⟨Subtype.val, Subtype.val_injective⟩).card := by
      simpa using hLodd
    have hL'_disjA' : Disjoint (L.map ⟨Subtype.val, Subtype.val_injective⟩) A' := by
      rw [Finset.disjoint_left]
      intro w hwL' hwA'
      rcases Finset.mem_map.mp hwL' with ⟨u, huL, rfl⟩
      rcases Finset.mem_union.mp hwA' with huA | hu_xT
      · exact Finset.disjoint_left.mp (delComps_disjoint_A hK₀_del) (Finset.mem_of_mem_erase u.2) huA
      · rcases Finset.mem_insert.mp hu_xT with hux | huT
        · exact (Finset.mem_erase.mp u.2).1 hux
        · rcases Finset.mem_map.mp huT with ⟨u', hu'T, hval⟩
          have huEq : u = u' := Subtype.ext hval.symm
          rw [huEq] at huL
          exact Finset.disjoint_left.mp (delComps_disjoint_A hLdel) huL hu'T
    refine Finset.mem_filter.mpr ⟨?_, hL'_odd⟩
    refine mem_delComps_of_closed (delComps_nonempty hLdel).map hL'_disjA' ?_ ?_
    · intro u hu v hv
      rcases Finset.mem_map.mp hu with ⟨u', hu'L, rfl⟩
      rcases Finset.mem_map.mp hv with ⟨v', hv'L, rfl⟩
      obtain ⟨hu1, hv1, ⟨p⟩⟩ := delComps_reachable hLdel hu'L hv'L
      have hwalk : ∀ (a b : ((⊤ : H₁.Subgraph).deleteVerts (Tfin : Set S₀)).verts)
          (q : (delGraph H₁ (Tfin : Set S₀)).Walk a b),
          a.1 ∈ L →
          ∃ (ha₂ : a.1.1 ∈ ((⊤ : H.Subgraph).deleteVerts (A' : Set W)).verts)
            (hb₂ : b.1.1 ∈ ((⊤ : H.Subgraph).deleteVerts (A' : Set W)).verts),
            (delGraph H (A' : Set W)).Reachable ⟨a.1.1, ha₂⟩ ⟨b.1.1, hb₂⟩ := by
        intro a b q
        induction q with
        | @nil c =>
          intro hcL
          have hc₂ : c.1.1 ∈ ((⊤ : H.Subgraph).deleteVerts (A' : Set W)).verts :=
            delGraph_mem_verts_iff.mpr (Finset.disjoint_left.mp hL'_disjA'
              (Finset.mem_map.mpr ⟨c.1, hcL, rfl⟩))
          exact ⟨hc₂, hc₂, Reachable.refl _⟩
        | @cons a1 a2 a3 h12 q' ihq =>
          intro ha1L
          have hH1 : H₁.Adj a1.1 a2.1 := delGraph_adj.mp h12
          have ha2L : a2.1 ∈ L :=
            delComps_closed hLdel ha1L (delGraph_mem_verts_iff.mp a2.2) hH1
          obtain ⟨ha2', ha3', hreach⟩ := ihq ha2L
          have ha1' : a1.1.1 ∈ ((⊤ : H.Subgraph).deleteVerts (A' : Set W)).verts :=
            delGraph_mem_verts_iff.mpr (Finset.disjoint_left.mp hL'_disjA'
              (Finset.mem_map.mpr ⟨a1.1, ha1L, rfl⟩))
          have hadj' : (delGraph H (A' : Set W)).Adj ⟨a1.1.1, ha1'⟩ ⟨a2.1.1, ha2'⟩ :=
            delGraph_adj.mpr hH1
          exact ⟨ha1', ha3', hadj'.reachable.trans hreach⟩
      exact hwalk _ _ p hu'L
    · intro u hu v hvA' hadj
      rcases Finset.mem_map.mp hu with ⟨u', hu'L, rfl⟩
      have hvK₀ : v ∈ K₀ :=
        delComps_closed hK₀_del (Finset.mem_of_mem_erase u'.2)
          (fun hvA => hvA' (Finset.mem_union_left _ hvA)) hadj
      have hvx : v ≠ x := fun hvx => hvA' (Finset.mem_union_right _ (Finset.mem_insert_self _ _) |> fun h => hvx.symm ▸ h)
      have hvS₀ : v ∈ S₀ := Finset.mem_erase.mpr ⟨hvx, hvK₀⟩
      have hvnotTfin : (⟨v, hvS₀⟩ : S₀) ∉ Tfin := fun hvT =>
        hvA' (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨v, hvS₀⟩, hvT, rfl⟩)))
      have hvL : (⟨v, hvS₀⟩ : S₀) ∈ L := delComps_closed hLdel hu'L hvnotTfin hadj
      exact Finset.mem_map.mpr ⟨⟨v, hvS₀⟩, hvL, rfl⟩
  have hdisj_old_new : Disjoint oldComps newComps := by
    rw [Finset.disjoint_left]
    intro K hKold hKnew
    have hKne : K ≠ K₀ := (Finset.mem_erase.mp hKold).1
    have hKdel : K ∈ delComps H A := (Finset.mem_filter.mp (Finset.mem_erase.mp hKold).2).1
    rcases Finset.mem_image.mp hKnew with ⟨L, hL, hLeq⟩
    obtain ⟨u, huL⟩ := delComps_nonempty (Finset.mem_filter.mp hL).1
    have huK : u.1 ∈ K := hLeq ▸ Finset.mem_map.mpr ⟨u, huL, rfl⟩
    have huK₀ : u.1 ∈ K₀ := Finset.mem_of_mem_erase u.2
    exact Finset.disjoint_left.mp (delComps_pairwise_disjoint hKdel hK₀_del hKne) huK huK₀
  have hnew_card : newComps.card = (oddDelComps H₁ Tfin).card := by
    apply Finset.card_image_of_injective
    intro L₁ L₂ hEq
    ext u
    have := Finset.ext_iff.mp hEq u.1
    simpa using this
  have hcard_ge : A'.card + deficit H ≤ (oddDelComps H A').card := by
    have hunion : oldComps ∪ newComps ⊆ oddDelComps H A' := Finset.union_subset hold_sub hnew_sub
    have hle := Finset.card_le_card hunion
    rw [Finset.card_union_of_disjoint hdisj_old_new, Finset.card_erase_of_mem hK₀, hnew_card] at hle
    have hpos : 1 ≤ (oddDelComps H A).card := Finset.one_le_card.mpr ⟨K₀, hK₀⟩
    omega
  have hcard_eq : (oddDelComps H A').card = A'.card + deficit H :=
    le_antisymm (oddDelComps_le_card_add_deficit H A') hcard_ge
  have hA'_mem : A' ∈ bars := Finset.mem_filter.mpr ⟨Finset.mem_univ A', hcard_eq⟩
  have hA'_le := hA_max A' hA'_mem
  omega

lemma exists_min_fc_barrier (H : SimpleGraph W) (hs : 2 ≤ deficit H) :
    ∃ A : Finset W,
      (oddDelComps H A).card = A.card + deficit H ∧
      (∀ K ∈ oddDelComps H A, IsFactorCritical H K) ∧
      (∀ A₀ ⊆ A, A₀.Nonempty →
        A₀.card + 1 ≤ (A₀.biUnion (fun a => (oddDelComps H A).filter (fun K => ∃ v ∈ K, H.Adj a v))).card) := by
  let fcBars : Finset (Finset W) :=
    Finset.univ.filter (fun A =>
      (oddDelComps H A).card = A.card + deficit H ∧
      ∀ K ∈ oddDelComps H A, IsFactorCritical H K)
  have hne : fcBars.Nonempty := by
    obtain ⟨A, hA1, hA2⟩ := exists_fc_barrier H hs
    exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ A, hA1, hA2⟩⟩
  obtain ⟨A, hA_mem, hA_min⟩ := Finset.exists_min_image fcBars Finset.card hne
  have hA_eq : (oddDelComps H A).card = A.card + deficit H := (Finset.mem_filter.mp hA_mem).2.1
  have hA_fc : ∀ K ∈ oddDelComps H A, IsFactorCritical H K := (Finset.mem_filter.mp hA_mem).2.2
  refine ⟨A, hA_eq, hA_fc, ?_⟩
  intro A₀ hA₀sub hA₀ne
  by_contra hlt
  let nbrs : W → Finset (Finset W) :=
    fun a => (oddDelComps H A).filter (fun K => ∃ v ∈ K, H.Adj a v)
  have hle : (A₀.biUnion nbrs).card ≤ A₀.card := by
    dsimp [nbrs]
    omega
  let A' : Finset W := A \ A₀
  let untouched : Finset (Finset W) := (oddDelComps H A) \ (A₀.biUnion nbrs)
  have huntouched_sub : untouched ⊆ oddDelComps H A' := by
    intro K hK
    have hKmem : K ∈ oddDelComps H A := (Finset.mem_sdiff.mp hK).1
    have hKno : K ∉ A₀.biUnion nbrs := (Finset.mem_sdiff.mp hK).2
    have hKdel : K ∈ delComps H A := (Finset.mem_filter.mp hKmem).1
    have hKodd : Odd K.card := (Finset.mem_filter.mp hKmem).2
    have hKdisjA' : Disjoint K A' := (delComps_disjoint_A hKdel).mono_right Finset.sdiff_subset
    refine Finset.mem_filter.mpr ⟨?_, hKodd⟩
    refine mem_delComps_of_closed (delComps_nonempty hKdel) hKdisjA' ?_ ?_
    · intro u hu v hv
      obtain ⟨hu1, hv1, ⟨p⟩⟩ := delComps_reachable hKdel hu hv
      exact walk_lift_del (fun a ha b hb hadj => delComps_closed hKdel ha hb hadj) hKdisjA' p hu
    · intro u hu v hvA' hadj
      have hvA : v ∉ A := by
        intro hvA
        have hvA₀ : v ∈ A₀ := by
          by_contra hnot
          exact hvA' (Finset.mem_sdiff.mpr ⟨hvA, hnot⟩)
        apply hKno
        exact Finset.mem_biUnion.mpr ⟨v, hvA₀, Finset.mem_filter.mpr ⟨hKmem, u, hu, hadj.symm⟩⟩
      exact delComps_closed hKdel hu hvA hadj
  have hbiUnion_sub : A₀.biUnion nbrs ⊆ oddDelComps H A := by
    intro K hK
    rcases Finset.mem_biUnion.mp hK with ⟨a, _, ha⟩
    exact (Finset.mem_filter.mp ha).1
  have hA'_card : A'.card = A.card - A₀.card := by
    dsimp [A']
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA₀sub]
  have huntouched_eq : untouched.card = (oddDelComps H A).card - (A₀.biUnion nbrs).card := by
    dsimp [untouched]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hbiUnion_sub]
  have huntouched_card : A'.card + deficit H ≤ untouched.card := by
    have hA₀le : A₀.card ≤ A.card := Finset.card_le_card hA₀sub
    omega
  have hodd'_le : (oddDelComps H A').card ≤ A'.card + deficit H :=
    oddDelComps_le_card_add_deficit H A'
  have hcard_le : (oddDelComps H A').card ≤ untouched.card := hodd'_le.trans huntouched_card
  have heq_set : untouched = oddDelComps H A' :=
    Finset.eq_of_subset_of_card_le huntouched_sub hcard_le
  have hA'_eq : (oddDelComps H A').card = A'.card + deficit H := by
    have := Finset.card_le_card huntouched_sub
    omega
  have hA'_fc : ∀ K ∈ oddDelComps H A', IsFactorCritical H K := by
    intro K hK
    rw [← heq_set] at hK
    exact hA_fc K (Finset.mem_sdiff.mp hK).1
  have hA'_mem : A' ∈ fcBars := Finset.mem_filter.mpr ⟨Finset.mem_univ A', hA'_eq, hA'_fc⟩
  have hmin := hA_min A' hA'_mem
  have hA₀pos : 0 < A₀.card := Finset.card_pos.mpr hA₀ne
  have hA₀le : A₀.card ≤ A.card := Finset.card_le_card hA₀sub
  omega

lemma exists_separated_max_matching (H : SimpleGraph W) {A : Finset W}
    (hA_eq : (oddDelComps H A).card = A.card + deficit H)
    (hA_fc : ∀ K ∈ oddDelComps H A, IsFactorCritical H K)
    (hHall : ∀ A₀ ⊆ A, A₀.Nonempty →
      A₀.card + 1 ≤ (A₀.biUnion (fun a => (oddDelComps H A).filter (fun K => ∃ v ∈ K, H.Adj a v))).card)
    {K₀ : Finset W} (hK₀ : K₀ ∈ oddDelComps H A) {x : W} (hx : x ∈ K₀) :
    ∃ R : Finset W,
      Disjoint R K₀ ∧
      HasMatchingOn H R ∧
      R.card + (K₀.card - 1) = maxMatched H ∧
      HasMatchingOn H (R ∪ K₀.erase x) ∧
      x ∉ R ∪ K₀.erase x ∧
      (R ∪ K₀.erase x).card = maxMatched H := by
  let nbrs : W → Finset (Finset W) :=
    fun a => (oddDelComps H A).filter (fun K => ∃ v ∈ K, H.Adj a v)
  let t : A → Finset (Finset W) := fun a => (nbrs a.1).erase K₀
  have hHall_t : ∀ s : Finset A, s.card ≤ (s.biUnion t).card := by
    intro s
    by_cases hs : s.Nonempty
    · let A₀ : Finset W := s.map ⟨Subtype.val, Subtype.val_injective⟩
      have hA₀sub : A₀ ⊆ A := by
        intro w hw
        rcases Finset.mem_map.mp hw with ⟨a, -, rfl⟩
        exact a.2
      have hA₀ne : A₀.Nonempty := hs.map
      have h1 : A₀.card + 1 ≤ (A₀.biUnion nbrs).card := hHall A₀ hA₀sub hA₀ne
      have hbi : s.biUnion t = (A₀.biUnion nbrs).erase K₀ := by
        ext K
        simp [t, A₀, Finset.mem_biUnion, Finset.mem_erase, and_comm, and_left_comm]
      rw [hbi]
      have her : (A₀.biUnion nbrs).card - 1 ≤ ((A₀.biUnion nbrs).erase K₀).card := by
        by_cases hmem : K₀ ∈ A₀.biUnion nbrs
        · rw [Finset.card_erase_of_mem hmem]
        · rw [Finset.erase_eq_of_notMem hmem]; omega
      have hcardA₀ : A₀.card = s.card := Finset.card_map _
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simp
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall_t
  have hf_odd : ∀ a : A, f a ∈ oddDelComps H A := fun a =>
    (Finset.mem_filter.mp (Finset.mem_erase.mp (hf_mem a)).2).1
  have hf_ne : ∀ a : A, f a ≠ K₀ := fun a => (Finset.mem_erase.mp (hf_mem a)).1
  have hf_adj : ∀ a : A, ∃ y ∈ f a, H.Adj a.1 y := fun a =>
    (Finset.mem_filter.mp (Finset.mem_erase.mp (hf_mem a)).2).2
  let y : A → W := fun a => Classical.choose (hf_adj a)
  have hy_mem : ∀ a : A, y a ∈ f a := fun a => (Classical.choose_spec (hf_adj a)).1
  have hy_adj : ∀ a : A, H.Adj a.1 (y a) := fun a => (Classical.choose_spec (hf_adj a)).2
  obtain ⟨Smax, hSmax_card, Mmax, hMmax, hMmax_v⟩ := exists_maxMatched H
  have hMmax_eq : (oddDelComps H A).card = A.card + (Finset.univ \ Mmax.verts.toFinset).card := by
    have hfin : Mmax.verts.toFinset = Smax := by ext w; simp [hMmax_v]
    rw [hfin, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hSmax_card]
    exact hA_eq
  let C : Finset W := ((delComps H A).filter (fun K => Even K.card)).biUnion id
  have hmatchC : HasMatchingOn H C := (barrier_even_comps_structure hMmax hMmax_eq).2.2
  let partA : A → Finset W := fun a => insert a.1 (f a)
  have hmatch_partA : ∀ a ∈ (Finset.univ : Finset A), HasMatchingOn H (partA a) := by
    intro a _
    have ha_not : a.1 ∉ f a :=
      Finset.disjoint_right.mp (delComps_disjoint_A (Finset.mem_filter.mp (hf_odd a)).1) a.2
    have heq_u : partA a = {a.1, y a} ∪ (f a).erase (y a) := by
      ext w
      simp only [partA, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
      by_cases hwy : w = y a
      · subst hwy
        simp [hy_mem a]
      · tauto
    rw [heq_u]
    apply hasMatchingOn_union
    · rw [Finset.disjoint_left]
      intro w hw1 hw2
      rcases Finset.mem_insert.mp hw1 with rfl | hw1'
      · exact ha_not (Finset.mem_of_mem_erase hw2)
      · rw [Finset.mem_singleton] at hw1'
        exact (Finset.mem_erase.mp hw2).1 hw1'
    · exact hasMatchingOn_pair (hy_adj a)
    · exact hA_fc (f a) (hf_odd a) (y a) (hy_mem a)
  have hdisj_partA : ((Finset.univ : Finset A) : Set A).PairwiseDisjoint partA := by
    intro a₁ _ a₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw1 hw2
    rcases Finset.mem_insert.mp hw1 with rfl | hw1' <;>
    rcases Finset.mem_insert.mp hw2 with hEq | hw2'
    · exact hne (Subtype.ext hEq)
    · exact Finset.disjoint_right.mp (delComps_disjoint_A (Finset.mem_filter.mp (hf_odd a₂)).1) a₁.2 hw2'
    · exact Finset.disjoint_right.mp (delComps_disjoint_A (Finset.mem_filter.mp (hf_odd a₁)).1) a₂.2 (hEq ▸ hw1')
    · exact Finset.disjoint_left.mp
        (delComps_pairwise_disjoint (Finset.mem_filter.mp (hf_odd a₁)).1
          (Finset.mem_filter.mp (hf_odd a₂)).1 (fun h => hne (hf_inj h))) hw1' hw2'
  let RA : Finset W := Finset.univ.biUnion partA
  have hmatchRA : HasMatchingOn H RA := hasMatchingOn_biUnion Finset.univ partA hdisj_partA hmatch_partA
  let remComps : Finset (Finset W) := ((oddDelComps H A).erase K₀) \ (Finset.univ.image f)
  let pickZ : Finset W → W := fun K =>
    if hK : K.Nonempty then Classical.choose hK else x
  have hpickZ : ∀ K ∈ remComps, pickZ K ∈ K := by
    intro K hK
    have hKne : K.Nonempty :=
      delComps_nonempty (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hK).1).2).1
    simp only [pickZ, dif_pos hKne]
    exact Classical.choose_spec hKne
  let partRem : Finset W → Finset W := fun K => K.erase (pickZ K)
  have hmatch_rem : ∀ K ∈ remComps, HasMatchingOn H (partRem K) := by
    intro K hK
    have hKodd : K ∈ oddDelComps H A := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hK).1).2
    exact hA_fc K hKodd (pickZ K) (hpickZ K hK)
  have hdisj_rem : (remComps : Set (Finset W)).PairwiseDisjoint partRem := by
    intro K₁ hK₁ K₂ hK₂ hne
    have h1 := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hK₁).1).2).1
    have h2 := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hK₂).1).2).1
    exact (delComps_pairwise_disjoint h1 h2 hne).mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  let Rrem : Finset W := remComps.biUnion partRem
  have hmatchRrem : HasMatchingOn H Rrem := hasMatchingOn_biUnion remComps partRem hdisj_rem hmatch_rem
  have hdisj_C_RA : Disjoint C RA := by
    rw [Finset.disjoint_left]
    intro w hwC hwRA
    rcases Finset.mem_biUnion.mp hwC with ⟨K, hKev, hwK⟩
    rcases Finset.mem_biUnion.mp hwRA with ⟨a, -, hwa⟩
    have hKdel : K ∈ delComps H A := (Finset.mem_filter.mp hKev).1
    have hKe : Even K.card := (Finset.mem_filter.mp hKev).2
    rcases Finset.mem_insert.mp hwa with rfl | hwfa
    · exact Finset.disjoint_right.mp (delComps_disjoint_A hKdel) a.2 hwK
    · have hne : K ≠ f a := fun h =>
        (Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp (hf_odd a)).2) (h ▸ hKe)
      exact Finset.disjoint_left.mp
        (delComps_pairwise_disjoint hKdel (Finset.mem_filter.mp (hf_odd a)).1 hne) hwK hwfa
  have hdisj_C_Rrem : Disjoint C Rrem := by
    rw [Finset.disjoint_left]
    intro w hwC hwRrem
    rcases Finset.mem_biUnion.mp hwC with ⟨K₁, hK₁ev, hwK₁⟩
    rcases Finset.mem_biUnion.mp hwRrem with ⟨K₂, hK₂rem, hwK₂⟩
    have hK₁del : K₁ ∈ delComps H A := (Finset.mem_filter.mp hK₁ev).1
    have hK₂odd := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hK₂rem).1).2
    have hne : K₁ ≠ K₂ := fun h =>
      (Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hK₂odd).2) (h ▸ (Finset.mem_filter.mp hK₁ev).2)
    exact Finset.disjoint_left.mp
      (delComps_pairwise_disjoint hK₁del (Finset.mem_filter.mp hK₂odd).1 hne)
      hwK₁ (Finset.mem_of_mem_erase hwK₂)
  have hdisj_RA_Rrem : Disjoint RA Rrem := by
    rw [Finset.disjoint_left]
    intro w hwRA hwRrem
    rcases Finset.mem_biUnion.mp hwRA with ⟨a, -, hwa⟩
    rcases Finset.mem_biUnion.mp hwRrem with ⟨K₂, hK₂rem, hwK₂⟩
    have hK₂odd := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hK₂rem).1).2
    have hK₂del := (Finset.mem_filter.mp hK₂odd).1
    rcases Finset.mem_insert.mp hwa with rfl | hwfa
    · exact Finset.disjoint_right.mp (delComps_disjoint_A hK₂del) a.2 (Finset.mem_of_mem_erase hwK₂)
    · have hne : f a ≠ K₂ := fun h =>
        (Finset.mem_sdiff.mp hK₂rem).2 (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, h⟩)
      exact Finset.disjoint_left.mp
        (delComps_pairwise_disjoint (Finset.mem_filter.mp (hf_odd a)).1 hK₂del hne)
        hwfa (Finset.mem_of_mem_erase hwK₂)
  let R : Finset W := (C ∪ RA) ∪ Rrem
  have hmatchR : HasMatchingOn H R :=
    hasMatchingOn_union (Finset.disjoint_union_left.mpr ⟨hdisj_C_Rrem, hdisj_RA_Rrem⟩)
      (hasMatchingOn_union hdisj_C_RA hmatchC hmatchRA) hmatchRrem
  have hdisj_R_K₀ : Disjoint R K₀ := by
    have hK₀del := (Finset.mem_filter.mp hK₀).1
    have hK₀odd := (Finset.mem_filter.mp hK₀).2
    rw [Finset.disjoint_left]
    intro w hwR hwK₀
    rcases Finset.mem_union.mp hwR with hwCRA | hwRrem
    · rcases Finset.mem_union.mp hwCRA with hwC | hwRA
      · rcases Finset.mem_biUnion.mp hwC with ⟨K, hKev, hwK⟩
        have hne : K ≠ K₀ := fun h =>
          (Nat.not_even_iff_odd.mpr hK₀odd) (h ▸ (Finset.mem_filter.mp hKev).2)
        exact Finset.disjoint_left.mp
          (delComps_pairwise_disjoint (Finset.mem_filter.mp hKev).1 hK₀del hne) hwK hwK₀
      · rcases Finset.mem_biUnion.mp hwRA with ⟨a, -, hwa⟩
        rcases Finset.mem_insert.mp hwa with rfl | hwfa
        · exact Finset.disjoint_right.mp (delComps_disjoint_A hK₀del) a.2 hwK₀
        · exact Finset.disjoint_left.mp
            (delComps_pairwise_disjoint (Finset.mem_filter.mp (hf_odd a)).1 hK₀del (hf_ne a))
            hwfa hwK₀
    · rcases Finset.mem_biUnion.mp hwRrem with ⟨K, hKrem, hwK⟩
      have hne : K ≠ K₀ := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hKrem).1).1
      have hKdel := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hKrem).1).2).1
      exact Finset.disjoint_left.mp
        (delComps_pairwise_disjoint hKdel hK₀del hne) (Finset.mem_of_mem_erase hwK) hwK₀
  have hmatch_full : HasMatchingOn H (R ∪ K₀.erase x) :=
    hasMatchingOn_union (hdisj_R_K₀.mono_right (Finset.erase_subset _ _)) hmatchR (hA_fc K₀ hK₀ x hx)
  have hxnot : x ∉ R ∪ K₀.erase x := by
    intro hmem
    rcases Finset.mem_union.mp hmem with hxR | hxer
    · exact Finset.disjoint_left.mp hdisj_R_K₀ hxR hx
    · exact (Finset.mem_erase.mp hxer).1 rfl
  let missed : Finset W := insert x (remComps.image pickZ)
  have hcompl : Finset.univ \ (R ∪ K₀.erase x) = missed := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, missed, Finset.mem_insert,
      Finset.mem_image]
    constructor
    · intro hw_not
      by_cases hwA : w ∈ A
      · exfalso
        apply hw_not
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨w, hwA⟩, Finset.mem_univ _, Finset.mem_insert_self _ _⟩)))
      · have hw_bi : w ∈ (delComps H A).biUnion id := by
          rw [delComps_biUnion_eq]
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwA⟩
        rcases Finset.mem_biUnion.mp hw_bi with ⟨K, hKdel, hwK⟩
        by_cases hKev : Even K.card
        · exfalso
          apply hw_not
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨K, Finset.mem_filter.mpr ⟨hKdel, hKev⟩, hwK⟩)))
        · have hKodd : K ∈ oddDelComps H A :=
            Finset.mem_filter.mpr ⟨hKdel, Nat.not_even_iff_odd.mp hKev⟩
          by_cases hKK₀ : K = K₀
          · subst hKK₀
            by_cases hwx : w = x
            · exact Or.inl hwx
            · exfalso
              apply hw_not
              exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hwx, hwK⟩)
          · by_cases hKf : K ∈ Finset.univ.image f
            · rcases Finset.mem_image.mp hKf with ⟨a, -, rfl⟩
              exfalso
              apply hw_not
              exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_insert_of_mem hwK⟩)))
            · have hKrem : K ∈ remComps :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hKK₀, hKodd⟩, hKf⟩
              by_cases hwz : w = pickZ K
              · exact Or.inr ⟨K, hKrem, hwz.symm⟩
              · exfalso
                apply hw_not
                exact Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_biUnion.mpr ⟨K, hKrem, Finset.mem_erase.mpr ⟨hwz, hwK⟩⟩))
    · rintro (rfl | ⟨K, hKrem, rfl⟩)
      · exact hxnot
      · intro hmem
        have hzK : pickZ K ∈ K := hpickZ K hKrem
        have hKodd := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hKrem).1).2
        have hKdel := (Finset.mem_filter.mp hKodd).1
        have hKneK₀ := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hKrem).1).1
        rcases Finset.mem_union.mp hmem with hR | hK₀er
        · rcases Finset.mem_union.mp hR with hCRA | hRrem
          · rcases Finset.mem_union.mp hCRA with hC | hRA
            · rcases Finset.mem_biUnion.mp hC with ⟨K', hK'ev, hzK'⟩
              have hne : K' ≠ K := fun h =>
                (Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hKodd).2)
                  (h ▸ (Finset.mem_filter.mp hK'ev).2)
              exact Finset.disjoint_left.mp
                (delComps_pairwise_disjoint (Finset.mem_filter.mp hK'ev).1 hKdel hne) hzK' hzK
            · rcases Finset.mem_biUnion.mp hRA with ⟨a, -, hza⟩
              rcases Finset.mem_insert.mp hza with haeq | hzfa
              · exact Finset.disjoint_right.mp (delComps_disjoint_A hKdel) a.2 (haeq ▸ hzK)
              · have hne : f a ≠ K := fun h =>
                  (Finset.mem_sdiff.mp hKrem).2 (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, h⟩)
                exact Finset.disjoint_left.mp
                  (delComps_pairwise_disjoint (Finset.mem_filter.mp (hf_odd a)).1 hKdel hne) hzfa hzK
          · rcases Finset.mem_biUnion.mp hRrem with ⟨K', hK'rem, hzK'⟩
            by_cases hEq : K' = K
            · subst hEq
              exact (Finset.mem_erase.mp hzK').1 rfl
            · have hK'del := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hK'rem).1).2).1
              exact Finset.disjoint_left.mp
                (delComps_pairwise_disjoint hK'del hKdel hEq) (Finset.mem_of_mem_erase hzK') hzK
        · exact Finset.disjoint_left.mp
            (delComps_pairwise_disjoint hKdel (Finset.mem_filter.mp hK₀).1 hKneK₀)
            hzK (Finset.mem_of_mem_erase hK₀er)
  have hmissed_card : missed.card = deficit H := by
    have hx_not_img : x ∉ remComps.image pickZ := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨K, hKrem, hEq⟩
      have hKneK₀ := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hKrem).1).1
      have hKdel := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hKrem).1).2).1
      exact Finset.disjoint_left.mp
        (delComps_pairwise_disjoint hKdel (Finset.mem_filter.mp hK₀).1 hKneK₀)
        (hEq ▸ hpickZ K hKrem) hx
    have hpick_inj : Set.InjOn pickZ (remComps : Set (Finset W)) := by
      intro K₁ hK₁ K₂ hK₂ hEq
      by_contra hne
      have h1 := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hK₁).1).2).1
      have h2 := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hK₂).1).2).1
      exact Finset.disjoint_left.mp (delComps_pairwise_disjoint h1 h2 hne)
        (hpickZ K₁ hK₁) (hEq ▸ hpickZ K₂ hK₂)
    have hf_sub : Finset.univ.image f ⊆ (oddDelComps H A).erase K₀ := by
      intro K hK
      rcases Finset.mem_image.mp hK with ⟨a, -, rfl⟩
      exact Finset.mem_erase.mpr ⟨hf_ne a, hf_odd a⟩
    have hf_card : (Finset.univ.image f).card = A.card := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_coe]
    have hrem_card : remComps.card = (oddDelComps H A).card - 1 - A.card := by
      show ((oddDelComps H A).erase K₀ \ Finset.univ.image f).card = (oddDelComps H A).card - 1 - A.card
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hf_sub, Finset.card_erase_of_mem hK₀, hf_card]
    have hpos : 1 ≤ (oddDelComps H A).card := Finset.one_le_card.mpr ⟨K₀, hK₀⟩
    have hle_sub : A.card ≤ (oddDelComps H A).card - 1 := by
      have := Finset.card_le_card hf_sub
      rw [hf_card, Finset.card_erase_of_mem hK₀] at this
      exact this
    dsimp [missed]
    rw [Finset.card_insert_of_notMem hx_not_img, Finset.card_image_of_injOn hpick_inj, hrem_card]
    omega
  have hfull_card : (R ∪ K₀.erase x).card = maxMatched H := by
    have hdiff := congrArg Finset.card hcompl
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hmissed_card] at hdiff
    have hle1 : (R ∪ K₀.erase x).card ≤ Fintype.card W := Finset.card_le_univ _
    have hle2 := maxMatched_le_card H
    dsimp [deficit] at hdiff
    omega
  have hR_card : R.card + (K₀.card - 1) = maxMatched H := by
    rw [Finset.card_union_of_disjoint (hdisj_R_K₀.mono_right (Finset.erase_subset _ _)),
      Finset.card_erase_of_mem hx] at hfull_card
    exact hfull_card
  exact ⟨R, hdisj_R_K₀, hmatchR, hR_card, hmatch_full, hxnot, hfull_card⟩

end FiniteGraph
end MatchingHelpers

section GallaiMain

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma color_classes_nonempty {G : SimpleGraph V} {k : ℕ}
    (hnot : ¬ ∃ c : V → Fin (k - 1), ∀ u v, G.Adj u v → c u ≠ c v)
    (c : V → Fin k) (hc : ∀ u v, G.Adj u v → c u ≠ c v) :
    ∀ i : Fin k, (Finset.univ.filter (fun v => c v = i)).Nonempty := by
  intro i
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hmiss : ∀ v : V, c v ≠ i := by
    intro v hv
    have : v ∈ (∅ : Finset V) := hne ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
    exact Finset.notMem_empty v this
  let S : Finset (Fin k) := Finset.univ.erase i
  have hScard : S.card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  let e : S ≃ Fin (k - 1) := Fintype.equivOfCardEq (by simp [hScard])
  apply hnot
  refine ⟨fun v => e ⟨c v, Finset.mem_erase.mpr ⟨hmiss v, Finset.mem_univ _⟩⟩, ?_⟩
  intro u v huv hEq
  exact hc u v huv (congrArg Subtype.val (e.injective hEq))

private lemma exists_k_coloring {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k)
    (hnot : ¬ ∃ c : V → Fin (k - 1), ∀ u v, G.Adj u v → c u ≠ c v)
    (hcrit : ∀ S : Finset V, S ≠ Finset.univ →
      ∃ c : V → Fin (k - 1), ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v) :
    ∃ c : V → Fin k, ∀ u v, G.Adj u v → c u ≠ c v := by
  have hVne : (Finset.univ : Finset V).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply hnot
    refine ⟨fun _ => ⟨0, by omega⟩, ?_⟩
    intro u
    exact False.elim (Finset.notMem_empty u (hne ▸ Finset.mem_univ u))
  obtain ⟨v₀, _⟩ := hVne
  have hne_univ : (Finset.univ : Finset V).erase v₀ ≠ Finset.univ := by
    intro hEq
    have : v₀ ∈ (Finset.univ : Finset V).erase v₀ := hEq.symm ▸ Finset.mem_univ v₀
    exact (Finset.mem_erase.mp this).1 rfl
  obtain ⟨c', hc'⟩ := hcrit ((Finset.univ : Finset V).erase v₀) hne_univ
  refine ⟨fun v => if v = v₀ then ⟨k - 1, by omega⟩ else ⟨(c' v).1, by omega⟩, ?_⟩
  intro u v huv
  by_cases hu : u = v₀ <;> by_cases hv : v = v₀
  · subst hu; subst hv; exact False.elim (G.loopless.irrefl _ huv)
  · simp only [if_pos hu, if_neg hv]
    intro hEq
    have hval : k - 1 = (c' v).1 := congrArg Fin.val hEq
    have hlt := (c' v).2
    omega
  · simp only [if_neg hu, if_pos hv]
    intro hEq
    have hval : (c' u).1 = k - 1 := congrArg Fin.val hEq
    have hlt := (c' u).2
    omega
  · simp only [if_neg hu, if_neg hv]
    intro hEq
    have hval : (c' u).1 = (c' v).1 := Fin.mk.inj hEq
    exact hc' u (Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩)
      v (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩) huv (Fin.ext hval)

private lemma matching_coloring_of_compl {G : SimpleGraph V} {U S : Finset V}
    (hSU : S ⊆ U) (hM : HasMatchingOn (Gᶜ.induce (U : Set V))
      (S.attach.map ⟨fun x => ⟨x.1, hSU x.2⟩,
        fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩)) :
    ∃ (c : U → Fin (U.card - S.card / 2)),
      ∀ u v : U, G.Adj u.1 v.1 → c u ≠ c v := by
  let S' : Finset U := S.attach.map ⟨fun x => ⟨x.1, hSU x.2⟩,
    fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩
  have hS'card : S'.card = S.card := by simp [S']
  obtain ⟨cM, hcM, _⟩ := hasMatchingOn_exists_coloring hM
  let R : Finset U := Finset.univ \ S'
  have hRcard : R.card = U.card - S.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_coe, hS'card]
  have hSle : S.card ≤ U.card := Finset.card_le_card hSU
  have hSeven : Even S.card := by
    rw [← hS'card]
    exact hasMatchingOn_even hM
  let eR : R ≃ Fin R.card := R.equivFin
  let m := S'.card / 2
  have htot : m + R.card = U.card - S.card / 2 := by
    rcases hSeven with ⟨r, hr⟩
    dsimp [m]
    rw [hS'card, hRcard]
    omega
  refine ⟨fun u =>
    if hu : u ∈ S' then ⟨(cM ⟨u, hu⟩).1, by
      have h1 := (cM ⟨u, hu⟩).2
      change (cM ⟨u, hu⟩).1 < S'.card / 2 at h1
      omega⟩
    else ⟨m + (eR ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩).1, by
      have := (eR ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩).2; omega⟩, ?_⟩
  intro u v huv
  by_cases hu : u ∈ S' <;> by_cases hv : v ∈ S'
  · simp only [dif_pos hu, dif_pos hv]
    intro hEq
    have hval : cM ⟨u, hu⟩ = cM ⟨v, hv⟩ := Fin.ext (Fin.mk.inj hEq)
    have hne : (⟨u, hu⟩ : S') ≠ ⟨v, hv⟩ := fun h =>
      G.loopless.irrefl u.1 (by have : u = v := congrArg Subtype.val h; rwa [← this] at huv)
    have hadj := hcM ⟨u, hu⟩ ⟨v, hv⟩ hval hne
    exact hadj.2 huv
  · simp only [dif_pos hu, dif_neg hv]
    intro hEq
    have h1 : (cM ⟨u, hu⟩).1 = m + (eR ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩).1 :=
      Fin.mk.inj hEq
    have h2 : (cM ⟨u, hu⟩).1 < m := (cM ⟨u, hu⟩).2
    omega
  · simp only [dif_neg hu, dif_pos hv]
    intro hEq
    have h1 : m + (eR ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩).1 = (cM ⟨v, hv⟩).1 :=
      Fin.mk.inj hEq
    have h2 : (cM ⟨v, hv⟩).1 < m := (cM ⟨v, hv⟩).2
    omega
  · simp only [dif_neg hu, dif_neg hv]
    intro hEq
    have h1 : m + (eR ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩).1 =
        m + (eR ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩).1 := Fin.mk.inj hEq
    have h2 : eR ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩ =
        eR ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩ := Fin.ext (by omega)
    have h3 : u = v := congrArg Subtype.val (eR.injective h2)
    exact G.loopless.irrefl u.1 (by rwa [← h3] at huv)

private lemma combine_two_colorings {G : SimpleGraph V} {A B : Finset V} {m₁ m₂ : ℕ}
    (hU : A ∪ B = Finset.univ)
    (hA : ∃ c : A → Fin m₁, ∀ u v : A, G.Adj u.1 v.1 → c u ≠ c v)
    (hB : ∃ c : B → Fin m₂, ∀ u v : B, G.Adj u.1 v.1 → c u ≠ c v) :
    ∃ c : V → Fin (m₁ + m₂), ∀ u v, G.Adj u v → c u ≠ c v := by
  rcases hA with ⟨cA, hcA⟩
  rcases hB with ⟨cB, hcB⟩
  refine ⟨fun v => if hv : v ∈ A then Fin.castAdd m₂ (cA ⟨v, hv⟩)
    else Fin.natAdd m₁ (cB ⟨v, (Finset.mem_union.mp (hU.symm ▸ Finset.mem_univ v)).resolve_left hv⟩), ?_⟩
  intro u v huv
  by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
  · simp only [dif_pos hu, dif_pos hv]
    intro hEq
    exact hcA ⟨u, hu⟩ ⟨v, hv⟩ huv (Fin.ext (by simpa [Fin.ext_iff] using hEq))
  · simp only [dif_pos hu, dif_neg hv]
    intro hEq
    have := congrArg Fin.val hEq
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  · simp only [dif_neg hu, dif_pos hv]
    intro hEq
    have := congrArg Fin.val hEq
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  · simp only [dif_neg hu, dif_neg hv]
    intro hEq
    have h1 := congrArg Fin.val hEq
    simp only [Fin.val_natAdd] at h1
    exact hcB ⟨u, (Finset.mem_union.mp (hU.symm ▸ Finset.mem_univ u)).resolve_left hu⟩
      ⟨v, (Finset.mem_union.mp (hU.symm ▸ Finset.mem_univ v)).resolve_left hv⟩
      huv (Fin.ext (by omega))

private lemma no_compl_edge_to_large_class {G : SimpleGraph V} {k s p q : ℕ}
    (c : V → Fin k) (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    (hc_min : ∀ c' : V → Fin k, (∀ u v, G.Adj u v → c' u ≠ c' v) →
      s ≤ (Finset.univ.filter (fun j : Fin k => (Finset.univ.filter (fun w => c' w = j)).card = 1)).card)
    (hpart : s + p + q = k) (hs2 : 2 ≤ s)
    {V₀ V₁ : Finset V} {I₃ : Finset (Fin k)}
    (hV_union : V₀ ∪ V₁ = Finset.univ) (hV_disj : Disjoint V₀ V₁)
    (hV₀_card : V₀.card = s + 2 * p)
    (hI₃_card : I₃.card = q)
    (hI₃_ge3 : ∀ i ∈ I₃, 3 ≤ (Finset.univ.filter (fun w => c w = i)).card)
    (hV₁_mem : ∀ w : V, w ∈ V₁ ↔ c w ∈ I₃)
    {Sfull : Finset V₀} {x : V₀}
    (hmatchFull : HasMatchingOn (Gᶜ.induce (V₀ : Set V)) Sfull)
    (hxnot : x ∉ Sfull) (hfull_eq : Sfull.card = 2 * p)
    {v : V} (hv : v ∈ V₁) : G.Adj x.1 v := by
  by_contra hnadj
  have hne : x.1 ≠ v := fun hEq => Finset.disjoint_left.mp hV_disj x.2 (hEq ▸ hv)
  obtain ⟨cM, hcM, hcardM⟩ := hasMatchingOn_exists_coloring hmatchFull
  have hhalf : Sfull.card / 2 = p := by omega
  let U₀ : Finset V₀ := (Finset.univ \ Sfull).erase x
  have hx_in_diff : x ∈ (Finset.univ : Finset V₀) \ Sfull :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxnot⟩
  have hU₀_card : U₀.card = s - 1 := by
    show ((Finset.univ \ Sfull).erase x).card = s - 1
    rw [Finset.card_erase_of_mem hx_in_diff, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Fintype.card_coe, hV₀_card, hfull_eq]
    omega
  let eU₀ : U₀ ≃ Fin (s - 1) := U₀.equivFin.trans (Fintype.equivOfCardEq (by simp [hU₀_card]))
  let i₀ : Fin k := c v
  have hi₀ : i₀ ∈ I₃ := (hV₁_mem v).mp hv
  let I₃' : Finset (Fin k) := I₃.erase i₀
  have hI₃'_card : I₃'.card = q - 1 := by
    dsimp [I₃']
    rw [Finset.card_erase_of_mem hi₀, hI₃_card]
  let eI₃' : I₃' ≃ Fin (q - 1) := I₃'.equivFin.trans (Fintype.equivOfCardEq (by simp [hI₃'_card]))
  have hq_pos : 1 ≤ q := by rw [← hI₃_card]; exact Finset.one_le_card.mpr ⟨i₀, hi₀⟩
  let col_pair : Fin k := ⟨p + (s - 1), by omega⟩
  let col_i₀ : Fin k := ⟨p + (s - 1) + 1, by omega⟩
  let cNew : V → Fin k := fun w =>
    if hw0 : w ∈ V₀ then
      if hwx : w = x.1 then col_pair
      else if hwS : ⟨w, hw0⟩ ∈ Sfull then
        ⟨(cM ⟨⟨w, hw0⟩, hwS⟩).1, by have := (cM ⟨⟨w, hw0⟩, hwS⟩).2; omega⟩
      else
        ⟨p + (eU₀ ⟨⟨w, hw0⟩, Finset.mem_erase.mpr ⟨fun h => hwx (congrArg Subtype.val h),
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwS⟩⟩⟩).1, by
          have := (eU₀ ⟨⟨w, hw0⟩, Finset.mem_erase.mpr ⟨fun h => hwx (congrArg Subtype.val h),
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwS⟩⟩⟩).2; omega⟩
    else
      if hwv : w = v then col_pair
      else if hwi₀ : c w = i₀ then col_i₀
      else
        ⟨p + (s - 1) + 2 + (eI₃' ⟨c w, Finset.mem_erase.mpr ⟨hwi₀,
          (hV₁_mem w).mp ((Finset.mem_union.mp (hV_union.symm ▸ Finset.mem_univ w)).resolve_left hw0)⟩⟩).1, by
          have := (eI₃' ⟨c w, Finset.mem_erase.mpr ⟨hwi₀,
            (hV₁_mem w).mp ((Finset.mem_union.mp (hV_union.symm ▸ Finset.mem_univ w)).resolve_left hw0)⟩⟩).2
          omega⟩
  have hcNew_proper : ∀ w₁ w₂, G.Adj w₁ w₂ → cNew w₁ ≠ cNew w₂ := by
    intro w₁ w₂ hGadj hEq
    have hne12 : w₁ ≠ w₂ := hGadj.ne
    by_cases hw₁0 : w₁ ∈ V₀ <;> by_cases hw₂0 : w₂ ∈ V₀
    · by_cases h1x : w₁ = x.1 <;> by_cases h2x : w₂ = x.1
      · exact hne12 (h1x.trans h2x.symm)
      · simp only [cNew, dif_pos hw₁0, dif_pos hw₂0, dif_pos h1x, dif_neg h2x] at hEq
        split_ifs at hEq with h2S
        · have hval : p + (s - 1) = (cM ⟨⟨w₂, hw₂0⟩, h2S⟩).1 := congrArg Fin.val hEq
          have hlt := (cM ⟨⟨w₂, hw₂0⟩, h2S⟩).2; omega
        · have hval : p + (s - 1) = p + (eU₀ _).1 := congrArg Fin.val hEq
          generalize eU₀ _ = t at hval
          have hlt := t.2; omega
      · simp only [cNew, dif_pos hw₁0, dif_pos hw₂0, dif_neg h1x, dif_pos h2x] at hEq
        split_ifs at hEq with h1S
        · have hval : (cM ⟨⟨w₁, hw₁0⟩, h1S⟩).1 = p + (s - 1) := congrArg Fin.val hEq
          have hlt := (cM ⟨⟨w₁, hw₁0⟩, h1S⟩).2; omega
        · have hval : p + (eU₀ _).1 = p + (s - 1) := congrArg Fin.val hEq
          generalize eU₀ _ = t at hval
          have hlt := t.2; omega
      · simp only [cNew, dif_pos hw₁0, dif_pos hw₂0, dif_neg h1x, dif_neg h2x] at hEq
        split_ifs at hEq with h1S h2S h2S
        · have hval : (cM ⟨⟨w₁, hw₁0⟩, h1S⟩).1 = (cM ⟨⟨w₂, hw₂0⟩, h2S⟩).1 := Fin.mk.inj hEq
          have hne' : (⟨⟨w₁, hw₁0⟩, h1S⟩ : Sfull) ≠ ⟨⟨w₂, hw₂0⟩, h2S⟩ := fun h =>
            hne12 (congrArg (fun z : Sfull => z.1.1) h)
          exact (hcM _ _ (Fin.ext hval) hne').2 hGadj
        · have hval : (cM ⟨⟨w₁, hw₁0⟩, h1S⟩).1 = p + (eU₀ _).1 := congrArg Fin.val hEq
          have hlt := (cM ⟨⟨w₁, hw₁0⟩, h1S⟩).2; omega
        · have hval : p + (eU₀ _).1 = (cM ⟨⟨w₂, hw₂0⟩, h2S⟩).1 := congrArg Fin.val hEq
          have hlt := (cM ⟨⟨w₂, hw₂0⟩, h2S⟩).2; omega
        · have hval : p + (eU₀ ⟨⟨w₁, hw₁0⟩, Finset.mem_erase.mpr ⟨fun h => h1x (congrArg Subtype.val h),
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1S⟩⟩⟩).1 =
            p + (eU₀ ⟨⟨w₂, hw₂0⟩, Finset.mem_erase.mpr ⟨fun h => h2x (congrArg Subtype.val h),
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2S⟩⟩⟩).1 := congrArg Fin.val hEq
          have h2 : eU₀ ⟨⟨w₁, hw₁0⟩, Finset.mem_erase.mpr ⟨fun h => h1x (congrArg Subtype.val h),
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1S⟩⟩⟩ =
            eU₀ ⟨⟨w₂, hw₂0⟩, Finset.mem_erase.mpr ⟨fun h => h2x (congrArg Subtype.val h),
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2S⟩⟩⟩ := Fin.ext (by omega)
          exact hne12 (congrArg (fun z : U₀ => z.1.1) (eU₀.injective h2))
    · by_cases h1x : w₁ = x.1
      · simp only [cNew, dif_pos hw₁0, dif_pos h1x, dif_neg hw₂0] at hEq
        by_cases h2v : w₂ = v
        · exact hnadj (by rw [← h1x, ← h2v]; exact hGadj)
        · rw [dif_neg h2v] at hEq
          split_ifs at hEq with h2i₀
          · have hval : p + (s - 1) = p + (s - 1) + 1 := congrArg Fin.val hEq; omega
          · have hval : p + (s - 1) = p + (s - 1) + 2 + (eI₃' _).1 := congrArg Fin.val hEq; omega
      · have hlt1 : (cNew w₁).1 < p + (s - 1) := by
          simp only [cNew, dif_pos hw₁0, dif_neg h1x]
          split_ifs with h1S
          · have := (cM ⟨⟨w₁, hw₁0⟩, h1S⟩).2; change (cM ⟨⟨w₁, hw₁0⟩, h1S⟩).1 < p + (s - 1); omega
          · change p + (eU₀ _).1 < p + (s - 1)
            generalize eU₀ _ = t; have := t.2; omega
        have hge2 : p + (s - 1) ≤ (cNew w₂).1 := by
          simp only [cNew, dif_neg hw₂0]
          split_ifs
          · change p + (s - 1) ≤ p + (s - 1); omega
          · change p + (s - 1) ≤ p + (s - 1) + 1; omega
          · change p + (s - 1) ≤ p + (s - 1) + 2 + (eI₃' _).1; omega
        have hval : (cNew w₁).1 = (cNew w₂).1 := congrArg Fin.val hEq
        omega
    · by_cases h2x : w₂ = x.1
      · simp only [cNew, dif_neg hw₁0, dif_pos hw₂0, dif_pos h2x] at hEq
        by_cases h1v : w₁ = v
        · exact hnadj (by rw [← h2x, ← h1v]; exact hGadj.symm)
        · rw [dif_neg h1v] at hEq
          split_ifs at hEq with h1i₀
          · have hval : p + (s - 1) + 1 = p + (s - 1) := congrArg Fin.val hEq; omega
          · have hval : p + (s - 1) + 2 + (eI₃' _).1 = p + (s - 1) := congrArg Fin.val hEq; omega
      · have hlt2 : (cNew w₂).1 < p + (s - 1) := by
          simp only [cNew, dif_pos hw₂0, dif_neg h2x]
          split_ifs with h2S
          · have := (cM ⟨⟨w₂, hw₂0⟩, h2S⟩).2; change (cM ⟨⟨w₂, hw₂0⟩, h2S⟩).1 < p + (s - 1); omega
          · change p + (eU₀ _).1 < p + (s - 1)
            generalize eU₀ _ = t; have := t.2; omega
        have hge1 : p + (s - 1) ≤ (cNew w₁).1 := by
          simp only [cNew, dif_neg hw₁0]
          split_ifs
          · change p + (s - 1) ≤ p + (s - 1); omega
          · change p + (s - 1) ≤ p + (s - 1) + 1; omega
          · change p + (s - 1) ≤ p + (s - 1) + 2 + (eI₃' _).1; omega
        have hval : (cNew w₁).1 = (cNew w₂).1 := congrArg Fin.val hEq
        omega
    · simp only [cNew, dif_neg hw₁0, dif_neg hw₂0] at hEq
      split_ifs at hEq with h1v h2v h2i₀ h1i₀ h2v h2i₀ h2v h2i₀
      · exact hne12 (h1v.trans h2v.symm)
      · have hval : p + (s - 1) = p + (s - 1) + 1 := congrArg Fin.val hEq; omega
      · have hval : p + (s - 1) = p + (s - 1) + 2 + (eI₃' _).1 := congrArg Fin.val hEq; omega
      · have hval : p + (s - 1) + 1 = p + (s - 1) := congrArg Fin.val hEq; omega
      · exact hc w₁ w₂ hGadj (h1i₀.trans h2i₀.symm)
      · have hval : p + (s - 1) + 1 = p + (s - 1) + 2 + (eI₃' _).1 := congrArg Fin.val hEq; omega
      · have hval : p + (s - 1) + 2 + (eI₃' _).1 = p + (s - 1) := congrArg Fin.val hEq; omega
      · have hval : p + (s - 1) + 2 + (eI₃' _).1 = p + (s - 1) + 1 := congrArg Fin.val hEq; omega
      · have hval : p + (s - 1) + 2 + (eI₃' ⟨c w₁, Finset.mem_erase.mpr ⟨h1i₀,
            (hV₁_mem w₁).mp ((Finset.mem_union.mp (hV_union.symm ▸ Finset.mem_univ w₁)).resolve_left hw₁0)⟩⟩).1 =
          p + (s - 1) + 2 + (eI₃' ⟨c w₂, Finset.mem_erase.mpr ⟨h2i₀,
            (hV₁_mem w₂).mp ((Finset.mem_union.mp (hV_union.symm ▸ Finset.mem_univ w₂)).resolve_left hw₂0)⟩⟩).1 :=
          congrArg Fin.val hEq
        have h2 : eI₃' ⟨c w₁, Finset.mem_erase.mpr ⟨h1i₀,
            (hV₁_mem w₁).mp ((Finset.mem_union.mp (hV_union.symm ▸ Finset.mem_univ w₁)).resolve_left hw₁0)⟩⟩ =
          eI₃' ⟨c w₂, Finset.mem_erase.mpr ⟨h2i₀,
            (hV₁_mem w₂).mp ((Finset.mem_union.mp (hV_union.symm ▸ Finset.mem_univ w₂)).resolve_left hw₂0)⟩⟩ :=
          Fin.ext (by omega)
        exact hc w₁ w₂ hGadj (congrArg Subtype.val (eI₃'.injective h2))
  have hsing_le : (Finset.univ.filter (fun j : Fin k => (Finset.univ.filter (fun w => cNew w = j)).card = 1)).card ≤ s - 1 := by
    have hsub : Finset.univ.filter (fun j : Fin k => (Finset.univ.filter (fun w => cNew w = j)).card = 1) ⊆
        Finset.univ.filter (fun j : Fin k => p ≤ j.1 ∧ j.1 < p + (s - 1)) := by
      intro j hj
      have hj1 : (Finset.univ.filter (fun w => cNew w = j)).card = 1 := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
      by_contra hnot_range
      by_cases hltp : j.1 < p
      · let j' : Fin (Sfull.card / 2) := ⟨j.1, by omega⟩
        have h2 := hcardM j'
        have hinj : (Finset.univ.filter (fun u : Sfull => cM u = j')).card ≤
            (Finset.univ.filter (fun w => cNew w = j)).card := by
          refine Finset.card_le_card_of_injOn (fun u : Sfull => u.1.1) ?_ ?_
          · intro u hu
            have huEq : cM u = j' := (Finset.mem_filter.mp hu).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hux : u.1.1 ≠ x.1 := fun h => by
              have huEqx : u.1 = x := Subtype.ext h
              exact hxnot (huEqx ▸ u.2)
            simp only [cNew, dif_pos u.1.2, dif_neg hux, dif_pos u.2]
            apply Fin.ext
            change (cM u).1 = j.1
            rw [huEq]
          · intro u₁ _ u₂ _ h
            exact Subtype.ext (Subtype.ext h)
        have h2' : (Finset.univ.filter (fun u : Sfull => cM u = j')).card = 2 := by
          convert h2; simp
        omega
      · by_cases hpair : j = col_pair
        · subst hpair
          have hx_c : cNew x.1 = col_pair := by simp [cNew, dif_pos x.2]
          have hv_c : cNew v = col_pair := by
            have hv0 : v ∉ V₀ := Finset.disjoint_right.mp hV_disj hv
            simp [cNew, dif_neg hv0]
          have h2 : ({x.1, v} : Finset V) ⊆ Finset.univ.filter (fun w => cNew w = col_pair) := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_c⟩
            · rw [Finset.mem_singleton.mp hw']
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_c⟩
          have hle := Finset.card_le_card h2
          rw [Finset.card_pair hne] at hle
          omega
        · by_cases hi0 : j = col_i₀
          · subst hi0
            let clsi₀ : Finset V := Finset.univ.filter (fun w => c w = i₀)
            have h3 : 3 ≤ clsi₀.card := hI₃_ge3 i₀ hi₀
            have hv_in : v ∈ clsi₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩
            have hsub2 : clsi₀.erase v ⊆ Finset.univ.filter (fun w => cNew w = col_i₀) := by
              intro w hw
              have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
              have hwc : c w = i₀ := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw)).2
              have hw1 : w ∈ V₁ := (hV₁_mem w).mpr (hwc ▸ hi₀)
              have hw0 : w ∉ V₀ := Finset.disjoint_right.mp hV_disj hw1
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
              simp only [cNew, dif_neg hw0, dif_neg hwv, dif_pos hwc]
            have hle := Finset.card_le_card hsub2
            rw [Finset.card_erase_of_mem hv_in] at hle
            omega
          · have hge2 : p + (s - 1) + 2 ≤ j.1 := by
              have hne1 : j.1 ≠ p + (s - 1) := fun h => hpair (Fin.ext h)
              have hne2 : j.1 ≠ p + (s - 1) + 1 := fun h => hi0 (Fin.ext h)
              omega
            let idx : Fin (q - 1) := ⟨j.1 - (p + (s - 1) + 2), by have := j.2; omega⟩
            let i' : I₃' := eI₃'.symm idx
            have hi'3 : i'.1 ∈ I₃ := Finset.mem_of_mem_erase i'.2
            have hi'ne : i'.1 ≠ i₀ := (Finset.mem_erase.mp i'.2).1
            have h3 : 3 ≤ (Finset.univ.filter (fun w => c w = i'.1)).card := hI₃_ge3 i'.1 hi'3
            have hsub3 : Finset.univ.filter (fun w => c w = i'.1) ⊆
                Finset.univ.filter (fun w => cNew w = j) := by
              intro w hw
              have hwc : c w = i'.1 := (Finset.mem_filter.mp hw).2
              have hw1 : w ∈ V₁ := (hV₁_mem w).mpr (hwc ▸ hi'3)
              have hw0 : w ∉ V₀ := Finset.disjoint_right.mp hV_disj hw1
              have hwv : w ≠ v := fun h => hi'ne (hwc.symm.trans (h ▸ rfl))
              have hwi0 : c w ≠ i₀ := hwc ▸ hi'ne
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
              simp only [cNew, dif_neg hw0, dif_neg hwv, dif_neg hwi0]
              apply Fin.ext
              have hEq' : (⟨c w, Finset.mem_erase.mpr ⟨hwi0, (hV₁_mem w).mp hw1⟩⟩ : I₃') = i' :=
                Subtype.ext hwc
              change p + (s - 1) + 2 + (eI₃' ⟨c w, Finset.mem_erase.mpr ⟨hwi0, (hV₁_mem w).mp hw1⟩⟩).1 = j.1
              rw [hEq', eI₃'.apply_symm_apply]
              dsimp [idx]
              omega
            have hle := Finset.card_le_card hsub3
            omega
    have hcard_range : (Finset.univ.filter (fun j : Fin k => p ≤ j.1 ∧ j.1 < p + (s - 1))).card = s - 1 := by
      calc
        (Finset.univ.filter (fun j : Fin k => p ≤ j.1 ∧ j.1 < p + (s - 1))).card
            = (Finset.univ : Finset (Fin (s - 1))).card := by
          symm
          refine Finset.card_bij (fun (t : Fin (s - 1)) _ => (⟨p + t.1, by omega⟩ : Fin k)) ?_ ?_ ?_
          · intro t _
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
            · change p ≤ p + t.1; omega
            · change p + t.1 < p + (s - 1); have := t.2; omega
          · intro t₁ _ t₂ _ h
            have hval : p + t₁.1 = p + t₂.1 := Fin.mk.inj h
            exact Fin.ext (by omega)
          · intro j hj
            have h1 := (Finset.mem_filter.mp hj).2
            refine ⟨⟨j.1 - p, by omega⟩, Finset.mem_univ _, ?_⟩
            exact Fin.ext (by change p + (j.1 - p) = j.1; omega)
        _ = s - 1 := by simp
    calc
      (Finset.univ.filter (fun j : Fin k => (Finset.univ.filter (fun w => cNew w = j)).card = 1)).card
          ≤ (Finset.univ.filter (fun j : Fin k => p ≤ j.1 ∧ j.1 < p + (s - 1))).card :=
        Finset.card_le_card hsub
      _ = s - 1 := hcard_range
  have hmin := hc_min cNew hcNew_proper
  omega

private lemma odd_comp_color_lb {G : SimpleGraph V} {k s p q : ℕ}
    (hnot : ¬ ∃ c : V → Fin (k - 1), ∀ u v, G.Adj u v → c u ≠ c v)
    (hpart : s + p + q = k)
    {V₀ V₁ : Finset V} (hV_union : V₀ ∪ V₁ = Finset.univ) (hV₀_card : V₀.card = s + 2 * p)
    (hcol_V₁ : ∃ c₁ : V₁ → Fin q, ∀ u v : V₁, G.Adj u.1 v.1 → c₁ u ≠ c₁ v)
    {K₀ R : Finset V₀} (hK₀_odd : Odd K₀.card)
    (hdisjR : Disjoint R K₀) (hmatchR : HasMatchingOn (Gᶜ.induce (V₀ : Set V)) R)
    (hRcard : R.card + (K₀.card - 1) = 2 * p)
    (c' : V → Fin (k - 1))
    (hc' : ∀ u ∈ K₀.map ⟨Subtype.val, Subtype.val_injective⟩,
      ∀ v ∈ K₀.map ⟨Subtype.val, Subtype.val_injective⟩, G.Adj u v → c' u ≠ c' v) :
    (K₀.card + 1) / 2 ≤ ((K₀.map ⟨Subtype.val, Subtype.val_injective⟩).image c').card := by
  let liftV : Finset V₀ → Finset V := fun S => S.map ⟨Subtype.val, Subtype.val_injective⟩
  by_contra hlt
  push Not at hlt
  let U₀ : Finset V := V₀ \ liftV K₀
  let R_V : Finset V := liftV R
  have hRV_sub : R_V ⊆ U₀ := by
    intro w hw
    rcases Finset.mem_map.mp hw with ⟨u, huR, rfl⟩
    refine Finset.mem_sdiff.mpr ⟨u.2, ?_⟩
    intro huK₀
    rcases Finset.mem_map.mp huK₀ with ⟨u', hu'K₀, hval⟩
    exact Finset.disjoint_left.mp hdisjR huR (Subtype.ext hval.symm ▸ hu'K₀)
  have hmatchR_U₀ : HasMatchingOn (Gᶜ.induce (U₀ : Set V))
      (R_V.attach.map ⟨fun z => ⟨z.1, hRV_sub z.2⟩,
        fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩) := by
    rcases hmatchR with ⟨MR, hMR, hMRv⟩
    let MR' : (Gᶜ.induce (U₀ : Set V)).Subgraph :=
      { verts := ((R_V.attach.map ⟨fun z => ⟨z.1, hRV_sub z.2⟩,
          fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩ : Finset U₀) : Set U₀)
        Adj := fun u v => ∃ (hu : u.1 ∈ V₀) (hv : v.1 ∈ V₀), MR.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩
        adj_sub := by
          rintro u v ⟨hu, hv, hadj⟩
          exact MR.adj_sub hadj
        edge_vert := by
          rintro u v ⟨hu, _, hadj⟩
          have huR : (⟨u.1, hu⟩ : V₀) ∈ R := by
            have : (⟨u.1, hu⟩ : V₀) ∈ MR.verts := MR.edge_vert hadj
            rwa [hMRv] at this
          simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_attach, true_and, R_V, liftV]
          exact ⟨⟨u.1, Finset.mem_map.mpr ⟨⟨u.1, hu⟩, huR, rfl⟩⟩, Subtype.ext rfl⟩
        symm := ⟨by rintro u v ⟨hu, hv, hadj⟩; exact ⟨hv, hu, hadj.symm⟩⟩ }
    refine ⟨MR', ?_, rfl⟩
    intro u hu
    have huRV : u.1 ∈ R_V := by
      simp only [MR', Finset.mem_coe, Finset.mem_map, Finset.mem_attach, true_and] at hu
      rcases hu with ⟨⟨w, hw⟩, hEq⟩
      have : w = u.1 := congrArg Subtype.val hEq
      rwa [← this]
    rcases Finset.mem_map.mp huRV with ⟨u₀, hu₀R, hu₀eq⟩
    have hu₀M : u₀ ∈ MR.verts := by rw [hMRv]; exact hu₀R
    obtain ⟨w₀, hw₀, huniq⟩ := hMR hu₀M
    have hw₀R : w₀ ∈ R := by
      have : w₀ ∈ MR.verts := MR.edge_vert hw₀.symm
      rwa [hMRv] at this
    have hw₀U₀ : w₀.1 ∈ U₀ := hRV_sub (Finset.mem_map.mpr ⟨w₀, hw₀R, rfl⟩)
    have hu_in_V₀ : u.1 ∈ V₀ := hu₀eq ▸ u₀.2
    refine ⟨⟨w₀.1, hw₀U₀⟩, ⟨hu_in_V₀, w₀.2, ?_⟩, ?_⟩
    · have hEq : (⟨u.1, hu_in_V₀⟩ : V₀) = u₀ := Subtype.ext hu₀eq.symm
      rwa [hEq]
    · rintro y ⟨hu', hy', hadj'⟩
      have hEq : (⟨u.1, hu'⟩ : V₀) = u₀ := Subtype.ext hu₀eq.symm
      rw [hEq] at hadj'
      have hyeq : (⟨y.1, hy'⟩ : V₀) = w₀ := huniq ⟨y.1, hy'⟩ hadj'
      exact Subtype.ext (congrArg (fun z : V₀ => z.1) hyeq)
  obtain ⟨cU₀, hcU₀⟩ := matching_coloring_of_compl hRV_sub hmatchR_U₀
  rcases hcol_V₁ with ⟨cV₁, hcV₁⟩
  let img := (liftV K₀).image c'
  let eImg : img ≃ Fin img.card := img.equivFin
  have hcol_K₀ : ∃ cK : liftV K₀ → Fin img.card, ∀ u v : liftV K₀, G.Adj u.1 v.1 → cK u ≠ cK v := by
    refine ⟨fun u => eImg ⟨c' u.1, Finset.mem_image_of_mem c' u.2⟩, ?_⟩
    intro u v huv hEq
    exact hc' u.1 u.2 v.1 v.2 huv (congrArg Subtype.val (eImg.injective hEq))
  have hU₀V₁_U : (U₀ ∪ V₁) ∪ liftV K₀ = Finset.univ := by
    ext w
    simp only [Finset.mem_union, U₀, Finset.mem_sdiff, Finset.mem_univ, iff_true]
    by_cases hwK : w ∈ liftV K₀
    · exact Or.inr hwK
    · rcases Finset.mem_union.mp (hV_union.symm ▸ Finset.mem_univ w) with hw0 | hw1
      · exact Or.inl (Or.inl ⟨hw0, hwK⟩)
      · exact Or.inl (Or.inr hw1)
  have hcol_U₀V₁ : ∃ cUV : (U₀ ∪ V₁ : Finset V) → Fin ((U₀.card - R_V.card / 2) + q),
      ∀ u v : (U₀ ∪ V₁ : Finset V), G.Adj u.1 v.1 → cUV u ≠ cUV v := by
    refine ⟨fun u =>
      if hu : u.1 ∈ U₀ then Fin.castAdd q (cU₀ ⟨u.1, hu⟩)
      else Fin.natAdd (U₀.card - R_V.card / 2) (cV₁ ⟨u.1, (Finset.mem_union.mp u.2).resolve_left hu⟩), ?_⟩
    intro u v huv
    by_cases hu : u.1 ∈ U₀ <;> by_cases hv : v.1 ∈ U₀
    · simp only [dif_pos hu, dif_pos hv]
      intro hEq
      exact hcU₀ ⟨u.1, hu⟩ ⟨v.1, hv⟩ huv (Fin.ext (by simpa [Fin.ext_iff] using hEq))
    · simp only [dif_pos hu, dif_neg hv]
      intro hEq
      have := congrArg Fin.val hEq
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    · simp only [dif_neg hu, dif_pos hv]
      intro hEq
      have := congrArg Fin.val hEq
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    · simp only [dif_neg hu, dif_neg hv]
      intro hEq
      have h1 := congrArg Fin.val hEq
      simp only [Fin.val_natAdd] at h1
      exact hcV₁ ⟨u.1, (Finset.mem_union.mp u.2).resolve_left hu⟩
        ⟨v.1, (Finset.mem_union.mp v.2).resolve_left hv⟩ huv (Fin.ext (by omega))
  obtain ⟨cAll, hcAll⟩ := combine_two_colorings hU₀V₁_U hcol_U₀V₁ hcol_K₀
  have hU₀_card : U₀.card = V₀.card - K₀.card := by
    have hsub : liftV K₀ ⊆ V₀ := by
      intro w hw; rcases Finset.mem_map.mp hw with ⟨u, -, rfl⟩; exact u.2
    dsimp [U₀]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_map]
  have hRV_card : R_V.card = R.card := Finset.card_map _
  have hR_even : Even R.card := hasMatchingOn_even hmatchR
  have htotal_le : (U₀.card - R_V.card / 2) + q + img.card ≤ k - 1 := by
    rcases hK₀_odd with ⟨r, hr⟩
    rcases hR_even with ⟨t, ht⟩
    have hK₀le : K₀.card ≤ V₀.card := by
      have := Finset.card_le_univ K₀
      simpa [Fintype.card_coe] using this
    dsimp [img, liftV] at hlt ⊢
    omega
  apply hnot
  refine ⟨fun w => ⟨(cAll w).1, lt_of_lt_of_le (cAll w).2 htotal_le⟩, ?_⟩
  intro u v huv hEq
  exact hcAll u v huv (Fin.ext (Fin.mk.inj hEq))

theorem gallai_join (G : SimpleGraph V) (k : ℕ)
    (hk : 2 ≤ k)
    (hcard : Fintype.card V ≤ 2 * k - 2)
    (hnot : ¬ ∃ c : V → Fin (k - 1), ∀ u v, G.Adj u v → c u ≠ c v)
    (hcrit : ∀ S : Finset V, S ≠ Finset.univ →
      ∃ c : V → Fin (k - 1), ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v) :
    ∃ A B : Finset V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = Finset.univ ∧
      ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := by
  let numSing : (V → Fin k) → ℕ := fun c =>
    (Finset.univ.filter (fun i : Fin k => (Finset.univ.filter (fun v => c v = i)).card = 1)).card
  let goodCols : Finset (V → Fin k) :=
    Finset.univ.filter (fun c => ∀ u v, G.Adj u v → c u ≠ c v)
  have hgood_ne : goodCols.Nonempty := by
    obtain ⟨c, hc⟩ := exists_k_coloring hk hnot hcrit
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩⟩
  obtain ⟨c, hc_mem, hc_min⟩ := Finset.exists_min_image goodCols numSing hgood_ne
  have hc : ∀ u v, G.Adj u v → c u ≠ c v := (Finset.mem_filter.mp hc_mem).2
  have hnonempty := color_classes_nonempty hnot c hc
  let cls : Fin k → Finset V := fun i => Finset.univ.filter (fun v => c v = i)
  let I₁ : Finset (Fin k) := Finset.univ.filter (fun i => (cls i).card = 1)
  let I₂ : Finset (Fin k) := Finset.univ.filter (fun i => (cls i).card = 2)
  let I₃ : Finset (Fin k) := Finset.univ.filter (fun i => 3 ≤ (cls i).card)
  let s := I₁.card
  let p := I₂.card
  let q := I₃.card
  have hI_part : s + p + q = k := by
    have hdisj12 : Disjoint I₁ I₂ := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [I₁, I₂, Finset.mem_filter] at h1 h2; omega
    have hdisj12_3 : Disjoint (I₁ ∪ I₂) I₃ := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [I₁, I₂, I₃, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    have hunion : (I₁ ∪ I₂) ∪ I₃ = Finset.univ := by
      ext i
      simp only [I₁, I₂, I₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hpos : 1 ≤ (cls i).card := Finset.one_le_card.mpr (hnonempty i)
      omega
    have := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj12_3, Finset.card_union_of_disjoint hdisj12,
      Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hsum_V : ∑ i : Fin k, (cls i).card = Fintype.card V := by
    rw [← Finset.card_univ]
    exact (Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)).symm
  have hs_ge2 : 2 ≤ s := by
    have hge : 2 * k - s ≤ Fintype.card V := by
      have hge1 : ∑ i : Fin k, (if i ∈ I₁ then 1 else 2) ≤ ∑ i : Fin k, (cls i).card := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : i ∈ I₁
        · rw [if_pos hi]; exact le_of_eq (Finset.mem_filter.mp hi).2.symm
        · rw [if_neg hi]
          have hpos : 1 ≤ (cls i).card := Finset.one_le_card.mpr (hnonempty i)
          have hne1 : (cls i).card ≠ 1 := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          omega
      have hsum_if : ∑ i : Fin k, (if i ∈ I₁ then 1 else 2) = 2 * k - s := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k => i ∈ I₁)]
        have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin k => i ∈ I₁), (if i ∈ I₁ then 1 else 2) = s := by
          have hfilt : Finset.univ.filter (fun i : Fin k => i ∈ I₁) = I₁ := by ext i; simp
          rw [hfilt]
          calc
            ∑ i ∈ I₁, (if i ∈ I₁ then 1 else 2) = ∑ _i ∈ I₁, 1 := Finset.sum_congr rfl (fun i hi => if_pos hi)
            _ = s := by simp [s]
        have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin k => i ∉ I₁), (if i ∈ I₁ then 1 else 2) = 2 * (k - s) := by
          have hfilt : (Finset.univ.filter (fun i : Fin k => i ∉ I₁)).card = k - s := by
            have : Finset.univ.filter (fun i : Fin k => i ∉ I₁) = Finset.univ \ I₁ := by ext i; simp
            rw [this, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
          calc
            ∑ i ∈ Finset.univ.filter (fun i : Fin k => i ∉ I₁), (if i ∈ I₁ then 1 else 2)
                = ∑ _i ∈ Finset.univ.filter (fun i : Fin k => i ∉ I₁), 2 :=
                  Finset.sum_congr rfl (fun i hi => if_neg (Finset.mem_filter.mp hi).2)
            _ = (k - s) * 2 := by rw [Finset.sum_const, smul_eq_mul, hfilt]
            _ = 2 * (k - s) := Nat.mul_comm _ _
        rw [h1, h2]
        have hsle : s ≤ k := by omega
        omega
      omega
    omega
  let V₀ : Finset V := Finset.univ.filter (fun v => c v ∈ I₁ ∪ I₂)
  let V₁ : Finset V := Finset.univ.filter (fun v => c v ∈ I₃)
  have hV_union : V₀ ∪ V₁ = Finset.univ := by
    ext v
    simp only [V₀, V₁, I₁, I₂, I₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hpos : 1 ≤ (cls (c v)).card := Finset.one_le_card.mpr (hnonempty (c v))
    omega
  have hV_disj : Disjoint V₀ V₁ := by
    rw [Finset.disjoint_left]
    intro v h0 h1
    simp only [V₀, V₁, I₁, I₂, I₃, Finset.mem_union, Finset.mem_filter] at h0 h1
    omega
  have hV₀_card : V₀.card = s + 2 * p := by
    have hfib : V₀.card = ∑ i ∈ I₁ ∪ I₂, (V₀.filter (fun v => c v = i)).card :=
      Finset.card_eq_sum_card_fiberwise (fun v hv => (Finset.mem_filter.mp hv).2)
    have hfilt : ∀ i ∈ I₁ ∪ I₂, V₀.filter (fun v => c v = i) = cls i := by
      intro i hi
      ext v
      simp only [V₀, cls, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨h ▸ hi, h⟩
    have hdisj12 : Disjoint I₁ I₂ := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [I₁, I₂, Finset.mem_filter] at h1 h2; omega
    rw [hfib, Finset.sum_congr rfl (fun i hi => by rw [hfilt i hi]),
      Finset.sum_union hdisj12]
    have h1 : ∑ i ∈ I₁, (cls i).card = s := by
      calc
        ∑ i ∈ I₁, (cls i).card = ∑ _i ∈ I₁, 1 := Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2)
        _ = s := by simp [s]
    have h2 : ∑ i ∈ I₂, (cls i).card = 2 * p := by
      calc
        ∑ i ∈ I₂, (cls i).card = ∑ _i ∈ I₂, 2 := Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2)
        _ = p * 2 := by simp [p]
        _ = 2 * p := Nat.mul_comm _ _
    rw [h1, h2]
  have hcol_V₁ : ∃ c₁ : V₁ → Fin q, ∀ u v : V₁, G.Adj u.1 v.1 → c₁ u ≠ c₁ v := by
    let e₃ : I₃ ≃ Fin q := I₃.equivFin
    refine ⟨fun u => e₃ ⟨c u.1, (Finset.mem_filter.mp u.2).2⟩, ?_⟩
    intro u v huv hEq
    exact hc u.1 v.1 huv (congrArg Subtype.val (e₃.injective hEq))
  let H₀ : SimpleGraph V₀ := Gᶜ.induce (V₀ : Set V)
  let pairSet : Fin k → Finset V₀ := fun i => Finset.univ.filter (fun u : V₀ => c u.1 = i)
  have hmatch_I₂ : HasMatchingOn H₀ (I₂.biUnion pairSet) := by
    apply hasMatchingOn_biUnion I₂ pairSet
    · intro i hi j hj hne
      rw [Function.onFun, Finset.disjoint_left]
      intro u hu1 hu2
      exact hne ((Finset.mem_filter.mp hu1).2.symm.trans (Finset.mem_filter.mp hu2).2)
    · intro i hi
      have hcard2 : (pairSet i).card = 2 := by
        have hEq : (pairSet i).map ⟨Subtype.val, Subtype.val_injective⟩ = cls i := by
          ext v
          simp only [pairSet, cls, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨u, hu, rfl⟩; exact hu
          · intro hv
            have hv0 : v ∈ V₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ v, Finset.mem_union_right _ (hv ▸ hi)⟩
            exact ⟨⟨v, hv0⟩, hv, rfl⟩
        rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hEq]
        exact (Finset.mem_filter.mp hi).2
      obtain ⟨u, v, huv_ne, hpair⟩ := Finset.card_eq_two.mp hcard2
      rw [hpair]
      apply hasMatchingOn_pair
      refine ⟨fun hEq => huv_ne (Subtype.ext hEq), fun hadj => ?_⟩
      have hu_in : u ∈ pairSet i := hpair.symm ▸ Finset.mem_insert_self u {v}
      have hv_in : v ∈ pairSet i := hpair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
      have hu_eq : c u.1 = i := (Finset.mem_filter.mp hu_in).2
      have hv_eq : c v.1 = i := (Finset.mem_filter.mp hv_in).2
      exact hc u.1 v.1 hadj (hu_eq.trans hv_eq.symm)
  have hM₀_card : (I₂.biUnion pairSet).card = 2 * p := by
    rw [Finset.card_biUnion]
    · have h2 : ∀ i ∈ I₂, (pairSet i).card = 2 := by
        intro i hi
        have hEq : (pairSet i).map ⟨Subtype.val, Subtype.val_injective⟩ = cls i := by
          ext v
          simp only [pairSet, cls, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨u, hu, rfl⟩; exact hu
          · intro hv
            have hv0 : v ∈ V₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ v, Finset.mem_union_right _ (hv ▸ hi)⟩
            exact ⟨⟨v, hv0⟩, hv, rfl⟩
        rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hEq]
        exact (Finset.mem_filter.mp hi).2
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    · intro i _ j _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro u hu1 hu2
      exact hne ((Finset.mem_filter.mp hu1).2.symm.trans (Finset.mem_filter.mp hu2).2)
  have hmax_H₀ : maxMatched H₀ = 2 * p := by
    apply le_antisymm
    · obtain ⟨Smax, hSmax_card, hSmax_M⟩ := exists_maxMatched H₀
      by_contra hgt
      push Not at hgt
      let S_V : Finset V := Smax.map ⟨Subtype.val, Subtype.val_injective⟩
      have hSV_sub : S_V ⊆ V₀ := by
        intro w hw; rcases Finset.mem_map.mp hw with ⟨u, -, rfl⟩; exact u.2
      have hSmax_eq : S_V.attach.map ⟨fun x => ⟨x.1, hSV_sub x.2⟩,
          fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩ = Smax := by
        ext u
        simp only [Finset.mem_map, Finset.mem_attach, true_and, S_V]
        constructor
        · rintro ⟨⟨w, hw⟩, hEq⟩
          rcases Finset.mem_map.mp hw with ⟨u', hu', rfl⟩
          have : u' = u := Subtype.ext (congrArg Subtype.val hEq)
          rwa [← this]
        · intro hu
          exact ⟨⟨u.1, Finset.mem_map.mpr ⟨u, hu, rfl⟩⟩, Subtype.ext rfl⟩
      have hcol_V₀ := matching_coloring_of_compl hSV_sub (hSmax_eq.symm ▸ hSmax_M)
      obtain ⟨ccomb, hccomb⟩ := combine_two_colorings hV_union hcol_V₀ hcol_V₁
      have hSV_card : S_V.card = maxMatched H₀ := by rw [Finset.card_map, hSmax_card]
      have hev := maxMatched_even H₀
      rcases hev with ⟨m, hm⟩
      have hlt_k : V₀.card - S_V.card / 2 + q ≤ k - 1 := by omega
      apply hnot
      refine ⟨fun v => ⟨(ccomb v).1, lt_of_lt_of_le (ccomb v).2 hlt_k⟩, ?_⟩
      intro u v huv hEq
      exact hccomb u v huv (Fin.ext (Fin.mk.inj hEq))
    · rw [← hM₀_card]
      exact card_le_maxMatched hmatch_I₂
  have hdef_H₀ : deficit H₀ = s := by
    dsimp [deficit]
    rw [Fintype.card_coe, hV₀_card, hmax_H₀]
    omega
  obtain ⟨Astar, hAstar_eq, hAstar_fc, hAstar_hall⟩ :=
    exists_min_fc_barrier H₀ (by omega)
  let oddComps := oddDelComps H₀ Astar
  let evenComps := (delComps H₀ Astar).filter (fun K => Even K.card)
  let C₀ : Finset V₀ := evenComps.biUnion id
  let liftV : Finset V₀ → Finset V := fun S => S.map ⟨Subtype.val, Subtype.val_injective⟩
  let D_V : Finset V := oddComps.biUnion liftV
  let A_V : Finset V := liftV Astar
  let C_V : Finset V := liftV C₀
  let W_V : Finset V := C_V ∪ V₁
  have hno_H_D_V₁ : ∀ u ∈ D_V, ∀ v ∈ V₁, G.Adj u v := by
    intro u hu v hv
    rcases Finset.mem_biUnion.mp hu with ⟨K₀, hK₀, huK₀⟩
    rcases Finset.mem_map.mp huK₀ with ⟨x, hxK₀, rfl⟩
    obtain ⟨R, _, _, _, hmatchFull, hxnot, hfullCard⟩ :=
      exists_separated_max_matching H₀ hAstar_eq hAstar_fc hAstar_hall hK₀ hxK₀
    exact no_compl_edge_to_large_class c hc
      (fun c' hc' => hc_min c' (Finset.mem_filter.mpr ⟨Finset.mem_univ c', hc'⟩))
      hI_part hs_ge2 hV_union hV_disj hV₀_card rfl
      (fun i hi => (Finset.mem_filter.mp hi).2)
      (fun w => by simp [V₁])
      hmatchFull hxnot (hfullCard.trans hmax_H₀) hv
  have hcol_K_lb : ∀ K₀ ∈ oddComps, ∀ (c' : V → Fin (k - 1)),
      (∀ u ∈ liftV K₀, ∀ v ∈ liftV K₀, G.Adj u v → c' u ≠ c' v) →
      (K₀.card + 1) / 2 ≤ ((liftV K₀).image c').card := by
    intro K₀ hK₀ c' hc'
    obtain ⟨x, hxK₀⟩ := delComps_nonempty (Finset.mem_filter.mp hK₀).1
    obtain ⟨R, hdisjR, hmatchR, hRcard, _, _, _⟩ :=
      exists_separated_max_matching H₀ hAstar_eq hAstar_fc hAstar_hall hK₀ hxK₀
    exact odd_comp_color_lb hnot hI_part hV_union hV₀_card hcol_V₁
      (Finset.mem_filter.mp hK₀).2 hdisjR hmatchR (hRcard.trans hmax_H₀) c' hc'
  let d : ℕ := ∑ K ∈ oddComps, (K.card + 1) / 2
  have hD_card : D_V.card = ∑ K ∈ oddComps, K.card := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl (fun K _ => Finset.card_map _)
    · intro K₁ hK₁ K₂ hK₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro w hw1 hw2
      rcases Finset.mem_map.mp hw1 with ⟨u₁, hu₁, rfl⟩
      rcases Finset.mem_map.mp hw2 with ⟨u₂, hu₂, hEq⟩
      have huEq : u₁ = u₂ := Subtype.ext hEq.symm
      exact Finset.disjoint_left.mp
        (delComps_pairwise_disjoint (Finset.mem_filter.mp hK₁).1 (Finset.mem_filter.mp hK₂).1 hne)
        hu₁ (huEq ▸ hu₂)
  have h2d : 2 * d = D_V.card + oddComps.card := by
    rw [hD_card, Finset.mul_sum]
    have hterm : ∀ K ∈ oddComps, 2 * ((K.card + 1) / 2) = K.card + 1 := by
      intro K hK
      rcases (Finset.mem_filter.mp hK).2 with ⟨r, hr⟩
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hV₀_part_card : D_V.card + A_V.card + C_V.card = V₀.card := by
    have hdisj_odd_even : Disjoint oddComps evenComps := by
      rw [Finset.disjoint_left]
      intro K h1 h2
      exact (Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp h1).2) (Finset.mem_filter.mp h2).2
    have hunion_comps : oddComps ∪ evenComps = delComps H₀ Astar := by
      ext K
      simp only [oddComps, evenComps, oddDelComps, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases he : Even K.card
        · exact Or.inr ⟨h, he⟩
        · exact Or.inl ⟨h, Nat.not_even_iff_odd.mp he⟩
    have hbi_eq : (oddComps.biUnion id) ∪ C₀ = Finset.univ \ Astar := by
      rw [← delComps_biUnion_eq H₀ Astar, ← hunion_comps]
      ext u
      simp only [C₀, Finset.mem_union, Finset.mem_biUnion, id_eq]
      constructor
      · rintro (⟨K, hK, huK⟩ | ⟨K, hK, huK⟩)
        · exact ⟨K, Or.inl hK, huK⟩
        · exact ⟨K, Or.inr hK, huK⟩
      · rintro ⟨K, hK | hK, huK⟩
        · exact Or.inl ⟨K, hK, huK⟩
        · exact Or.inr ⟨K, hK, huK⟩
    have hdisj_bi : Disjoint (oddComps.biUnion id) C₀ := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      rcases Finset.mem_biUnion.mp hu1 with ⟨K₁, hK₁, huK₁⟩
      rcases Finset.mem_biUnion.mp hu2 with ⟨K₂, hK₂, huK₂⟩
      have hne : K₁ ≠ K₂ := fun h => Finset.disjoint_left.mp hdisj_odd_even hK₁ (h ▸ hK₂)
      exact Finset.disjoint_left.mp
        (delComps_pairwise_disjoint (Finset.mem_filter.mp hK₁).1 (Finset.mem_filter.mp hK₂).1 hne)
        huK₁ huK₂
    have hD_eq : (oddComps.biUnion id).card = D_V.card := by
      rw [Finset.card_biUnion]
      · rw [hD_card]; rfl
      · intro K₁ hK₁ K₂ hK₂ hne
        exact delComps_pairwise_disjoint (Finset.mem_filter.mp hK₁).1 (Finset.mem_filter.mp hK₂).1 hne
    have h1 := congrArg Finset.card hbi_eq
    rw [Finset.card_union_of_disjoint hdisj_bi, hD_eq, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Fintype.card_coe] at h1
    have hAcard : A_V.card = Astar.card := Finset.card_map _
    have hCcard : C_V.card = C₀.card := Finset.card_map _
    have hAle : Astar.card ≤ V₀.card := by
      have := Finset.card_le_univ Astar; simpa [Fintype.card_coe] using this
    omega
  obtain ⟨Smax, hSmax_card, Mmax, hMmax, hMmax_v⟩ := exists_maxMatched H₀
  have hMmax_fin : Mmax.verts.toFinset = Smax := by ext w; simp [hMmax_v]
  have hMmax_eq : (oddDelComps H₀ Astar).card = Astar.card + (Finset.univ \ Mmax.verts.toFinset).card := by
    rw [hMmax_fin, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hSmax_card, hmax_H₀,
      hAstar_eq, hdef_H₀, Fintype.card_coe, hV₀_card]
    omega
  obtain ⟨hC₀_sub_M, hMmax_C₀_closed, hC₀_match⟩ := barrier_even_comps_structure hMmax hMmax_eq
  have hC₀_sub_Smax : C₀ ⊆ Smax := hMmax_fin ▸ hC₀_sub_M
  have hC₀_even : Even C₀.card := hasMatchingOn_even hC₀_match
  have hd_eq : d + C_V.card / 2 = p + s := by
    have hAcard : A_V.card = Astar.card := Finset.card_map _
    have hCcard : C_V.card = C₀.card := Finset.card_map _
    have hodd_eq : oddComps.card = Astar.card + s := by
      dsimp [oddComps]; rw [hAstar_eq, hdef_H₀]
    rcases hC₀_even with ⟨t, ht⟩
    omega
  have hcol_DA : ∃ cDA : (D_V ∪ A_V : Finset V) → Fin d,
      ∀ u v : (D_V ∪ A_V : Finset V), G.Adj u.1 v.1 → cDA u ≠ cDA v := by
    let DA₀ : Finset V₀ := Finset.univ \ C₀
    let MDA_verts : Finset V₀ := Smax \ C₀
    have hDA_eq : D_V ∪ A_V = liftV DA₀ := by
      ext w
      simp only [Finset.mem_union, D_V, A_V, liftV, DA₀, Finset.mem_biUnion, Finset.mem_map,
        Finset.mem_sdiff, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
      constructor
      · rintro (⟨K, hKodd, u, huK, rfl⟩ | ⟨u, huA, rfl⟩)
        · refine ⟨u, ?_, rfl⟩
          intro huC₀
          rcases Finset.mem_biUnion.mp huC₀ with ⟨K', hK'ev, huK'⟩
          have hne : K ≠ K' := fun h =>
            (Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hKodd).2) (h ▸ (Finset.mem_filter.mp hK'ev).2)
          exact Finset.disjoint_left.mp
            (delComps_pairwise_disjoint (Finset.mem_filter.mp hKodd).1 (Finset.mem_filter.mp hK'ev).1 hne)
            huK huK'
        · refine ⟨u, ?_, rfl⟩
          intro huC₀
          rcases Finset.mem_biUnion.mp huC₀ with ⟨K', hK'ev, huK'⟩
          exact Finset.disjoint_right.mp (delComps_disjoint_A (Finset.mem_filter.mp hK'ev).1) huA huK'
      · rintro ⟨u, huNotC₀, rfl⟩
        by_cases huA : u ∈ Astar
        · exact Or.inr ⟨u, huA, rfl⟩
        · have hu_bi : u ∈ (delComps H₀ Astar).biUnion id := by
            rw [delComps_biUnion_eq]
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huA⟩
          rcases Finset.mem_biUnion.mp hu_bi with ⟨K, hKdel, huK⟩
          by_cases hKev : Even K.card
          · exact False.elim (huNotC₀ (Finset.mem_biUnion.mpr ⟨K, Finset.mem_filter.mpr ⟨hKdel, hKev⟩, huK⟩))
          · exact Or.inl ⟨K, Finset.mem_filter.mpr ⟨hKdel, Nat.not_even_iff_odd.mp hKev⟩, u, huK, rfl⟩
    have hM_DA_sub : liftV MDA_verts ⊆ D_V ∪ A_V := by
      rw [hDA_eq]
      intro w hw
      rcases Finset.mem_map.mp hw with ⟨u, hu, rfl⟩
      exact Finset.mem_map.mpr ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, (Finset.mem_sdiff.mp hu).2⟩, rfl⟩
    let M_DA : (Gᶜ.induce ((D_V ∪ A_V : Finset V) : Set V)).Subgraph :=
      { verts := ((liftV MDA_verts).attach.map ⟨fun z => ⟨z.1, hM_DA_sub z.2⟩,
          fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩ : Finset (D_V ∪ A_V : Finset V))
        Adj := fun u v => ∃ (hu : u.1 ∈ V₀) (hv : v.1 ∈ V₀),
          ⟨u.1, hu⟩ ∉ C₀ ∧ ⟨v.1, hv⟩ ∉ C₀ ∧ Mmax.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩
        adj_sub := by rintro u v ⟨_, _, _, _, hadj⟩; exact Mmax.adj_sub hadj
        edge_vert := by
          rintro u v ⟨hu, _, huC, _, hadj⟩
          have huS : (⟨u.1, hu⟩ : V₀) ∈ Smax := by
            have : (⟨u.1, hu⟩ : V₀) ∈ Mmax.verts := Mmax.edge_vert hadj
            rwa [hMmax_v] at this
          simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_attach, true_and,
            liftV, MDA_verts]
          exact ⟨⟨u.1, Finset.mem_map.mpr ⟨⟨u.1, hu⟩, Finset.mem_sdiff.mpr ⟨huS, huC⟩, rfl⟩⟩, Subtype.ext rfl⟩
        symm := ⟨by rintro u v ⟨hu, hv, huC, hvC, hadj⟩; exact ⟨hv, hu, hvC, huC, hadj.symm⟩⟩ }
    have hM_DA_match : HasMatchingOn (Gᶜ.induce ((D_V ∪ A_V : Finset V) : Set V))
        ((liftV MDA_verts).attach.map ⟨fun z => ⟨z.1, hM_DA_sub z.2⟩,
          fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩) := by
      refine ⟨M_DA, ?_, rfl⟩
      intro u hu
      have huM : u.1 ∈ liftV MDA_verts := by
        simp only [M_DA, Finset.mem_coe, Finset.mem_map, Finset.mem_attach, true_and] at hu
        rcases hu with ⟨⟨w, hw⟩, hEq⟩
        have : w = u.1 := congrArg Subtype.val hEq
        rwa [← this]
      rcases Finset.mem_map.mp huM with ⟨u₀, hu₀, hu₀eq⟩
      have hu₀S : u₀ ∈ Smax := (Finset.mem_sdiff.mp hu₀).1
      have hu₀C : u₀ ∉ C₀ := (Finset.mem_sdiff.mp hu₀).2
      have hu₀M : u₀ ∈ Mmax.verts := by rw [hMmax_v]; exact hu₀S
      obtain ⟨w₀, hw₀, huniq⟩ := hMmax hu₀M
      have hw₀C : w₀ ∉ C₀ := fun hwC => hu₀C ((hMmax_C₀_closed u₀ w₀ hw₀).mpr hwC)
      have hw₀DA : w₀.1 ∈ D_V ∪ A_V := by
        rw [hDA_eq]
        exact Finset.mem_map.mpr ⟨w₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w₀, hw₀C⟩, rfl⟩
      have hu_in_V₀ : u.1 ∈ V₀ := hu₀eq ▸ u₀.2
      refine ⟨⟨w₀.1, hw₀DA⟩, ⟨hu_in_V₀, w₀.2, ?_, hw₀C, ?_⟩, ?_⟩
      · have hEq : (⟨u.1, hu_in_V₀⟩ : V₀) = u₀ := Subtype.ext hu₀eq.symm; rwa [hEq]
      · have hEq : (⟨u.1, hu_in_V₀⟩ : V₀) = u₀ := Subtype.ext hu₀eq.symm; rwa [hEq]
      · rintro y ⟨hu', hy', _, _, hadj'⟩
        have hEq : (⟨u.1, hu'⟩ : V₀) = u₀ := Subtype.ext hu₀eq.symm
        rw [hEq] at hadj'
        have hyeq : (⟨y.1, hy'⟩ : V₀) = w₀ := huniq ⟨y.1, hy'⟩ hadj'
        exact Subtype.ext (congrArg (fun z : V₀ => z.1) hyeq)
    obtain ⟨cDA, hcDA⟩ := matching_coloring_of_compl hM_DA_sub hM_DA_match
    have hDA_card : (D_V ∪ A_V).card = V₀.card - C₀.card := by
      rw [hDA_eq, Finset.card_map, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_coe]
    have hMDA_card : (liftV MDA_verts).card = 2 * p - C₀.card := by
      rw [Finset.card_map, Finset.card_sdiff, Finset.inter_eq_left.mpr hC₀_sub_Smax, hSmax_card, hmax_H₀]
    have hnum_eq : (D_V ∪ A_V).card - (liftV MDA_verts).card / 2 = d := by
      rcases hC₀_even with ⟨t, ht⟩
      have hCcard : C_V.card = C₀.card := Finset.card_map _
      have hCle : C₀.card ≤ 2 * p := by
        have := Finset.card_le_card hC₀_sub_Smax
        omega
      omega
    refine ⟨fun u => ⟨(cDA u).1, by have := (cDA u).2; omega⟩, ?_⟩
    intro u v huv hEq
    exact hcDA u v huv (Fin.ext (Fin.mk.inj hEq))
  have hcol_W_lb : ∀ (c' : V → Fin (k - 1)),
      (∀ u ∈ W_V, ∀ v ∈ W_V, G.Adj u v → c' u ≠ c' v) →
      k - d ≤ (W_V.image c').card := by
    intro c' hc'
    by_contra hlt
    push Not at hlt
    let img := W_V.image c'
    let eImg : img ≃ Fin img.card := img.equivFin
    have hcol_W : ∃ cW : W_V → Fin img.card, ∀ u v : W_V, G.Adj u.1 v.1 → cW u ≠ cW v := by
      refine ⟨fun u => eImg ⟨c' u.1, Finset.mem_image_of_mem c' u.2⟩, ?_⟩
      intro u v huv hEq
      exact hc' u.1 u.2 v.1 v.2 huv (congrArg Subtype.val (eImg.injective hEq))
    have hU_all : (D_V ∪ A_V) ∪ W_V = Finset.univ := by
      ext w
      simp only [Finset.mem_union, W_V, Finset.mem_univ, iff_true]
      by_cases hw0 : w ∈ V₀
      · let u : V₀ := ⟨w, hw0⟩
        by_cases huA : u ∈ Astar
        · exact Or.inl (Or.inr (Finset.mem_map.mpr ⟨u, huA, rfl⟩))
        · have hu_bi : u ∈ (delComps H₀ Astar).biUnion id := by
            rw [delComps_biUnion_eq]
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huA⟩
          rcases Finset.mem_biUnion.mp hu_bi with ⟨K, hKdel, huK⟩
          by_cases hKev : Even K.card
          · exact Or.inr (Or.inl (Finset.mem_map.mpr ⟨u, Finset.mem_biUnion.mpr ⟨K, Finset.mem_filter.mpr ⟨hKdel, hKev⟩, huK⟩, rfl⟩))
          · exact Or.inl (Or.inl (Finset.mem_biUnion.mpr ⟨K, Finset.mem_filter.mpr ⟨hKdel, Nat.not_even_iff_odd.mp hKev⟩, Finset.mem_map.mpr ⟨u, huK, rfl⟩⟩))
      · exact Or.inr (Or.inr ((Finset.mem_union.mp (hV_union.symm ▸ Finset.mem_univ w)).resolve_left hw0))
    obtain ⟨cAll, hcAll⟩ := combine_two_colorings hU_all hcol_DA hcol_W
    have hd_le_k : d ≤ k := by omega
    have htot_le : d + img.card ≤ k - 1 := by dsimp [img]; omega
    apply hnot
    refine ⟨fun w => ⟨(cAll w).1, lt_of_lt_of_le (cAll w).2 htot_le⟩, ?_⟩
    intro u v huv hEq
    exact hcAll u v huv (Fin.ext (Fin.mk.inj hEq))
  have hG_between_odd : ∀ K₁ ∈ oddComps, ∀ K₂ ∈ oddComps, K₁ ≠ K₂ →
      ∀ u ∈ liftV K₁, ∀ v ∈ liftV K₂, G.Adj u v := by
    intro K₁ hK₁ K₂ hK₂ hne u hu v hv
    rcases Finset.mem_map.mp hu with ⟨u₀, hu₀, rfl⟩
    rcases Finset.mem_map.mp hv with ⟨v₀, hv₀, rfl⟩
    have hdisj := delComps_pairwise_disjoint (Finset.mem_filter.mp hK₁).1 (Finset.mem_filter.mp hK₂).1 hne
    have hne0 : u₀ ≠ v₀ := fun h => Finset.disjoint_left.mp hdisj hu₀ (h ▸ hv₀)
    by_contra hnadj
    have hHadj : H₀.Adj u₀ v₀ := ⟨fun h => hne0 (Subtype.ext h), hnadj⟩
    have hv₀A : v₀ ∉ Astar := Finset.disjoint_left.mp (delComps_disjoint_A (Finset.mem_filter.mp hK₂).1) hv₀
    have hv₀K₁ : v₀ ∈ K₁ := delComps_closed (Finset.mem_filter.mp hK₁).1 hu₀ hv₀A hHadj
    exact Finset.disjoint_left.mp hdisj hv₀K₁ hv₀
  have hG_odd_W : ∀ K ∈ oddComps, ∀ u ∈ liftV K, ∀ v ∈ W_V, G.Adj u v := by
    intro K hK u hu v hv
    rcases Finset.mem_union.mp hv with hvC | hv₁
    · rcases Finset.mem_map.mp hu with ⟨u₀, hu₀, rfl⟩
      rcases Finset.mem_map.mp hvC with ⟨v₀, hv₀C, rfl⟩
      rcases Finset.mem_biUnion.mp hv₀C with ⟨K', hK'ev, hv₀K'⟩
      have hneK : K ≠ K' := fun h =>
        (Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hK).2) (h ▸ (Finset.mem_filter.mp hK'ev).2)
      have hdisj := delComps_pairwise_disjoint (Finset.mem_filter.mp hK).1 (Finset.mem_filter.mp hK'ev).1 hneK
      have hne0 : u₀ ≠ v₀ := fun h => Finset.disjoint_left.mp hdisj hu₀ (h ▸ hv₀K')
      by_contra hnadj
      have hHadj : H₀.Adj u₀ v₀ := ⟨fun h => hne0 (Subtype.ext h), hnadj⟩
      have hv₀A : v₀ ∉ Astar := Finset.disjoint_left.mp (delComps_disjoint_A (Finset.mem_filter.mp hK'ev).1) hv₀K'
      have hv₀K : v₀ ∈ K := delComps_closed (Finset.mem_filter.mp hK).1 hu₀ hv₀A hHadj
      exact Finset.disjoint_left.mp hdisj hv₀K hv₀K'
    · exact hno_H_D_V₁ u (Finset.mem_biUnion.mpr ⟨K, hK, hu⟩) v hv₁
  have hDW_univ : D_V ∪ W_V = Finset.univ := by
    by_contra hne_univ
    obtain ⟨c', hc'⟩ := hcrit (D_V ∪ W_V) hne_univ
    have hdisj_img_K : (oddComps : Set (Finset V₀)).PairwiseDisjoint (fun K => (liftV K).image c') := by
      intro K₁ hK₁ K₂ hK₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro col h1 h2
      rcases Finset.mem_image.mp h1 with ⟨u, hu, hcu⟩
      rcases Finset.mem_image.mp h2 with ⟨v, hv, hcv⟩
      have huDW : u ∈ D_V ∪ W_V := Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨K₁, hK₁, hu⟩)
      have hvDW : v ∈ D_V ∪ W_V := Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨K₂, hK₂, hv⟩)
      exact hc' u huDW v hvDW (hG_between_odd K₁ hK₁ K₂ hK₂ hne u hu v hv) (hcu.trans hcv.symm)
    have hdisj_img_W : Disjoint (oddComps.biUnion (fun K => (liftV K).image c')) (W_V.image c') := by
      rw [Finset.disjoint_left]
      intro col h1 h2
      rcases Finset.mem_biUnion.mp h1 with ⟨K, hK, hcolK⟩
      rcases Finset.mem_image.mp hcolK with ⟨u, hu, hcu⟩
      rcases Finset.mem_image.mp h2 with ⟨v, hv, hcv⟩
      have huDW : u ∈ D_V ∪ W_V := Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨K, hK, hu⟩)
      have hvDW : v ∈ D_V ∪ W_V := Finset.mem_union_right _ hv
      exact hc' u huDW v hvDW (hG_odd_W K hK u hu v hv) (hcu.trans hcv.symm)
    have hlb_K : ∀ K ∈ oddComps, (K.card + 1) / 2 ≤ ((liftV K).image c').card := by
      intro K hK
      apply hcol_K_lb K hK c'
      intro u hu v hv huv
      exact hc' u (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨K, hK, hu⟩))
        v (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨K, hK, hv⟩)) huv
    have hlb_W : k - d ≤ (W_V.image c').card := by
      apply hcol_W_lb c'
      intro u hu v hv huv
      exact hc' u (Finset.mem_union_right _ hu) v (Finset.mem_union_right _ hv) huv
    have hcard_le : ((oddComps.biUnion (fun K => (liftV K).image c')) ∪ (W_V.image c')).card ≤ k - 1 := by
      have := Finset.card_le_univ ((oddComps.biUnion (fun K => (liftV K).image c')) ∪ (W_V.image c'))
      simpa using this
    rw [Finset.card_union_of_disjoint hdisj_img_W, Finset.card_biUnion hdisj_img_K] at hcard_le
    have hsum_ge : d ≤ ∑ K ∈ oddComps, ((liftV K).image c').card := Finset.sum_le_sum hlb_K
    have hd_le_k : d ≤ k := by omega
    omega
  have hodd_ge2 : 2 ≤ oddComps.card := by
    dsimp [oddComps]; rw [hAstar_eq, hdef_H₀]; omega
  obtain ⟨K₁, hK₁⟩ := Finset.card_pos.mp (by omega : 0 < oddComps.card)
  have hrem_pos : 0 < (oddComps.erase K₁).card := by
    rw [Finset.card_erase_of_mem hK₁]; omega
  obtain ⟨K₂, hK₂er⟩ := Finset.card_pos.mp hrem_pos
  have hK₂ne : K₂ ≠ K₁ := (Finset.mem_erase.mp hK₂er).1
  have hK₂ : K₂ ∈ oddComps := (Finset.mem_erase.mp hK₂er).2
  let A_out : Finset V := liftV K₁
  let B_out : Finset V := Finset.univ \ A_out
  refine ⟨A_out, B_out, (delComps_nonempty (Finset.mem_filter.mp hK₁).1).map, ?_,
    Finset.disjoint_sdiff, ?_, ?_⟩
  · obtain ⟨u₂, hu₂⟩ := delComps_nonempty (Finset.mem_filter.mp hK₂).1
    refine ⟨u₂.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro hmem
    rcases Finset.mem_map.mp hmem with ⟨u₁, hu₁, hEq⟩
    have huEq : u₁ = u₂ := Subtype.ext hEq
    exact Finset.disjoint_left.mp
      (delComps_pairwise_disjoint (Finset.mem_filter.mp hK₁).1 (Finset.mem_filter.mp hK₂).1 hK₂ne.symm)
      hu₁ (huEq ▸ hu₂)
  · ext w
    simp [B_out]
  · intro a ha b hb
    have hb_notA : b ∉ A_out := (Finset.mem_sdiff.mp hb).2
    rcases Finset.mem_union.mp (hDW_univ.symm ▸ Finset.mem_univ b) with hbD | hbW
    · rcases Finset.mem_biUnion.mp hbD with ⟨K, hK, hbK⟩
      have hne : K₁ ≠ K := fun h => hb_notA (by dsimp [A_out]; rw [h]; exact hbK)
      exact hG_between_odd K₁ hK₁ K hK hne a ha b hbK
    · exact hG_odd_W K₁ hK₁ a ha b hbW

end GallaiMain

end OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1.LocalGallai

namespace OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1

open Metric Finset OMA.S_mo_196319
open scoped RealInnerProductSpace Classical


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

private lemma subColorable_of_image_card {d : ℕ} {F : Finset (Space d)} {k : ℕ}
    (c : F → Fin k) (hc : ∀ x y : F, dist x.1 y.1 = 1 → c x ≠ c y) :
    SubColorable F (Finset.univ.image c).card := by
  let S : Finset (Fin k) := Finset.univ.image c
  let e : S ≃ Fin S.card := S.equivFin
  refine ⟨fun x => e ⟨c x, Finset.mem_image_of_mem c (Finset.mem_univ x)⟩, ?_⟩
  intro x y hd heq
  exact hc x y hd (congrArg Subtype.val (e.injective heq))

private lemma subColorable_of_isom_image {d1 d2 : ℕ} {F : Finset (Space d1)} {k : ℕ}
    (φ : Space d1 → Space d2)
    (hdist : ∀ x ∈ F, ∀ y ∈ F, dist (φ x) (φ y) = dist x y)
    (hcol : SubColorable (F.image φ) k) :
    SubColorable F k := by
  rcases hcol with ⟨c, hc⟩
  refine ⟨fun x => c ⟨φ x.1, Finset.mem_image_of_mem φ x.2⟩, ?_⟩
  intro x y hd
  exact hc ⟨φ x.1, Finset.mem_image_of_mem φ x.2⟩ ⟨φ y.1, Finset.mem_image_of_mem φ y.2⟩
    (by rw [hdist x.1 x.2 y.1 y.2]; exact hd)

private lemma subColorable_image_of_isom {d1 d2 : ℕ} {F : Finset (Space d1)} {k : ℕ}
    (φ : Space d1 → Space d2)
    (hdist : ∀ x ∈ F, ∀ y ∈ F, dist (φ x) (φ y) = dist x y)
    (hcol : SubColorable F k) :
    SubColorable (F.image φ) k := by
  rcases hcol with ⟨c, hc⟩
  have hmem : ∀ z : F.image φ, ∃ x ∈ F, φ x = z.1 := fun z => Finset.mem_image.mp z.2
  refine ⟨fun z => c ⟨Classical.choose (hmem z), (Classical.choose_spec (hmem z)).1⟩, ?_⟩
  intro u v hd
  set x1 := Classical.choose (hmem u)
  set x2 := Classical.choose (hmem v)
  have hx1 := Classical.choose_spec (hmem u)
  have hx2 := Classical.choose_spec (hmem v)
  have hd' : dist x1 x2 = 1 := by
    rw [← hdist x1 hx1.1 x2 hx2.1, hx1.2, hx2.2]
    exact hd
  exact hc ⟨x1, hx1.1⟩ ⟨x2, hx2.1⟩ hd'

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
        have huNx : u.1 ∈ Nx := Finset.mem_filter.mpr ⟨u.2, by rw [dist_comm, ← hvx]; exact hd⟩
        rw [← heq]
        exact Finset.mem_image_of_mem _ (Finset.mem_attach Nx ⟨u.1, huNx⟩)
      · simp only [dif_neg hux, dif_neg hvx]
        exact hc' ⟨u.1, Finset.mem_erase.mpr ⟨hux, u.2⟩⟩ ⟨v.1, Finset.mem_erase.mpr ⟨hvx, v.2⟩⟩ hd
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact subColorable_of_card_le (by simp)

private lemma crit_join_split {d : ℕ} {F A B : Finset (Space d)} {k : ℕ}
    (hF : IsCrit F k) (hA_ne : A.Nonempty) (hB_ne : B.Nonempty)
    (hdisj : Disjoint A B) (hU : A ∪ B = F) (hjoin : ∀ a ∈ A, ∀ b ∈ B, dist a b = 1) :
    ∃ kA kB : ℕ, kA + kB = k ∧ IsCrit A kA ∧ IsCrit B kB := by
  have hA_ss : A ⊂ F := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hU ▸ Finset.subset_union_left, ?_⟩
    intro hEq
    obtain ⟨b, hb⟩ := hB_ne
    have hbA : b ∈ A := hEq ▸ (hU ▸ Finset.mem_union_right A hb)
    exact Finset.disjoint_left.mp hdisj hbA hb
  have hB_ss : B ⊂ F := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hU ▸ Finset.subset_union_right, ?_⟩
    intro hEq
    obtain ⟨a, ha⟩ := hA_ne
    have haB : a ∈ B := hEq ▸ (hU ▸ Finset.mem_union_left B ha)
    exact Finset.disjoint_left.mp hdisj ha haB
  have hA_ex : ∃ m : ℕ, SubColorable A m := ⟨k - 1, hF.2.2 A hA_ss⟩
  have hB_ex : ∃ m : ℕ, SubColorable B m := ⟨k - 1, hF.2.2 B hB_ss⟩
  let kA : ℕ := Nat.find hA_ex
  let kB : ℕ := Nat.find hB_ex
  have hkA_col : SubColorable A kA := Nat.find_spec hA_ex
  have hkB_col : SubColorable B kB := Nat.find_spec hB_ex
  have hkA_pos : 1 ≤ kA := by
    by_contra h0
    have hz : kA = 0 := by omega
    rw [hz] at hkA_col
    rcases hkA_col with ⟨c, _⟩
    obtain ⟨a, ha⟩ := hA_ne
    exact Fin.elim0 (c ⟨a, ha⟩)
  have hkB_pos : 1 ≤ kB := by
    by_contra h0
    have hz : kB = 0 := by omega
    rw [hz] at hkB_col
    rcases hkB_col with ⟨c, _⟩
    obtain ⟨b, hb⟩ := hB_ne
    exact Fin.elim0 (c ⟨b, hb⟩)
  have hkA_not : ¬ SubColorable A (kA - 1) := Nat.find_min hA_ex (by omega)
  have hkB_not : ¬ SubColorable B (kB - 1) := Nat.find_min hB_ex (by omega)
  have hsum_ge : k ≤ kA + kB := by
    by_contra hlt
    exact hF.2.1 (subColorable_le (by omega) (subColorable_join hU hkA_col hkB_col))
  have hA_crit : ∀ A' ⊂ A, SubColorable A' (kA - 1) := by
    intro A' hA'ss
    have hAB'_ss : A' ∪ B ⊂ F := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨hU ▸ Finset.union_subset_union_left hA'ss.subset, ?_⟩
      intro hEq
      obtain ⟨x, hxA, hxnot⟩ := Finset.exists_of_ssubset hA'ss
      have hxU : x ∈ A' ∪ B := hEq.symm ▸ (hU ▸ Finset.mem_union_left B hxA)
      rcases Finset.mem_union.mp hxU with h1 | h2
      · exact hxnot h1
      · exact Finset.disjoint_left.mp hdisj hxA h2
    obtain ⟨c, hc⟩ := hF.2.2 (A' ∪ B) hAB'_ss
    let cA' : A' → Fin (k - 1) := fun x => c ⟨x.1, Finset.mem_union_left B x.2⟩
    let cB' : B → Fin (k - 1) := fun x => c ⟨x.1, Finset.mem_union_right A' x.2⟩
    have hcA' : ∀ x y : A', dist x.1 y.1 = 1 → cA' x ≠ cA' y :=
      fun x y hd => hc ⟨x.1, Finset.mem_union_left B x.2⟩ ⟨y.1, Finset.mem_union_left B y.2⟩ hd
    have hcB' : ∀ x y : B, dist x.1 y.1 = 1 → cB' x ≠ cB' y :=
      fun x y hd => hc ⟨x.1, Finset.mem_union_right A' x.2⟩ ⟨y.1, Finset.mem_union_right A' y.2⟩ hd
    let SA : Finset (Fin (k - 1)) := Finset.univ.image cA'
    let SB : Finset (Fin (k - 1)) := Finset.univ.image cB'
    have hdisjS : Disjoint SA SB := by
      rw [Finset.disjoint_left]
      intro col h1 h2
      rcases Finset.mem_image.mp h1 with ⟨x, -, hx⟩
      rcases Finset.mem_image.mp h2 with ⟨y, -, hy⟩
      exact hc ⟨x.1, Finset.mem_union_left B x.2⟩ ⟨y.1, Finset.mem_union_right A' y.2⟩
        (hjoin x.1 (hA'ss.subset x.2) y.1 y.2) (hx.trans hy.symm)
    have hcardU : SA.card + SB.card ≤ k - 1 := by
      rw [← Finset.card_union_of_disjoint hdisjS]
      have := Finset.card_le_univ (SA ∪ SB)
      simpa using this
    have hB_ge : kB ≤ SB.card := by
      by_contra hlt
      exact Nat.find_min hB_ex (by omega : SB.card < kB) (subColorable_of_image_card cB' hcB')
    exact subColorable_le (by dsimp only [SA, SB, kA, kB] at hcardU hB_ge hsum_ge ⊢; omega)
      (subColorable_of_image_card cA' hcA')
  have hB_crit : ∀ B' ⊂ B, SubColorable B' (kB - 1) := by
    intro B' hB'ss
    have hA_B'_ss : A ∪ B' ⊂ F := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨hU ▸ Finset.union_subset_union_right hB'ss.subset, ?_⟩
      intro hEq
      obtain ⟨x, hxB, hxnot⟩ := Finset.exists_of_ssubset hB'ss
      have hxU : x ∈ A ∪ B' := hEq.symm ▸ (hU ▸ Finset.mem_union_right A hxB)
      rcases Finset.mem_union.mp hxU with h1 | h2
      · exact Finset.disjoint_left.mp hdisj h1 hxB
      · exact hxnot h2
    obtain ⟨c, hc⟩ := hF.2.2 (A ∪ B') hA_B'_ss
    let cA' : A → Fin (k - 1) := fun x => c ⟨x.1, Finset.mem_union_left B' x.2⟩
    let cB' : B' → Fin (k - 1) := fun x => c ⟨x.1, Finset.mem_union_right A x.2⟩
    have hcA' : ∀ x y : A, dist x.1 y.1 = 1 → cA' x ≠ cA' y :=
      fun x y hd => hc ⟨x.1, Finset.mem_union_left B' x.2⟩ ⟨y.1, Finset.mem_union_left B' y.2⟩ hd
    have hcB' : ∀ x y : B', dist x.1 y.1 = 1 → cB' x ≠ cB' y :=
      fun x y hd => hc ⟨x.1, Finset.mem_union_right A x.2⟩ ⟨y.1, Finset.mem_union_right A y.2⟩ hd
    let SA : Finset (Fin (k - 1)) := Finset.univ.image cA'
    let SB : Finset (Fin (k - 1)) := Finset.univ.image cB'
    have hdisjS : Disjoint SA SB := by
      rw [Finset.disjoint_left]
      intro col h1 h2
      rcases Finset.mem_image.mp h1 with ⟨x, -, hx⟩
      rcases Finset.mem_image.mp h2 with ⟨y, -, hy⟩
      exact hc ⟨x.1, Finset.mem_union_left B' x.2⟩ ⟨y.1, Finset.mem_union_right A y.2⟩
        (hjoin x.1 x.2 y.1 (hB'ss.subset y.2)) (hx.trans hy.symm)
    have hcardU : SA.card + SB.card ≤ k - 1 := by
      rw [← Finset.card_union_of_disjoint hdisjS]
      have := Finset.card_le_univ (SA ∪ SB)
      simpa using this
    have hA_ge : kA ≤ SA.card := by
      by_contra hlt
      exact Nat.find_min hA_ex (by omega : SA.card < kA) (subColorable_of_image_card cA' hcA')
    exact subColorable_le (by dsimp only [SA, SB, kA, kB] at hcardU hA_ge hsum_ge ⊢; omega)
      (subColorable_of_image_card cB' hcB')
  have hsum_le : kA + kB ≤ k := by
    obtain ⟨a0, ha0⟩ := hA_ne
    have hcolA' : SubColorable (A.erase a0) (kA - 1) := hA_crit (A.erase a0) (Finset.erase_ssubset ha0)
    have hcolB : SubColorable B kB := hkB_col
    by_contra hgt
    have hcard_er : (A.erase a0 ∪ B) ⊂ F := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨hU ▸ Finset.union_subset_union_left (Finset.erase_subset a0 A), ?_⟩
      intro hEq
      have haU : a0 ∈ A.erase a0 ∪ B := hEq.symm ▸ (hU ▸ Finset.mem_union_left B ha0)
      rcases Finset.mem_union.mp haU with h1 | h2
      · exact (Finset.mem_erase.mp h1).1 rfl
      · exact Finset.disjoint_left.mp hdisj ha0 h2
    obtain ⟨c, hc⟩ := hF.2.2 (A.erase a0 ∪ B) hcard_er
    let cA' : A.erase a0 → Fin (k - 1) := fun x => c ⟨x.1, Finset.mem_union_left B x.2⟩
    let cB' : B → Fin (k - 1) := fun x => c ⟨x.1, Finset.mem_union_right (A.erase a0) x.2⟩
    have hcA' : ∀ x y : A.erase a0, dist x.1 y.1 = 1 → cA' x ≠ cA' y :=
      fun x y hd => hc ⟨x.1, Finset.mem_union_left B x.2⟩ ⟨y.1, Finset.mem_union_left B y.2⟩ hd
    have hcB' : ∀ x y : B, dist x.1 y.1 = 1 → cB' x ≠ cB' y :=
      fun x y hd => hc ⟨x.1, Finset.mem_union_right (A.erase a0) x.2⟩ ⟨y.1, Finset.mem_union_right (A.erase a0) y.2⟩ hd
    let SA : Finset (Fin (k - 1)) := Finset.univ.image cA'
    let SB : Finset (Fin (k - 1)) := Finset.univ.image cB'
    have hdisjS : Disjoint SA SB := by
      rw [Finset.disjoint_left]
      intro col h1 h2
      rcases Finset.mem_image.mp h1 with ⟨x, -, hx⟩
      rcases Finset.mem_image.mp h2 with ⟨y, -, hy⟩
      exact hc ⟨x.1, Finset.mem_union_left B x.2⟩ ⟨y.1, Finset.mem_union_right (A.erase a0) y.2⟩
        (hjoin x.1 (Finset.mem_of_mem_erase x.2) y.1 y.2) (hx.trans hy.symm)
    have hcardU : SA.card + SB.card ≤ k - 1 := by
      rw [← Finset.card_union_of_disjoint hdisjS]
      have := Finset.card_le_univ (SA ∪ SB)
      simpa using this
    have hB_ge : kB ≤ SB.card := by
      by_contra hlt
      exact Nat.find_min hB_ex (by omega : SB.card < kB) (subColorable_of_image_card cB' hcB')
    have hA'_col : SubColorable (A.erase a0) (kA - 2) :=
      subColorable_le (by dsimp only [SA, SB, kA, kB] at hcardU hB_ge hgt ⊢; omega)
        (subColorable_of_image_card cA' hcA')
    have hsing : SubColorable ({a0} : Finset (Space d)) 1 := subColorable_of_card_le (by simp)
    have hUA : ({a0} : Finset (Space d)) ∪ A.erase a0 = A := by
      rw [Finset.singleton_union, Finset.insert_erase ha0]
    exact hkA_not (subColorable_le (by omega) (subColorable_join hUA hsing hA'_col))
  exact ⟨kA, kB, by omega, ⟨hkA_pos, hkA_not, hA_crit⟩, ⟨hkB_pos, hkB_not, hB_crit⟩⟩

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
      (Finset.mem_attach Nx ⟨u.1, Finset.mem_filter.mpr ⟨u.2, by rw [dist_comm, ← hvx]; exact hd⟩⟩)
  · simp only [dif_neg hux, dif_neg hvx]
    exact hc' ⟨u.1, Finset.mem_erase.mpr ⟨hux, u.2⟩⟩ ⟨v.1, Finset.mem_erase.mpr ⟨hvx, v.2⟩⟩ hd

private lemma crit_card_ge {d : ℕ} {F : Finset (Space d)} {k : ℕ} (hF : IsCrit F k) :
    k ≤ F.card := by
  by_contra hlt
  exact hF.2.1 (subColorable_of_card_le (by omega))

private lemma subColorable_of_r2_lt_quarter {d : ℕ} {r2 : ℝ} {X : Finset (Space d)}
    (hr2 : r2 < (1 : ℝ) / 4) (hnorm : ∀ x ∈ X, ‖x‖ ^ 2 = r2) :
    SubColorable X 1 := by
  refine ⟨fun _ => ⟨0, by omega⟩, ?_⟩
  intro x y hd
  exfalso
  have h1 : ‖x.1 - y.1‖ ^ 2 = 1 := by rw [← dist_eq_norm, hd]; norm_num
  have h2 := norm_sub_sq_real x.1 y.1
  have h3 := norm_add_sq_real x.1 y.1
  have hnn : 0 ≤ ‖x.1 + y.1‖ ^ 2 := sq_nonneg _
  have hnx := hnorm x.1 x.2
  have hny := hnorm y.1 y.2
  linarith

private lemma space2_norm_sq (x : Space 2) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]

private lemma space2_inner (x y : Space 2) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply]; simp [Fin.sum_univ_two, mul_comm]

private lemma sphere2_deg_le_two {r2 : ℝ} {X : Finset (Space 2)}
    (hr2 : 0 < r2) (hnorm : ∀ x ∈ X, ‖x‖ ^ 2 = r2) :
    ∀ x ∈ X, (X.filter (fun y => dist x y = 1)).card ≤ 2 := by
  intro x hx
  by_contra hgt
  have hge3 : 3 ≤ (X.filter (fun y => dist x y = 1)).card := by omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hge3
  obtain ⟨y1, y2, y3, h12, h13, h23, hSeq⟩ := Finset.card_eq_three.mp hScard
  have hy1 : y1 ∈ X ∧ dist x y1 = 1 := Finset.mem_filter.mp (hSsub (hSeq ▸ by simp))
  have hy2 : y2 ∈ X ∧ dist x y2 = 1 := Finset.mem_filter.mp (hSsub (hSeq ▸ by simp))
  have hy3 : y3 ∈ X ∧ dist x y3 = 1 := Finset.mem_filter.mp (hSsub (hSeq ▸ by simp))
  have hinner : ∀ y ∈ X, dist x y = 1 → x 0 * y 0 + x 1 * y 1 = r2 - (1 : ℝ) / 2 := by
    intro y hy hd
    have h1 : ‖x - y‖ ^ 2 = 1 := by rw [← dist_eq_norm, hd]; norm_num
    have h2 := norm_sub_sq_real x y
    rw [hnorm x hx, hnorm y hy, space2_inner] at h2
    linarith
  have hcross_sq : ∀ y ∈ X, dist x y = 1 → (x 0 * y 1 - x 1 * y 0) ^ 2 = r2 - (1 : ℝ) / 4 := by
    intro y hy hd
    have hxsq : (x 0) ^ 2 + (x 1) ^ 2 = r2 := by rw [← space2_norm_sq, hnorm x hx]
    have hysq : (y 0) ^ 2 + (y 1) ^ 2 = r2 := by rw [← space2_norm_sq, hnorm y hy]
    have hin := hinner y hy hd
    have hlag :
        (x 0 * y 0 + x 1 * y 1) ^ 2 + (x 0 * y 1 - x 1 * y 0) ^ 2 =
        ((x 0) ^ 2 + (x 1) ^ 2) * ((y 0) ^ 2 + (y 1) ^ 2) := by ring
    rw [hxsq, hysq, hin] at hlag
    linarith
  have huniq : ∀ y ∈ X, ∀ z ∈ X, dist x y = 1 → dist x z = 1 →
      x 0 * y 1 - x 1 * y 0 = x 0 * z 1 - x 1 * z 0 → y = z := by
    intro y hy z hz hdy hdz hceq
    have h1 := hinner y hy hdy
    have h2 := hinner z hz hdz
    have hxsq : (x 0) ^ 2 + (x 1) ^ 2 = r2 := by rw [← space2_norm_sq, hnorm x hx]
    have hd0 : ((x 0) ^ 2 + (x 1) ^ 2) * (y 0 - z 0) = 0 := by
      have hid :
          ((x 0) ^ 2 + (x 1) ^ 2) * (y 0 - z 0) =
          x 0 * ((x 0 * y 0 + x 1 * y 1) - (x 0 * z 0 + x 1 * z 1)) -
          x 1 * ((x 0 * y 1 - x 1 * y 0) - (x 0 * z 1 - x 1 * z 0)) := by ring
      rw [hid, h1, h2, hceq]; ring
    have hd1 : ((x 0) ^ 2 + (x 1) ^ 2) * (y 1 - z 1) = 0 := by
      have hid :
          ((x 0) ^ 2 + (x 1) ^ 2) * (y 1 - z 1) =
          x 1 * ((x 0 * y 0 + x 1 * y 1) - (x 0 * z 0 + x 1 * z 1)) +
          x 0 * ((x 0 * y 1 - x 1 * y 0) - (x 0 * z 1 - x 1 * z 0)) := by ring
      rw [hid, h1, h2, hceq]; ring
    rw [hxsq] at hd0 hd1
    have h0 : y 0 = z 0 := by have := (mul_eq_zero.mp hd0).resolve_left hr2.ne'; linarith
    have h1' : y 1 = z 1 := by have := (mul_eq_zero.mp hd1).resolve_left hr2.ne'; linarith
    ext i; fin_cases i
    · exact h0
    · exact h1'
  let s1 := x 0 * y1 1 - x 1 * y1 0
  let s2 := x 0 * y2 1 - x 1 * y2 0
  let s3 := x 0 * y3 1 - x 1 * y3 0
  have hs1 : s1 ^ 2 = r2 - (1 : ℝ) / 4 := hcross_sq y1 hy1.1 hy1.2
  have hs2 : s2 ^ 2 = r2 - (1 : ℝ) / 4 := hcross_sq y2 hy2.1 hy2.2
  have hs3 : s3 ^ 2 = r2 - (1 : ℝ) / 4 := hcross_sq y3 hy3.1 hy3.2
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hs1.trans hs2.symm) with heq12 | hneg12
  · exact h12 (huniq y1 hy1.1 y2 hy2.1 hy1.2 hy2.2 heq12)
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hs1.trans hs3.symm) with heq13 | hneg13
    · exact h13 (huniq y1 hy1.1 y3 hy3.1 hy1.2 hy3.2 heq13)
    · exact h23 (huniq y2 hy2.1 y3 hy3.1 hy2.2 hy3.2 (by linarith))

private lemma euclid_symm_apply {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    ((EuclideanSpace.equiv (Fin n) ℝ).symm f) i = f i := rfl

private lemma neighborhood_sphere_embed {d : ℕ} {r2 : ℝ} {X : Finset (Space d)} {x : Space d}
    (hd : 1 ≤ d) (hr2_pos : 0 < r2) (hr2_lt : r2 < (1 : ℝ) / 2)
    (hx : x ∈ X) (hnorm : ∀ y ∈ X, ‖y‖ ^ 2 = r2) :
    ∃ (rN2 : ℝ) (φ : Space d → Space (d - 1)),
      rN2 < (1 : ℝ) / 2 ∧
      (∀ y ∈ X.filter (fun z => dist x z = 1), ‖φ y‖ ^ 2 = rN2) ∧
      (∀ y1 ∈ X.filter (fun z => dist x z = 1),
       ∀ y2 ∈ X.filter (fun z => dist x z = 1), dist (φ y1) (φ y2) = dist y1 y2) := by
  let L : Submodule ℝ (Space d) := ℝ ∙ x
  let H : Submodule ℝ (Space d) := Lᗮ
  have hx_ne : x ≠ 0 := by
    intro h0; have := hnorm x hx; rw [h0, norm_zero] at this; linarith
  have hfinL : Module.finrank ℝ L = 1 := finrank_span_singleton hx_ne
  have hfinH : Module.finrank ℝ H = d - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal L
    change Module.finrank ℝ L + Module.finrank ℝ H = Module.finrank ℝ (Space d) at hsum
    rw [finrank_euclideanSpace_fin, hfinL] at hsum; omega
  let cN : Space d := ((r2 - (1 : ℝ) / 2) / r2) • x
  let rN2 : ℝ := 1 - 1 / (4 * r2)
  have hrN2_lt : rN2 < (1 : ℝ) / 2 := by
    simp only [rN2]
    have h4 : 0 < 4 * r2 := by linarith
    have hdiff : (1 : ℝ) / 2 - (1 - 1 / (4 * r2)) = (1 - 2 * r2) / (4 * r2) := by
      field_simp [hr2_pos.ne']; ring
    have hpos : 0 < (1 - 2 * r2) / (4 * r2) := div_pos (by linarith) h4
    linarith
  have hy_memH : ∀ y ∈ X.filter (fun z => dist x z = 1), y - cN ∈ H := by
    intro y hy
    have hyX := (Finset.mem_filter.mp hy).1
    have hd1 := (Finset.mem_filter.mp hy).2
    have hxy : ⟪x, y⟫ = r2 - (1 : ℝ) / 2 := by
      have h1 : ‖x - y‖ ^ 2 = 1 := by rw [← dist_eq_norm, hd1]; norm_num
      have h2 := norm_sub_sq_real x y
      rw [hnorm x hx, hnorm y hyX] at h2; linarith
    rw [Submodule.mem_orthogonal]
    intro u hu
    rcases Submodule.mem_span_singleton.mp hu with ⟨t, rfl⟩
    rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hnorm x hx, hxy]
    field_simp [hr2_pos.ne']; ring
  have hy_norm : ∀ y ∈ X.filter (fun z => dist x z = 1), ‖y - cN‖ ^ 2 = rN2 := by
    intro y hy
    have hyX := (Finset.mem_filter.mp hy).1
    have h0 : ⟪cN, y - cN⟫ = 0 := by
      have hcL : cN ∈ L := Submodule.mem_span_singleton.mpr ⟨(r2 - (1 : ℝ) / 2) / r2, rfl⟩
      exact (Submodule.mem_orthogonal L _).mp (hy_memH y hy) cN hcL
    have hn : ‖y‖ ^ 2 = ‖cN‖ ^ 2 + ‖y - cN‖ ^ 2 := by
      conv_lhs => rw [show y = cN + (y - cN) by abel]
      rw [norm_add_sq_real, h0]; ring
    have hcN_sq : ‖cN‖ ^ 2 = (r2 - (1 : ℝ) / 2) ^ 2 / r2 := by
      simp only [cN, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hnorm x hx]
      field_simp [hr2_pos.ne']
    rw [hnorm y hyX, hcN_sq] at hn
    simp only [rN2]; field_simp [hr2_pos.ne'] at hn ⊢; linarith
  let bH := stdOrthonormalBasis ℝ H
  let eFin : Fin (Module.finrank ℝ H) ≃ Fin (d - 1) := finCongr hfinH
  let φ : Space d → Space (d - 1) := fun y =>
    if hy : y - cN ∈ H then
      (EuclideanSpace.equiv (Fin (d - 1)) ℝ).symm (fun i => bH.repr ⟨y - cN, hy⟩ (eFin.symm i))
    else 0
  have hφ_norm : ∀ y (hy : y - cN ∈ H), ‖φ y‖ ^ 2 = ‖y - cN‖ ^ 2 := by
    intro y hy
    simp only [φ, dif_pos hy]
    have h1 : ‖(EuclideanSpace.equiv (Fin (d - 1)) ℝ).symm
        (fun i => bH.repr ⟨y - cN, hy⟩ (eFin.symm i))‖ ^ 2 =
        ‖bH.repr ⟨y - cN, hy⟩‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [euclid_symm_apply]
      exact Equiv.sum_comp eFin.symm (fun j => ‖bH.repr ⟨y - cN, hy⟩ j‖ ^ 2)
    rw [h1, bH.repr.norm_map]; rfl
  refine ⟨rN2, φ, hrN2_lt, ?_, ?_⟩
  · intro y hy; rw [hφ_norm y (hy_memH y hy), hy_norm y hy]
  · intro y1 hy1 y2 hy2
    have h1 := hy_memH y1 hy1
    have h2 := hy_memH y2 hy2
    have hsq : ‖φ y1 - φ y2‖ ^ 2 = ‖y1 - y2‖ ^ 2 := by
      simp only [φ, dif_pos h1, dif_pos h2]
      have hL :
          ‖(EuclideanSpace.equiv (Fin (d - 1)) ℝ).symm
            (fun i => bH.repr ⟨y1 - cN, h1⟩ (eFin.symm i)) -
           (EuclideanSpace.equiv (Fin (d - 1)) ℝ).symm
            (fun i => bH.repr ⟨y2 - cN, h2⟩ (eFin.symm i))‖ ^ 2 =
          ‖bH.repr ⟨y1 - cN, h1⟩ - bH.repr ⟨y2 - cN, h2⟩‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp only [PiLp.sub_apply, euclid_symm_apply]
        exact Equiv.sum_comp eFin.symm
          (fun j => ‖bH.repr ⟨y1 - cN, h1⟩ j - bH.repr ⟨y2 - cN, h2⟩ j‖ ^ 2)
      rw [hL, ← map_sub, bH.repr.norm_map]
      change ‖(y1 - cN) - (y2 - cN)‖ ^ 2 = ‖y1 - y2‖ ^ 2
      have : (y1 - cN) - (y2 - cN) = y1 - y2 := by abel
      rw [this]
    rw [dist_eq_norm, dist_eq_norm]
    nlinarith [norm_nonneg (φ y1 - φ y2), norm_nonneg (y1 - y2)]

private noncomputable def liftVec {d : ℕ} (r2 : ℝ) (x : Space d) : Space (d + 1) :=
  (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm
    (fun i => if h : i.1 < d then Real.sqrt 2 * x ⟨i.1, h⟩ else Real.sqrt (1 - 2 * r2))

private noncomputable def eLast (d : ℕ) : Space (d + 1) :=
  EuclideanSpace.single (Fin.last d) (1 : ℝ)

private lemma liftVec_inner {d : ℕ} {r2 : ℝ} (hr2 : r2 < (1 : ℝ) / 2) (x y : Space d) :
    ⟪liftVec r2 x, liftVec r2 y⟫ = 2 * ⟪x, y⟫ + (1 - 2 * r2) := by
  have ht_sq : Real.sqrt (1 - 2 * r2) ^ 2 = 1 - 2 * r2 := Real.sq_sqrt (by linarith)
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have hsplit :
      (∑ i : Fin (d + 1), liftVec r2 y i * liftVec r2 x i) =
      (∑ i : Fin d, (Real.sqrt 2 * y i) * (Real.sqrt 2 * x i)) +
      Real.sqrt (1 - 2 * r2) * Real.sqrt (1 - 2 * r2) := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [liftVec, euclid_symm_apply, Fin.val_castSucc, dif_pos i.2, Fin.eta]
    · simp only [liftVec, euclid_symm_apply, Fin.val_last, lt_self_iff_false, dif_neg,
        not_false_eq_true]
  have hR : (∑ i : Fin d, (Real.sqrt 2 * y i) * (Real.sqrt 2 * x i)) =
      2 * ∑ i : Fin d, y i * x i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc
      Real.sqrt 2 * y i * (Real.sqrt 2 * x i) = (Real.sqrt 2 * Real.sqrt 2) * (y i * x i) := by ring
      _ = 2 * (y i * x i) := by rw [h2]
  have htt : Real.sqrt (1 - 2 * r2) * Real.sqrt (1 - 2 * r2) = 1 - 2 * r2 := by
    rw [← sq]; exact ht_sq
  simpa only [RCLike.inner_apply, conj_trivial] using by rw [hsplit, hR, htt]

private lemma liftVec_norm_sq {d : ℕ} {r2 : ℝ} (hr2 : r2 < (1 : ℝ) / 2) {x : Space d}
    (hx : ‖x‖ ^ 2 = r2) : ‖liftVec r2 x‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, liftVec_inner hr2, real_inner_self_eq_norm_sq, hx]; ring

private lemma liftVec_inner_eq_one_sub_dist_sq {d : ℕ} {r2 : ℝ} (hr2 : r2 < (1 : ℝ) / 2)
    {x y : Space d} (hx : ‖x‖ ^ 2 = r2) (hy : ‖y‖ ^ 2 = r2) :
    ⟪liftVec r2 x, liftVec r2 y⟫ = 1 - dist x y ^ 2 := by
  rw [liftVec_inner hr2, dist_eq_norm, norm_sub_sq_real, hx, hy]; ring

private lemma liftVec_inner_eLast {d : ℕ} (r2 : ℝ) (x : Space d) :
    ⟪liftVec r2 x, eLast d⟫ = Real.sqrt (1 - 2 * r2) := by
  rw [real_inner_comm, eLast, EuclideanSpace.inner_single_left]
  simp only [liftVec, euclid_symm_apply, Fin.val_last, lt_self_iff_false, dif_neg,
    not_false_eq_true, one_mul, RCLike.conj_to_real]

private def IsConePolar {d : ℕ} (r2 : ℝ) (S : Finset (Space d)) : Prop :=
  ∀ w ∈ Submodule.span ℝ ((liftVec r2) '' (S : Set (Space d))),
    (∀ s ∈ S, 0 ≤ ⟪w, liftVec r2 s⟫) →
    0 ≤ ⟪w, eLast d⟫ ∧ (1 - 2 * r2) * ‖w‖ ^ 2 ≤ ⟪w, eLast d⟫ ^ 2

private lemma cone_polar_join_saturation {d : ℕ} {r2 : ℝ} {X A B : Finset (Space d)}
    (hr2 : r2 < (1 : ℝ) / 2)
    (hAX : A ⊆ X) (hBX : B ⊆ X) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hnorm : ∀ x ∈ X, ‖x‖ ^ 2 = r2)
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 1)
    (hjoin : ∀ a ∈ A, ∀ b ∈ B, dist a b = 1)
    (hdim : Module.finrank ℝ (Submodule.span ℝ ((liftVec r2) '' (A : Set (Space d)))) +
            Module.finrank ℝ (Submodule.span ℝ ((liftVec r2) '' (B : Set (Space d)))) = d + 1)
    (hpolA : IsConePolar r2 A) (hpolB : IsConePolar r2 B) :
    ∃ XA XB : Finset (Space d),
      XA.Nonempty ∧ XB.Nonempty ∧ Disjoint XA XB ∧ XA ∪ XB = X ∧
      ∀ a ∈ XA, ∀ b ∈ XB, dist a b = 1 := by
  let UA : Submodule ℝ (Space (d + 1)) := Submodule.span ℝ ((liftVec r2) '' (A : Set (Space d)))
  let UB : Submodule ℝ (Space (d + 1)) := Submodule.span ℝ ((liftVec r2) '' (B : Set (Space d)))
  have ht_pos : 0 < Real.sqrt (1 - 2 * r2) := Real.sqrt_pos.mpr (by linarith)
  have ht_sq : Real.sqrt (1 - 2 * r2) ^ 2 = 1 - 2 * r2 := Real.sq_sqrt (by linarith)
  have h12r2_pos : 0 < 1 - 2 * r2 := by linarith
  have hUA_UB_orth : ∀ u ∈ UA, ∀ v ∈ UB, ⟪u, v⟫ = 0 := by
    intro u hu v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨a, ha, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨b, hb, rfl⟩
        rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm a (hAX ha)) (hnorm b (hBX hb)),
          hjoin a ha b hb]; norm_num
      · simp
      · intro y1 y2 _ _ h1 h2; rw [inner_add_right, h1, h2, add_zero]
      · intro r y _ h1; rw [real_inner_smul_right, h1, mul_zero]
    · simp
    · intro x1 x2 _ _ h1 h2; rw [inner_add_left, h1, h2, add_zero]
    · intro r x _ h1; rw [real_inner_smul_left, h1, mul_zero]
  have hdisj_U : Disjoint UA UB := by
    rw [Submodule.disjoint_def]
    intro z hzA hzB; exact inner_self_eq_zero.mp (hUA_UB_orth z hzA z hzB)
  have hsup_top : UA ⊔ UB = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h := Submodule.finrank_sup_add_finrank_inf_eq UA UB
    rw [disjoint_iff.mp hdisj_U, finrank_bot, add_zero] at h
    rw [h, hdim, finrank_euclideanSpace_fin]
  have hdecomp : ∀ z : Space (d + 1), ∃ uA ∈ UA, ∃ uB ∈ UB, z = uA + uB := by
    intro z
    have hz : z ∈ UA ⊔ UB := hsup_top ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hz with ⟨uA, huA, uB, huB, hEq⟩
    exact ⟨uA, huA, uB, huB, hEq.symm⟩
  have hsplit_pt : ∀ p ∈ X, liftVec r2 p ∈ UA ∨ liftVec r2 p ∈ UB := by
    intro p hp
    obtain ⟨uA, huA, uB, huB, hpEq⟩ := hdecomp (liftVec r2 p)
    have hA_ge : ∀ a ∈ A, 0 ≤ ⟪uA, liftVec r2 a⟫ := by
      intro a ha
      have h0 : ⟪uB, liftVec r2 a⟫ = 0 := by
        rw [real_inner_comm]; exact hUA_UB_orth (liftVec r2 a) (Submodule.subset_span ⟨a, ha, rfl⟩) uB huB
      have hEq : ⟪uA, liftVec r2 a⟫ = ⟪liftVec r2 p, liftVec r2 a⟫ := by
        rw [hpEq, inner_add_left, h0, add_zero]
      rw [hEq, liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm p hp) (hnorm a (hAX ha))]
      have hd := hdiam p hp a (hAX ha)
      nlinarith [dist_nonneg (x := p) (y := a)]
    have hB_ge : ∀ b ∈ B, 0 ≤ ⟪uB, liftVec r2 b⟫ := by
      intro b hb
      have h0 : ⟪uA, liftVec r2 b⟫ = 0 :=
        hUA_UB_orth uA huA (liftVec r2 b) (Submodule.subset_span ⟨b, hb, rfl⟩)
      have hEq : ⟪uB, liftVec r2 b⟫ = ⟪liftVec r2 p, liftVec r2 b⟫ := by
        rw [hpEq, inner_add_left, h0, zero_add]
      rw [hEq, liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm p hp) (hnorm b (hBX hb))]
      have hd := hdiam p hp b (hBX hb)
      nlinarith [dist_nonneg (x := p) (y := b)]
    obtain ⟨hxA_nn, hnormA_le⟩ := hpolA uA huA hA_ge
    obtain ⟨hxB_nn, hnormB_le⟩ := hpolB uB huB hB_ge
    have hsum_e : ⟪uA, eLast d⟫ + ⟪uB, eLast d⟫ = Real.sqrt (1 - 2 * r2) := by
      rw [← inner_add_left, ← hpEq, liftVec_inner_eLast]
    have hnorm_sum : ‖uA‖ ^ 2 + ‖uB‖ ^ 2 = 1 := by
      have h1 : ‖liftVec r2 p‖ ^ 2 = 1 := liftVec_norm_sq hr2 (hnorm p hp)
      rw [hpEq, norm_add_sq_real, hUA_UB_orth uA huA uB huB] at h1
      linarith
    have hprod : ⟪uA, eLast d⟫ * ⟪uB, eLast d⟫ = 0 := by
      have hsq : (⟪uA, eLast d⟫ + ⟪uB, eLast d⟫) ^ 2 = 1 - 2 * r2 := by rw [hsum_e, ht_sq]
      nlinarith
    rcases mul_eq_zero.mp hprod with hA0 | hB0
    · rw [hA0] at hnormA_le
      have huA0 : uA = 0 := by
        have hle0 : ‖uA‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖uA‖]
        have h0 : ‖uA‖ = 0 := by nlinarith [norm_nonneg uA]
        exact norm_eq_zero.mp h0
      right
      rw [hpEq, huA0, zero_add]; exact huB
    · rw [hB0] at hnormB_le
      have huB0 : uB = 0 := by
        have hle0 : ‖uB‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖uB‖]
        have h0 : ‖uB‖ = 0 := by nlinarith [norm_nonneg uB]
        exact norm_eq_zero.mp h0
      left
      rw [hpEq, huB0, add_zero]; exact huA
  let XA : Finset (Space d) := X.filter (fun p => liftVec r2 p ∈ UA)
  let XB : Finset (Space d) := X.filter (fun p => liftVec r2 p ∈ UB)
  refine ⟨XA, XB, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hAne
    exact ⟨a, Finset.mem_filter.mpr ⟨hAX ha, Submodule.subset_span ⟨a, ha, rfl⟩⟩⟩
  · obtain ⟨b, hb⟩ := hBne
    exact ⟨b, Finset.mem_filter.mpr ⟨hBX hb, Submodule.subset_span ⟨b, hb, rfl⟩⟩⟩
  · rw [Finset.disjoint_left]
    intro p hpA hpB
    have hpX : p ∈ X := (Finset.mem_filter.mp hpA).1
    have h0 : liftVec r2 p = 0 :=
      (Submodule.disjoint_def.mp hdisj_U) (liftVec r2 p) (Finset.mem_filter.mp hpA).2 (Finset.mem_filter.mp hpB).2
    have h1 := liftVec_norm_sq hr2 (hnorm p hpX)
    rw [h0, norm_zero] at h1; norm_num at h1
  · ext p
    simp only [Finset.mem_union, XA, XB, Finset.mem_filter]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      rcases hsplit_pt p hp with hA | hB
      · exact Or.inl ⟨hp, hA⟩
      · exact Or.inr ⟨hp, hB⟩
  · intro a ha b hb
    have haX := (Finset.mem_filter.mp ha).1
    have hbX := (Finset.mem_filter.mp hb).1
    have horth := hUA_UB_orth (liftVec r2 a) (Finset.mem_filter.mp ha).2 (liftVec r2 b) (Finset.mem_filter.mp hb).2
    rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm a haX) (hnorm b hbX)] at horth
    nlinarith [dist_nonneg (x := a) (y := b)]

private lemma clique_lift_dim_and_conePolar {d : ℕ} {r2 : ℝ} {K : Finset (Space d)}
    (hr2 : r2 < (1 : ℝ) / 2)
    (hnorm : ∀ x ∈ K, ‖x‖ ^ 2 = r2)
    (hclique : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1) :
    Module.finrank ℝ (Submodule.span ℝ ((liftVec r2) '' (K : Set (Space d)))) = K.card ∧
    IsConePolar r2 K := by
  have horth : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ⟪liftVec r2 x, liftVec r2 y⟫ = 0 := by
    intro x hx y hy hne
    rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm x hx) (hnorm y hy), hclique x hx y hy hne]
    norm_num
  have hli : LinearIndependent ℝ (fun x : K => liftVec r2 x.1) := by
    rw [Fintype.linearIndependent_iff]
    intro α hα
    intro x
    have h0 : ⟪∑ y : K, α y • liftVec r2 y.1, liftVec r2 x.1⟫ = 0 := by rw [hα, inner_zero_left]
    rw [sum_inner] at h0
    rw [Finset.sum_eq_single x] at h0
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, liftVec_norm_sq hr2 (hnorm x.1 x.2),
        mul_one] at h0
      exact h0
    · intro y _ hyx
      rw [real_inner_smul_left, horth y.1 y.2 x.1 x.2 (fun h => hyx (Subtype.ext h)), mul_zero]
    · intro hxNot; exact False.elim (hxNot (Finset.mem_univ x))
  have hrange : Set.range (fun x : K => liftVec r2 x.1) = (liftVec r2) '' (K : Set (Space d)) := by
    ext z; simp [Set.mem_range, Set.mem_image]
  have hdim : Module.finrank ℝ (Submodule.span ℝ ((liftVec r2) '' (K : Set (Space d)))) = K.card := by
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_coe]
  refine ⟨hdim, ?_⟩
  intro w hw hge
  have hw_span : w ∈ Submodule.span ℝ (Set.range (fun x : K => liftVec r2 x.1)) := hrange ▸ hw
  rw [Submodule.mem_span_range_iff_exists_fun] at hw_span
  rcases hw_span with ⟨α, hα⟩
  have hα_eq : ∀ x : K, α x = ⟪w, liftVec r2 x.1⟫ := by
    intro x
    rw [← hα, sum_inner, Finset.sum_eq_single x]
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, liftVec_norm_sq hr2 (hnorm x.1 x.2), mul_one]
    · intro y _ hyx
      rw [real_inner_smul_left, horth y.1 y.2 x.1 x.2 (fun h => hyx (Subtype.ext h)), mul_zero]
    · intro hxNot; exact False.elim (hxNot (Finset.mem_univ x))
  have hα_nn : ∀ x : K, 0 ≤ α x := fun x => by rw [hα_eq x]; exact hge x.1 x.2
  have ht_nn : 0 ≤ Real.sqrt (1 - 2 * r2) := Real.sqrt_nonneg _
  have ht_sq : Real.sqrt (1 - 2 * r2) ^ 2 = 1 - 2 * r2 := Real.sq_sqrt (by linarith)
  have hwe : ⟪w, eLast d⟫ = (∑ x : K, α x) * Real.sqrt (1 - 2 * r2) := by
    rw [← hα, sum_inner, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [real_inner_smul_left, liftVec_inner_eLast]
  have hwnorm : ‖w‖ ^ 2 = ∑ x : K, (α x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← hα, sum_inner]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [real_inner_smul_left, inner_sum, Finset.sum_eq_single x]
    · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, liftVec_norm_sq hr2 (hnorm x.1 x.2)]
      ring
    · intro y _ hyx
      rw [real_inner_smul_right, horth x.1 x.2 y.1 y.2 (fun h => hyx (Subtype.ext h.symm)),
        mul_zero]
    · intro hxNot; exact False.elim (hxNot (Finset.mem_univ x))
  have hsum_sq_le : (∑ x : K, (α x) ^ 2) ≤ (∑ x : K, α x) ^ 2 := by
    have hsub : (∑ x : K, α x) ^ 2 - (∑ x : K, (α x) ^ 2) =
        ∑ x : K, ∑ y ∈ (Finset.univ : Finset K).erase x, α x * α y := by
      rw [sq, Finset.sum_mul]
      have h1 : (∑ x : K, α x * ∑ y : K, α y) =
          ∑ x : K, ((α x) ^ 2 + ∑ y ∈ (Finset.univ : Finset K).erase x, α x * α y) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ (fun y => α x * α y) (Finset.mem_univ x), sq]
      rw [h1, Finset.sum_add_distrib]; ring
    have hnn : 0 ≤ ∑ x : K, ∑ y ∈ (Finset.univ : Finset K).erase x, α x * α y :=
      Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ => mul_nonneg (hα_nn x) (hα_nn y)))
    linarith
  refine ⟨?_, ?_⟩
  · rw [hwe]; exact mul_nonneg (Finset.sum_nonneg (fun x _ => hα_nn x)) ht_nn
  · rw [hwe, hwnorm, mul_pow, ht_sq]
    nlinarith [show 0 ≤ 1 - 2 * r2 by linarith]

private lemma exists_c5_of_crit3_card5 {d : ℕ} {B : Finset (Space d)}
    (hcard : B.card = 5)
    (hdiam : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ 1)
    (hdeg2 : ∀ x ∈ B, (B.filter (fun y => dist x y = 1)).card = 2)
    (hcrit : IsCrit B 3) :
    ∃ b : Fin 5 → Space d,
      Function.Injective b ∧
      Finset.univ.image b = B ∧
      (∀ i : Fin 5, dist (b i) (b (i + 1)) = 1) ∧
      (∀ i : Fin 5, dist (b i) (b (i + 2)) < 1) := by
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v0, hv0⟩ := hBne
  obtain ⟨v1, v4, hv14, hN0⟩ := Finset.card_eq_two.mp (hdeg2 v0 hv0)
  have hv1_m : v1 ∈ B ∧ dist v0 v1 = 1 :=
    Finset.mem_filter.mp (hN0.symm ▸ Finset.mem_insert_self v1 _)
  have hv4_m : v4 ∈ B ∧ dist v0 v4 = 1 :=
    Finset.mem_filter.mp (hN0.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v4))
  have hv01 : v0 ≠ v1 := by intro h; rw [h] at hv1_m; simp at hv1_m
  have hv04 : v0 ≠ v4 := by intro h; rw [h] at hv4_m; simp at hv4_m
  
  have hv14_nadj : dist v1 v4 ≠ 1 := by
    intro hd14
    have hsub : ({v0, v1, v4} : Finset (Space d)) ⊂ B := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hv0
        · exact hv1_m.1
        · exact hv4_m.1
      · intro hEq
        have hc := congrArg Finset.card hEq
        have hc3 : ({v0, v1, v4} : Finset (Space d)).card ≤ 3 := by
          exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
        omega
    obtain ⟨c, hc⟩ := hcrit.2.2 {v0, v1, v4} hsub
    have h01 := hc ⟨v0, by simp⟩ ⟨v1, by simp⟩ hv1_m.2
    have h04 := hc ⟨v0, by simp⟩ ⟨v4, by simp⟩ hv4_m.2
    have h14 := hc ⟨v1, by simp⟩ ⟨v4, by simp⟩ hd14
    have := (c ⟨v0, by simp⟩).2
    have := (c ⟨v1, by simp⟩).2
    have := (c ⟨v4, by simp⟩).2
    have hne01 : (c ⟨v0, by simp⟩).1 ≠ (c ⟨v1, by simp⟩).1 := fun h => h01 (Fin.ext h)
    have hne04 : (c ⟨v0, by simp⟩).1 ≠ (c ⟨v4, by simp⟩).1 := fun h => h04 (Fin.ext h)
    have hne14 : (c ⟨v1, by simp⟩).1 ≠ (c ⟨v4, by simp⟩).1 := fun h => h14 (Fin.ext h)
    omega
  
  have hv0_N1 : v0 ∈ B.filter (fun y => dist v1 y = 1) :=
    Finset.mem_filter.mpr ⟨hv0, by rw [dist_comm]; exact hv1_m.2⟩
  have hN1_er : ((B.filter (fun y => dist v1 y = 1)).erase v0).card = 1 := by
    rw [Finset.card_erase_of_mem hv0_N1, hdeg2 v1 hv1_m.1]
  obtain ⟨v2, hv2_eq⟩ := Finset.card_eq_one.mp hN1_er
  have hv2_er : v2 ∈ (B.filter (fun y => dist v1 y = 1)).erase v0 := hv2_eq ▸ Finset.mem_singleton_self v2
  have hv20 : v2 ≠ v0 := (Finset.mem_erase.mp hv2_er).1
  have hv2_m : v2 ∈ B ∧ dist v1 v2 = 1 := Finset.mem_filter.mp (Finset.mem_erase.mp hv2_er).2
  have hv21 : v2 ≠ v1 := by intro h; rw [h] at hv2_m; simp at hv2_m
  have hv24 : v2 ≠ v4 := fun h => hv14_nadj (h ▸ hv2_m.2)
  have hv02_nadj : dist v0 v2 ≠ 1 := by
    intro hd02
    have hm : v2 ∈ ({v1, v4} : Finset (Space d)) := hN0 ▸ Finset.mem_filter.mpr ⟨hv2_m.1, hd02⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · exact hv21 h
    · exact hv24 h
  
  have hv0_N4 : v0 ∈ B.filter (fun y => dist v4 y = 1) :=
    Finset.mem_filter.mpr ⟨hv0, by rw [dist_comm]; exact hv4_m.2⟩
  have hN4_er : ((B.filter (fun y => dist v4 y = 1)).erase v0).card = 1 := by
    rw [Finset.card_erase_of_mem hv0_N4, hdeg2 v4 hv4_m.1]
  obtain ⟨v3, hv3_eq⟩ := Finset.card_eq_one.mp hN4_er
  have hv3_er : v3 ∈ (B.filter (fun y => dist v4 y = 1)).erase v0 := hv3_eq ▸ Finset.mem_singleton_self v3
  have hv30 : v3 ≠ v0 := (Finset.mem_erase.mp hv3_er).1
  have hv3_m : v3 ∈ B ∧ dist v4 v3 = 1 := Finset.mem_filter.mp (Finset.mem_erase.mp hv3_er).2
  have hv34 : v3 ≠ v4 := by intro h; rw [h] at hv3_m; simp at hv3_m
  have hv31 : v3 ≠ v1 := fun h => hv14_nadj (by rw [dist_comm, ← h]; exact hv3_m.2)
  have hv03_nadj : dist v0 v3 ≠ 1 := by
    intro hd03
    have hm : v3 ∈ ({v1, v4} : Finset (Space d)) := hN0 ▸ Finset.mem_filter.mpr ⟨hv3_m.1, hd03⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · exact hv31 h
    · exact hv34 h
  
  have hv32 : v3 ≠ v2 := by
    intro hEq
    subst hEq
    
    have hsub : ({v0, v1, v3, v4} : Finset (Space d)) ⊂ B := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact hv0
        · exact hv1_m.1
        · exact hv3_m.1
        · exact hv4_m.1
      · intro hEqB
        have hc := congrArg Finset.card hEqB
        have hc4 : ({v0, v1, v3, v4} : Finset (Space d)).card ≤ 4 := by
          exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
            ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)))
        omega
    obtain ⟨w, hwB, hwnot⟩ := Finset.exists_of_ssubset hsub
    have hw_deg : (B.filter (fun y => dist w y = 1)).card = 2 := hdeg2 w hwB
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (B.filter (fun y => dist w y = 1)).card)
    have huB := (Finset.mem_filter.mp hu).1
    have hdwu := (Finset.mem_filter.mp hu).2
    have hwu : w ≠ u := by intro h; rw [h] at hdwu; simp at hdwu
    have hB_eq : B = insert w {v0, v1, v3, v4} := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        by_contra hnot
        have : ({w, v0, v1, v3, v4} : Finset (Space d)) ⊆ B := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl | rfl
          · exact hwB
          · exact hv0
          · exact hv1_m.1
          · exact hv3_m.1
          · exact hv4_m.1
        have hcard5 : ({w, v0, v1, v3, v4} : Finset (Space d)).card = 5 := by
          have hw0 : w ≠ v0 := fun h => hwnot (h ▸ by simp)
          have hw1 : w ≠ v1 := fun h => hwnot (h ▸ by simp)
          have hw3 : w ≠ v3 := fun h => hwnot (h ▸ by simp)
          have hw4 : w ≠ v4 := fun h => hwnot (h ▸ by simp)
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hv34]
          · simp [hv31.symm, hv14]
          · simp [hv01, hv30.symm, hv04]
          · simp [hw0, hw1, hw3, hw4]
        have hEq5 := Finset.eq_of_subset_of_card_le this (by omega)
        exact hnot (hEq5 ▸ hz)
      · rw [Finset.card_insert_of_notMem hwnot]
        have hcard4 : ({v0, v1, v3, v4} : Finset (Space d)).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hv34]
          · simp [hv31.symm, hv14]
          · simp [hv01, hv30.symm, hv04]
        omega
    have hu_in4 : u ∈ ({v0, v1, v3, v4} : Finset (Space d)) := by
      have hu' : u ∈ insert w {v0, v1, v3, v4} := hB_eq ▸ huB
      exact (Finset.mem_insert.mp hu').resolve_left hwu.symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in4
    rcases hu_in4 with h | h | h | h
    · rw [h] at hdwu
      have hwN0 : w ∈ ({v1, v4} : Finset (Space d)) :=
        hN0 ▸ Finset.mem_filter.mpr ⟨hwB, by rw [dist_comm]; exact hdwu⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwN0
      rcases hwN0 with rfl | rfl <;> exact hwnot (by simp)
    · rw [h] at hdwu
      have hwN1 : w ∈ (B.filter (fun y => dist v1 y = 1)).erase v0 :=
        Finset.mem_erase.mpr ⟨fun h' => hwnot (h' ▸ by simp),
          Finset.mem_filter.mpr ⟨hwB, by rw [dist_comm]; exact hdwu⟩⟩
      rw [hv2_eq, Finset.mem_singleton] at hwN1
      exact hwnot (hwN1 ▸ by simp)
    · rw [h] at hdwu
      have hN3_sub : ({v1, v4} : Finset (Space d)) ⊆ B.filter (fun y => dist v3 y = 1) := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hv1_m.1, by rw [dist_comm]; exact hv2_m.2⟩
        · exact Finset.mem_filter.mpr ⟨hv4_m.1, by rw [dist_comm]; exact hv3_m.2⟩
      have hN3_eq : ({v1, v4} : Finset (Space d)) = B.filter (fun y => dist v3 y = 1) :=
        Finset.eq_of_subset_of_card_le hN3_sub (by rw [Finset.card_pair hv14, hdeg2 v3 hv3_m.1])
      have hwN3 : w ∈ ({v1, v4} : Finset (Space d)) :=
        hN3_eq.symm ▸ Finset.mem_filter.mpr ⟨hwB, by rw [dist_comm]; exact hdwu⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwN3
      rcases hwN3 with rfl | rfl <;> exact hwnot (by simp)
    · rw [h] at hdwu
      have hwN4 : w ∈ (B.filter (fun y => dist v4 y = 1)).erase v0 :=
        Finset.mem_erase.mpr ⟨fun h' => hwnot (h' ▸ by simp),
          Finset.mem_filter.mpr ⟨hwB, by rw [dist_comm]; exact hdwu⟩⟩
      rw [hv3_eq, Finset.mem_singleton] at hwN4
      exact hwnot (hwN4 ▸ by simp)
  
  let b : Fin 5 → Space d := ![v0, v1, v2, v3, v4]
  have hinj : Function.Injective b := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [b] at hij ⊢
    all_goals first
      | exact hv01 hij | exact hv20 hij.symm | exact hv30 hij.symm | exact hv04 hij
      | exact hv01 hij.symm | exact hv21 hij.symm | exact hv31 hij.symm | exact hv14 hij
      | exact hv20 hij | exact hv21 hij | exact hv32 hij.symm | exact hv24 hij
      | exact hv30 hij | exact hv31 hij | exact hv32 hij | exact hv34 hij
      | exact hv04 hij.symm | exact hv14 hij.symm | exact hv24 hij.symm | exact hv34 hij.symm
  have himg_sub : Finset.univ.image b ⊆ B := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨i, -, rfl⟩
    fin_cases i
    · exact hv0
    · exact hv1_m.1
    · exact hv2_m.1
    · exact hv3_m.1
    · exact hv4_m.1
  have himg_eq : Finset.univ.image b = B := by
    apply Finset.eq_of_subset_of_card_le himg_sub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hcard]
  
  have hv24_nadj : dist v2 v4 ≠ 1 := by
    intro hd24
    have hm : v2 ∈ (B.filter (fun y => dist v4 y = 1)).erase v0 :=
      Finset.mem_erase.mpr ⟨hv20, Finset.mem_filter.mpr ⟨hv2_m.1, by rw [dist_comm]; exact hd24⟩⟩
    rw [hv3_eq, Finset.mem_singleton] at hm
    exact hv32 hm.symm
  have hv13_nadj : dist v1 v3 ≠ 1 := by
    intro hd13
    have hm : v3 ∈ (B.filter (fun y => dist v1 y = 1)).erase v0 :=
      Finset.mem_erase.mpr ⟨hv30, Finset.mem_filter.mpr ⟨hv3_m.1, hd13⟩⟩
    rw [hv2_eq, Finset.mem_singleton] at hm
    exact hv32 hm
  have hv23_adj : dist v2 v3 = 1 := by
    have hv1_N2 : v1 ∈ B.filter (fun y => dist v2 y = 1) :=
      Finset.mem_filter.mpr ⟨hv1_m.1, by rw [dist_comm]; exact hv2_m.2⟩
    have hN2_er : ((B.filter (fun y => dist v2 y = 1)).erase v1).card = 1 := by
      rw [Finset.card_erase_of_mem hv1_N2, hdeg2 v2 hv2_m.1]
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hN2_er
    have hw_er : w ∈ (B.filter (fun y => dist v2 y = 1)).erase v1 := hw_eq ▸ Finset.mem_singleton_self w
    have hw1 : w ≠ v1 := (Finset.mem_erase.mp hw_er).1
    have hw_m : w ∈ B ∧ dist v2 w = 1 := Finset.mem_filter.mp (Finset.mem_erase.mp hw_er).2
    have hw_in : w ∈ Finset.univ.image b := himg_eq.symm ▸ hw_m.1
    rcases Finset.mem_image.mp hw_in with ⟨i, -, rfl⟩
    fin_cases i
    · exact False.elim (hv02_nadj (by rw [dist_comm]; exact hw_m.2))
    · exact False.elim (hw1 rfl)
    · simp [b] at hw_m
    · exact hw_m.2
    · exact False.elim (hv24_nadj hw_m.2)
  refine ⟨b, hinj, himg_eq, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hv1_m.2
    · exact hv2_m.2
    · exact hv23_adj
    · rw [dist_comm]; exact hv3_m.2
    · rw [dist_comm]; exact hv4_m.2
  · intro i
    fin_cases i
    · exact lt_of_le_of_ne (hdiam v0 hv0 v2 hv2_m.1) hv02_nadj
    · exact lt_of_le_of_ne (hdiam v1 hv1_m.1 v3 hv3_m.1) hv13_nadj
    · exact lt_of_le_of_ne (hdiam v2 hv2_m.1 v4 hv4_m.1) hv24_nadj
    · exact lt_of_le_of_ne (hdiam v3 hv3_m.1 v0 hv0) (fun h => hv03_nadj (by rw [dist_comm]; exact h))
    · exact lt_of_le_of_ne (hdiam v4 hv4_m.1 v1 hv1_m.1) (fun h => hv14_nadj (by rw [dist_comm]; exact h))

private lemma crit3_deg2_card_ne_four {d : ℕ} {B : Finset (Space d)}
    (hB4 : B.card = 4)
    (hB_deg2 : ∀ x ∈ B, (B.filter (fun y => dist x y = 1)).card = 2)
    (hcritB : IsCrit B 3) : False := by
  obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  obtain ⟨v1, v2, hv12, hN0⟩ := Finset.card_eq_two.mp (hB_deg2 v0 hv0)
  have hv1_m : v1 ∈ B ∧ dist v0 v1 = 1 :=
    Finset.mem_filter.mp (hN0.symm ▸ Finset.mem_insert_self v1 _)
  have hv2_m : v2 ∈ B ∧ dist v0 v2 = 1 :=
    Finset.mem_filter.mp (hN0.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v2))
  have hv01 : v0 ≠ v1 := by intro h; rw [h] at hv1_m; simp at hv1_m
  have hv02 : v0 ≠ v2 := by intro h; rw [h] at hv2_m; simp at hv2_m
  have hsub3 : ({v0, v1, v2} : Finset (Space d)) ⊂ B := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hv0
      · exact hv1_m.1
      · exact hv2_m.1
    · intro hEq
      have hc := congrArg Finset.card hEq
      have hc3 : ({v0, v1, v2} : Finset (Space d)).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
      omega
  obtain ⟨v3, hv3B, hv3not⟩ := Finset.exists_of_ssubset hsub3
  have hv30 : v3 ≠ v0 := fun h => hv3not (h ▸ by simp)
  have hv31 : v3 ≠ v1 := fun h => hv3not (h ▸ by simp)
  have hv32 : v3 ≠ v2 := fun h => hv3not (h ▸ by simp)
  have hBeq : B = {v3, v0, v1, v2} := by
    have hsub4 : ({v3, v0, v1, v2} : Finset (Space d)) ⊆ B := by
      intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact hv3B
      · exact hv0
      · exact hv1_m.1
      · exact hv2_m.1
    have hc4 : ({v3, v0, v1, v2} : Finset (Space d)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hv12]
      · simp [hv01, hv02]
      · simp [hv30, hv31, hv32]
    exact (Finset.eq_of_subset_of_card_le hsub4 (by omega)).symm
  have hv03_nadj : dist v0 v3 ≠ 1 := by
    intro hd
    have hm : v3 ∈ ({v1, v2} : Finset (Space d)) := hN0 ▸ Finset.mem_filter.mpr ⟨hv3B, hd⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> exact hv3not (by simp)
  have hv12_nadj : dist v1 v2 ≠ 1 := by
    intro hd12
    have hN1_sub : ({v0, v2} : Finset (Space d)) ⊆ B.filter (fun y => dist v1 y = 1) := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hv0, by rw [dist_comm]; exact hv1_m.2⟩
      · exact Finset.mem_filter.mpr ⟨hv2_m.1, hd12⟩
    have hN1_eq := Finset.eq_of_subset_of_card_le hN1_sub (by rw [Finset.card_pair hv02, hB_deg2 v1 hv1_m.1])
    have hN3_sub : B.filter (fun y => dist v3 y = 1) ⊆ {v2} := by
      intro z hz
      have hzB := (Finset.mem_filter.mp hz).1
      have hdz := (Finset.mem_filter.mp hz).2
      have hz4 : z ∈ ({v3, v0, v1, v2} : Finset (Space d)) := hBeq ▸ hzB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz4
      rcases hz4 with h | h | h | h
      · rw [h] at hdz; simp at hdz
      · rw [h] at hdz; exact False.elim (hv03_nadj (by rw [dist_comm]; exact hdz))
      · rw [h] at hdz
        have : v3 ∈ ({v0, v2} : Finset (Space d)) :=
          hN1_eq.symm ▸ Finset.mem_filter.mpr ⟨hv3B, by rw [dist_comm]; exact hdz⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> exact False.elim (hv3not (by simp))
      · rw [h]; exact Finset.mem_singleton_self v2
    have hle1 := Finset.card_le_card hN3_sub
    rw [hB_deg2 v3 hv3B, Finset.card_singleton] at hle1; omega
  apply hcritB.2.1
  refine ⟨fun x => if x.1 = v0 ∨ x.1 = v3 then ⟨0, by omega⟩ else ⟨1, by omega⟩, ?_⟩
  intro u v hd
  by_cases hu : u.1 = v0 ∨ u.1 = v3 <;> by_cases hv : v.1 = v0 ∨ v.1 = v3
  · exfalso
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · rw [hu, hv] at hd; simp at hd
    · rw [hu, hv] at hd; exact hv03_nadj hd
    · rw [hu, hv, dist_comm] at hd; exact hv03_nadj hd
    · rw [hu, hv] at hd; simp at hd
  · simp [hu, hv]
  · simp [hu, hv]
  · exfalso
    have hu4 : u.1 ∈ ({v3, v0, v1, v2} : Finset (Space d)) := hBeq ▸ u.2
    have hv4 : v.1 ∈ ({v3, v0, v1, v2} : Finset (Space d)) := hBeq ▸ v.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu4 hv4
    have hu12 : u.1 = v1 ∨ u.1 = v2 := by
      rcases hu4 with h | h | h | h
      · exact False.elim (hu (Or.inr h))
      · exact False.elim (hu (Or.inl h))
      · exact Or.inl h
      · exact Or.inr h
    have hv12' : v.1 = v1 ∨ v.1 = v2 := by
      rcases hv4 with h | h | h | h
      · exact False.elim (hv (Or.inr h))
      · exact False.elim (hv (Or.inl h))
      · exact Or.inl h
      · exact Or.inr h
    rcases hu12 with hu12 | hu12 <;> rcases hv12' with hv12' | hv12'
    · rw [hu12, hv12'] at hd; simp at hd
    · rw [hu12, hv12'] at hd; exact hv12_nadj hd
    · rw [hu12, hv12', dist_comm] at hd; exact hv12_nadj hd
    · rw [hu12, hv12'] at hd; simp at hd

private lemma crit3_deg2_card_ne_six {d : ℕ} {B : Finset (Space d)}
    (hB6 : B.card = 6)
    (hB_deg2 : ∀ x ∈ B, (B.filter (fun y => dist x y = 1)).card = 2)
    (hcritB : IsCrit B 3) : False := by
  have hnotri : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, dist x y = 1 → dist y z = 1 → dist x z ≠ 1 := by
    intro x hx y hy z hz hxy hyz hxz
    have hsub : ({x, y, z} : Finset (Space d)) ⊂ B := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact hx
        · exact hy
        · exact hz
      · intro hEq
        have hc := congrArg Finset.card hEq
        have hc3 : ({x, y, z} : Finset (Space d)).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
        omega
    obtain ⟨c, hc⟩ := hcritB.2.2 {x, y, z} hsub
    have c1 := hc ⟨x, by simp⟩ ⟨y, by simp⟩ hxy
    have c2 := hc ⟨y, by simp⟩ ⟨z, by simp⟩ hyz
    have c3 := hc ⟨x, by simp⟩ ⟨z, by simp⟩ hxz
    have := (c ⟨x, by simp⟩).2
    have := (c ⟨y, by simp⟩).2
    have := (c ⟨z, by simp⟩).2
    have n1 : (c ⟨x, by simp⟩).1 ≠ (c ⟨y, by simp⟩).1 := fun h => c1 (Fin.ext h)
    have n2 : (c ⟨y, by simp⟩).1 ≠ (c ⟨z, by simp⟩).1 := fun h => c2 (Fin.ext h)
    have n3 : (c ⟨x, by simp⟩).1 ≠ (c ⟨z, by simp⟩).1 := fun h => c3 (Fin.ext h)
    omega
  obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  obtain ⟨v1, v5, hv15, hN0⟩ := Finset.card_eq_two.mp (hB_deg2 v0 hv0)
  have hv1_m : v1 ∈ B ∧ dist v0 v1 = 1 :=
    Finset.mem_filter.mp (hN0.symm ▸ Finset.mem_insert_self v1 _)
  have hv5_m : v5 ∈ B ∧ dist v0 v5 = 1 :=
    Finset.mem_filter.mp (hN0.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v5))
  have hv01 : v0 ≠ v1 := by intro h; rw [h] at hv1_m; simp at hv1_m
  have hv05 : v0 ≠ v5 := by intro h; rw [h] at hv5_m; simp at hv5_m
  have hv15_nadj : dist v1 v5 ≠ 1 :=
    hnotri v1 hv1_m.1 v0 hv0 v5 hv5_m.1 (by rw [dist_comm]; exact hv1_m.2) hv5_m.2
  have hv0_N1 : v0 ∈ B.filter (fun y => dist v1 y = 1) := Finset.mem_filter.mpr ⟨hv0, by rw [dist_comm]; exact hv1_m.2⟩
  obtain ⟨v2, hv2_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hv0_N1, hB_deg2 v1 hv1_m.1])
  have hv2_er : v2 ∈ (B.filter (fun y => dist v1 y = 1)).erase v0 := hv2_eq ▸ Finset.mem_singleton_self v2
  have hv20 : v2 ≠ v0 := (Finset.mem_erase.mp hv2_er).1
  have hv2_m : v2 ∈ B ∧ dist v1 v2 = 1 := Finset.mem_filter.mp (Finset.mem_erase.mp hv2_er).2
  have hv21 : v2 ≠ v1 := by intro h; rw [h] at hv2_m; simp at hv2_m
  have hv25 : v2 ≠ v5 := fun h => hv15_nadj (h ▸ hv2_m.2)
  have hv02_nadj : dist v0 v2 ≠ 1 := fun hd => by
    have hm : v2 ∈ ({v1, v5} : Finset (Space d)) := hN0 ▸ Finset.mem_filter.mpr ⟨hv2_m.1, hd⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · exact hv21 h
    · exact hv25 h
  have hv0_N5 : v0 ∈ B.filter (fun y => dist v5 y = 1) := Finset.mem_filter.mpr ⟨hv0, by rw [dist_comm]; exact hv5_m.2⟩
  obtain ⟨v4, hv4_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hv0_N5, hB_deg2 v5 hv5_m.1])
  have hv4_er : v4 ∈ (B.filter (fun y => dist v5 y = 1)).erase v0 := hv4_eq ▸ Finset.mem_singleton_self v4
  have hv40 : v4 ≠ v0 := (Finset.mem_erase.mp hv4_er).1
  have hv4_m : v4 ∈ B ∧ dist v5 v4 = 1 := Finset.mem_filter.mp (Finset.mem_erase.mp hv4_er).2
  have hv45 : v4 ≠ v5 := by intro h; rw [h] at hv4_m; simp at hv4_m
  have hv41 : v4 ≠ v1 := fun h => hv15_nadj (by rw [dist_comm, ← h]; exact hv4_m.2)
  have hv04_nadj : dist v0 v4 ≠ 1 := fun hd => by
    have hm : v4 ∈ ({v1, v5} : Finset (Space d)) := hN0 ▸ Finset.mem_filter.mpr ⟨hv4_m.1, hd⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · exact hv41 h
    · exact hv45 h
  have hv42 : v4 ≠ v2 := by
    intro hEq; subst hEq
    let C4 : Finset (Space d) := {v0, v1, v4, v5}
    have hC4_sub : C4 ⊆ B := by
      intro z hz; simp only [C4, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hv0
      · exact hv1_m.1
      · exact hv4_m.1
      · exact hv5_m.1
    have hC4_card : C4.card = 4 := by
      simp only [C4]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hv45]
      · simp [hv41.symm, hv15]
      · simp [hv01, hv40.symm, hv05]
    have hRest_card : (B \ C4).card = 2 := by
      have := Finset.card_sdiff_add_card_eq_card hC4_sub; omega
    obtain ⟨u, huRest⟩ := Finset.card_pos.mp (by omega : 0 < (B \ C4).card)
    have huB := (Finset.mem_sdiff.mp huRest).1
    have hunot := (Finset.mem_sdiff.mp huRest).2
    have hNu_sub : B.filter (fun y => dist u y = 1) ⊆ (B \ C4).erase u := by
      intro w hw
      have hwB := (Finset.mem_filter.mp hw).1
      have hduw := (Finset.mem_filter.mp hw).2
      have hwu : w ≠ u := by intro h; rw [h] at hduw; simp at hduw
      refine Finset.mem_erase.mpr ⟨hwu, Finset.mem_sdiff.mpr ⟨hwB, ?_⟩⟩
      intro hwC4
      simp only [C4, Finset.mem_insert, Finset.mem_singleton] at hwC4
      rcases hwC4 with h | h | h | h
      · rw [h] at hduw
        have hm : u ∈ ({v1, v5} : Finset (Space d)) :=
          hN0 ▸ Finset.mem_filter.mpr ⟨huB, by rw [dist_comm]; exact hduw⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> exact hunot (by simp [C4])
      · rw [h] at hduw
        have hm : u ∈ (B.filter (fun y => dist v1 y = 1)).erase v0 :=
          Finset.mem_erase.mpr ⟨fun h' => hunot (h' ▸ by simp [C4]),
            Finset.mem_filter.mpr ⟨huB, by rw [dist_comm]; exact hduw⟩⟩
        rw [hv2_eq, Finset.mem_singleton] at hm
        exact hunot (hm ▸ by simp [C4])
      · rw [h] at hduw
        have hN4_sub : ({v1, v5} : Finset (Space d)) ⊆ B.filter (fun y => dist v4 y = 1) := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hv1_m.1, by rw [dist_comm]; exact hv2_m.2⟩
          · exact Finset.mem_filter.mpr ⟨hv5_m.1, by rw [dist_comm]; exact hv4_m.2⟩
        have hN4_eq := Finset.eq_of_subset_of_card_le hN4_sub (by rw [Finset.card_pair hv15, hB_deg2 v4 hv4_m.1])
        have hm : u ∈ ({v1, v5} : Finset (Space d)) :=
          hN4_eq.symm ▸ Finset.mem_filter.mpr ⟨huB, by rw [dist_comm]; exact hduw⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> exact hunot (by simp [C4])
      · rw [h] at hduw
        have hm : u ∈ (B.filter (fun y => dist v5 y = 1)).erase v0 :=
          Finset.mem_erase.mpr ⟨fun h' => hunot (h' ▸ by simp [C4]),
            Finset.mem_filter.mpr ⟨huB, by rw [dist_comm]; exact hduw⟩⟩
        rw [hv4_eq, Finset.mem_singleton] at hm
        exact hunot (hm ▸ by simp [C4])
    have hle1 := Finset.card_le_card hNu_sub
    rw [hB_deg2 u huB, Finset.card_erase_of_mem huRest, hRest_card] at hle1
    omega
  have hv24_nadj : dist v2 v4 ≠ 1 := by
    intro hd24
    let C5 : Finset (Space d) := {v0, v1, v2, v4, v5}
    have hC5_sub : C5 ⊆ B := by
      intro z hz; simp only [C5, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact hv0
      · exact hv1_m.1
      · exact hv2_m.1
      · exact hv4_m.1
      · exact hv5_m.1
    have hC5_card : C5.card = 5 := by
      simp only [C5]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hv45]
      · simp [hv42.symm, hv25]
      · simp [hv21.symm, hv41.symm, hv15]
      · simp [hv01, hv20.symm, hv40.symm, hv05]
    have hC5_ss : C5 ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨hC5_sub, fun h => by rw [h, hB6] at hC5_card; omega⟩
    obtain ⟨c, hc⟩ := hcritB.2.2 C5 hC5_ss
    have c01 := hc ⟨v0, by simp [C5]⟩ ⟨v1, by simp [C5]⟩ hv1_m.2
    have c12 := hc ⟨v1, by simp [C5]⟩ ⟨v2, by simp [C5]⟩ hv2_m.2
    have c24 := hc ⟨v2, by simp [C5]⟩ ⟨v4, by simp [C5]⟩ hd24
    have c45 := hc ⟨v4, by simp [C5]⟩ ⟨v5, by simp [C5]⟩ (by rw [dist_comm]; exact hv4_m.2)
    have c50 := hc ⟨v5, by simp [C5]⟩ ⟨v0, by simp [C5]⟩ (by rw [dist_comm]; exact hv5_m.2)
    have := (c ⟨v0, by simp [C5]⟩).2; have := (c ⟨v1, by simp [C5]⟩).2
    have := (c ⟨v2, by simp [C5]⟩).2; have := (c ⟨v4, by simp [C5]⟩).2
    have := (c ⟨v5, by simp [C5]⟩).2
    have n01 : (c ⟨v0, by simp [C5]⟩).1 ≠ (c ⟨v1, by simp [C5]⟩).1 := fun h => c01 (Fin.ext h)
    have n12 : (c ⟨v1, by simp [C5]⟩).1 ≠ (c ⟨v2, by simp [C5]⟩).1 := fun h => c12 (Fin.ext h)
    have n24 : (c ⟨v2, by simp [C5]⟩).1 ≠ (c ⟨v4, by simp [C5]⟩).1 := fun h => c24 (Fin.ext h)
    have n45 : (c ⟨v4, by simp [C5]⟩).1 ≠ (c ⟨v5, by simp [C5]⟩).1 := fun h => c45 (Fin.ext h)
    have n50 : (c ⟨v5, by simp [C5]⟩).1 ≠ (c ⟨v0, by simp [C5]⟩).1 := fun h => c50 (Fin.ext h)
    omega
  let S5 : Finset (Space d) := {v0, v1, v2, v4, v5}
  have hS5_sub : S5 ⊆ B := by
    intro z hz; simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact hv0
    · exact hv1_m.1
    · exact hv2_m.1
    · exact hv4_m.1
    · exact hv5_m.1
  have hS5_card : S5.card = 5 := by
    simp only [S5]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hv45]
    · simp [hv42.symm, hv25]
    · simp [hv21.symm, hv41.symm, hv15]
    · simp [hv01, hv20.symm, hv40.symm, hv05]
  have hRest1 : (B \ S5).card = 1 := by
    have := Finset.card_sdiff_add_card_eq_card hS5_sub; omega
  obtain ⟨v3, hv3_eq⟩ := Finset.card_eq_one.mp hRest1
  have hv3_sdiff : v3 ∈ B \ S5 := hv3_eq ▸ Finset.mem_singleton_self v3
  have hv3B : v3 ∈ B := (Finset.mem_sdiff.mp hv3_sdiff).1
  have hv3not : v3 ∉ S5 := (Finset.mem_sdiff.mp hv3_sdiff).2
  have hBeq : B = insert v3 S5 := by
    have hU : (B \ S5) ∪ S5 = B := Finset.sdiff_union_of_subset hS5_sub
    rw [hv3_eq, Finset.singleton_union] at hU; exact hU.symm
  have hv13_nadj : dist v1 v3 ≠ 1 := fun hd => by
    have hm : v3 ∈ (B.filter (fun y => dist v1 y = 1)).erase v0 :=
      Finset.mem_erase.mpr ⟨fun h => hv3not (h ▸ by simp [S5]), Finset.mem_filter.mpr ⟨hv3B, hd⟩⟩
    rw [hv2_eq, Finset.mem_singleton] at hm; exact hv3not (hm ▸ by simp [S5])
  have hv53_nadj : dist v5 v3 ≠ 1 := fun hd => by
    have hm : v3 ∈ (B.filter (fun y => dist v5 y = 1)).erase v0 :=
      Finset.mem_erase.mpr ⟨fun h => hv3not (h ▸ by simp [S5]), Finset.mem_filter.mpr ⟨hv3B, hd⟩⟩
    rw [hv4_eq, Finset.mem_singleton] at hm; exact hv3not (hm ▸ by simp [S5])
  apply hcritB.2.1
  refine ⟨fun x => if x.1 = v0 ∨ x.1 = v2 ∨ x.1 = v4 then ⟨0, by omega⟩ else ⟨1, by omega⟩, ?_⟩
  intro u v hd
  by_cases hu : u.1 = v0 ∨ u.1 = v2 ∨ u.1 = v4 <;> by_cases hv : v.1 = v0 ∨ v.1 = v2 ∨ v.1 = v4
  · exfalso
    rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv
    · rw [hu, hv] at hd; simp at hd
    · rw [hu, hv] at hd; exact hv02_nadj hd
    · rw [hu, hv] at hd; exact hv04_nadj hd
    · rw [hu, hv, dist_comm] at hd; exact hv02_nadj hd
    · rw [hu, hv] at hd; simp at hd
    · rw [hu, hv] at hd; exact hv24_nadj hd
    · rw [hu, hv, dist_comm] at hd; exact hv04_nadj hd
    · rw [hu, hv, dist_comm] at hd; exact hv24_nadj hd
    · rw [hu, hv] at hd; simp at hd
  · simp [hu, hv]
  · simp [hu, hv]
  · exfalso
    have hu6 : u.1 ∈ insert v3 S5 := hBeq ▸ u.2
    have hv6 : v.1 ∈ insert v3 S5 := hBeq ▸ v.2
    simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hu6 hv6
    have hu135 : u.1 = v1 ∨ u.1 = v3 ∨ u.1 = v5 := by
      rcases hu6 with h | h | h | h | h | h
      · exact Or.inr (Or.inl h)
      · exact False.elim (hu (Or.inl h))
      · exact Or.inl h
      · exact False.elim (hu (Or.inr (Or.inl h)))
      · exact False.elim (hu (Or.inr (Or.inr h)))
      · exact Or.inr (Or.inr h)
    have hv135 : v.1 = v1 ∨ v.1 = v3 ∨ v.1 = v5 := by
      rcases hv6 with h | h | h | h | h | h
      · exact Or.inr (Or.inl h)
      · exact False.elim (hv (Or.inl h))
      · exact Or.inl h
      · exact False.elim (hv (Or.inr (Or.inl h)))
      · exact False.elim (hv (Or.inr (Or.inr h)))
      · exact Or.inr (Or.inr h)
    rcases hu135 with hu' | hu' | hu' <;> rcases hv135 with hv' | hv' | hv'
    · rw [hu', hv'] at hd; simp at hd
    · rw [hu', hv'] at hd; exact hv13_nadj hd
    · rw [hu', hv'] at hd; exact hv15_nadj hd
    · rw [hu', hv', dist_comm] at hd; exact hv13_nadj hd
    · rw [hu', hv'] at hd; simp at hd
    · rw [hu', hv', dist_comm] at hd; exact hv53_nadj hd
    · rw [hu', hv', dist_comm] at hd; exact hv15_nadj hd
    · rw [hu', hv'] at hd; exact hv53_nadj hd
    · rw [hu', hv'] at hd; simp at hd

private lemma mk3_lift_dim_and_conePolar {d : ℕ} {r2 : ℝ} {v : Fin 7 → Space d}
    (hr2 : r2 < (1 : ℝ) / 2)
    (hnorm : ∀ i : Fin 7, ‖v i‖ ^ 2 = r2)
    (he03 : dist (v 0) (v 3) = 1) (he04 : dist (v 0) (v 4) = 1) (he06 : dist (v 0) (v 6) = 1)
    (he13 : dist (v 1) (v 3) = 1) (he15 : dist (v 1) (v 5) = 1) (he16 : dist (v 1) (v 6) = 1)
    (he24 : dist (v 2) (v 4) = 1) (he25 : dist (v 2) (v 5) = 1) (he26 : dist (v 2) (v 6) = 1)
    (he34 : dist (v 3) (v 4) = 1) (he35 : dist (v 3) (v 5) = 1) (he45 : dist (v 4) (v 5) = 1)
    (hn05 : dist (v 0) (v 5) < 1) (hn14 : dist (v 1) (v 4) < 1) (hn23 : dist (v 2) (v 3) < 1)
    (hn36 : dist (v 3) (v 6) < 1) (hn46 : dist (v 4) (v 6) < 1) (hn56 : dist (v 5) (v 6) < 1)
    (hdim_le : Module.finrank ℝ
      (Submodule.span ℝ ((liftVec r2) '' ((Finset.univ.image v : Finset (Space d)) : Set (Space d)))) ≤ 4) :
    Module.finrank ℝ
      (Submodule.span ℝ ((liftVec r2) '' ((Finset.univ.image v : Finset (Space d)) : Set (Space d)))) = 4 ∧
    IsConePolar r2 (Finset.univ.image v) := by
  let S : Finset (Space d) := Finset.univ.image v
  let U : Submodule ℝ (Space (d + 1)) := Submodule.span ℝ ((liftVec r2) '' (S : Set (Space d)))
  let u : Fin 7 → Space (d + 1) := fun i => liftVec r2 (v i)
  have hu_mem : ∀ i : Fin 7, u i ∈ U := fun i =>
    Submodule.subset_span ⟨v i, Finset.mem_image_of_mem v (Finset.mem_univ i), rfl⟩
  have hu_norm : ∀ i : Fin 7, ‖u i‖ = 1 := fun i => by
    have h1 := liftVec_norm_sq hr2 (hnorm i); nlinarith only [h1, norm_nonneg (u i)]
  have hu_sq : ∀ i : Fin 7, ⟪u i, u i⟫ = 1 := fun i => by
    rw [real_inner_self_eq_norm_sq, liftVec_norm_sq hr2 (hnorm i)]
  have horth : ∀ i j : Fin 7, dist (v i) (v j) = 1 → ⟪u i, u j⟫ = 0 := fun i j hd => by
    rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm i) (hnorm j), hd]; norm_num
  have hpos : ∀ i j : Fin 7, dist (v i) (v j) < 1 → 0 < ⟪u i, u j⟫ := fun i j hd => by
    rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm i) (hnorm j)]
    nlinarith only [hd, dist_nonneg (x := v i) (y := v j)]
  have o03 : ⟪u 0, u 3⟫ = 0 := horth 0 3 he03
  have o04 : ⟪u 0, u 4⟫ = 0 := horth 0 4 he04
  have o06 : ⟪u 0, u 6⟫ = 0 := horth 0 6 he06
  have o13 : ⟪u 1, u 3⟫ = 0 := horth 1 3 he13
  have o15 : ⟪u 1, u 5⟫ = 0 := horth 1 5 he15
  have o16 : ⟪u 1, u 6⟫ = 0 := horth 1 6 he16
  have o24 : ⟪u 2, u 4⟫ = 0 := horth 2 4 he24
  have o25 : ⟪u 2, u 5⟫ = 0 := horth 2 5 he25
  have o26 : ⟪u 2, u 6⟫ = 0 := horth 2 6 he26
  have o34 : ⟪u 3, u 4⟫ = 0 := horth 3 4 he34
  have o35 : ⟪u 3, u 5⟫ = 0 := horth 3 5 he35
  have o45 : ⟪u 4, u 5⟫ = 0 := horth 4 5 he45
  have p05 : 0 < ⟪u 0, u 5⟫ := hpos 0 5 hn05
  have p14 : 0 < ⟪u 1, u 4⟫ := hpos 1 4 hn14
  have p23 : 0 < ⟪u 2, u 3⟫ := hpos 2 3 hn23
  let s3 : ℝ := ⟪u 6, u 3⟫
  let s4 : ℝ := ⟪u 6, u 4⟫
  let s5 : ℝ := ⟪u 6, u 5⟫
  have hs3_pos : 0 < s3 := by rw [show s3 = ⟪u 3, u 6⟫ from real_inner_comm _ _]; exact hpos 3 6 hn36
  have hs4_pos : 0 < s4 := by rw [show s4 = ⟪u 4, u 6⟫ from real_inner_comm _ _]; exact hpos 4 6 hn46
  have hs5_pos : 0 < s5 := by rw [show s5 = ⟪u 5, u 6⟫ from real_inner_comm _ _]; exact hpos 5 6 hn56
  let r6 : Space (d + 1) := u 6 - (s3 • u 3 + s4 • u 4 + s5 • u 5)
  have h43 : ⟪u 4, u 3⟫ = 0 := by rw [real_inner_comm]; exact o34
  have h53 : ⟪u 5, u 3⟫ = 0 := by rw [real_inner_comm]; exact o35
  have h54 : ⟪u 5, u 4⟫ = 0 := by rw [real_inner_comm]; exact o45
  have h36 : ⟪u 3, u 6⟫ = s3 := real_inner_comm _ _
  have h46 : ⟪u 4, u 6⟫ = s4 := real_inner_comm _ _
  have h56 : ⟪u 5, u 6⟫ = s5 := real_inner_comm _ _
  have hr6_sq : ‖r6‖ ^ 2 = 1 - (s3 ^ 2 + s4 ^ 2 + s5 ^ 2) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [r6, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, hu_sq, o34, o35, o45, h43, h53, h54,
      h36, h46, h56]
    dsimp only [s3, s4, s5]
    ring
  have hr6_ne : r6 ≠ 0 := by
    intro hr0
    have h0 : ⟪u 0, r6⟫ = 0 := by rw [hr0, inner_zero_right]
    simp only [r6, inner_sub_right, inner_add_right, real_inner_smul_right, o06, o03, o04] at h0
    nlinarith only [h0, p05, hs5_pos]
  have hQ_lt : s3 ^ 2 + s4 ^ 2 + s5 ^ 2 < 1 := by
    have hpos_r : 0 < ‖r6‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hr6_ne)
    linarith only [hr6_sq, hpos_r]
  have hli : LinearIndependent ℝ ![u 3, u 4, u 5, u 6] := by
    rw [Fintype.linearIndependent_iff]
    intro α hα
    have hsum : α 0 • u 3 + α 1 • u 4 + α 2 • u 5 + α 3 • u 6 = 0 := by
      simpa [Fin.sum_univ_four] using hα
    have d3 : ⟪α 0 • u 3 + α 1 • u 4 + α 2 • u 5 + α 3 • u 6, u 3⟫ = 0 := by rw [hsum, inner_zero_left]
    have d4 : ⟪α 0 • u 3 + α 1 • u 4 + α 2 • u 5 + α 3 • u 6, u 4⟫ = 0 := by rw [hsum, inner_zero_left]
    have d5 : ⟪α 0 • u 3 + α 1 • u 4 + α 2 • u 5 + α 3 • u 6, u 5⟫ = 0 := by rw [hsum, inner_zero_left]
    have d6 : ⟪α 0 • u 3 + α 1 • u 4 + α 2 • u 5 + α 3 • u 6, u 6⟫ = 0 := by rw [hsum, inner_zero_left]
    simp only [inner_add_left, real_inner_smul_left, hu_sq, o34, o35, o45, h43, h53, h54,
      h36, h46, h56] at d3 d4 d5 d6
    have ha0 : α 0 = -(α 3 * s3) := by change α 0 * 1 + α 1 * 0 + α 2 * 0 + α 3 * s3 = 0 at d3; linarith only [d3]
    have ha1 : α 1 = -(α 3 * s4) := by change α 0 * 0 + α 1 * 1 + α 2 * 0 + α 3 * s4 = 0 at d4; linarith only [d4]
    have ha2 : α 2 = -(α 3 * s5) := by change α 0 * 0 + α 1 * 0 + α 2 * 1 + α 3 * s5 = 0 at d5; linarith only [d5]
    have ha3 : α 3 = 0 := by
      have h' : α 3 * (1 - (s3 ^ 2 + s4 ^ 2 + s5 ^ 2)) = 0 := by
        rw [ha0, ha1, ha2] at d6; linarith only [d6]
      exact (mul_eq_zero.mp h').resolve_right (by linarith only [hQ_lt])
    intro i; fin_cases i <;> simp [ha0, ha1, ha2, ha3]
  let V4 : Submodule ℝ (Space (d + 1)) := Submodule.span ℝ (Set.range ![u 3, u 4, u 5, u 6])
  have hV4_le : V4 ≤ U := by
    rw [Submodule.span_le]; rintro z ⟨i, rfl⟩; fin_cases i <;> exact hu_mem _
  have hfinV4 : Module.finrank ℝ V4 = 4 := by rw [finrank_span_eq_card hli]; simp
  have hdim_ge : 4 ≤ Module.finrank ℝ U := hfinV4 ▸ Submodule.finrank_mono hV4_le
  have hdim_eq : Module.finrank ℝ U = 4 := by dsimp only [U, S] at hdim_ge ⊢; omega
  have hV4_eq : V4 = U := Submodule.eq_of_le_of_finrank_eq hV4_le (by rw [hfinV4, hdim_eq])
  have hexpand : ∀ z ∈ U, ∃ a3 a4 a5 a6 : ℝ, z = a3 • u 3 + a4 • u 4 + a5 • u 5 + a6 • u 6 := by
    intro z hz
    have hz' : z ∈ V4 := hV4_eq.symm ▸ hz
    rw [Submodule.mem_span_range_iff_exists_fun] at hz'
    rcases hz' with ⟨α, hα⟩
    refine ⟨α 0, α 1, α 2, α 3, ?_⟩
    simpa [Fin.sum_univ_four] using hα.symm
  let Ssum : ℝ := s3 + s4 + s5
  let Qsum : ℝ := s3 ^ 2 + s4 ^ 2 + s5 ^ 2
  have ht_pos : 0 < Real.sqrt (1 - 2 * r2) := Real.sqrt_pos.mpr (by linarith only [hr2])
  have ht_sq : Real.sqrt (1 - 2 * r2) ^ 2 = 1 - 2 * r2 := Real.sq_sqrt (by linarith only [hr2])
  have hsym_eq : ∀ (x : Space (d + 1)) (hx1 : ⟪x, x⟫ = 1)
      (hxe : ⟪x, eLast d⟫ = Real.sqrt (1 - 2 * r2))
      (sc : ℝ) (hsc : 0 < sc)
      (hc_eq : ∃ a3 a4 a5 a6 : ℝ, x = a3 • u 3 + a4 • u 4 + a5 • u 5 + a6 • u 6 ∧
        a3 + a4 + a5 = -a6 * (Ssum - sc) + (-a6) * ((1 - Qsum) / sc + sc) ∧
        a3 * a3 + a4 * a4 + a5 * a5 + a6 * a6 + 2 * a6 * (a3 * s3 + a4 * s4 + a5 * s5) =
          a6 ^ 2 * ((1 - Qsum) / sc * ((1 - Qsum) / sc + sc))),
      ((1 - Qsum) - (Ssum - 1) ^ 2) * sc = 2 * (Ssum - 1) * (1 - Qsum) := by
    intro x hx1 hxe sc hsc ⟨a3, a4, a5, a6, hxeq, hsum_a, hnorm_a⟩
    have hxe' : (a3 + a4 + a5 + a6) * Real.sqrt (1 - 2 * r2) = Real.sqrt (1 - 2 * r2) := by
      calc (a3 + a4 + a5 + a6) * Real.sqrt (1 - 2 * r2)
          = ⟪x, eLast d⟫ := by
            rw [hxeq, inner_add_left, inner_add_left, inner_add_left,
              real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
              liftVec_inner_eLast, liftVec_inner_eLast, liftVec_inner_eLast, liftVec_inner_eLast]
            ring
        _ = Real.sqrt (1 - 2 * r2) := hxe
    have hsum1 : a3 + a4 + a5 + a6 = 1 :=
      mul_right_cancel₀ ht_pos.ne' (by linarith only [hxe'])
    have hxx : a3 * a3 + a4 * a4 + a5 * a5 + a6 * a6 + 2 * a6 * (a3 * s3 + a4 * s4 + a5 * s5) = 1 := by
      rw [← hx1, hxeq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hu_sq, o34, o35, o45, h43, h53, h54, h36, h46, h56]
      dsimp only [s3, s4, s5]
      ring
    have ha6_ne : a6 ≠ 0 := by intro h0; rw [h0] at hxx hnorm_a; linarith only [hxx, hnorm_a]
    have hsum_simp : -a6 * ((Ssum - 1) + (1 - Qsum) / sc) = 1 := by linarith only [hsum1, hsum_a]
    have hsq_eq : a6 ^ 2 * ((Ssum - 1) + (1 - Qsum) / sc) ^ 2 =
        a6 ^ 2 * ((1 - Qsum) / sc * ((1 - Qsum) / sc + sc)) := by
      have h1 : (-a6 * ((Ssum - 1) + (1 - Qsum) / sc)) ^ 2 = 1 ^ 2 := congrArg (· ^ 2) hsum_simp
      nlinarith only [h1, hxx, hnorm_a]
    have hcancel : ((Ssum - 1) + (1 - Qsum) / sc) ^ 2 = (1 - Qsum) / sc * ((1 - Qsum) / sc + sc) :=
      mul_left_cancel₀ (sq_pos_of_ne_zero ha6_ne).ne' hsq_eq
    have hsc_ne : sc ≠ 0 := hsc.ne'
    have hmul : (((Ssum - 1) + (1 - Qsum) / sc) ^ 2) * sc ^ 2 =
        ((1 - Qsum) / sc * ((1 - Qsum) / sc + sc)) * sc ^ 2 := congrArg (· * sc ^ 2) hcancel
    have h1 : (((Ssum - 1) + (1 - Qsum) / sc) ^ 2) * sc ^ 2 = ((Ssum - 1) * sc + (1 - Qsum)) ^ 2 := by
      field_simp [hsc_ne]
    have h2 : ((1 - Qsum) / sc * ((1 - Qsum) / sc + sc)) * sc ^ 2 = (1 - Qsum) * ((1 - Qsum) + sc ^ 2) := by
      field_simp [hsc_ne]
    rw [h1, h2] at hmul
    have h3 : sc * (((1 - Qsum) - (Ssum - 1) ^ 2) * sc - 2 * (Ssum - 1) * (1 - Qsum)) = 0 := by
      linarith only [hmul]
    linarith only [(mul_eq_zero.mp h3).resolve_left hsc_ne]
  have heq_s5 : ((1 - Qsum) - (Ssum - 1) ^ 2) * s5 = 2 * (Ssum - 1) * (1 - Qsum) := by
    obtain ⟨a3, a4, a5, a6, h0eq⟩ := hexpand (u 0) (hu_mem 0)
    have d3 : a3 + a6 * s3 = 0 := by
      have h := o03; rw [h0eq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, o34, o35, h43, h53] at h
      change a3 * 1 + a4 * 0 + a5 * 0 + a6 * s3 = 0 at h; linarith only [h]
    have d4 : a4 + a6 * s4 = 0 := by
      have h := o04; rw [h0eq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, o34, o45, h54] at h
      change a3 * 0 + a4 * 1 + a5 * 0 + a6 * s4 = 0 at h; linarith only [h]
    have d6 : a3 * s3 + a4 * s4 + a5 * s5 + a6 = 0 := by
      have h := o06; rw [h0eq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, h36, h46, h56] at h; linarith only [h]
    have hs5_ne : s5 ≠ 0 := hs5_pos.ne'
    have ha5 : a5 = -a6 * ((1 - Qsum) / s5 + s5) := by
      have h1 : a5 * s5 = -a6 * (1 - s3 ^ 2 - s4 ^ 2) := by
        rw [show a3 = -a6 * s3 by linarith only [d3], show a4 = -a6 * s4 by linarith only [d4]] at d6
        linarith only [d6]
      have h2 : (a5 - (-a6 * ((1 - Qsum) / s5 + s5))) * s5 = 0 := by
        have h3 : (-a6 * ((1 - Qsum) / s5 + s5)) * s5 = -a6 * (1 - s3 ^ 2 - s4 ^ 2) := by
          dsimp only [Qsum]; field_simp [hs5_ne]; ring
        linarith only [h1, h3]
      linarith only [(mul_eq_zero.mp h2).resolve_right hs5_ne]
    refine hsym_eq (u 0) (hu_sq 0) (liftVec_inner_eLast r2 (v 0)) s5 hs5_pos ⟨a3, a4, a5, a6, h0eq, ?_, ?_⟩
    · dsimp only [Ssum]; linarith only [d3, d4, ha5]
    · rw [show a3 = -a6 * s3 by linarith only [d3], show a4 = -a6 * s4 by linarith only [d4], ha5]
      have hmul : (-(a6 * s3) * -(a6 * s3) + -(a6 * s4) * -(a6 * s4) +
          -a6 * ((1 - Qsum) / s5 + s5) * (-a6 * ((1 - Qsum) / s5 + s5)) + a6 * a6 +
          2 * a6 * (-(a6 * s3) * s3 + -(a6 * s4) * s4 + -a6 * ((1 - Qsum) / s5 + s5) * s5) -
          a6 ^ 2 * ((1 - Qsum) / s5 * ((1 - Qsum) / s5 + s5))) * s5 ^ 2 = 0 := by
        dsimp only [Qsum]; field_simp [hs5_ne]; ring
      linarith only [(mul_eq_zero.mp hmul).resolve_right (sq_pos_of_pos hs5_pos).ne']
  have heq_s4 : ((1 - Qsum) - (Ssum - 1) ^ 2) * s4 = 2 * (Ssum - 1) * (1 - Qsum) := by
    obtain ⟨a3, a4, a5, a6, h1eq⟩ := hexpand (u 1) (hu_mem 1)
    have d3 : a3 + a6 * s3 = 0 := by
      have h := o13; rw [h1eq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, o34, o35, h43, h53] at h
      change a3 * 1 + a4 * 0 + a5 * 0 + a6 * s3 = 0 at h; linarith only [h]
    have d5 : a5 + a6 * s5 = 0 := by
      have h := o15; rw [h1eq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, o35, o45] at h
      change a3 * 0 + a4 * 0 + a5 * 1 + a6 * s5 = 0 at h; linarith only [h]
    have d6 : a3 * s3 + a4 * s4 + a5 * s5 + a6 = 0 := by
      have h := o16; rw [h1eq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, h36, h46, h56] at h; linarith only [h]
    have hs4_ne : s4 ≠ 0 := hs4_pos.ne'
    have ha4 : a4 = -a6 * ((1 - Qsum) / s4 + s4) := by
      have h1 : a4 * s4 = -a6 * (1 - s3 ^ 2 - s5 ^ 2) := by
        rw [show a3 = -a6 * s3 by linarith only [d3], show a5 = -a6 * s5 by linarith only [d5]] at d6
        linarith only [d6]
      have h2 : (a4 - (-a6 * ((1 - Qsum) / s4 + s4))) * s4 = 0 := by
        have h3 : (-a6 * ((1 - Qsum) / s4 + s4)) * s4 = -a6 * (1 - s3 ^ 2 - s5 ^ 2) := by
          dsimp only [Qsum]; field_simp [hs4_ne]; ring
        linarith only [h1, h3]
      linarith only [(mul_eq_zero.mp h2).resolve_right hs4_ne]
    refine hsym_eq (u 1) (hu_sq 1) (liftVec_inner_eLast r2 (v 1)) s4 hs4_pos ⟨a3, a4, a5, a6, h1eq, ?_, ?_⟩
    · dsimp only [Ssum]; linarith only [d3, d5, ha4]
    · rw [show a3 = -a6 * s3 by linarith only [d3], show a5 = -a6 * s5 by linarith only [d5], ha4]
      have hmul : (-(a6 * s3) * -(a6 * s3) + -a6 * ((1 - Qsum) / s4 + s4) * (-a6 * ((1 - Qsum) / s4 + s4)) +
          -(a6 * s5) * -(a6 * s5) + a6 * a6 +
          2 * a6 * (-(a6 * s3) * s3 + -a6 * ((1 - Qsum) / s4 + s4) * s4 + -(a6 * s5) * s5) -
          a6 ^ 2 * ((1 - Qsum) / s4 * ((1 - Qsum) / s4 + s4))) * s4 ^ 2 = 0 := by
        dsimp only [Qsum]; field_simp [hs4_ne]; ring
      linarith only [(mul_eq_zero.mp hmul).resolve_right (sq_pos_of_pos hs4_pos).ne']
  have heq_s3 : ((1 - Qsum) - (Ssum - 1) ^ 2) * s3 = 2 * (Ssum - 1) * (1 - Qsum) := by
    obtain ⟨a3, a4, a5, a6, h2eq⟩ := hexpand (u 2) (hu_mem 2)
    have d4 : a4 + a6 * s4 = 0 := by
      have h := o24; rw [h2eq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, o34, o45, h54] at h
      change a3 * 0 + a4 * 1 + a5 * 0 + a6 * s4 = 0 at h; linarith only [h]
    have d5 : a5 + a6 * s5 = 0 := by
      have h := o25; rw [h2eq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, o35, o45] at h
      change a3 * 0 + a4 * 0 + a5 * 1 + a6 * s5 = 0 at h; linarith only [h]
    have d6 : a3 * s3 + a4 * s4 + a5 * s5 + a6 = 0 := by
      have h := o26; rw [h2eq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, h36, h46, h56] at h; linarith only [h]
    have hs3_ne : s3 ≠ 0 := hs3_pos.ne'
    have ha3 : a3 = -a6 * ((1 - Qsum) / s3 + s3) := by
      have h1 : a3 * s3 = -a6 * (1 - s4 ^ 2 - s5 ^ 2) := by
        rw [show a4 = -a6 * s4 by linarith only [d4], show a5 = -a6 * s5 by linarith only [d5]] at d6
        linarith only [d6]
      have h2 : (a3 - (-a6 * ((1 - Qsum) / s3 + s3))) * s3 = 0 := by
        have h3 : (-a6 * ((1 - Qsum) / s3 + s3)) * s3 = -a6 * (1 - s4 ^ 2 - s5 ^ 2) := by
          dsimp only [Qsum]; field_simp [hs3_ne]; ring
        linarith only [h1, h3]
      linarith only [(mul_eq_zero.mp h2).resolve_right hs3_ne]
    refine hsym_eq (u 2) (hu_sq 2) (liftVec_inner_eLast r2 (v 2)) s3 hs3_pos ⟨a3, a4, a5, a6, h2eq, ?_, ?_⟩
    · dsimp only [Ssum]; linarith only [d4, d5, ha3]
    · rw [show a4 = -a6 * s4 by linarith only [d4], show a5 = -a6 * s5 by linarith only [d5], ha3]
      have hmul : (-a6 * ((1 - Qsum) / s3 + s3) * (-a6 * ((1 - Qsum) / s3 + s3)) +
          -(a6 * s4) * -(a6 * s4) + -(a6 * s5) * -(a6 * s5) + a6 * a6 +
          2 * a6 * (-a6 * ((1 - Qsum) / s3 + s3) * s3 + -(a6 * s4) * s4 + -(a6 * s5) * s5) -
          a6 ^ 2 * ((1 - Qsum) / s3 * ((1 - Qsum) / s3 + s3))) * s3 ^ 2 = 0 := by
        dsimp only [Qsum]; field_simp [hs3_ne]; ring
      linarith only [(mul_eq_zero.mp hmul).resolve_right (sq_pos_of_pos hs3_pos).ne']
  have hS_ne1 : Ssum - 1 ≠ 0 := by intro h0; rw [h0] at heq_s5; nlinarith only [heq_s5, hQ_lt, hs5_pos]
  have hcoeff_ne0 : (1 - Qsum) - (Ssum - 1) ^ 2 ≠ 0 := by
    intro h0; rw [h0, zero_mul] at heq_s5
    have h1 : (Ssum - 1) * (1 - Qsum) ≠ 0 := mul_ne_zero hS_ne1 (by linarith only [hQ_lt])
    apply h1; linarith only [heq_s5]
  have hs34 : s3 = s4 := by
    have hdiff : ((1 - Qsum) - (Ssum - 1) ^ 2) * (s3 - s4) = 0 := by linarith only [heq_s3, heq_s4]
    linarith only [(mul_eq_zero.mp hdiff).resolve_left hcoeff_ne0]
  have hs35 : s3 = s5 := by
    have hdiff : ((1 - Qsum) - (Ssum - 1) ^ 2) * (s3 - s5) = 0 := by linarith only [heq_s3, heq_s5]
    linarith only [(mul_eq_zero.mp hdiff).resolve_left hcoeff_ne0]
  have hcubic : 3 * s3 ^ 3 - 3 * s3 + 1 = 0 := by
    have hS : Ssum = 3 * s3 := by dsimp only [Ssum]; linarith only [hs34, hs35]
    have hQ : Qsum = 3 * s3 ^ 2 := by dsimp only [Qsum]; rw [← hs34, ← hs35]; ring
    rw [hS, hQ] at heq_s3; nlinarith only [heq_s3]
  have hs3_gt_third : (1 : ℝ) / 3 < s3 := by
    have hpos3 : 0 < s3 ^ 3 := pow_pos hs3_pos 3; linarith only [hcubic, hpos3]
  refine ⟨hdim_eq, ?_⟩
  intro w hw hge
  have hge_u : ∀ i : Fin 7, 0 ≤ ⟪w, u i⟫ := fun i =>
    hge (v i) (Finset.mem_image_of_mem v (Finset.mem_univ i))
  obtain ⟨a3, a4, a5, a6, hweq⟩ := hexpand w hw
  have h3_0 : ⟪u 3, u 0⟫ = 0 := by rw [real_inner_comm]; exact o03
  have h4_0 : ⟪u 4, u 0⟫ = 0 := by rw [real_inner_comm]; exact o04
  have h6_0 : ⟪u 6, u 0⟫ = 0 := by rw [real_inner_comm]; exact o06
  have h5_0 : 0 < ⟪u 5, u 0⟫ := by rw [real_inner_comm]; exact p05
  have h3_1 : ⟪u 3, u 1⟫ = 0 := by rw [real_inner_comm]; exact o13
  have h5_1 : ⟪u 5, u 1⟫ = 0 := by rw [real_inner_comm]; exact o15
  have h6_1 : ⟪u 6, u 1⟫ = 0 := by rw [real_inner_comm]; exact o16
  have h4_1 : 0 < ⟪u 4, u 1⟫ := by rw [real_inner_comm]; exact p14
  have h4_2 : ⟪u 4, u 2⟫ = 0 := by rw [real_inner_comm]; exact o24
  have h5_2 : ⟪u 5, u 2⟫ = 0 := by rw [real_inner_comm]; exact o25
  have h6_2 : ⟪u 6, u 2⟫ = 0 := by rw [real_inner_comm]; exact o26
  have h3_2 : 0 < ⟪u 3, u 2⟫ := by rw [real_inner_comm]; exact p23
  have ha5_nn : 0 ≤ a5 := by
    have h0 := hge_u 0
    rw [hweq, inner_add_left, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      h3_0, h4_0, h6_0] at h0; nlinarith only [h0, h5_0]
  have ha4_nn : 0 ≤ a4 := by
    have h1 := hge_u 1
    rw [hweq, inner_add_left, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      h3_1, h5_1, h6_1] at h1; nlinarith only [h1, h4_1]
  have ha3_nn : 0 ≤ a3 := by
    have h2 := hge_u 2
    rw [hweq, inner_add_left, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      h4_2, h5_2, h6_2] at h2; nlinarith only [h2, h3_2]
  have hwe : ⟪w, eLast d⟫ = (a3 + a4 + a5 + a6) * Real.sqrt (1 - 2 * r2) := by
    rw [hweq, inner_add_left, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      liftVec_inner_eLast, liftVec_inner_eLast, liftVec_inner_eLast, liftVec_inner_eLast]
    ring
  by_cases ha6_nn : 0 ≤ a6
  · have hnorm_le : ‖w‖ ≤ a3 + a4 + a5 + a6 := by
      calc
        ‖w‖ = ‖(a3 • u 3 + a4 • u 4 + a5 • u 5) + a6 • u 6‖ := by rw [hweq]
        _ ≤ ‖a3 • u 3 + a4 • u 4 + a5 • u 5‖ + ‖a6 • u 6‖ := norm_add_le _ _
        _ ≤ (‖a3 • u 3 + a4 • u 4‖ + ‖a5 • u 5‖) + ‖a6 • u 6‖ := by linarith only [norm_add_le (a3 • u 3 + a4 • u 4) (a5 • u 5)]
        _ ≤ ((‖a3 • u 3‖ + ‖a4 • u 4‖) + ‖a5 • u 5‖) + ‖a6 • u 6‖ := by linarith only [norm_add_le (a3 • u 3) (a4 • u 4)]
        _ = a3 + a4 + a5 + a6 := by
          simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha3_nn, abs_of_nonneg ha4_nn,
            abs_of_nonneg ha5_nn, abs_of_nonneg ha6_nn, hu_norm, mul_one]
    refine ⟨by rw [hwe]; exact mul_nonneg (by linarith only [ha3_nn, ha4_nn, ha5_nn, ha6_nn]) ht_pos.le, ?_⟩
    rw [hwe, mul_pow, ht_sq]
    have hsq : ‖w‖ ^ 2 ≤ (a3 + a4 + a5 + a6) ^ 2 := by nlinarith only [hnorm_le, norm_nonneg w]
    nlinarith only [hsq, hr2]
  · let β : ℝ := -a6
    have hβ_pos : 0 < β := by dsimp only [β]; linarith only [ha6_nn]
    have hw3 : 0 ≤ a3 - β * s3 := by
      have h := hge_u 3; rw [hweq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, o34, o35, h43, h53] at h
      change 0 ≤ a3 * 1 + a4 * 0 + a5 * 0 + a6 * s3 at h
      dsimp only [β]; linarith only [h]
    have hw4 : 0 ≤ a4 - β * s3 := by
      have h := hge_u 4; rw [hweq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, o34, o45, h54] at h
      change 0 ≤ a3 * 0 + a4 * 1 + a5 * 0 + a6 * s4 at h
      dsimp only [β]; rw [← hs34] at h; linarith only [h]
    have hw5 : 0 ≤ a5 - β * s3 := by
      have h := hge_u 5; rw [hweq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, o35, o45] at h
      change 0 ≤ a3 * 0 + a4 * 0 + a5 * 1 + a6 * s5 at h
      dsimp only [β]; rw [← hs35] at h; linarith only [h]
    have hw6 : 0 ≤ (a3 + a4 + a5) * s3 - β := by
      have h := hge_u 6; rw [hweq] at h
      simp only [inner_add_left, real_inner_smul_left, hu_sq, h36, h46, h56] at h
      rw [← hs34, ← hs35] at h; dsimp only [β]; linarith only [h]
    let d3 : ℝ := a3 - β * s3
    let d4 : ℝ := a4 - β * s3
    let d5 : ℝ := a5 - β * s3
    have hdsum : β * (1 - 3 * s3 ^ 2) ≤ s3 * (d3 + d4 + d5) := by
      have hid : s3 * (d3 + d4 + d5) - β * (1 - 3 * s3 ^ 2) = (a3 + a4 + a5) * s3 - β := by
        dsimp only [d3, d4, d5]; ring
      linarith only [hw6, hid]
    have hwnorm : ‖w‖ ^ 2 = a3 ^ 2 + a4 ^ 2 + a5 ^ 2 + β ^ 2 - 2 * β * s3 * (a3 + a4 + a5) := by
      rw [← real_inner_self_eq_norm_sq, hweq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hu_sq, o34, o35, o45, h43, h53, h54, h36, h46, h56]
      have h63 : ⟪u 6, u 3⟫ = s3 := rfl
      have h64 : ⟪u 6, u 4⟫ = s4 := rfl
      have h65 : ⟪u 6, u 5⟫ = s5 := rfl
      rw [h63, h64, h65, ← hs34, ← hs35]
      dsimp only [β]; ring
    have hsum_nn : 0 ≤ a3 + a4 + a5 - β := by
      have hid : a3 + a4 + a5 - β = d3 + d4 + d5 + β * (3 * s3 - 1) := by dsimp only [d3, d4, d5]; ring
      rw [hid]; nlinarith only [hw3, hw4, hw5, hβ_pos, hs3_gt_third]
    refine ⟨by rw [hwe]; dsimp only [β] at hsum_nn; exact mul_nonneg (by linarith only [hsum_nn]) ht_pos.le, ?_⟩
    rw [hwe, hwnorm, mul_pow, ht_sq]
    have hkey : a3 ^ 2 + a4 ^ 2 + a5 ^ 2 + β ^ 2 - 2 * β * s3 * (a3 + a4 + a5) ≤ (a3 + a4 + a5 - β) ^ 2 := by
      have hdiff : (a3 + a4 + a5 - β) ^ 2 - (a3 ^ 2 + a4 ^ 2 + a5 ^ 2 + β ^ 2 - 2 * β * s3 * (a3 + a4 + a5)) =
          2 * (d3 * d4 + d4 * d5 + d5 * d3 + β * (3 * s3 - 1) * (d3 + d4 + d5) + 3 * β ^ 2 * s3 * (2 * s3 - 1)) := by
        dsimp only [d3, d4, d5]; ring
      have hnonneg_s : 0 ≤ s3 * (β * (3 * s3 - 1) * (d3 + d4 + d5) + 3 * β ^ 2 * s3 * (2 * s3 - 1)) := by
        have h1 : β * (3 * s3 - 1) * (β * (1 - 3 * s3 ^ 2)) ≤ β * (3 * s3 - 1) * (s3 * (d3 + d4 + d5)) :=
          mul_le_mul_of_nonneg_left hdsum (by nlinarith only [hβ_pos, hs3_gt_third])
        have h2 : β * (3 * s3 - 1) * (β * (1 - 3 * s3 ^ 2)) + s3 * (3 * β ^ 2 * s3 * (2 * s3 - 1)) =
            -(β ^ 2 * (3 * s3 ^ 3 - 3 * s3 + 1)) := by ring
        rw [hcubic, mul_zero, neg_zero] at h2
        linarith only [h1, h2]
      have hnonneg2 : 0 ≤ β * (3 * s3 - 1) * (d3 + d4 + d5) + 3 * β ^ 2 * s3 * (2 * s3 - 1) := by
        nlinarith only [hnonneg_s, hs3_pos]
      have hdd : 0 ≤ d3 * d4 + d4 * d5 + d5 * d3 := by nlinarith only [hw3, hw4, hw5]
      linarith only [hdiff, hnonneg2, hdd]
    have hsum_eq : a3 + a4 + a5 + a6 = a3 + a4 + a5 - β := by dsimp only [β]; ring
    rw [hsum_eq]
    nlinarith only [hkey, hr2]

private lemma no_K23_sphere3 {r2 : ℝ} (hr2 : r2 < (1 : ℝ) / 2)
    {x y z1 z2 z3 : Space 3}
    (hxy : x ≠ y) (h12 : z1 ≠ z2) (h13 : z1 ≠ z3) (h23 : z2 ≠ z3)
    (hnx : ‖x‖ ^ 2 = r2) (hny : ‖y‖ ^ 2 = r2)
    (hn1 : ‖z1‖ ^ 2 = r2) (hn2 : ‖z2‖ ^ 2 = r2) (hn3 : ‖z3‖ ^ 2 = r2)
    (hx1 : dist x z1 = 1) (hx2 : dist x z2 = 1) (hx3 : dist x z3 = 1)
    (hy1 : dist y z1 = 1) (hy2 : dist y z2 = 1) (hy3 : dist y z3 = 1) : False := by
  have hip : ∀ a b : Space 3, ‖a‖ ^ 2 = r2 → ‖b‖ ^ 2 = r2 → dist a b = 1 → ⟪a, b⟫ = r2 - (1 : ℝ) / 2 := by
    intro a b ha hb hd
    have h1 : ‖a - b‖ ^ 2 = 1 := by rw [← dist_eq_norm, hd]; norm_num
    have h2 := norm_sub_sq_real a b; linarith only [h1, h2, ha, hb]
  have ix1 := hip x z1 hnx hn1 hx1
  have ix2 := hip x z2 hnx hn2 hx2
  have ix3 := hip x z3 hnx hn3 hx3
  have iy1 := hip y z1 hny hn1 hy1
  have iy2 := hip y z2 hny hn2 hy2
  have iy3 := hip y z3 hny hn3 hy3
  have hli_xy : LinearIndependent ℝ ![x, y] := by
    rw [Fintype.linearIndependent_iff]
    intro α hα
    have hsum : α 0 • x + α 1 • y = 0 := by simpa [Fin.sum_univ_two] using hα
    have hdot : α 0 * ⟪x, z1⟫ + α 1 * ⟪y, z1⟫ = 0 := by
      have h0 := congrArg (fun v => ⟪v, z1⟫) hsum
      simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at h0; exact h0
    rw [ix1, iy1] at hdot
    have ha01 : α 0 + α 1 = 0 := by
      have h' : (α 0 + α 1) * (r2 - (1 : ℝ) / 2) = 0 := by linarith only [hdot]
      exact (mul_eq_zero.mp h').resolve_right (by linarith only [hr2])
    have ha1 : α 1 = -α 0 := by linarith only [ha01]
    rw [ha1, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hsum
    have ha0 : α 0 = 0 := (smul_eq_zero.mp hsum).resolve_right (sub_ne_zero.mpr hxy)
    have ha1' : α 1 = 0 := by linarith only [ha0, ha1]
    intro i; fin_cases i
    · exact ha0
    · exact ha1'
  let L : Submodule ℝ (Space 3) := Submodule.span ℝ (Set.range ![x, y])
  have hfinL : Module.finrank ℝ L = 2 := by rw [finrank_span_eq_card hli_xy]; simp
  have hfinO : Module.finrank ℝ (Lᗮ) = 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal L
    rw [finrank_euclideanSpace_fin, hfinL] at hsum; omega
  have hmemO : ∀ z : Space 3, ⟪x, z⟫ = r2 - (1 : ℝ) / 2 → ⟪y, z⟫ = r2 - (1 : ℝ) / 2 → z - z1 ∈ Lᗮ := by
    intro z hxz hyz
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [Submodule.mem_span_range_iff_exists_fun] at hu
    rcases hu with ⟨β, rfl⟩
    simp only [Fin.sum_univ_two, inner_add_left, inner_sub_right, real_inner_smul_left]
    change β 0 * ⟪x, z⟫ + β 1 * ⟪y, z⟫ - (β 0 * ⟪x, z1⟫ + β 1 * ⟪y, z1⟫) = 0
    rw [hxz, ix1, hyz, iy1]; ring
  have hv2 : z2 - z1 ∈ Lᗮ := hmemO z2 ix2 iy2
  have hv3 : z3 - z1 ∈ Lᗮ := hmemO z3 ix3 iy3
  have hv2_ne : (⟨z2 - z1, hv2⟩ : Lᗮ) ≠ 0 := fun h0 => h12 (sub_eq_zero.mp (congrArg Subtype.val h0)).symm
  have hspanO : Submodule.span ℝ ({(⟨z2 - z1, hv2⟩ : Lᗮ)} : Set (Lᗮ)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_singleton hv2_ne, hfinO]
  have hmem_span : (⟨z3 - z1, hv3⟩ : Lᗮ) ∈ Submodule.span ℝ ({(⟨z2 - z1, hv2⟩ : Lᗮ)} : Set (Lᗮ)) :=
    hspanO ▸ Submodule.mem_top
  rcases Submodule.mem_span_singleton.mp hmem_span with ⟨t, ht⟩
  have hcol : z3 - z1 = t • (z2 - z1) := (congrArg Subtype.val ht).symm
  have hnorm_v : 0 < ‖z2 - z1‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr h12.symm)
  have hq1 : 2 * ⟪z1, z2 - z1⟫ + ‖z2 - z1‖ ^ 2 = 0 := by
    have h : ‖z1 + (z2 - z1)‖ ^ 2 = r2 := by rw [add_sub_cancel]; exact hn2
    rw [norm_add_sq_real, hn1] at h; linarith only [h]
  have hqt : 2 * t * ⟪z1, z2 - z1⟫ + t ^ 2 * ‖z2 - z1‖ ^ 2 = 0 := by
    have h : ‖z1 + t • (z2 - z1)‖ ^ 2 = r2 := by rw [← hcol, add_sub_cancel]; exact hn3
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right, hn1] at h
    linarith only [h]
  have hfac : t * (t - 1) * ‖z2 - z1‖ ^ 2 = 0 := by
    have h1 : 2 * t * ⟪z1, z2 - z1⟫ = -(t * ‖z2 - z1‖ ^ 2) := by
      have := congrArg (t * ·) hq1; linarith only [this]
    linarith only [hqt, h1]
  have ht01 : t = 0 ∨ t = 1 := by
    have h1 := (mul_eq_zero.mp hfac).resolve_right hnorm_v.ne'
    rcases mul_eq_zero.mp h1 with h0 | h1'
    · exact Or.inl h0
    · exact Or.inr (by linarith only [h1'])
  rcases ht01 with rfl | rfl
  · simp only [zero_smul] at hcol; exact h13 (sub_eq_zero.mp hcol).symm
  · simp only [one_smul] at hcol
    have heq : z3 = z2 := by rw [← sub_add_cancel z3 z1, hcol, sub_add_cancel]
    exact h23 heq.symm

private lemma diamond_linear_id {r2 : ℝ} (hr2 : r2 < (1 : ℝ) / 2)
    {a b c d : Space 3}
    (hcd : c ≠ d)
    (hna : ‖a‖ ^ 2 = r2) (hnb : ‖b‖ ^ 2 = r2) (hnc : ‖c‖ ^ 2 = r2) (hnd : ‖d‖ ^ 2 = r2)
    (hab : dist a b = 1) (hac : dist a c = 1) (hbc : dist b c = 1)
    (had : dist a d = 1) (hbd : dist b d = 1) :
    (1 : ℝ) / 3 < r2 ∧
    c + d = (2 * (2 * r2 - 1) / (4 * r2 - 1)) • (a + b) ∧
    ⟪c, d⟫ = (4 * r2 ^ 2 - 7 * r2 + 2) / (4 * r2 - 1) := by
  have hip : ∀ u v : Space 3, ‖u‖ ^ 2 = r2 → ‖v‖ ^ 2 = r2 → dist u v = 1 → ⟪u, v⟫ = r2 - (1 : ℝ) / 2 := by
    intro u v hu hv hd
    have h1 : ‖u - v‖ ^ 2 = 1 := by rw [← dist_eq_norm, hd]; norm_num
    have h2 := norm_sub_sq_real u v; linarith only [h1, h2, hu, hv]
  have iab := hip a b hna hnb hab
  have iac := hip a c hna hnc hac
  have ibc := hip b c hnb hnc hbc
  have iad := hip a d hna hnd had
  have ibd := hip b d hnb hnd hbd
  have iba : ⟪b, a⟫ = r2 - (1 : ℝ) / 2 := by rw [real_inner_comm]; exact iab
  have ica : ⟪c, a⟫ = r2 - (1 : ℝ) / 2 := by rw [real_inner_comm]; exact iac
  have icb : ⟪c, b⟫ = r2 - (1 : ℝ) / 2 := by rw [real_inner_comm]; exact ibc
  have ida : ⟪d, a⟫ = r2 - (1 : ℝ) / 2 := by rw [real_inner_comm]; exact iad
  have idb : ⟪d, b⟫ = r2 - (1 : ℝ) / 2 := by rw [real_inner_comm]; exact ibd
  have hr2_ge_third : (1 : ℝ) / 3 ≤ r2 := by
    have hnn : 0 ≤ ‖a + b + c‖ ^ 2 := sq_nonneg _
    have hexp : ‖a + b + c‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + 2 * ⟪a, b⟫ + 2 * ⟪a, c⟫ + 2 * ⟪b, c⟫ := by
      rw [norm_add_sq_real, norm_add_sq_real, inner_add_left]; ring
    rw [hna, hnb, hnc, iab, iac, ibc] at hexp; linarith only [hnn, hexp]
  have h4r_pos : 0 < 4 * r2 - 1 := by linarith only [hr2_ge_third]
  have h4r_ne : 4 * r2 - 1 ≠ 0 := h4r_pos.ne'
  have hcd_orth_a : ⟪a, c - d⟫ = 0 := by rw [inner_sub_right, iac, iad, sub_self]
  have hcd_orth_b : ⟪b, c - d⟫ = 0 := by rw [inner_sub_right, ibc, ibd, sub_self]
  have hcd_sq_pos : 0 < ‖c - d‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hcd)
  have hli : LinearIndependent ℝ ![a, b, c - d] := by
    rw [Fintype.linearIndependent_iff]
    intro α hα
    have hsum : α 0 • a + α 1 • b + α 2 • (c - d) = 0 := by simpa [Fin.sum_univ_three] using hα
    have dcd : ⟪α 0 • a + α 1 • b + α 2 • (c - d), c - d⟫ = 0 := by rw [hsum, inner_zero_left]
    simp only [inner_add_left, real_inner_smul_left, hcd_orth_a, hcd_orth_b,
      real_inner_self_eq_norm_sq] at dcd
    have ha2 : α 2 = 0 := by
      have : α 2 * ‖c - d‖ ^ 2 = 0 := by linarith only [dcd]
      exact (mul_eq_zero.mp this).resolve_right hcd_sq_pos.ne'
    rw [ha2, zero_smul, add_zero] at hsum
    have da : α 0 * r2 + α 1 * (r2 - (1 : ℝ) / 2) = 0 := by
      have h0 := congrArg (fun v => ⟪v, a⟫) hsum
      simp only [inner_add_left, real_inner_smul_left, inner_zero_left, real_inner_self_eq_norm_sq,
        hna, iba] at h0; exact h0
    have db : α 0 * (r2 - (1 : ℝ) / 2) + α 1 * r2 = 0 := by
      have h0 := congrArg (fun v => ⟪v, b⟫) hsum
      simp only [inner_add_left, real_inner_smul_left, inner_zero_left, real_inner_self_eq_norm_sq,
        hnb, iab] at h0; exact h0
    have ha01 : (α 0 + α 1) * (2 * r2 - (1 : ℝ) / 2) = 0 := by linarith only [da, db]
    have ha01' : α 0 + α 1 = 0 :=
      (mul_eq_zero.mp ha01).resolve_right (by linarith only [hr2_ge_third] : (0 : ℝ) < 2 * r2 - 1 / 2).ne'
    have ha0 : α 0 = 0 := by
      have h1 : α 1 = -α 0 := by linarith only [ha01']
      rw [h1] at da; linarith only [da]
    have ha1 : α 1 = 0 := by linarith only [ha0, ha01']
    intro i; fin_cases i <;> assumption
  have hspan_top : Submodule.span ℝ (Set.range ![a, b, c - d]) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, finrank_euclideanSpace_fin]; simp
  let lam : ℝ := 2 * (2 * r2 - 1) / (4 * r2 - 1)
  have hlam_m : lam * (4 * r2 - 1) = 2 * (2 * r2 - 1) := div_mul_cancel₀ _ h4r_ne
  let w : Space 3 := (c + d) - lam • (a + b)
  have hwa : ⟪w, a⟫ = 0 := by
    simp only [w, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hna, ica, ida, iba]
    have hmul : (r2 - (1 : ℝ) / 2 + (r2 - 1 / 2) - lam * (r2 + (r2 - 1 / 2))) * (4 * r2 - 1) = 0 := by
      have h1 : (r2 - (1 : ℝ) / 2 + (r2 - 1 / 2) - lam * (r2 + (r2 - 1 / 2))) * (4 * r2 - 1) =
          (2 * r2 - 1) * (4 * r2 - 1) - (lam * (4 * r2 - 1)) * (2 * r2 - 1 / 2) := by ring
      rw [h1, hlam_m]; ring
    exact (mul_eq_zero.mp hmul).resolve_right h4r_ne
  have hwb : ⟪w, b⟫ = 0 := by
    simp only [w, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hnb, icb, idb, iab]
    have hmul : (r2 - (1 : ℝ) / 2 + (r2 - 1 / 2) - lam * (r2 - 1 / 2 + r2)) * (4 * r2 - 1) = 0 := by
      have h1 : (r2 - (1 : ℝ) / 2 + (r2 - 1 / 2) - lam * (r2 - 1 / 2 + r2)) * (4 * r2 - 1) =
          (2 * r2 - 1) * (4 * r2 - 1) - (lam * (4 * r2 - 1)) * (2 * r2 - 1 / 2) := by ring
      rw [h1, hlam_m]; ring
    exact (mul_eq_zero.mp hmul).resolve_right h4r_ne
  have hwcd : ⟪w, c - d⟫ = 0 := by
    have hcd0 : ⟪c + d, c - d⟫ = 0 := by
      rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, real_inner_comm c d, hnc, hnd]; ring
    simp only [w, inner_sub_left, real_inner_smul_left, inner_add_left, hcd0, hcd_orth_a, hcd_orth_b]
    ring
  have hw_orth : ∀ u ∈ Submodule.span ℝ (Set.range ![a, b, c - d]), ⟪w, u⟫ = 0 := by
    intro u hu
    rw [Submodule.mem_span_range_iff_exists_fun] at hu
    rcases hu with ⟨β, rfl⟩
    simp only [Fin.sum_univ_three, inner_add_right, real_inner_smul_right]
    change β 0 * ⟪w, a⟫ + β 1 * ⟪w, b⟫ + β 2 * ⟪w, c - d⟫ = 0
    rw [hwa, hwb, hwcd]; ring
  have hw0 : w = 0 := inner_self_eq_zero.mp (hw_orth w (hspan_top ▸ Submodule.mem_top))
  have hlin : c + d = lam • (a + b) := sub_eq_zero.mp hw0
  have hip_cd : ⟪c, d⟫ = (4 * r2 ^ 2 - 7 * r2 + 2) / (4 * r2 - 1) := by
    have hsq : ‖c + d‖ ^ 2 = lam ^ 2 * ‖a + b‖ ^ 2 := by
      rw [hlin, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [norm_add_sq_real, norm_add_sq_real, hnc, hnd, hna, hnb, iab] at hsq
    have hmul : (r2 + 2 * ⟪c, d⟫ + r2) * (4 * r2 - 1) ^ 2 =
        4 * (2 * r2 - 1) ^ 2 * (4 * r2 - 1) := by
      have h1 := congrArg (· * (4 * r2 - 1) ^ 2) hsq
      have h2 : (lam ^ 2 * (r2 + 2 * (r2 - (1 : ℝ) / 2) + r2)) * (4 * r2 - 1) ^ 2 =
          (lam * (4 * r2 - 1)) ^ 2 * (4 * r2 - 1) := by ring
      rw [h2, hlam_m] at h1; linarith only [h1]
    have h3 : (4 * r2 ^ 2 - 7 * r2 + 2) / (4 * r2 - 1) * (4 * r2 - 1) = 4 * r2 ^ 2 - 7 * r2 + 2 :=
      div_mul_cancel₀ _ h4r_ne
    have h2 : (⟪c, d⟫ - (4 * r2 ^ 2 - 7 * r2 + 2) / (4 * r2 - 1)) * (4 * r2 - 1) ^ 2 = 0 := by
      have h4 : (⟪c, d⟫ - (4 * r2 ^ 2 - 7 * r2 + 2) / (4 * r2 - 1)) * (4 * r2 - 1) ^ 2 =
          ⟪c, d⟫ * (4 * r2 - 1) ^ 2 - ((4 * r2 ^ 2 - 7 * r2 + 2) / (4 * r2 - 1) * (4 * r2 - 1)) * (4 * r2 - 1) := by ring
      rw [h4, h3]; linarith only [hmul]
    linarith only [(mul_eq_zero.mp h2).resolve_right (sq_pos_of_pos h4r_pos).ne']
  have hr2_gt_third : (1 : ℝ) / 3 < r2 := by
    have hcd_eq : ‖c - d‖ ^ 2 = 2 * r2 - 2 * ⟪c, d⟫ := by rw [norm_sub_sq_real, hnc, hnd]; ring
    rw [hip_cd] at hcd_eq
    have h3 : (4 * r2 ^ 2 - 7 * r2 + 2) / (4 * r2 - 1) * (4 * r2 - 1) = 4 * r2 ^ 2 - 7 * r2 + 2 :=
      div_mul_cancel₀ _ h4r_ne
    have hmul : (2 * r2 - 2 * ((4 * r2 ^ 2 - 7 * r2 + 2) / (4 * r2 - 1))) * (4 * r2 - 1) = 4 * (3 * r2 - 1) := by
      have h1 : (2 * r2 - 2 * ((4 * r2 ^ 2 - 7 * r2 + 2) / (4 * r2 - 1))) * (4 * r2 - 1) =
          2 * r2 * (4 * r2 - 1) - 2 * ((4 * r2 ^ 2 - 7 * r2 + 2) / (4 * r2 - 1) * (4 * r2 - 1)) := by ring
      rw [h1, h3]; ring
    have hpos_m : 0 < (2 * r2 - 2 * ((4 * r2 ^ 2 - 7 * r2 + 2) / (4 * r2 - 1))) * (4 * r2 - 1) :=
      mul_pos (by linarith only [hcd_sq_pos, hcd_eq]) h4r_pos
    linarith only [hmul, hpos_m]
  exact ⟨hr2_gt_third, hlin, hip_cd⟩

private lemma no_graph1_sphere3 {r2 : ℝ} (hr2 : r2 < (1 : ℝ) / 2)
    {v0 v1 v2 v3 v4 v6 : Space 3}
    (h02 : v0 ≠ v2) (h13 : v1 ≠ v3) (h46 : v4 ≠ v6)
    (hn0 : ‖v0‖ ^ 2 = r2) (hn1 : ‖v1‖ ^ 2 = r2) (hn2 : ‖v2‖ ^ 2 = r2)
    (hn3 : ‖v3‖ ^ 2 = r2) (hn4 : ‖v4‖ ^ 2 = r2) (hn6 : ‖v6‖ ^ 2 = r2)
    (he34 : dist v3 v4 = 1) (he23 : dist v2 v3 = 1) (he24 : dist v2 v4 = 1)
    (he03 : dist v0 v3 = 1) (he04 : dist v0 v4 = 1) (he12 : dist v1 v2 = 1)
    (he14 : dist v1 v4 = 1) (he06 : dist v0 v6 = 1) (he36 : dist v3 v6 = 1)
    (hnoK4 : dist v0 v2 < 1)
    (hd16 : dist v1 v6 ≤ 1) : False := by
  have hip : ∀ u v : Space 3, ‖u‖ ^ 2 = r2 → ‖v‖ ^ 2 = r2 → dist u v = 1 → ⟪u, v⟫ = r2 - (1 : ℝ) / 2 := by
    intro u v hu hv hd
    have h1 : ‖u - v‖ ^ 2 = 1 := by rw [← dist_eq_norm, hd]; norm_num
    have h2 := norm_sub_sq_real u v; linarith only [h1, h2, hu, hv]
  have hip_le : ∀ u v : Space 3, ‖u‖ ^ 2 = r2 → ‖v‖ ^ 2 = r2 → dist u v ≤ 1 → r2 - (1 : ℝ) / 2 ≤ ⟪u, v⟫ := by
    intro u v hu hv hd
    have h1 : ‖u - v‖ ^ 2 ≤ 1 := by rw [← dist_eq_norm]; nlinarith only [hd, dist_nonneg (x := u) (y := v)]
    have h2 := norm_sub_sq_real u v; linarith only [h1, h2, hu, hv]
  obtain ⟨hr2_third, _, htip02⟩ := diamond_linear_id hr2 h02 hn3 hn4 hn0 hn2 he34
    (by rw [dist_comm]; exact he03) (by rw [dist_comm]; exact he04)
    (by rw [dist_comm]; exact he23) (by rw [dist_comm]; exact he24)
  obtain ⟨_, hD2, _⟩ := diamond_linear_id hr2 h13 hn2 hn4 hn1 hn3 he24
    (by rw [dist_comm]; exact he12) (by rw [dist_comm]; exact he14)
    he23 (by rw [dist_comm]; exact he34)
  obtain ⟨_, hD3, htip46⟩ := diamond_linear_id hr2 h46 hn0 hn3 hn4 hn6 he03
    he04 he34 he06 he36
  have h4r_pos : 0 < 4 * r2 - 1 := by linarith only [hr2_third]
  have h4r_ne : 4 * r2 - 1 ≠ 0 := h4r_pos.ne'
  let lam : ℝ := 2 * (2 * r2 - 1) / (4 * r2 - 1)
  let e : ℝ := r2 - (1 : ℝ) / 2
  let dtip : ℝ := (4 * r2 ^ 2 - 7 * r2 + 2) / (4 * r2 - 1)
  have hlam_m : lam * (4 * r2 - 1) = 2 * (2 * r2 - 1) := div_mul_cancel₀ _ h4r_ne
  have hdtip_m : dtip * (4 * r2 - 1) = 4 * r2 ^ 2 - 7 * r2 + 2 := div_mul_cancel₀ _ h4r_ne
  have hr2_lt_38 : r2 < (3 : ℝ) / 8 := by
    have hlt : e < ⟪v0, v2⟫ := by
      have h1 : ‖v0 - v2‖ ^ 2 < 1 := by rw [← dist_eq_norm]; nlinarith only [hnoK4, dist_nonneg (x := v0) (y := v2)]
      have h2 := norm_sub_sq_real v0 v2; dsimp only [e]; linarith only [h1, h2, hn0, hn2]
    rw [htip02] at hlt
    have hmul : (dtip - e) * (4 * r2 - 1) = (3 - 8 * r2) / 2 := by
      have h1 : (dtip - e) * (4 * r2 - 1) = dtip * (4 * r2 - 1) - e * (4 * r2 - 1) := by ring
      rw [h1, hdtip_m]; dsimp only [e]; ring
    have hpos : 0 < (dtip - e) * (4 * r2 - 1) :=
      mul_pos (by dsimp only [dtip]; linarith only [hlt]) h4r_pos
    linarith only [hmul, hpos]
  have i42 : ⟪v4, v2⟫ = e := by rw [real_inner_comm]; exact hip v2 v4 hn2 hn4 he24
  have i32 : ⟪v3, v2⟫ = e := by rw [real_inner_comm]; exact hip v2 v3 hn2 hn3 he23
  have i26 : ⟪v2, v6⟫ = lam * (dtip + e) - e := by
    have h := congrArg (fun z => ⟪z, v2⟫) hD3
    simp only [inner_add_left, real_inner_smul_left] at h
    rw [i42, i32, htip02, real_inner_comm v2 v6] at h
    dsimp only [lam, e, dtip] at h ⊢; linarith only [h]
  have i16 : ⟪v1, v6⟫ = lam * (⟪v2, v6⟫ + dtip) - e := by
    have h := congrArg (fun z => ⟪z, v6⟫) hD2
    simp only [inner_add_left, real_inner_smul_left] at h
    rw [hip v3 v6 hn3 hn6 he36, htip46] at h
    dsimp only [lam, e, dtip]; linarith only [h]
  have hge16 : e ≤ ⟪v1, v6⟫ := hip_le v1 v6 hn1 hn6 hd16
  rw [i16, i26] at hge16
  have hmul : (lam * (lam * (dtip + e) - e + dtip) - e - e) * (4 * r2 - 1) ^ 3 =
      -4 * (2 * r2 - 1) * (3 * r2 - 1) * (8 * r2 - 3) := by
    have h1 : (lam * (lam * (dtip + e) - e + dtip) - e - e) * (4 * r2 - 1) ^ 3 =
        (lam * (4 * r2 - 1)) * ((lam * (4 * r2 - 1)) * (dtip * (4 * r2 - 1) + e * (4 * r2 - 1)) -
          e * (4 * r2 - 1) ^ 2 + dtip * (4 * r2 - 1) * (4 * r2 - 1)) - 2 * e * (4 * r2 - 1) ^ 3 := by ring
    rw [h1, hlam_m, hdtip_m]; dsimp only [e]; ring
  have hnn : 0 ≤ (lam * (lam * (dtip + e) - e + dtip) - e - e) * (4 * r2 - 1) ^ 3 :=
    mul_nonneg (by linarith only [hge16]) (pow_nonneg h4r_pos.le 3)
  have hneg : -4 * (2 * r2 - 1) * (3 * r2 - 1) * (8 * r2 - 3) < 0 := by
    have h1 : 2 * r2 - 1 < 0 := by linarith only [hr2]
    have h2 : 0 < 3 * r2 - 1 := by linarith only [hr2_third]
    have h3 : 8 * r2 - 3 < 0 := by linarith only [hr2_lt_38]
    have h13 : 0 < (2 * r2 - 1) * (8 * r2 - 3) := mul_pos_of_neg_of_neg h1 h3
    have h123 : 0 < (2 * r2 - 1) * (8 * r2 - 3) * (3 * r2 - 1) := mul_pos h13 h2
    linarith only [h123]
  linarith only [hmul, hnn, hneg]

private lemma moser_partB_alg {r2 S_ip : ℝ}
    (hr2_third : (1 : ℝ) / 3 < r2) (hr2_lt_38 : r2 < (3 : ℝ) / 8)
    (hS_eq : (2 * (2 * r2 - 1) / (4 * r2 - 1)) ^ 2 * S_ip =
      (4 * r2 - 3) * (8 * r2 - 3) / (2 * (4 * r2 - 1)))
    (hnn : 0 ≤ (2 * (2 * r2 - 1) / (4 * r2 - 1) * S_ip - 4 * (r2 - (1 : ℝ) / 2)) ^ 2 -
      (2 * (2 * r2 - 1) / (4 * r2 - 1)) ^ 2 *
        ((4 * (1 - 1 / (4 * r2)) - 1) -
          (S_ip - 4 * ((r2 - (1 : ℝ) / 2) / r2) ^ 2 * r2) ^ 2 / (4 * (1 - 1 / (4 * r2)) - 1))) :
    0 ≤ 16 * r2 ^ 2 - 20 * r2 + 5 := by
  let e : ℝ := r2 - (1 : ℝ) / 2
  let alpha : ℝ := e / r2
  let rN2 : ℝ := 1 - 1 / (4 * r2)
  let m2 : ℝ := 4 * rN2 - 1
  let lam : ℝ := 2 * (2 * r2 - 1) / (4 * r2 - 1)
  have hr2_pos : 0 < r2 := by linarith only [hr2_third]
  have hr2_ne : r2 ≠ 0 := hr2_pos.ne'
  have h4r_pos : 0 < 4 * r2 - 1 := by linarith only [hr2_third]
  have h4r_ne : 4 * r2 - 1 ≠ 0 := h4r_pos.ne'
  have h2r_ne : 2 * r2 - 1 ≠ 0 := by linarith only [hr2_lt_38]
  have h3r_ne : 3 * r2 - 1 ≠ 0 := by linarith only [hr2_third]
  have h2r2_ne : (2 * r2 - 1) ^ 2 ≠ 0 := pow_ne_zero 2 h2r_ne
  have h8_2r2_ne : 8 * (2 * r2 - 1) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) h2r2_ne
  have h8r_2r2_ne : 8 * r2 * (2 * r2 - 1) ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hr2_ne) h2r2_ne
  have h16_2r2_ne : 16 * (2 * r2 - 1) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) h2r2_ne
  have h16_den_ne : 16 * (2 * r2 - 1) ^ 2 * (3 * r2 - 1) ≠ 0 := mul_ne_zero h16_2r2_ne h3r_ne
  have h4_tot_ne : 4 * r2 * (4 * r2 - 1) ^ 2 * (2 * r2 - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hr2_ne) (pow_ne_zero 2 h4r_ne)) h2r2_ne
  have hlam_m : lam * (4 * r2 - 1) = 2 * (2 * r2 - 1) := div_mul_cancel₀ _ h4r_ne
  have halpha_m : alpha * r2 = e := div_mul_cancel₀ _ hr2_ne
  have hrN2_eq : rN2 = (4 * r2 - 1) / (4 * r2) := by
    dsimp only [rN2]; rw [eq_div_iff (by linarith only [hr2_pos] : 4 * r2 ≠ 0), sub_mul, one_mul,
      div_mul_cancel₀ _ (by linarith only [hr2_pos] : 4 * r2 ≠ 0)]
  have hm2_eq : m2 = (3 * r2 - 1) / r2 := by
    dsimp only [m2]; rw [hrN2_eq, eq_div_iff hr2_ne, sub_mul, one_mul, mul_div_assoc',
      show 4 * (4 * r2 - 1) / (4 * r2) * r2 = 4 * r2 - 1 by
        rw [div_mul_eq_mul_div, div_eq_iff (by linarith only [hr2_pos] : 4 * r2 ≠ 0)]; ring]
    ring
  have hS_val : S_ip = (4 * r2 - 3) * (4 * r2 - 1) * (8 * r2 - 3) / (8 * (2 * r2 - 1) ^ 2) := by
    rw [eq_div_iff h8_2r2_ne]
    have h2 := congrArg (· * (2 * (4 * r2 - 1) ^ 2)) hS_eq
    have hL : lam ^ 2 * S_ip * (2 * (4 * r2 - 1) ^ 2) = S_ip * (2 * (lam * (4 * r2 - 1)) ^ 2) := by ring
    have hR : (4 * r2 - 3) * (8 * r2 - 3) / (2 * (4 * r2 - 1)) * (2 * (4 * r2 - 1) ^ 2) =
        ((4 * r2 - 3) * (8 * r2 - 3) / (2 * (4 * r2 - 1)) * (2 * (4 * r2 - 1))) * (4 * r2 - 1) := by ring
    change lam ^ 2 * S_ip * (2 * (4 * r2 - 1) ^ 2) = _ at h2
    rw [hL, hR, hlam_m, div_mul_cancel₀ _ (by linarith only [h4r_pos] : 2 * (4 * r2 - 1) ≠ 0)] at h2
    linarith only [h2]
  have hu34 : S_ip - 4 * alpha ^ 2 * r2 =
      (80 * r2 ^ 3 - 120 * r2 ^ 2 + 55 * r2 - 8) / (8 * r2 * (2 * r2 - 1) ^ 2) := by
    rw [hS_val, eq_div_iff h8r_2r2_ne]
    have hstep : ((4 * r2 - 3) * (4 * r2 - 1) * (8 * r2 - 3) / (8 * (2 * r2 - 1) ^ 2) - 4 * alpha ^ 2 * r2) *
        (8 * r2 * (2 * r2 - 1) ^ 2) =
        ((4 * r2 - 3) * (4 * r2 - 1) * (8 * r2 - 3) / (8 * (2 * r2 - 1) ^ 2) * (8 * (2 * r2 - 1) ^ 2)) * r2 -
        32 * (alpha * r2) ^ 2 * (2 * r2 - 1) ^ 2 := by ring
    rw [hstep, div_mul_cancel₀ _ h8_2r2_ne, halpha_m]; dsimp only [e]; ring
  have htermS : lam * S_ip - 4 * e = -(4 * r2 - 1) / (4 * (2 * r2 - 1)) := by
    rw [hS_val, eq_div_iff (by linarith only [hr2_lt_38] : 4 * (2 * r2 - 1) ≠ 0)]
    have hstep : (lam * ((4 * r2 - 3) * (4 * r2 - 1) * (8 * r2 - 3) / (8 * (2 * r2 - 1) ^ 2)) - 4 * e) *
        (4 * (2 * r2 - 1)) * (2 * r2 - 1) =
        (lam * (4 * r2 - 1)) * ((4 * r2 - 3) * (8 * r2 - 3) / (8 * (2 * r2 - 1) ^ 2) * (8 * (2 * r2 - 1) ^ 2)) / 2 -
        16 * e * (2 * r2 - 1) ^ 2 := by ring
    have hstep2 : (lam * ((4 * r2 - 3) * (4 * r2 - 1) * (8 * r2 - 3) / (8 * (2 * r2 - 1) ^ 2)) - 4 * e) *
        (4 * (2 * r2 - 1)) * (2 * r2 - 1) = -(4 * r2 - 1) * (2 * r2 - 1) := by
      rw [hstep, hlam_m, div_mul_cancel₀ _ h8_2r2_ne]; dsimp only [e]; ring
    exact mul_right_cancel₀ h2r_ne hstep2
  have htermD2 : lam ^ 2 * (m2 - (S_ip - 4 * alpha ^ 2 * r2) ^ 2 / m2) =
      (176 * r2 ^ 3 - 248 * r2 ^ 2 + 111 * r2 - 16) / (16 * (2 * r2 - 1) ^ 2 * (3 * r2 - 1)) := by
    rw [hu34, hm2_eq, eq_div_iff h16_den_ne]
    have hinner_d : ((3 * r2 - 1) / r2 -
        ((80 * r2 ^ 3 - 120 * r2 ^ 2 + 55 * r2 - 8) / (8 * r2 * (2 * r2 - 1) ^ 2)) ^ 2 / ((3 * r2 - 1) / r2)) *
        (64 * r2 * (2 * r2 - 1) ^ 4 * (3 * r2 - 1)) =
        r2 * (4 * r2 - 1) ^ 2 * (176 * r2 ^ 3 - 248 * r2 ^ 2 + 111 * r2 - 16) := by
      have hstep1 : ((3 * r2 - 1) / r2) * (64 * r2 * (2 * r2 - 1) ^ 4 * (3 * r2 - 1)) =
          ((3 * r2 - 1) / r2 * r2) * (64 * (2 * r2 - 1) ^ 4 * (3 * r2 - 1)) := by ring
      have hstep2 : (((80 * r2 ^ 3 - 120 * r2 ^ 2 + 55 * r2 - 8) / (8 * r2 * (2 * r2 - 1) ^ 2)) ^ 2 / ((3 * r2 - 1) / r2)) *
          (64 * r2 * (2 * r2 - 1) ^ 4 * (3 * r2 - 1)) =
          (80 * r2 ^ 3 - 120 * r2 ^ 2 + 55 * r2 - 8) ^ 2 := by
        have hden2 : (3 * r2 - 1) / r2 ≠ 0 := div_ne_zero h3r_ne hr2_ne
        rw [div_mul_eq_mul_div, div_eq_iff hden2, div_pow]
        have hsub : (80 * r2 ^ 3 - 120 * r2 ^ 2 + 55 * r2 - 8) ^ 2 / (8 * r2 * (2 * r2 - 1) ^ 2) ^ 2 *
            (64 * r2 * (2 * r2 - 1) ^ 4 * (3 * r2 - 1)) * r2 =
            (80 * r2 ^ 3 - 120 * r2 ^ 2 + 55 * r2 - 8) ^ 2 / (8 * r2 * (2 * r2 - 1) ^ 2) ^ 2 *
            (8 * r2 * (2 * r2 - 1) ^ 2) ^ 2 * (3 * r2 - 1) := by ring
        have hsub2 : (80 * r2 ^ 3 - 120 * r2 ^ 2 + 55 * r2 - 8) ^ 2 * ((3 * r2 - 1) / r2) * r2 =
            (80 * r2 ^ 3 - 120 * r2 ^ 2 + 55 * r2 - 8) ^ 2 * ((3 * r2 - 1) / r2 * r2) := by ring
        apply mul_right_cancel₀ hr2_ne
        rw [hsub, div_mul_cancel₀ _ (pow_ne_zero 2 h8r_2r2_ne), hsub2, div_mul_cancel₀ _ hr2_ne]
      rw [sub_mul, hstep1, div_mul_cancel₀ _ hr2_ne, hstep2]; ring
    have hmul_tot : lam ^ 2 * ((3 * r2 - 1) / r2 -
        ((80 * r2 ^ 3 - 120 * r2 ^ 2 + 55 * r2 - 8) / (8 * r2 * (2 * r2 - 1) ^ 2)) ^ 2 / ((3 * r2 - 1) / r2)) *
        (16 * (2 * r2 - 1) ^ 2 * (3 * r2 - 1)) * (4 * r2 * (4 * r2 - 1) ^ 2 * (2 * r2 - 1) ^ 2) =
        (176 * r2 ^ 3 - 248 * r2 ^ 2 + 111 * r2 - 16) * (4 * r2 * (4 * r2 - 1) ^ 2 * (2 * r2 - 1) ^ 2) := by
      have hL : lam ^ 2 * ((3 * r2 - 1) / r2 -
          ((80 * r2 ^ 3 - 120 * r2 ^ 2 + 55 * r2 - 8) / (8 * r2 * (2 * r2 - 1) ^ 2)) ^ 2 / ((3 * r2 - 1) / r2)) *
          (16 * (2 * r2 - 1) ^ 2 * (3 * r2 - 1)) * (4 * r2 * (4 * r2 - 1) ^ 2 * (2 * r2 - 1) ^ 2) =
          (lam * (4 * r2 - 1)) ^ 2 * (((3 * r2 - 1) / r2 -
            ((80 * r2 ^ 3 - 120 * r2 ^ 2 + 55 * r2 - 8) / (8 * r2 * (2 * r2 - 1) ^ 2)) ^ 2 / ((3 * r2 - 1) / r2)) *
            (64 * r2 * (2 * r2 - 1) ^ 4 * (3 * r2 - 1))) := by ring
      rw [hL, hlam_m, hinner_d]; ring
    exact mul_right_cancel₀ h4_tot_ne hmul_tot
  have hnn' : 0 ≤ (lam * S_ip - 4 * e) ^ 2 - lam ^ 2 * (m2 - (S_ip - 4 * alpha ^ 2 * r2) ^ 2 / m2) := hnn
  rw [htermS, htermD2] at hnn'
  have hden_pos : 0 < 16 * (2 * r2 - 1) ^ 2 * (3 * r2 - 1) := by
    have h1 : 0 < (2 * r2 - 1) ^ 2 := sq_pos_of_ne_zero h2r_ne
    nlinarith only [h1, hr2_third]
  have hmul_final : ((-(4 * r2 - 1) / (4 * (2 * r2 - 1))) ^ 2 -
      (176 * r2 ^ 3 - 248 * r2 ^ 2 + 111 * r2 - 16) / (16 * (2 * r2 - 1) ^ 2 * (3 * r2 - 1))) *
      (16 * (2 * r2 - 1) ^ 2 * (3 * r2 - 1)) =
      -(8 * r2 - 3) * (16 * r2 ^ 2 - 20 * r2 + 5) := by
    rw [sub_mul, div_mul_cancel₀ _ hden_pos.ne', div_pow]
    have h1 : (-(4 * r2 - 1)) ^ 2 / (4 * (2 * r2 - 1)) ^ 2 * (16 * (2 * r2 - 1) ^ 2 * (3 * r2 - 1)) =
        ((-(4 * r2 - 1)) ^ 2 / (16 * (2 * r2 - 1) ^ 2) * (16 * (2 * r2 - 1) ^ 2)) * (3 * r2 - 1) := by
      have : (4 * (2 * r2 - 1)) ^ 2 = 16 * (2 * r2 - 1) ^ 2 := by ring
      rw [this]; ring
    rw [h1, div_mul_cancel₀ _ h16_2r2_ne]; ring
  have hnum_nn : 0 ≤ -(8 * r2 - 3) * (16 * r2 ^ 2 - 20 * r2 + 5) := by
    have := mul_nonneg hnn' hden_pos.le
    linarith only [hmul_final, this]
  have h83 : 0 < -(8 * r2 - 3) := by linarith only [hr2_lt_38]
  nlinarith only [hnum_nn, h83]

private lemma moser_partA_alg {r2 : ℝ}
    (hr2_third : (1 : ℝ) / 3 < r2) (hr2_lt_38 : r2 < (3 : ℝ) / 8)
    (h2 : (2 * (2 * r2 - 1) / (4 * r2 - 1)) ^ 2 *
      ((1 - 1 / (2 * (1 - 1 / (4 * r2)))) * (4 * (1 - 1 / (4 * r2)) - 1) +
        4 * ((r2 - (1 : ℝ) / 2) / r2) ^ 2 * r2) <
      (4 * r2 - 3) * (8 * r2 - 3) / (2 * (4 * r2 - 1))) :
    16 * r2 ^ 2 - 20 * r2 + 5 < 0 := by
  let e : ℝ := r2 - (1 : ℝ) / 2
  let alpha : ℝ := e / r2
  let rN2 : ℝ := 1 - 1 / (4 * r2)
  let m2 : ℝ := 4 * rN2 - 1
  let lam : ℝ := 2 * (2 * r2 - 1) / (4 * r2 - 1)
  have hr2_pos : 0 < r2 := by linarith only [hr2_third]
  have hr2_ne : r2 ≠ 0 := hr2_pos.ne'
  have h4r_pos : 0 < 4 * r2 - 1 := by linarith only [hr2_third]
  have h4r_ne : 4 * r2 - 1 ≠ 0 := h4r_pos.ne'
  have hlam_m : lam * (4 * r2 - 1) = 2 * (2 * r2 - 1) := div_mul_cancel₀ _ h4r_ne
  have halpha_m : alpha * r2 = e := div_mul_cancel₀ _ hr2_ne
  have hrN2_eq : rN2 = (4 * r2 - 1) / (4 * r2) := by
    dsimp only [rN2]; rw [eq_div_iff (by linarith only [hr2_pos] : 4 * r2 ≠ 0), sub_mul, one_mul,
      div_mul_cancel₀ _ (by linarith only [hr2_pos] : 4 * r2 ≠ 0)]
  have hm2_eq : m2 = (3 * r2 - 1) / r2 := by
    dsimp only [m2]; rw [hrN2_eq, eq_div_iff hr2_ne, sub_mul, one_mul, mul_div_assoc',
      show 4 * (4 * r2 - 1) / (4 * r2) * r2 = 4 * r2 - 1 by
        rw [div_mul_eq_mul_div, div_eq_iff (by linarith only [hr2_pos] : 4 * r2 ≠ 0)]; ring]
    ring
  have hinner : (1 - 1 / (2 * rN2)) * m2 + 4 * alpha ^ 2 * r2 = (2 * r2 - 1) * (8 * r2 - 3) / (4 * r2 - 1) := by
    have h2rN_m : (1 - 1 / (2 * rN2)) * (4 * r2 - 1) = 2 * r2 - 1 := by
      rw [hrN2_eq, sub_mul, one_mul]
      have hdiv : 1 / (2 * ((4 * r2 - 1) / (4 * r2))) * (4 * r2 - 1) = 2 * r2 := by
        have hden : 2 * ((4 * r2 - 1) / (4 * r2)) ≠ 0 := by
          rw [mul_div_assoc']; exact div_ne_zero (by linarith only [h4r_pos]) (by linarith only [hr2_pos])
        rw [one_div, inv_mul_eq_iff_eq_mul₀ hden]
        have : 2 * ((4 * r2 - 1) / (4 * r2)) * (2 * r2) = (4 * r2 - 1) / (4 * r2) * (4 * r2) := by ring
        rw [this, div_mul_cancel₀ _ (by linarith only [hr2_pos] : 4 * r2 ≠ 0)]
      rw [hdiv]; ring
    rw [eq_div_iff h4r_ne, add_mul, mul_comm _ m2, mul_assoc, h2rN_m, hm2_eq]
    have hmul_r2 : ((3 * r2 - 1) / r2 * (2 * r2 - 1) + 4 * alpha ^ 2 * r2 * (4 * r2 - 1) -
        (2 * r2 - 1) * (8 * r2 - 3)) * r2 = 0 := by
      have hstep : ((3 * r2 - 1) / r2 * (2 * r2 - 1) + 4 * alpha ^ 2 * r2 * (4 * r2 - 1) -
          (2 * r2 - 1) * (8 * r2 - 3)) * r2 =
          ((3 * r2 - 1) / r2 * r2) * (2 * r2 - 1) + 4 * (alpha * r2) ^ 2 * (4 * r2 - 1) -
          (2 * r2 - 1) * (8 * r2 - 3) * r2 := by ring
      rw [hstep, div_mul_cancel₀ _ hr2_ne, halpha_m]; dsimp only [e]; ring
    linarith only [(mul_eq_zero.mp hmul_r2).resolve_right hr2_ne]
  have h2_lt : lam ^ 2 * ((1 - 1 / (2 * rN2)) * m2 + 4 * alpha ^ 2 * r2) <
      (4 * r2 - 3) * (8 * r2 - 3) / (2 * (4 * r2 - 1)) := h2
  rw [hinner] at h2_lt
  have hdiff : ((4 * r2 - 3) * (8 * r2 - 3) / (2 * (4 * r2 - 1)) -
      lam ^ 2 * ((2 * r2 - 1) * (8 * r2 - 3) / (4 * r2 - 1))) * (2 * (4 * r2 - 1) ^ 3) =
      (8 * r2 - 3) * (16 * r2 ^ 2 - 20 * r2 + 5) := by
    have hstep : ((4 * r2 - 3) * (8 * r2 - 3) / (2 * (4 * r2 - 1)) -
        lam ^ 2 * ((2 * r2 - 1) * (8 * r2 - 3) / (4 * r2 - 1))) * (2 * (4 * r2 - 1) ^ 3) =
        ((4 * r2 - 3) * (8 * r2 - 3) / (2 * (4 * r2 - 1)) * (2 * (4 * r2 - 1))) * (4 * r2 - 1) ^ 2 -
        2 * (lam * (4 * r2 - 1)) ^ 2 * ((2 * r2 - 1) * (8 * r2 - 3) / (4 * r2 - 1) * (4 * r2 - 1)) := by ring
    rw [hstep, div_mul_cancel₀ _ (by linarith only [h4r_pos] : 2 * (4 * r2 - 1) ≠ 0),
      hlam_m, div_mul_cancel₀ _ h4r_ne]; ring
  have h2' : 0 < (4 * r2 - 3) * (8 * r2 - 3) / (2 * (4 * r2 - 1)) -
      lam ^ 2 * ((2 * r2 - 1) * (8 * r2 - 3) / (4 * r2 - 1)) := by linarith only [h2_lt]
  have hden : 0 < 2 * (4 * r2 - 1) ^ 3 := mul_pos two_pos (pow_pos h4r_pos 3)
  have hpos : 0 < (8 * r2 - 3) * (16 * r2 ^ 2 - 20 * r2 + 5) := by
    have := mul_pos h2' hden; linarith only [hdiff, this]
  have h83 : 8 * r2 - 3 < 0 := by linarith only [hr2_lt_38]
  nlinarith only [hpos, h83]

private lemma no_moser_sphere3 {r2 : ℝ} (hr2 : r2 < (1 : ℝ) / 2)
    {v0 v1 v2 v3 v4 v5 v6 : Space 3}
    (h05 : v0 ≠ v5) (h06 : v0 ≠ v6)
    (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h23 : v2 ≠ v3) (h24 : v2 ≠ v4)
    (hn0 : ‖v0‖ ^ 2 = r2) (hn1 : ‖v1‖ ^ 2 = r2) (hn2 : ‖v2‖ ^ 2 = r2)
    (hn3 : ‖v3‖ ^ 2 = r2) (hn4 : ‖v4‖ ^ 2 = r2) (hn5 : ‖v5‖ ^ 2 = r2) (hn6 : ‖v6‖ ^ 2 = r2)
    (he01 : dist v0 v1 = 1) (he02 : dist v0 v2 = 1) (he03 : dist v0 v3 = 1) (he04 : dist v0 v4 = 1)
    (he12 : dist v1 v2 = 1) (he16 : dist v1 v6 = 1) (he26 : dist v2 v6 = 1)
    (he34 : dist v3 v4 = 1) (he35 : dist v3 v5 = 1) (he45 : dist v4 v5 = 1)
    (he56 : dist v5 v6 = 1)
    (hnoK4 : dist v0 v6 < 1)
    (hd13 : dist v1 v3 ≤ 1) (hd14 : dist v1 v4 ≤ 1) (hd23 : dist v2 v3 ≤ 1) (hd24 : dist v2 v4 ≤ 1)
    (hd15 : dist v1 v5 ≤ 1) (hd25 : dist v2 v5 ≤ 1) : False := by
  have hip : ∀ u v : Space 3, ‖u‖ ^ 2 = r2 → ‖v‖ ^ 2 = r2 → dist u v = 1 → ⟪u, v⟫ = r2 - (1 : ℝ) / 2 := by
    intro u v hu hv hd
    have h1 : ‖u - v‖ ^ 2 = 1 := by rw [← dist_eq_norm, hd]; norm_num
    have h2 := norm_sub_sq_real u v; linarith only [h1, h2, hu, hv]
  have hip_le : ∀ u v : Space 3, ‖u‖ ^ 2 = r2 → ‖v‖ ^ 2 = r2 → dist u v ≤ 1 → r2 - (1 : ℝ) / 2 ≤ ⟪u, v⟫ := by
    intro u v hu hv hd
    have h1 : ‖u - v‖ ^ 2 ≤ 1 := by rw [← dist_eq_norm]; nlinarith only [hd, dist_nonneg (x := u) (y := v)]
    have h2 := norm_sub_sq_real u v; linarith only [h1, h2, hu, hv]
  obtain ⟨hr2_third, hD1, htip06⟩ := diamond_linear_id hr2 h06 hn1 hn2 hn0 hn6 he12
    (by rw [dist_comm]; exact he01) (by rw [dist_comm]; exact he02) he16 he26
  obtain ⟨_, hD2, htip05⟩ := diamond_linear_id hr2 h05 hn3 hn4 hn0 hn5 he34
    (by rw [dist_comm]; exact he03) (by rw [dist_comm]; exact he04) he35 he45
  have hr2_pos : 0 < r2 := by linarith only [hr2_third]
  have hr2_ne : r2 ≠ 0 := hr2_pos.ne'
  have h4r_pos : 0 < 4 * r2 - 1 := by linarith only [hr2_third]
  have h4r_ne : 4 * r2 - 1 ≠ 0 := h4r_pos.ne'
  have hr2_lt_38 : r2 < (3 : ℝ) / 8 := by
    have hlt : r2 - (1 : ℝ) / 2 < ⟪v0, v6⟫ := by
      have h1 : ‖v0 - v6‖ ^ 2 < 1 := by rw [← dist_eq_norm]; nlinarith only [hnoK4, dist_nonneg (x := v0) (y := v6)]
      have h2 := norm_sub_sq_real v0 v6; linarith only [h1, h2, hn0, hn6]
    rw [htip06] at hlt
    have hmul : ((4 * r2 ^ 2 - 7 * r2 + 2) / (4 * r2 - 1) - (r2 - (1 : ℝ) / 2)) * (4 * r2 - 1) = (3 - 8 * r2) / 2 := by
      field_simp [h4r_ne]; ring
    have hpos : 0 < ((4 * r2 ^ 2 - 7 * r2 + 2) / (4 * r2 - 1) - (r2 - (1 : ℝ) / 2)) * (4 * r2 - 1) :=
      mul_pos (by linarith only [hlt]) h4r_pos
    linarith only [hmul, hpos]
  let e : ℝ := r2 - (1 : ℝ) / 2
  let alpha : ℝ := e / r2
  let rN2 : ℝ := 1 - 1 / (4 * r2)
  let m2 : ℝ := 4 * rN2 - 1
  let eN : ℝ := rN2 - (1 : ℝ) / 2
  let lam : ℝ := 2 * (2 * r2 - 1) / (4 * r2 - 1)
  have hrN2_gt : (1 : ℝ) / 4 < rN2 := by
    have hmul : (rN2 - (1 : ℝ) / 4) * (4 * r2) = 3 * r2 - 1 := by dsimp only [rN2]; field_simp [hr2_ne]; ring
    have hpos : 0 < (rN2 - (1 : ℝ) / 4) * (4 * r2) := by linarith only [hmul, hr2_third]
    nlinarith only [hpos, hr2_pos]
  have hrN2_lt : rN2 < (1 : ℝ) / 3 := by
    have hmul : ((1 : ℝ) / 3 - rN2) * (12 * r2) = 3 - 8 * r2 := by dsimp only [rN2]; field_simp [hr2_ne]; ring
    have hpos : 0 < ((1 : ℝ) / 3 - rN2) * (12 * r2) := by linarith only [hmul, hr2_lt_38]
    nlinarith only [hpos, hr2_pos]
  have hrN2_ne : rN2 ≠ 0 := by linarith only [hrN2_gt]
  have hm2_pos : 0 < m2 := by dsimp only [m2]; linarith only [hrN2_gt]
  have hm2_ne : m2 ≠ 0 := hm2_pos.ne'
  let y1 : Space 3 := v1 - alpha • v0
  let y2 : Space 3 := v2 - alpha • v0
  let y3 : Space 3 := v3 - alpha • v0
  let y4 : Space 3 := v4 - alpha • v0
  have hy_orth : ∀ x : Space 3, ‖x‖ ^ 2 = r2 → dist v0 x = 1 → ⟪x - alpha • v0, v0⟫ = 0 := by
    intro x hnx hd
    have hx0 : ⟪x, v0⟫ = r2 - (1 : ℝ) / 2 := by rw [real_inner_comm]; exact hip v0 x hn0 hnx hd
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn0, hx0]
    dsimp only [alpha, e]
    have hmul : (r2 - (1 : ℝ) / 2 - (r2 - 1 / 2) / r2 * r2) * r2 = 0 := by field_simp [hr2_ne]; ring
    exact (mul_eq_zero.mp hmul).resolve_right hr2_ne
  have hy_ip : ∀ x z : Space 3, ‖x‖ ^ 2 = r2 → ‖z‖ ^ 2 = r2 → dist v0 x = 1 → dist v0 z = 1 →
      ⟪x - alpha • v0, z - alpha • v0⟫ = ⟪x, z⟫ - alpha ^ 2 * r2 := by
    intro x z hnx hnz hdx hdz
    have hx0 : ⟪x, v0⟫ = r2 - (1 : ℝ) / 2 := by rw [real_inner_comm]; exact hip v0 x hn0 hnx hdx
    have hz0 : ⟪v0, z⟫ = r2 - (1 : ℝ) / 2 := hip v0 z hn0 hnz hdz
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hn0, hx0, hz0]
    dsimp only [alpha, e]
    have hmul : ((⟪x, z⟫ - (r2 - 1 / 2) / r2 * (r2 - 1 / 2) -
        ((r2 - 1 / 2) / r2 * (r2 - 1 / 2) - (r2 - 1 / 2) / r2 * ((r2 - 1 / 2) / r2 * r2))) -
        (⟪x, z⟫ - ((r2 - 1 / 2) / r2) ^ 2 * r2)) * r2 ^ 2 = 0 := by
      field_simp [hr2_ne]; ring
    linarith only [(mul_eq_zero.mp hmul).resolve_right (sq_pos_of_pos hr2_pos).ne']
  have hy_norm : ∀ x : Space 3, ‖x‖ ^ 2 = r2 → dist v0 x = 1 → ‖x - alpha • v0‖ ^ 2 = rN2 := by
    intro x hnx hdx
    rw [← real_inner_self_eq_norm_sq, hy_ip x x hnx hnx hdx hdx, real_inner_self_eq_norm_sq, hnx]
    dsimp only [alpha, e, rN2]
    have hmul : ((r2 - ((r2 - 1 / 2) / r2) ^ 2 * r2) - (1 - 1 / (4 * r2))) * (4 * r2 ^ 2) = 0 := by
      field_simp [hr2_ne]; ring
    linarith only [(mul_eq_zero.mp hmul).resolve_right (by positivity : (4 * r2 ^ 2) ≠ 0)]
  have hy_dist : ∀ x z : Space 3, ‖(x - alpha • v0) - (z - alpha • v0)‖ ^ 2 = dist x z ^ 2 := by
    intro x z; rw [show (x - alpha • v0) - (z - alpha • v0) = x - z by abel, dist_eq_norm]
  have hy1n : ‖y1‖ ^ 2 = rN2 := hy_norm v1 hn1 he01
  have hy2n : ‖y2‖ ^ 2 = rN2 := hy_norm v2 hn2 he02
  have hy3n : ‖y3‖ ^ 2 = rN2 := hy_norm v3 hn3 he03
  have hy4n : ‖y4‖ ^ 2 = rN2 := hy_norm v4 hn4 he04
  have hy12_ip : ⟪y1, y2⟫ = eN := by
    have h := hy_dist v1 v2; rw [he12, norm_sub_sq_real, hy1n, hy2n] at h; dsimp only [eN]; linarith only [h]
  have hy34_ip : ⟪y3, y4⟫ = eN := by
    have h := hy_dist v3 v4; rw [he34, norm_sub_sq_real, hy3n, hy4n] at h; dsimp only [eN]; linarith only [h]
  have hy_le : ∀ x z : Space 3, ‖x‖ ^ 2 = r2 → ‖z‖ ^ 2 = r2 → dist v0 x = 1 → dist v0 z = 1 →
      dist x z ≤ 1 → eN ≤ ⟪x - alpha • v0, z - alpha • v0⟫ := by
    intro x z hnx hnz hdx hdz hxz
    have h := hy_dist x z
    have hle1 : dist x z ^ 2 ≤ 1 := by nlinarith only [hxz, dist_nonneg (x := x) (y := z)]
    rw [norm_sub_sq_real, hy_norm x hnx hdx, hy_norm z hnz hdz] at h
    dsimp only [eN]; linarith only [h, hle1]
  let u : Space 3 := y1 + y2
  let w : Space 3 := y1 - y2
  have hu_sq : ‖u‖ ^ 2 = m2 := by
    dsimp only [u, m2]; rw [norm_add_sq_real, hy1n, hy2n, hy12_ip]; dsimp only [eN]; ring
  have hw_sq : ‖w‖ ^ 2 = 1 := by
    dsimp only [w]; rw [norm_sub_sq_real, hy1n, hy2n, hy12_ip]; dsimp only [eN]; ring
  have huw : ⟪u, w⟫ = 0 := by
    have hdiff_sq : ∀ p q : Space 3, ⟪p + q, p - q⟫ = ‖p‖ ^ 2 - ‖q‖ ^ 2 := fun p q => by
      rw [inner_add_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm p q]; ring
    dsimp only [u, w]; rw [hdiff_sq y1 y2, hy1n, hy2n, sub_self]
  have hwu : ⟪w, u⟫ = 0 := by rw [real_inner_comm]; exact huw
  have hu0 : ⟪u, v0⟫ = 0 := by dsimp only [u]; rw [inner_add_left, hy_orth v1 hn1 he01, hy_orth v2 hn2 he02, add_zero]
  have hw0 : ⟪w, v0⟫ = 0 := by dsimp only [w]; rw [inner_sub_left, hy_orth v1 hn1 he01, hy_orth v2 hn2 he02, sub_self]
  have h0u : ⟪v0, u⟫ = 0 := by rw [real_inner_comm]; exact hu0
  have h0w : ⟪v0, w⟫ = 0 := by rw [real_inner_comm]; exact hw0
  have hexp2 : ∀ z : Space 3, ⟪z, v0⟫ = 0 → z = (⟪z, u⟫ / m2) • u + ⟪z, w⟫ • w := by
    intro z hz0
    let r : Space 3 := z - ((⟪z, u⟫ / m2) • u + ⟪z, w⟫ • w)
    have hli : LinearIndependent ℝ ![u, w, v0] := by
      rw [Fintype.linearIndependent_iff]
      intro β hβ
      have hsum : β 0 • u + β 1 • w + β 2 • v0 = 0 := by simpa [Fin.sum_univ_three] using hβ
      have du : β 0 * m2 = 0 := by
        have h := congrArg (fun x => ⟪x, u⟫) hsum
        simp only [inner_add_left, real_inner_smul_left, inner_zero_left, real_inner_self_eq_norm_sq,
          hu_sq, hwu, h0u] at h; linarith only [h]
      have dw : β 1 = 0 := by
        have h := congrArg (fun x => ⟪x, w⟫) hsum
        simp only [inner_add_left, real_inner_smul_left, inner_zero_left, real_inner_self_eq_norm_sq,
          hw_sq, huw, h0w] at h; linarith only [h]
      have dv : β 2 * r2 = 0 := by
        have h := congrArg (fun x => ⟪x, v0⟫) hsum
        simp only [inner_add_left, real_inner_smul_left, inner_zero_left, real_inner_self_eq_norm_sq,
          hn0, hu0, hw0] at h; linarith only [h]
      intro i; fin_cases i
      · exact (mul_eq_zero.mp du).resolve_right hm2_ne
      · exact dw
      · exact (mul_eq_zero.mp dv).resolve_right hr2_ne
    have htop : Submodule.span ℝ (Set.range ![u, w, v0]) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq; rw [finrank_span_eq_card hli, finrank_euclideanSpace_fin]; simp
    have hru : ⟪r, u⟫ = 0 := by
      simp only [r, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        hu_sq, hwu]
      have hmul : (⟪z, u⟫ - (⟪z, u⟫ / m2 * m2 + ⟪z, w⟫ * 0)) * m2 = 0 := by field_simp [hm2_ne]; ring
      exact (mul_eq_zero.mp hmul).resolve_right hm2_ne
    have hrw : ⟪r, w⟫ = 0 := by
      simp only [r, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        hw_sq, huw]; ring
    have hr0 : ⟪r, v0⟫ = 0 := by
      simp only [r, inner_sub_left, inner_add_left, real_inner_smul_left, hz0, hu0, hw0]; ring
    have hr_orth : ∀ q ∈ Submodule.span ℝ (Set.range ![u, w, v0]), ⟪r, q⟫ = 0 := by
      intro q hq; rw [Submodule.mem_span_range_iff_exists_fun] at hq; rcases hq with ⟨β, rfl⟩
      simp only [Fin.sum_univ_three, inner_add_right, real_inner_smul_right]
      change β 0 * ⟪r, u⟫ + β 1 * ⟪r, w⟫ + β 2 * ⟪r, v0⟫ = 0; rw [hru, hrw, hr0]; ring
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (hr_orth r (htop ▸ Submodule.mem_top)))
  let a3 : ℝ := ⟪y3, u⟫ / m2
  let b3 : ℝ := ⟪y3, w⟫
  let a4 : ℝ := ⟪y4, u⟫ / m2
  let b4 : ℝ := ⟪y4, w⟫
  have hy3_eq : y3 = a3 • u + b3 • w := hexp2 y3 (hy_orth v3 hn3 he03)
  have hy4_eq : y4 = a4 • u + b4 • w := hexp2 y4 (hy_orth v4 hn4 he04)
  have hnorm3 : a3 ^ 2 * m2 + b3 ^ 2 = rN2 := by
    have h := hy3n; rw [hy3_eq, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, hu_sq, hw_sq, real_inner_smul_left, real_inner_smul_right, huw] at h
    linarith only [h]
  have hnorm4 : a4 ^ 2 * m2 + b4 ^ 2 = rN2 := by
    have h := hy4n; rw [hy4_eq, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, hu_sq, hw_sq, real_inner_smul_left, real_inner_smul_right, huw] at h
    linarith only [h]
  have hip34_ab : a3 * a4 * m2 + b3 * b4 = eN := by
    have h := hy34_ip; rw [hy3_eq, hy4_eq] at h
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu_sq, hw_sq, huw, hwu] at h
    linarith only [h]
  have hdich : ∀ (y x : Space 3) (a b : ℝ), y = x - alpha • v0 → y = a • u + b • w →
      a ^ 2 * m2 + b ^ 2 = rN2 → x ≠ v1 → x ≠ v2 →
      eN ≤ ⟪y, y1⟫ → eN ≤ ⟪y, y2⟫ →
      (1 : ℝ) / 2 < a ∨ a ≤ (rN2 - 1) / (2 * rN2) := by
    intro y x a b hyx hyab hnab hx1 hx2 h1 h2
    have hy1_eq : y1 = ((1 : ℝ) / 2) • u + ((1 : ℝ) / 2) • w := by
      dsimp only [u, w]; rw [smul_add, smul_sub]; module
    have hy2_eq : y2 = ((1 : ℝ) / 2) • u + (-((1 : ℝ) / 2)) • w := by
      dsimp only [u, w]; rw [smul_add, smul_sub]; module
    have hip1 : ⟪y, y1⟫ = (a * m2 + b) / 2 := by
      rw [hyab, hy1_eq]; simp only [inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hu_sq, hw_sq, huw, hwu]; ring
    have hip2 : ⟪y, y2⟫ = (a * m2 - b) / 2 := by
      rw [hyab, hy2_eq]; simp only [inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hu_sq, hw_sq, huw, hwu]; ring
    rw [hip1] at h1; rw [hip2] at h2
    have hQ : 0 ≤ (a * m2 - 2 * eN) ^ 2 - (rN2 - a ^ 2 * m2) := by
      have hsq : b ^ 2 ≤ (a * m2 - 2 * eN) ^ 2 := by nlinarith only [h1, h2]
      linarith only [hsq, hnab]
    have hfac : (a * m2 - 2 * eN) ^ 2 - (rN2 - a ^ 2 * m2) =
        (2 * a - 1) * (4 * rN2 - 1) * (2 * a * rN2 - rN2 + 1) := by
      dsimp only [m2, eN]; ring
    rw [hfac] at hQ
    have hne_half : a ≠ (1 : ℝ) / 2 := by
      intro ha; subst ha
      have hb2 : b ^ 2 = (1 : ℝ) / 4 := by dsimp only [m2] at hnab; linarith only [hnab]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show b ^ 2 = ((1 : ℝ) / 2) ^ 2 by linarith only [hb2]) with rfl | hbneg
      · have : y = y1 := by rw [hyab, hy1_eq]
        rw [hyx] at this; exact hx1 (sub_left_inj.mp this)
      · have : y = y2 := by rw [hyab, hbneg, hy2_eq]
        rw [hyx] at this; exact hx2 (sub_left_inj.mp this)
    by_cases hgt : (1 : ℝ) / 2 < a
    · exact Or.inl hgt
    · right
      have hlt : 2 * a - 1 < 0 := by
        have := lt_of_le_of_ne (not_lt.mp hgt) hne_half; linarith only [this]
      have hnonpos : 2 * a * rN2 - rN2 + 1 ≤ 0 := by
        have hm2' : 0 < 4 * rN2 - 1 := hm2_pos
        have hneg : (2 * a - 1) * (4 * rN2 - 1) < 0 := mul_neg_of_neg_of_pos hlt hm2'
        nlinarith only [hQ, hneg]
      rw [le_div_iff₀ (by linarith only [hrN2_gt] : 0 < 2 * rN2)]; linarith only [hnonpos]
  have hd3 := hdich y3 v3 a3 b3 rfl hy3_eq hnorm3 h13.symm h23.symm
    (by rw [real_inner_comm]; exact hy_le v1 v3 hn1 hn3 he01 he03 hd13)
    (by rw [real_inner_comm]; exact hy_le v2 v3 hn2 hn3 he02 he03 hd23)
  have hd4 := hdich y4 v4 a4 b4 rfl hy4_eq hnorm4 h14.symm h24.symm
    (by rw [real_inner_comm]; exact hy_le v1 v4 hn1 hn4 he01 he04 hd14)
    (by rw [real_inner_comm]; exact hy_le v2 v4 hn2 hn4 he02 he04 hd24)
  have hdiff_gt : 1 / (2 * rN2) < |a3 - a4| := by
    have h2rN_ne : 2 * rN2 ≠ 0 := (by linarith only [hrN2_gt] : 0 < 2 * rN2).ne'
    have h1_sub : (1 : ℝ) / 2 - (rN2 - 1) / (2 * rN2) = 1 / (2 * rN2) := by
      have hmul : (((1 : ℝ) / 2 - (rN2 - 1) / (2 * rN2)) - 1 / (2 * rN2)) * (2 * rN2) = 0 := by
        rw [sub_mul, sub_mul, div_mul_cancel₀ _ h2rN_ne, div_mul_cancel₀ _ h2rN_ne]; ring
      linarith only [(mul_eq_zero.mp hmul).resolve_right h2rN_ne]
    have ha2_lt_half : (rN2 - 1) / (2 * rN2) < (1 : ℝ) / 2 := by
      rw [div_lt_iff₀ (by linarith only [hrN2_gt] : 0 < 2 * rN2)]; linarith only [hrN2_lt]
    rcases hd3 with h3hi | h3lo <;> rcases hd4 with h4hi | h4lo
    · exfalso
      have h3sq : (1 : ℝ) / 4 < a3 ^ 2 := by nlinarith only [h3hi]
      have h4sq : (1 : ℝ) / 4 < a4 ^ 2 := by nlinarith only [h4hi]
      have h34 : (1 : ℝ) / 4 < a3 * a4 := by nlinarith only [h3hi, h4hi]
      have hb3 : b3 ^ 2 < (1 : ℝ) / 4 := by
        have h1 : (1 : ℝ) / 4 * m2 < a3 ^ 2 * m2 := by nlinarith only [h3sq, hm2_pos]
        dsimp only [m2] at h1 hnorm3; linarith only [h1, hnorm3]
      have hb4 : b4 ^ 2 < (1 : ℝ) / 4 := by
        have h1 : (1 : ℝ) / 4 * m2 < a4 ^ 2 * m2 := by nlinarith only [h4sq, hm2_pos]
        dsimp only [m2] at h1 hnorm4; linarith only [h1, hnorm4]
      have hbb : -((1 : ℝ) / 4) < b3 * b4 := by nlinarith only [hb3, hb4, sq_nonneg (b3 + b4)]
      have haa : (1 : ℝ) / 4 * m2 < a3 * a4 * m2 := by nlinarith only [h34, hm2_pos]
      dsimp only [m2, eN] at haa hip34_ab; linarith only [haa, hbb, hip34_ab]
    · rw [abs_of_pos (by linarith only [h3hi, h4lo, ha2_lt_half])]
      linarith only [h3hi, h4lo, h1_sub]
    · rw [abs_of_neg (by linarith only [h3lo, h4hi, ha2_lt_half])]
      linarith only [h3lo, h4hi, h1_sub]
    · exfalso
      let a2 : ℝ := (rN2 - 1) / (2 * rN2)
      have ha2_neg : a2 < 0 := div_neg_of_neg_of_pos (by linarith only [hrN2_lt]) (by linarith only [hrN2_gt])
      have h3sq : a2 ^ 2 ≤ a3 ^ 2 := by nlinarith only [h3lo, ha2_neg]
      have h4sq : a2 ^ 2 ≤ a4 ^ 2 := by nlinarith only [h4lo, ha2_neg]
      have h34 : a2 ^ 2 ≤ a3 * a4 := by nlinarith only [h3lo, h4lo, ha2_neg]
      have haa : a2 ^ 2 * m2 ≤ a3 * a4 * m2 := by nlinarith only [h34, hm2_pos]
      have hb3 : b3 ^ 2 ≤ rN2 - a2 ^ 2 * m2 := by nlinarith only [h3sq, hm2_pos, hnorm3]
      have hb4 : b4 ^ 2 ≤ rN2 - a2 ^ 2 * m2 := by nlinarith only [h4sq, hm2_pos, hnorm4]
      have hbb : -(rN2 - a2 ^ 2 * m2) ≤ b3 * b4 := by nlinarith only [hb3, hb4, sq_nonneg (b3 + b4)]
      have ha2_m : a2 * (2 * rN2) = rN2 - 1 := div_mul_cancel₀ _ h2rN_ne
      have hmul : (2 * a2 ^ 2 * m2 - rN2 - eN) * (2 * rN2 ^ 2) = -(2 * rN2 - 1) * (4 * rN2 - 1) := by
        have h1 : (2 * a2 ^ 2 * m2 - rN2 - eN) * (2 * rN2 ^ 2) =
            (a2 * (2 * rN2)) ^ 2 * m2 - (rN2 + eN) * (2 * rN2 ^ 2) := by ring
        rw [h1, ha2_m]; dsimp only [m2, eN]; ring
      have hpos : 0 < -(2 * rN2 - 1) * (4 * rN2 - 1) := by nlinarith only [hrN2_gt, hrN2_lt]
      have hgt : eN < 2 * a2 ^ 2 * m2 - rN2 := by
        have hden : 0 < 2 * rN2 ^ 2 := by nlinarith only [hrN2_gt]
        nlinarith only [hmul, hpos, hden]
      linarith only [haa, hbb, hip34_ab, hgt]
  have hpyth_ab : (a3 - a4) ^ 2 * m2 = 1 - (a3 + a4) ^ 2 := by
    have h1 : (a3 + a4) ^ 2 * m2 + (b3 + b4) ^ 2 = m2 := by
      have : (a3 + a4) ^ 2 * m2 + (b3 + b4) ^ 2 = (a3 ^ 2 * m2 + b3 ^ 2) + (a4 ^ 2 * m2 + b4 ^ 2) + 2 * (a3 * a4 * m2 + b3 * b4) := by ring
      rw [this, hnorm3, hnorm4, hip34_ab]; dsimp only [m2, eN]; ring
    have h2 : (a3 - a4) ^ 2 * m2 + (b3 - b4) ^ 2 = 1 := by
      have : (a3 - a4) ^ 2 * m2 + (b3 - b4) ^ 2 = (a3 ^ 2 * m2 + b3 ^ 2) + (a4 ^ 2 * m2 + b4 ^ 2) - 2 * (a3 * a4 * m2 + b3 * b4) := by ring
      rw [this, hnorm3, hnorm4, hip34_ab]; dsimp only [eN]; ring
    have h3 : (a3 + a4) * (a3 - a4) * m2 + (b3 + b4) * (b3 - b4) = 0 := by
      have : (a3 + a4) * (a3 - a4) * m2 + (b3 + b4) * (b3 - b4) = (a3 ^ 2 * m2 + b3 ^ 2) - (a4 ^ 2 * m2 + b4 ^ 2) := by ring
      rw [this, hnorm3, hnorm4]; ring
    have h4 : ((a3 + a4) * (a3 - a4) * m2) ^ 2 = ((b3 + b4) * (b3 - b4)) ^ 2 := by
      have h' : (a3 + a4) * (a3 - a4) * m2 = -((b3 + b4) * (b3 - b4)) := by linarith only [h3]
      rw [h']; ring
    have h5 : ((b3 + b4) * (b3 - b4)) ^ 2 = (b3 + b4) ^ 2 * (b3 - b4) ^ 2 := by ring
    rw [h5, show (b3 + b4) ^ 2 = m2 * (1 - (a3 + a4) ^ 2) by linarith only [h1],
      show (b3 - b4) ^ 2 = 1 - (a3 - a4) ^ 2 * m2 by linarith only [h2]] at h4
    have h6 : m2 * ((a3 - a4) ^ 2 * m2 - (1 - (a3 + a4) ^ 2)) = 0 := by linarith only [h4]
    linarith only [(mul_eq_zero.mp h6).resolve_left hm2_ne]
  have hsum_gt : 1 - 1 / (2 * rN2) < a3 + a4 := by
    have hpos : 0 < 1 / (2 * rN2) := div_pos zero_lt_one (by linarith only [hrN2_gt])
    have hsq1 : (1 / (2 * rN2)) ^ 2 < (a3 - a4) ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos hpos]; exact hdiff_gt)
    have hhid : (1 - (1 / (2 * rN2)) ^ 2 * m2 - ((2 * rN2 - 1) / (2 * rN2)) ^ 2) * (4 * rN2 ^ 2) = 0 := by
      dsimp only [m2]; field_simp [hrN2_ne]; ring
    have hid : 1 - (1 / (2 * rN2)) ^ 2 * m2 = ((2 * rN2 - 1) / (2 * rN2)) ^ 2 := by
      linarith only [(mul_eq_zero.mp hhid).resolve_right (by positivity : 4 * rN2 ^ 2 ≠ 0)]
    have hsq2 : (a3 + a4) ^ 2 < ((2 * rN2 - 1) / (2 * rN2)) ^ 2 := by
      nlinarith only [hsq1, hpyth_ab, hm2_pos, hid]
    have hneg_rhs : (2 * rN2 - 1) / (2 * rN2) < 0 :=
      div_neg_of_neg_of_pos (by linarith only [hrN2_lt]) (by linarith only [hrN2_gt])
    have hgt_neg : (2 * rN2 - 1) / (2 * rN2) < a3 + a4 := by nlinarith only [hsq2, hneg_rhs]
    have hheq : ((1 - 1 / (2 * rN2)) - (2 * rN2 - 1) / (2 * rN2)) * (2 * rN2) = 0 := by
      field_simp [hrN2_ne]; ring
    have heq_r : 1 - 1 / (2 * rN2) = (2 * rN2 - 1) / (2 * rN2) := by
      linarith only [(mul_eq_zero.mp hheq).resolve_right (by linarith only [hrN2_gt] : 2 * rN2 ≠ 0)]
    linarith only [hgt_neg, heq_r]
  have hip_x12_x34 : lam ^ 2 * ⟪v1 + v2, v3 + v4⟫ = e + 2 * ((4 * r2 ^ 2 - 7 * r2 + 2) / (4 * r2 - 1)) + r2 := by
    have h1 : ⟪v5 + v0, v6 + v0⟫ = lam ^ 2 * ⟪v3 + v4, v1 + v2⟫ := by
      have hD1' : v6 + v0 = lam • (v1 + v2) := by rw [add_comm]; exact hD1
      have hD2' : v5 + v0 = lam • (v3 + v4) := by rw [add_comm]; exact hD2
      rw [hD1', hD2', real_inner_smul_left, real_inner_smul_right]; ring
    rw [inner_add_left, inner_add_right, inner_add_right, hip v5 v6 hn5 hn6 he56,
      real_inner_comm v0 v5, htip05, htip06, real_inner_self_eq_norm_sq, hn0,
      real_inner_comm (v1 + v2) (v3 + v4)] at h1
    dsimp only [e]; linarith only [h1]
  have hlam_ne : lam ≠ 0 := div_ne_zero (by linarith only [hr2]) h4r_ne
  have hip_u_y34 : ⟪u, y3 + y4⟫ = (a3 + a4) * m2 := by
    rw [inner_add_right, real_inner_comm y3 u, real_inner_comm y4 u]
    dsimp only [a3, a4]
    rw [add_mul, div_mul_cancel₀ _ hm2_ne, div_mul_cancel₀ _ hm2_ne]
  have hip_u_y34_eq : ⟪u, y3 + y4⟫ = ⟪v1 + v2, v3 + v4⟫ - 4 * alpha ^ 2 * r2 := by
    dsimp only [u, y1, y2, y3, y4]
    have h1 : ⟪v1 - alpha • v0 + (v2 - alpha • v0), v3 - alpha • v0 + (v4 - alpha • v0)⟫ =
        ⟪v1 - alpha • v0, v3 - alpha • v0⟫ + ⟪v1 - alpha • v0, v4 - alpha • v0⟫ +
        ⟪v2 - alpha • v0, v3 - alpha • v0⟫ + ⟪v2 - alpha • v0, v4 - alpha • v0⟫ := by
      rw [inner_add_left, inner_add_right, inner_add_right]; ring
    rw [h1, hy_ip v1 v3 hn1 hn3 he01 he03, hy_ip v1 v4 hn1 hn4 he01 he04,
      hy_ip v2 v3 hn2 hn3 he02 he03, hy_ip v2 v4 hn2 hn4 he02 he04,
      inner_add_left, inner_add_right, inner_add_right]; ring
  have hdtip_m : (4 * r2 ^ 2 - 7 * r2 + 2) / (4 * r2 - 1) * (4 * r2 - 1) = 4 * r2 ^ 2 - 7 * r2 + 2 :=
    div_mul_cancel₀ _ h4r_ne
  have hrhs_x : e + 2 * ((4 * r2 ^ 2 - 7 * r2 + 2) / (4 * r2 - 1)) + r2 =
      (4 * r2 - 3) * (8 * r2 - 3) / (2 * (4 * r2 - 1)) := by
    rw [eq_div_iff (by linarith only [h4r_pos] : 2 * (4 * r2 - 1) ≠ 0)]
    have h1 : (e + 2 * ((4 * r2 ^ 2 - 7 * r2 + 2) / (4 * r2 - 1)) + r2) * (2 * (4 * r2 - 1)) =
        2 * (e + r2) * (4 * r2 - 1) + 4 * ((4 * r2 ^ 2 - 7 * r2 + 2) / (4 * r2 - 1) * (4 * r2 - 1)) := by ring
    rw [h1, hdtip_m]; dsimp only [e]; ring
  
  have hpoly_lt : 16 * r2 ^ 2 - 20 * r2 + 5 < 0 := by
    have h1 : (1 - 1 / (2 * rN2)) * m2 < ⟪v1 + v2, v3 + v4⟫ - 4 * alpha ^ 2 * r2 := by
      rw [← hip_u_y34_eq, hip_u_y34]; nlinarith only [hsum_gt, hm2_pos]
    have hlam2 : 0 < lam ^ 2 := sq_pos_of_ne_zero hlam_ne
    have h2 : lam ^ 2 * ((1 - 1 / (2 * rN2)) * m2 + 4 * alpha ^ 2 * r2) <
        (4 * r2 - 3) * (8 * r2 - 3) / (2 * (4 * r2 - 1)) := by
      rw [← hrhs_x]; nlinarith only [h1, hlam2, hip_x12_x34]
    exact moser_partA_alg hr2_third hr2_lt_38 h2
  
  have hpoly_ge : 0 ≤ 16 * r2 ^ 2 - 20 * r2 + 5 := by
    have h15 : e ≤ ⟪v1, v5⟫ := hip_le v1 v5 hn1 hn5 hd15
    have h25 : e ≤ ⟪v2, v5⟫ := hip_le v2 v5 hn2 hn5 hd25
    have hprod_nn : 0 ≤ 4 * (⟪v1, v5⟫ - e) * (⟪v2, v5⟫ - e) := by nlinarith only [h15, h25]
    have h10 : ⟪v1, v0⟫ = e := by rw [real_inner_comm]; exact hip v0 v1 hn0 hn1 he01
    have h20 : ⟪v2, v0⟫ = e := by rw [real_inner_comm]; exact hip v0 v2 hn0 hn2 he02
    have hS : ⟪v1 + v2, v5⟫ - 2 * e = lam * ⟪v1 + v2, v3 + v4⟫ - 4 * e := by
      have h := congrArg (fun z => ⟪v1 + v2, z⟫) hD2
      rw [inner_add_right, real_inner_smul_right] at h
      have h120 : ⟪v1 + v2, v0⟫ = 2 * e := by rw [inner_add_left, h10, h20]; ring
      rw [h120] at h; linarith only [h]
    have hD : ⟪v1 - v2, v5⟫ = lam * ⟪w, y3 + y4⟫ := by
      have h := congrArg (fun z => ⟪v1 - v2, z⟫) hD2
      have h12_eq : v1 - v2 = w := by dsimp only [w, y1, y2]; abel
      have h34_eq : v3 + v4 = (y3 + y4) + (2 * alpha) • v0 := by dsimp only [y3, y4]; module
      rw [h12_eq, h34_eq, inner_add_right, real_inner_smul_right, inner_add_right,
        real_inner_smul_right, hw0, zero_add, mul_zero, add_zero] at h
      rw [h12_eq]; exact h
    have hDw_sq : ⟪w, y3 + y4⟫ ^ 2 = m2 - ⟪u, y3 + y4⟫ ^ 2 / m2 := by
      have h1 : ⟪w, y3 + y4⟫ = b3 + b4 := by rw [inner_add_right, real_inner_comm y3 w, real_inner_comm y4 w]
      have h2 : (a3 + a4) ^ 2 * m2 + (b3 + b4) ^ 2 = m2 := by
        have : (a3 + a4) ^ 2 * m2 + (b3 + b4) ^ 2 = (a3 ^ 2 * m2 + b3 ^ 2) + (a4 ^ 2 * m2 + b4 ^ 2) + 2 * (a3 * a4 * m2 + b3 * b4) := by ring
        rw [this, hnorm3, hnorm4, hip34_ab]; dsimp only [m2, eN]; ring
      rw [h1, hip_u_y34]
      have h3 : ((a3 + a4) * m2) ^ 2 / m2 = (a3 + a4) ^ 2 * m2 := by
        rw [mul_pow, sq m2, ← mul_assoc, mul_div_cancel_right₀ _ hm2_ne]
      rw [h3]; linarith only [h2]
    have hSD : (⟪v1 + v2, v5⟫ - 2 * e) ^ 2 - ⟪v1 - v2, v5⟫ ^ 2 =
        4 * (⟪v1, v5⟫ - e) * (⟪v2, v5⟫ - e) := by rw [inner_add_left, inner_sub_left]; ring
    rw [hS, hD, mul_pow, hDw_sq, hip_u_y34_eq] at hSD
    have hnn_sd : 0 ≤ (lam * ⟪v1 + v2, v3 + v4⟫ - 4 * e) ^ 2 -
        lam ^ 2 * (m2 - (⟪v1 + v2, v3 + v4⟫ - 4 * alpha ^ 2 * r2) ^ 2 / m2) := by
      linarith only [hSD, hprod_nn]
    exact moser_partB_alg hr2_third hr2_lt_38 (by rw [← hrhs_x]; exact hip_x12_x34) hnn_sd
  linarith only [hpoly_lt, hpoly_ge]

private def bitOn (m : ℕ) (k : ℕ) : Bool := (m / (2 ^ k)) % 2 == 1

private def deg7 (adj : Fin 7 → Fin 7 → Bool) (u : Fin 7) : ℕ :=
  (List.finRange 7).countP (fun v => adj u v)

private def hasK4Bool (adj : Fin 7 → Fin 7 → Bool) : Bool :=
  (List.finRange 7).any (fun a =>
    (List.finRange 7).any (fun b => a.1 < b.1 && adj a b &&
      (List.finRange 7).any (fun c => b.1 < c.1 && adj a c && adj b c &&
        (List.finRange 7).any (fun d => c.1 < d.1 && adj a d && adj b d && adj c d))))

private def hasK23Bool (adj : Fin 7 → Fin 7 → Bool) : Bool :=
  (List.finRange 7).any (fun a =>
    (List.finRange 7).any (fun b => a.1 < b.1 &&
      3 ≤ (List.finRange 7).countP (fun z => adj a z && adj b z)))

private def is3ColBool (adj : Fin 7 → Fin 7 → Bool) : Bool :=
  let cols : List (Fin 3) := [0, 1, 2]
  cols.any (fun c1 => !(adj 0 1 && c1 == 0) &&
  cols.any (fun c2 => !(adj 0 2 && c2 == 0) && !(adj 1 2 && c2 == c1) &&
  cols.any (fun c3 => !(adj 0 3 && c3 == 0) && !(adj 1 3 && c3 == c1) && !(adj 2 3 && c3 == c2) &&
  cols.any (fun c4 => !(adj 0 4 && c4 == 0) && !(adj 1 4 && c4 == c1) && !(adj 2 4 && c4 == c2) && !(adj 3 4 && c4 == c3) &&
  cols.any (fun c5 => !(adj 0 5 && c5 == 0) && !(adj 1 5 && c5 == c1) && !(adj 2 5 && c5 == c2) && !(adj 3 5 && c5 == c3) && !(adj 4 5 && c5 == c4) &&
  cols.any (fun c6 => !(adj 0 6 && c6 == 0) && !(adj 1 6 && c6 == c1) && !(adj 2 6 && c6 == c2) && !(adj 3 6 && c6 == c3) && !(adj 4 6 && c6 == c4) && !(adj 5 6 && c6 == c5)))))))

private lemma is3ColBool_sound (adj : Fin 7 → Fin 7 → Bool)
    (hsym : ∀ i j, adj i j = adj j i) (hirr : ∀ i, adj i i = false)
    (h : is3ColBool adj = true) :
    ∃ c : Fin 7 → Fin 3, ∀ i j : Fin 7, adj i j = true → c i ≠ c j := by
  simp only [is3ColBool, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, beq_eq_false_iff_ne] at h
  rcases h with ⟨c1, -, h01, c2, -, ⟨h02, h12⟩, c3, -, ⟨⟨h03, h13⟩, h23⟩,
    c4, -, ⟨⟨⟨h04, h14⟩, h24⟩, h34⟩, c5, -, ⟨⟨⟨⟨h05, h15⟩, h25⟩, h35⟩, h45⟩,
    c6, -, ⟨⟨⟨⟨⟨h06, h16⟩, h26⟩, h36⟩, h46⟩, h56⟩⟩
  let c : Fin 7 → Fin 3
    | 0 => 0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | 5 => c5 | 6 => c6
  refine ⟨c, ?_⟩
  have chk : ∀ {a b : Fin 7} {ca cb : Fin 3},
      (adj a b = false ∨ cb ≠ ca) → adj a b = true → ca ≠ cb := by
    intro a b ca cb h1 h2; rcases h1 with h1 | h1
    · rw [h1] at h2; cases h2
    · exact h1.symm
  have chkr : ∀ {a b : Fin 7} {ca cb : Fin 3},
      (adj a b = false ∨ cb ≠ ca) → adj b a = true → cb ≠ ca := by
    intro a b ca cb h1 h2; rw [hsym] at h2; exact (chk h1 h2).symm
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp only at hij ⊢
  · exact False.elim (by rw [hirr] at hij; cases hij)
  · exact chk h01 hij
  · exact chk h02 hij
  · exact chk h03 hij
  · exact chk h04 hij
  · exact chk h05 hij
  · exact chk h06 hij
  · exact chkr h01 hij
  · exact False.elim (by rw [hirr] at hij; cases hij)
  · exact chk h12 hij
  · exact chk h13 hij
  · exact chk h14 hij
  · exact chk h15 hij
  · exact chk h16 hij
  · exact chkr h02 hij
  · exact chkr h12 hij
  · exact False.elim (by rw [hirr] at hij; cases hij)
  · exact chk h23 hij
  · exact chk h24 hij
  · exact chk h25 hij
  · exact chk h26 hij
  · exact chkr h03 hij
  · exact chkr h13 hij
  · exact chkr h23 hij
  · exact False.elim (by rw [hirr] at hij; cases hij)
  · exact chk h34 hij
  · exact chk h35 hij
  · exact chk h36 hij
  · exact chkr h04 hij
  · exact chkr h14 hij
  · exact chkr h24 hij
  · exact chkr h34 hij
  · exact False.elim (by rw [hirr] at hij; cases hij)
  · exact chk h45 hij
  · exact chk h46 hij
  · exact chkr h05 hij
  · exact chkr h15 hij
  · exact chkr h25 hij
  · exact chkr h35 hij
  · exact chkr h45 hij
  · exact False.elim (by rw [hirr] at hij; cases hij)
  · exact chk h56 hij
  · exact chkr h06 hij
  · exact chkr h16 hij
  · exact chkr h26 hij
  · exact chkr h36 hij
  · exact chkr h46 hij
  · exact chkr h56 hij
  · exact False.elim (by rw [hirr] at hij; cases hij)

private def mkCase1 (m5 m6 m14 : ℕ) (i j : Fin 7) : Bool :=
  if i == j then false else
  let a := min i.1 j.1
  let b := max i.1 j.1
  if a == 0 then b == 1 || b == 2 || b == 3 || b == 4
  else if a == 5 && b == 6 then true
  else if b == 5 then bitOn m5 (a - 1)
  else if b == 6 then bitOn m6 (a - 1)
  else if a == 1 && b == 2 then bitOn m14 0
  else if a == 1 && b == 3 then bitOn m14 1
  else if a == 1 && b == 4 then bitOn m14 2
  else if a == 2 && b == 3 then bitOn m14 3
  else if a == 2 && b == 4 then bitOn m14 4
  else if a == 3 && b == 4 then bitOn m14 5
  else false

private def isMoserCase1 (adj : Fin 7 → Fin 7 → Bool) : Bool :=
  ([1, 2, 3, 4] : List (Fin 7)).any (fun a =>
  ([1, 2, 3, 4] : List (Fin 7)).any (fun b => a != b && adj a b && adj 6 a && adj 6 b &&
  ([1, 2, 3, 4] : List (Fin 7)).any (fun c => c != a && c != b &&
  ([1, 2, 3, 4] : List (Fin 7)).any (fun d => d != a && d != b && d != c && adj c d && adj 5 c && adj 5 d))))

private def pairs4 : List ℕ := [3, 5, 6, 9, 10, 12]

private def pairs6_2 : List ℕ := [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48]

private def triples6_3 : List ℕ := [7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42, 44, 49, 50, 52, 56]

private abbrev C1 (m5 m6 : ℕ) : Prop :=
  (pairs6_2.all (fun m14 =>
  let adj := mkCase1 m5 m6 m14
  if !(deg7 adj 1 == 3 && deg7 adj 2 == 3 && deg7 adj 3 == 3 && deg7 adj 4 == 3) then true
  else if hasK4Bool adj || hasK23Bool adj || is3ColBool adj then true
  else isMoserCase1 adj)) = true

private def checkCase1One (m5 : ℕ) : Bool :=
  pairs4.all (fun m6 => pairs6_2.all (fun m14 =>
      let adj := mkCase1 m5 m6 m14
      if !(deg7 adj 1 == 3 && deg7 adj 2 == 3 && deg7 adj 3 == 3 && deg7 adj 4 == 3) then true
      else if hasK4Bool adj || hasK23Bool adj || is3ColBool adj then true
      else isMoserCase1 adj))

private theorem c3_3 : C1 3 3 := by decide +kernel
private theorem c3_5 : C1 3 5 := by decide +kernel
private theorem c3_6 : C1 3 6 := by decide +kernel
private theorem c3_9 : C1 3 9 := by decide +kernel
private theorem c3_10 : C1 3 10 := by decide +kernel
private theorem c3_12 : C1 3 12 := by decide +kernel
private theorem c5_3 : C1 5 3 := by decide +kernel
private theorem c5_5 : C1 5 5 := by decide +kernel
private theorem c5_6 : C1 5 6 := by decide +kernel
private theorem c5_9 : C1 5 9 := by decide +kernel
private theorem c5_10 : C1 5 10 := by decide +kernel
private theorem c5_12 : C1 5 12 := by decide +kernel
private theorem c6_3 : C1 6 3 := by decide +kernel
private theorem c6_5 : C1 6 5 := by decide +kernel
private theorem c6_6 : C1 6 6 := by decide +kernel
private theorem c6_9 : C1 6 9 := by decide +kernel
private theorem c6_10 : C1 6 10 := by decide +kernel
private theorem c6_12 : C1 6 12 := by decide +kernel
private theorem c9_3 : C1 9 3 := by decide +kernel
private theorem c9_5 : C1 9 5 := by decide +kernel
private theorem c9_6 : C1 9 6 := by decide +kernel
private theorem c9_9 : C1 9 9 := by decide +kernel
private theorem c9_10 : C1 9 10 := by decide +kernel
private theorem c9_12 : C1 9 12 := by decide +kernel
private theorem c10_3 : C1 10 3 := by decide +kernel
private theorem c10_5 : C1 10 5 := by decide +kernel
private theorem c10_6 : C1 10 6 := by decide +kernel
private theorem c10_9 : C1 10 9 := by decide +kernel
private theorem c10_10 : C1 10 10 := by decide +kernel
private theorem c10_12 : C1 10 12 := by decide +kernel
private theorem c12_3 : C1 12 3 := by decide +kernel
private theorem c12_5 : C1 12 5 := by decide +kernel
private theorem c12_6 : C1 12 6 := by decide +kernel
private theorem c12_9 : C1 12 9 := by decide +kernel
private theorem c12_10 : C1 12 10 := by decide +kernel
private theorem c12_12 : C1 12 12 := by decide +kernel

private theorem checkCase1_all : pairs4.all checkCase1One = true := by
  apply List.all_eq_true.mpr
  intro a ha
  apply List.all_eq_true.mpr
  intro b hb
  simp only [pairs4, List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact c3_3
  · exact c3_5
  · exact c3_6
  · exact c3_9
  · exact c3_10
  · exact c3_12
  · exact c5_3
  · exact c5_5
  · exact c5_6
  · exact c5_9
  · exact c5_10
  · exact c5_12
  · exact c6_3
  · exact c6_5
  · exact c6_6
  · exact c6_9
  · exact c6_10
  · exact c6_12
  · exact c9_3
  · exact c9_5
  · exact c9_6
  · exact c9_9
  · exact c9_10
  · exact c9_12
  · exact c10_3
  · exact c10_5
  · exact c10_6
  · exact c10_9
  · exact c10_10
  · exact c10_12
  · exact c12_3
  · exact c12_5
  · exact c12_6
  · exact c12_9
  · exact c12_10
  · exact c12_12

private def idx4 (x : ℕ) : ℕ := if x == 6 then 3 else x

private def mkCase2 (m3 m4 m5 mIn : ℕ) (i j : Fin 7) : Bool :=
  if i == j then false else
  let a := min i.1 j.1
  let b := max i.1 j.1
  if (a == 3 && b == 4) || (a == 3 && b == 5) || (a == 4 && b == 5) then true
  else if a == 3 then bitOn m3 (idx4 b)
  else if b == 3 then bitOn m3 (idx4 a)
  else if a == 4 then bitOn m4 (idx4 b)
  else if b == 4 then bitOn m4 (idx4 a)
  else if a == 5 then bitOn m5 (idx4 b)
  else if b == 5 then bitOn m5 (idx4 a)
  else
    let ia := idx4 a
    let ib := idx4 b
    if ia == 0 && ib == 1 then bitOn mIn 0
    else if ia == 0 && ib == 2 then bitOn mIn 1
    else if ia == 0 && ib == 3 then bitOn mIn 2
    else if ia == 1 && ib == 2 then bitOn mIn 3
    else if ia == 1 && ib == 3 then bitOn mIn 4
    else if ia == 2 && ib == 3 then bitOn mIn 5
    else false

private def hasGraph1Bool (adj : Fin 7 → Fin 7 → Bool) : Bool :=
  (List.finRange 7).any (fun v3 =>
  (List.finRange 7).any (fun v4 => v3 != v4 && adj v3 v4 &&
  (List.finRange 7).any (fun v2 => v2 != v3 && v2 != v4 && adj v2 v3 && adj v2 v4 &&
  (List.finRange 7).any (fun v0 => v0 != v2 && v0 != v3 && v0 != v4 && adj v0 v3 && adj v0 v4 &&
  (List.finRange 7).any (fun v1 => v1 != v3 && v1 != v2 && v1 != v4 && adj v1 v2 && adj v1 v4 &&
  (List.finRange 7).any (fun v6 => v6 != v4 && v6 != v0 && v6 != v3 && adj v0 v6 && adj v3 v6))))))

private def hasMK3Bool (adj : Fin 7 → Fin 7 → Bool) : Bool :=
  ([0, 1, 2, 6] : List (Fin 7)).any (fun p =>
    let leaves := ([0, 1, 2, 6] : List (Fin 7)).filter (fun x => x != p)
    match leaves with
    | [x0, x1, x2] =>
      adj p x0 && adj p x1 && adj p x2 &&
      !adj p 3 && !adj p 4 && !adj p 5 &&
      !adj x0 x1 && !adj x0 x2 && !adj x1 x2 &&
      ([3, 4, 5] : List (Fin 7)).any (fun t3 =>
      ([3, 4, 5] : List (Fin 7)).any (fun t4 => t4 != t3 &&
      ([3, 4, 5] : List (Fin 7)).any (fun t5 => t5 != t3 && t5 != t4 &&
        adj x0 t3 && adj x0 t4 && !adj x0 t5 &&
        adj x1 t3 && adj x1 t5 && !adj x1 t4 &&
        adj x2 t4 && adj x2 t5 && !adj x2 t3)))
    | _ => false)

private abbrev C2 (m3 m4 m5 : ℕ) : Prop :=
  (triples6_3.all (fun mIn =>
  let adj := mkCase2 m3 m4 m5 mIn
  if !(deg7 adj 0 == 3 && deg7 adj 1 == 3 && deg7 adj 2 == 3 && deg7 adj 6 == 3) then true
  else if hasK4Bool adj || hasK23Bool adj || is3ColBool adj then true
  else hasGraph1Bool adj || hasMK3Bool adj)) = true

private def checkCase2One (m3 : ℕ) : Bool :=
  pairs4.all (fun m4 =>
    pairs4.all (fun m5 =>
      triples6_3.all (fun mIn =>
        let adj := mkCase2 m3 m4 m5 mIn
        if !(deg7 adj 0 == 3 && deg7 adj 1 == 3 && deg7 adj 2 == 3 && deg7 adj 6 == 3) then true
        else if hasK4Bool adj || hasK23Bool adj || is3ColBool adj then true
        else hasGraph1Bool adj || hasMK3Bool adj)))

private theorem c3_3_3 : C2 3 3 3 := by decide +kernel
private theorem c3_3_5 : C2 3 3 5 := by decide +kernel
private theorem c3_3_6 : C2 3 3 6 := by decide +kernel
private theorem c3_3_9 : C2 3 3 9 := by decide +kernel
private theorem c3_3_10 : C2 3 3 10 := by decide +kernel
private theorem c3_3_12 : C2 3 3 12 := by decide +kernel
private theorem c3_5_3 : C2 3 5 3 := by decide +kernel
private theorem c3_5_5 : C2 3 5 5 := by decide +kernel
private theorem c3_5_6 : C2 3 5 6 := by decide +kernel
private theorem c3_5_9 : C2 3 5 9 := by decide +kernel
private theorem c3_5_10 : C2 3 5 10 := by decide +kernel
private theorem c3_5_12 : C2 3 5 12 := by decide +kernel
private theorem c3_6_3 : C2 3 6 3 := by decide +kernel
private theorem c3_6_5 : C2 3 6 5 := by decide +kernel
private theorem c3_6_6 : C2 3 6 6 := by decide +kernel
private theorem c3_6_9 : C2 3 6 9 := by decide +kernel
private theorem c3_6_10 : C2 3 6 10 := by decide +kernel
private theorem c3_6_12 : C2 3 6 12 := by decide +kernel
private theorem c3_9_3 : C2 3 9 3 := by decide +kernel
private theorem c3_9_5 : C2 3 9 5 := by decide +kernel
private theorem c3_9_6 : C2 3 9 6 := by decide +kernel
private theorem c3_9_9 : C2 3 9 9 := by decide +kernel
private theorem c3_9_10 : C2 3 9 10 := by decide +kernel
private theorem c3_9_12 : C2 3 9 12 := by decide +kernel
private theorem c3_10_3 : C2 3 10 3 := by decide +kernel
private theorem c3_10_5 : C2 3 10 5 := by decide +kernel
private theorem c3_10_6 : C2 3 10 6 := by decide +kernel
private theorem c3_10_9 : C2 3 10 9 := by decide +kernel
private theorem c3_10_10 : C2 3 10 10 := by decide +kernel
private theorem c3_10_12 : C2 3 10 12 := by decide +kernel
private theorem c3_12_3 : C2 3 12 3 := by decide +kernel
private theorem c3_12_5 : C2 3 12 5 := by decide +kernel
private theorem c3_12_6 : C2 3 12 6 := by decide +kernel
private theorem c3_12_9 : C2 3 12 9 := by decide +kernel
private theorem c3_12_10 : C2 3 12 10 := by decide +kernel
private theorem c3_12_12 : C2 3 12 12 := by decide +kernel
private theorem c5_3_3 : C2 5 3 3 := by decide +kernel
private theorem c5_3_5 : C2 5 3 5 := by decide +kernel
private theorem c5_3_6 : C2 5 3 6 := by decide +kernel
private theorem c5_3_9 : C2 5 3 9 := by decide +kernel
private theorem c5_3_10 : C2 5 3 10 := by decide +kernel
private theorem c5_3_12 : C2 5 3 12 := by decide +kernel
private theorem c5_5_3 : C2 5 5 3 := by decide +kernel
private theorem c5_5_5 : C2 5 5 5 := by decide +kernel
private theorem c5_5_6 : C2 5 5 6 := by decide +kernel
private theorem c5_5_9 : C2 5 5 9 := by decide +kernel
private theorem c5_5_10 : C2 5 5 10 := by decide +kernel
private theorem c5_5_12 : C2 5 5 12 := by decide +kernel
private theorem c5_6_3 : C2 5 6 3 := by decide +kernel
private theorem c5_6_5 : C2 5 6 5 := by decide +kernel
private theorem c5_6_6 : C2 5 6 6 := by decide +kernel
private theorem c5_6_9 : C2 5 6 9 := by decide +kernel
private theorem c5_6_10 : C2 5 6 10 := by decide +kernel
private theorem c5_6_12 : C2 5 6 12 := by decide +kernel
private theorem c5_9_3 : C2 5 9 3 := by decide +kernel
private theorem c5_9_5 : C2 5 9 5 := by decide +kernel
private theorem c5_9_6 : C2 5 9 6 := by decide +kernel
private theorem c5_9_9 : C2 5 9 9 := by decide +kernel
private theorem c5_9_10 : C2 5 9 10 := by decide +kernel
private theorem c5_9_12 : C2 5 9 12 := by decide +kernel
private theorem c5_10_3 : C2 5 10 3 := by decide +kernel
private theorem c5_10_5 : C2 5 10 5 := by decide +kernel
private theorem c5_10_6 : C2 5 10 6 := by decide +kernel
private theorem c5_10_9 : C2 5 10 9 := by decide +kernel
private theorem c5_10_10 : C2 5 10 10 := by decide +kernel
private theorem c5_10_12 : C2 5 10 12 := by decide +kernel
private theorem c5_12_3 : C2 5 12 3 := by decide +kernel
private theorem c5_12_5 : C2 5 12 5 := by decide +kernel
private theorem c5_12_6 : C2 5 12 6 := by decide +kernel
private theorem c5_12_9 : C2 5 12 9 := by decide +kernel
private theorem c5_12_10 : C2 5 12 10 := by decide +kernel
private theorem c5_12_12 : C2 5 12 12 := by decide +kernel
private theorem c6_3_3 : C2 6 3 3 := by decide +kernel
private theorem c6_3_5 : C2 6 3 5 := by decide +kernel
private theorem c6_3_6 : C2 6 3 6 := by decide +kernel
private theorem c6_3_9 : C2 6 3 9 := by decide +kernel
private theorem c6_3_10 : C2 6 3 10 := by decide +kernel
private theorem c6_3_12 : C2 6 3 12 := by decide +kernel
private theorem c6_5_3 : C2 6 5 3 := by decide +kernel
private theorem c6_5_5 : C2 6 5 5 := by decide +kernel
private theorem c6_5_6 : C2 6 5 6 := by decide +kernel
private theorem c6_5_9 : C2 6 5 9 := by decide +kernel
private theorem c6_5_10 : C2 6 5 10 := by decide +kernel
private theorem c6_5_12 : C2 6 5 12 := by decide +kernel
private theorem c6_6_3 : C2 6 6 3 := by decide +kernel
private theorem c6_6_5 : C2 6 6 5 := by decide +kernel
private theorem c6_6_6 : C2 6 6 6 := by decide +kernel
private theorem c6_6_9 : C2 6 6 9 := by decide +kernel
private theorem c6_6_10 : C2 6 6 10 := by decide +kernel
private theorem c6_6_12 : C2 6 6 12 := by decide +kernel
private theorem c6_9_3 : C2 6 9 3 := by decide +kernel
private theorem c6_9_5 : C2 6 9 5 := by decide +kernel
private theorem c6_9_6 : C2 6 9 6 := by decide +kernel
private theorem c6_9_9 : C2 6 9 9 := by decide +kernel
private theorem c6_9_10 : C2 6 9 10 := by decide +kernel
private theorem c6_9_12 : C2 6 9 12 := by decide +kernel
private theorem c6_10_3 : C2 6 10 3 := by decide +kernel
private theorem c6_10_5 : C2 6 10 5 := by decide +kernel
private theorem c6_10_6 : C2 6 10 6 := by decide +kernel
private theorem c6_10_9 : C2 6 10 9 := by decide +kernel
private theorem c6_10_10 : C2 6 10 10 := by decide +kernel
private theorem c6_10_12 : C2 6 10 12 := by decide +kernel
private theorem c6_12_3 : C2 6 12 3 := by decide +kernel
private theorem c6_12_5 : C2 6 12 5 := by decide +kernel
private theorem c6_12_6 : C2 6 12 6 := by decide +kernel
private theorem c6_12_9 : C2 6 12 9 := by decide +kernel
private theorem c6_12_10 : C2 6 12 10 := by decide +kernel
private theorem c6_12_12 : C2 6 12 12 := by decide +kernel
private theorem c9_3_3 : C2 9 3 3 := by decide +kernel
private theorem c9_3_5 : C2 9 3 5 := by decide +kernel
private theorem c9_3_6 : C2 9 3 6 := by decide +kernel
private theorem c9_3_9 : C2 9 3 9 := by decide +kernel
private theorem c9_3_10 : C2 9 3 10 := by decide +kernel
private theorem c9_3_12 : C2 9 3 12 := by decide +kernel
private theorem c9_5_3 : C2 9 5 3 := by decide +kernel
private theorem c9_5_5 : C2 9 5 5 := by decide +kernel
private theorem c9_5_6 : C2 9 5 6 := by decide +kernel
private theorem c9_5_9 : C2 9 5 9 := by decide +kernel
private theorem c9_5_10 : C2 9 5 10 := by decide +kernel
private theorem c9_5_12 : C2 9 5 12 := by decide +kernel
private theorem c9_6_3 : C2 9 6 3 := by decide +kernel
private theorem c9_6_5 : C2 9 6 5 := by decide +kernel
private theorem c9_6_6 : C2 9 6 6 := by decide +kernel
private theorem c9_6_9 : C2 9 6 9 := by decide +kernel
private theorem c9_6_10 : C2 9 6 10 := by decide +kernel
private theorem c9_6_12 : C2 9 6 12 := by decide +kernel
private theorem c9_9_3 : C2 9 9 3 := by decide +kernel
private theorem c9_9_5 : C2 9 9 5 := by decide +kernel
private theorem c9_9_6 : C2 9 9 6 := by decide +kernel
private theorem c9_9_9 : C2 9 9 9 := by decide +kernel
private theorem c9_9_10 : C2 9 9 10 := by decide +kernel
private theorem c9_9_12 : C2 9 9 12 := by decide +kernel
private theorem c9_10_3 : C2 9 10 3 := by decide +kernel
private theorem c9_10_5 : C2 9 10 5 := by decide +kernel
private theorem c9_10_6 : C2 9 10 6 := by decide +kernel
private theorem c9_10_9 : C2 9 10 9 := by decide +kernel
private theorem c9_10_10 : C2 9 10 10 := by decide +kernel
private theorem c9_10_12 : C2 9 10 12 := by decide +kernel
private theorem c9_12_3 : C2 9 12 3 := by decide +kernel
private theorem c9_12_5 : C2 9 12 5 := by decide +kernel
private theorem c9_12_6 : C2 9 12 6 := by decide +kernel
private theorem c9_12_9 : C2 9 12 9 := by decide +kernel
private theorem c9_12_10 : C2 9 12 10 := by decide +kernel
private theorem c9_12_12 : C2 9 12 12 := by decide +kernel
private theorem c10_3_3 : C2 10 3 3 := by decide +kernel
private theorem c10_3_5 : C2 10 3 5 := by decide +kernel
private theorem c10_3_6 : C2 10 3 6 := by decide +kernel
private theorem c10_3_9 : C2 10 3 9 := by decide +kernel
private theorem c10_3_10 : C2 10 3 10 := by decide +kernel
private theorem c10_3_12 : C2 10 3 12 := by decide +kernel
private theorem c10_5_3 : C2 10 5 3 := by decide +kernel
private theorem c10_5_5 : C2 10 5 5 := by decide +kernel
private theorem c10_5_6 : C2 10 5 6 := by decide +kernel
private theorem c10_5_9 : C2 10 5 9 := by decide +kernel
private theorem c10_5_10 : C2 10 5 10 := by decide +kernel
private theorem c10_5_12 : C2 10 5 12 := by decide +kernel
private theorem c10_6_3 : C2 10 6 3 := by decide +kernel
private theorem c10_6_5 : C2 10 6 5 := by decide +kernel
private theorem c10_6_6 : C2 10 6 6 := by decide +kernel
private theorem c10_6_9 : C2 10 6 9 := by decide +kernel
private theorem c10_6_10 : C2 10 6 10 := by decide +kernel
private theorem c10_6_12 : C2 10 6 12 := by decide +kernel
private theorem c10_9_3 : C2 10 9 3 := by decide +kernel
private theorem c10_9_5 : C2 10 9 5 := by decide +kernel
private theorem c10_9_6 : C2 10 9 6 := by decide +kernel
private theorem c10_9_9 : C2 10 9 9 := by decide +kernel
private theorem c10_9_10 : C2 10 9 10 := by decide +kernel
private theorem c10_9_12 : C2 10 9 12 := by decide +kernel
private theorem c10_10_3 : C2 10 10 3 := by decide +kernel
private theorem c10_10_5 : C2 10 10 5 := by decide +kernel
private theorem c10_10_6 : C2 10 10 6 := by decide +kernel
private theorem c10_10_9 : C2 10 10 9 := by decide +kernel
private theorem c10_10_10 : C2 10 10 10 := by decide +kernel
private theorem c10_10_12 : C2 10 10 12 := by decide +kernel
private theorem c10_12_3 : C2 10 12 3 := by decide +kernel
private theorem c10_12_5 : C2 10 12 5 := by decide +kernel
private theorem c10_12_6 : C2 10 12 6 := by decide +kernel
private theorem c10_12_9 : C2 10 12 9 := by decide +kernel
private theorem c10_12_10 : C2 10 12 10 := by decide +kernel
private theorem c10_12_12 : C2 10 12 12 := by decide +kernel
private theorem c12_3_3 : C2 12 3 3 := by decide +kernel
private theorem c12_3_5 : C2 12 3 5 := by decide +kernel
private theorem c12_3_6 : C2 12 3 6 := by decide +kernel
private theorem c12_3_9 : C2 12 3 9 := by decide +kernel
private theorem c12_3_10 : C2 12 3 10 := by decide +kernel
private theorem c12_3_12 : C2 12 3 12 := by decide +kernel
private theorem c12_5_3 : C2 12 5 3 := by decide +kernel
private theorem c12_5_5 : C2 12 5 5 := by decide +kernel
private theorem c12_5_6 : C2 12 5 6 := by decide +kernel
private theorem c12_5_9 : C2 12 5 9 := by decide +kernel
private theorem c12_5_10 : C2 12 5 10 := by decide +kernel
private theorem c12_5_12 : C2 12 5 12 := by decide +kernel
private theorem c12_6_3 : C2 12 6 3 := by decide +kernel
private theorem c12_6_5 : C2 12 6 5 := by decide +kernel
private theorem c12_6_6 : C2 12 6 6 := by decide +kernel
private theorem c12_6_9 : C2 12 6 9 := by decide +kernel
private theorem c12_6_10 : C2 12 6 10 := by decide +kernel
private theorem c12_6_12 : C2 12 6 12 := by decide +kernel
private theorem c12_9_3 : C2 12 9 3 := by decide +kernel
private theorem c12_9_5 : C2 12 9 5 := by decide +kernel
private theorem c12_9_6 : C2 12 9 6 := by decide +kernel
private theorem c12_9_9 : C2 12 9 9 := by decide +kernel
private theorem c12_9_10 : C2 12 9 10 := by decide +kernel
private theorem c12_9_12 : C2 12 9 12 := by decide +kernel
private theorem c12_10_3 : C2 12 10 3 := by decide +kernel
private theorem c12_10_5 : C2 12 10 5 := by decide +kernel
private theorem c12_10_6 : C2 12 10 6 := by decide +kernel
private theorem c12_10_9 : C2 12 10 9 := by decide +kernel
private theorem c12_10_10 : C2 12 10 10 := by decide +kernel
private theorem c12_10_12 : C2 12 10 12 := by decide +kernel
private theorem c12_12_3 : C2 12 12 3 := by decide +kernel
private theorem c12_12_5 : C2 12 12 5 := by decide +kernel
private theorem c12_12_6 : C2 12 12 6 := by decide +kernel
private theorem c12_12_9 : C2 12 12 9 := by decide +kernel
private theorem c12_12_10 : C2 12 12 10 := by decide +kernel
private theorem c12_12_12 : C2 12 12 12 := by decide +kernel

private theorem checkCase2_all : ∀ m3 ∈ pairs4, checkCase2One m3 = true := by
  intro a ha
  apply List.all_eq_true.mpr
  intro b hb
  apply List.all_eq_true.mpr
  intro c hc
  simp only [pairs4, List.mem_cons, List.not_mem_nil, or_false] at ha hb hc
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact c3_3_3
  · exact c3_3_5
  · exact c3_3_6
  · exact c3_3_9
  · exact c3_3_10
  · exact c3_3_12
  · exact c3_5_3
  · exact c3_5_5
  · exact c3_5_6
  · exact c3_5_9
  · exact c3_5_10
  · exact c3_5_12
  · exact c3_6_3
  · exact c3_6_5
  · exact c3_6_6
  · exact c3_6_9
  · exact c3_6_10
  · exact c3_6_12
  · exact c3_9_3
  · exact c3_9_5
  · exact c3_9_6
  · exact c3_9_9
  · exact c3_9_10
  · exact c3_9_12
  · exact c3_10_3
  · exact c3_10_5
  · exact c3_10_6
  · exact c3_10_9
  · exact c3_10_10
  · exact c3_10_12
  · exact c3_12_3
  · exact c3_12_5
  · exact c3_12_6
  · exact c3_12_9
  · exact c3_12_10
  · exact c3_12_12
  · exact c5_3_3
  · exact c5_3_5
  · exact c5_3_6
  · exact c5_3_9
  · exact c5_3_10
  · exact c5_3_12
  · exact c5_5_3
  · exact c5_5_5
  · exact c5_5_6
  · exact c5_5_9
  · exact c5_5_10
  · exact c5_5_12
  · exact c5_6_3
  · exact c5_6_5
  · exact c5_6_6
  · exact c5_6_9
  · exact c5_6_10
  · exact c5_6_12
  · exact c5_9_3
  · exact c5_9_5
  · exact c5_9_6
  · exact c5_9_9
  · exact c5_9_10
  · exact c5_9_12
  · exact c5_10_3
  · exact c5_10_5
  · exact c5_10_6
  · exact c5_10_9
  · exact c5_10_10
  · exact c5_10_12
  · exact c5_12_3
  · exact c5_12_5
  · exact c5_12_6
  · exact c5_12_9
  · exact c5_12_10
  · exact c5_12_12
  · exact c6_3_3
  · exact c6_3_5
  · exact c6_3_6
  · exact c6_3_9
  · exact c6_3_10
  · exact c6_3_12
  · exact c6_5_3
  · exact c6_5_5
  · exact c6_5_6
  · exact c6_5_9
  · exact c6_5_10
  · exact c6_5_12
  · exact c6_6_3
  · exact c6_6_5
  · exact c6_6_6
  · exact c6_6_9
  · exact c6_6_10
  · exact c6_6_12
  · exact c6_9_3
  · exact c6_9_5
  · exact c6_9_6
  · exact c6_9_9
  · exact c6_9_10
  · exact c6_9_12
  · exact c6_10_3
  · exact c6_10_5
  · exact c6_10_6
  · exact c6_10_9
  · exact c6_10_10
  · exact c6_10_12
  · exact c6_12_3
  · exact c6_12_5
  · exact c6_12_6
  · exact c6_12_9
  · exact c6_12_10
  · exact c6_12_12
  · exact c9_3_3
  · exact c9_3_5
  · exact c9_3_6
  · exact c9_3_9
  · exact c9_3_10
  · exact c9_3_12
  · exact c9_5_3
  · exact c9_5_5
  · exact c9_5_6
  · exact c9_5_9
  · exact c9_5_10
  · exact c9_5_12
  · exact c9_6_3
  · exact c9_6_5
  · exact c9_6_6
  · exact c9_6_9
  · exact c9_6_10
  · exact c9_6_12
  · exact c9_9_3
  · exact c9_9_5
  · exact c9_9_6
  · exact c9_9_9
  · exact c9_9_10
  · exact c9_9_12
  · exact c9_10_3
  · exact c9_10_5
  · exact c9_10_6
  · exact c9_10_9
  · exact c9_10_10
  · exact c9_10_12
  · exact c9_12_3
  · exact c9_12_5
  · exact c9_12_6
  · exact c9_12_9
  · exact c9_12_10
  · exact c9_12_12
  · exact c10_3_3
  · exact c10_3_5
  · exact c10_3_6
  · exact c10_3_9
  · exact c10_3_10
  · exact c10_3_12
  · exact c10_5_3
  · exact c10_5_5
  · exact c10_5_6
  · exact c10_5_9
  · exact c10_5_10
  · exact c10_5_12
  · exact c10_6_3
  · exact c10_6_5
  · exact c10_6_6
  · exact c10_6_9
  · exact c10_6_10
  · exact c10_6_12
  · exact c10_9_3
  · exact c10_9_5
  · exact c10_9_6
  · exact c10_9_9
  · exact c10_9_10
  · exact c10_9_12
  · exact c10_10_3
  · exact c10_10_5
  · exact c10_10_6
  · exact c10_10_9
  · exact c10_10_10
  · exact c10_10_12
  · exact c10_12_3
  · exact c10_12_5
  · exact c10_12_6
  · exact c10_12_9
  · exact c10_12_10
  · exact c10_12_12
  · exact c12_3_3
  · exact c12_3_5
  · exact c12_3_6
  · exact c12_3_9
  · exact c12_3_10
  · exact c12_3_12
  · exact c12_5_3
  · exact c12_5_5
  · exact c12_5_6
  · exact c12_5_9
  · exact c12_5_10
  · exact c12_5_12
  · exact c12_6_3
  · exact c12_6_5
  · exact c12_6_6
  · exact c12_6_9
  · exact c12_6_10
  · exact c12_6_12
  · exact c12_9_3
  · exact c12_9_5
  · exact c12_9_6
  · exact c12_9_9
  · exact c12_9_10
  · exact c12_9_12
  · exact c12_10_3
  · exact c12_10_5
  · exact c12_10_6
  · exact c12_10_9
  · exact c12_10_10
  · exact c12_10_12
  · exact c12_12_3
  · exact c12_12_5
  · exact c12_12_6
  · exact c12_12_9
  · exact c12_12_10
  · exact c12_12_12

private lemma list_finRange7 : List.finRange 7 = [0, 1, 2, 3, 4, 5, 6] := by decide

private lemma countP_cons_eq {α : Type*} (p : α → Bool) (a : α) (l : List α) :
    (a :: l).countP p = l.countP p + (if p a then 1 else 0) := by
  rw [List.countP_cons]

private lemma sum_fin7 (f : Fin 7 → ℕ) :
    ∑ j : Fin 7, f j = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  have h : (Finset.univ : Finset (Fin 7)) = (List.finRange 7).toFinset := by
    ext x; simp [List.mem_finRange]
  rw [h, List.sum_toFinset _ (List.nodup_finRange 7), list_finRange7]
  simp [add_assoc]

private lemma mem_pairs4_of_sum2 : ∀ (b0 b1 b2 b3 : Bool),
    (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) = 2 →
    (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0) ∈ pairs4 := by
  decide

private lemma mem_pairs6_2_of_sum2 : ∀ (b0 b1 b2 b3 b4 b5 : Bool),
    (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
    (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0) = 2 →
    (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
    (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) ∈ pairs6_2 := by
  decide

private lemma mem_triples6_3_of_sum3 : ∀ (b0 b1 b2 b3 b4 b5 : Bool),
    (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
    (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0) = 3 →
    (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
    (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) ∈ triples6_3 := by
  decide

private lemma bitOn_mask4 : ∀ (b0 b1 b2 b3 : Bool),
    let m := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0)
    bitOn m 0 = b0 ∧ bitOn m 1 = b1 ∧ bitOn m 2 = b2 ∧ bitOn m 3 = b3 := by
  decide

private lemma bitOn_mask6 : ∀ (b0 b1 b2 b3 b4 b5 : Bool),
    let m := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
             (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)
    bitOn m 0 = b0 ∧ bitOn m 1 = b1 ∧ bitOn m 2 = b2 ∧
    bitOn m 3 = b3 ∧ bitOn m 4 = b4 ∧ bitOn m 5 = b5 := by
  decide

private lemma deg7_eq_sum (adj : Fin 7 → Fin 7 → Bool) (u : Fin 7) :
    deg7 adj u = (if adj u 0 then 1 else 0) + (if adj u 1 then 1 else 0) +
      (if adj u 2 then 1 else 0) + (if adj u 3 then 1 else 0) +
      (if adj u 4 then 1 else 0) + (if adj u 5 then 1 else 0) + (if adj u 6 then 1 else 0) := by
  simp only [deg7, list_finRange7, countP_cons_eq, List.countP_nil]
  omega

private lemma exists_perm_image_eq (S T : Finset (Fin 7)) (hcard : S.card = T.card) :
    ∃ σ : Equiv.Perm (Fin 7), S.image σ = T := by
  have h1 : Fintype.card S = Fintype.card T := by simp [hcard]
  have h2 : Fintype.card {x : Fin 7 // x ∉ S} = Fintype.card {y : Fin 7 // y ∉ T} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe, hcard]
  let e1 : S ≃ T := Fintype.equivOfCardEq h1
  let e2 : {x : Fin 7 // x ∉ S} ≃ {y : Fin 7 // y ∉ T} := Fintype.equivOfCardEq h2
  let f : Fin 7 → Fin 7 := fun x => if hx : x ∈ S then (e1 ⟨x, hx⟩).1 else (e2 ⟨x, hx⟩).1
  let g : Fin 7 → Fin 7 := fun y => if hy : y ∈ T then (e1.symm ⟨y, hy⟩).1 else (e2.symm ⟨y, hy⟩).1
  have hfg : Function.LeftInverse g f := by
    intro x
    by_cases hx : x ∈ S
    · simp only [f, dif_pos hx, g, dif_pos (e1 ⟨x, hx⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
    · simp only [f, dif_neg hx, g, dif_neg (e2 ⟨x, hx⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
  have hgf : Function.RightInverse g f := by
    intro y
    by_cases hy : y ∈ T
    · simp only [g, dif_pos hy, f, dif_pos (e1.symm ⟨y, hy⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]
    · simp only [g, dif_neg hy, f, dif_neg (e2.symm ⟨y, hy⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]
  refine ⟨⟨f, g, hfg, hgf⟩, ?_⟩
  ext y
  simp only [Finset.mem_image, Equiv.coe_fn_mk]
  constructor
  · rintro ⟨x, hx, rfl⟩; simp only [f, dif_pos hx]; exact (e1 ⟨x, hx⟩).2
  · intro hy
    refine ⟨(e1.symm ⟨y, hy⟩).1, (e1.symm ⟨y, hy⟩).2, ?_⟩
    simp only [f, dif_pos (e1.symm ⟨y, hy⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]

private lemma eq_mkCase1 (adj : Fin 7 → Fin 7 → Bool)
    (hsym : ∀ i j, adj i j = adj j i) (hirr : ∀ i, adj i i = false)
    (h01 : adj 0 1 = true) (h02 : adj 0 2 = true) (h03 : adj 0 3 = true) (h04 : adj 0 4 = true)
    (h05 : adj 0 5 = false) (h06 : adj 0 6 = false) (h56 : adj 5 6 = true) :
    adj = mkCase1
      ((if adj 5 1 then 1 else 0) + (if adj 5 2 then 2 else 0) + (if adj 5 3 then 4 else 0) + (if adj 5 4 then 8 else 0))
      ((if adj 6 1 then 1 else 0) + (if adj 6 2 then 2 else 0) + (if adj 6 3 then 4 else 0) + (if adj 6 4 then 8 else 0))
      ((if adj 1 2 then 1 else 0) + (if adj 1 3 then 2 else 0) + (if adj 1 4 then 4 else 0) +
       (if adj 2 3 then 8 else 0) + (if adj 2 4 then 16 else 0) + (if adj 3 4 then 32 else 0)) := by
  have hb5 := bitOn_mask4 (adj 5 1) (adj 5 2) (adj 5 3) (adj 5 4)
  have hb6 := bitOn_mask4 (adj 6 1) (adj 6 2) (adj 6 3) (adj 6 4)
  have hb14 := bitOn_mask6 (adj 1 2) (adj 1 3) (adj 1 4) (adj 2 3) (adj 2 4) (adj 3 4)
  funext i j
  fin_cases i <;> fin_cases j <;> dsimp only
  · exact hirr 0
  · exact h01
  · exact h02
  · exact h03
  · exact h04
  · exact h05
  · exact h06
  · rw [hsym]; exact h01
  · exact hirr 1
  · exact hb14.1.symm
  · exact hb14.2.1.symm
  · exact hb14.2.2.1.symm
  · rw [hsym]; exact hb5.1.symm
  · rw [hsym]; exact hb6.1.symm
  · rw [hsym]; exact h02
  · rw [hsym]; exact hb14.1.symm
  · exact hirr 2
  · exact hb14.2.2.2.1.symm
  · exact hb14.2.2.2.2.1.symm
  · rw [hsym]; exact hb5.2.1.symm
  · rw [hsym]; exact hb6.2.1.symm
  · rw [hsym]; exact h03
  · rw [hsym]; exact hb14.2.1.symm
  · rw [hsym]; exact hb14.2.2.2.1.symm
  · exact hirr 3
  · exact hb14.2.2.2.2.2.symm
  · rw [hsym]; exact hb5.2.2.1.symm
  · rw [hsym]; exact hb6.2.2.1.symm
  · rw [hsym]; exact h04
  · rw [hsym]; exact hb14.2.2.1.symm
  · rw [hsym]; exact hb14.2.2.2.2.1.symm
  · rw [hsym]; exact hb14.2.2.2.2.2.symm
  · exact hirr 4
  · rw [hsym]; exact hb5.2.2.2.symm
  · rw [hsym]; exact hb6.2.2.2.symm
  · rw [hsym]; exact h05
  · exact hb5.1.symm
  · exact hb5.2.1.symm
  · exact hb5.2.2.1.symm
  · exact hb5.2.2.2.symm
  · exact hirr 5
  · exact h56
  · rw [hsym]; exact h06
  · exact hb6.1.symm
  · exact hb6.2.1.symm
  · exact hb6.2.2.1.symm
  · exact hb6.2.2.2.symm
  · rw [hsym]; exact h56
  · exact hirr 6

private lemma eq_mkCase2 (adj : Fin 7 → Fin 7 → Bool)
    (hsym : ∀ i j, adj i j = adj j i) (hirr : ∀ i, adj i i = false)
    (h34 : adj 3 4 = true) (h35 : adj 3 5 = true) (h45 : adj 4 5 = true) :
    adj = mkCase2
      ((if adj 3 0 then 1 else 0) + (if adj 3 1 then 2 else 0) + (if adj 3 2 then 4 else 0) + (if adj 3 6 then 8 else 0))
      ((if adj 4 0 then 1 else 0) + (if adj 4 1 then 2 else 0) + (if adj 4 2 then 4 else 0) + (if adj 4 6 then 8 else 0))
      ((if adj 5 0 then 1 else 0) + (if adj 5 1 then 2 else 0) + (if adj 5 2 then 4 else 0) + (if adj 5 6 then 8 else 0))
      ((if adj 0 1 then 1 else 0) + (if adj 0 2 then 2 else 0) + (if adj 0 6 then 4 else 0) +
       (if adj 1 2 then 8 else 0) + (if adj 1 6 then 16 else 0) + (if adj 2 6 then 32 else 0)) := by
  have hb3 := bitOn_mask4 (adj 3 0) (adj 3 1) (adj 3 2) (adj 3 6)
  have hb4 := bitOn_mask4 (adj 4 0) (adj 4 1) (adj 4 2) (adj 4 6)
  have hb5 := bitOn_mask4 (adj 5 0) (adj 5 1) (adj 5 2) (adj 5 6)
  have hbIn := bitOn_mask6 (adj 0 1) (adj 0 2) (adj 0 6) (adj 1 2) (adj 1 6) (adj 2 6)
  funext i j
  fin_cases i <;> fin_cases j <;> dsimp only
  · exact hirr 0
  · exact hbIn.1.symm
  · exact hbIn.2.1.symm
  · rw [hsym]; exact hb3.1.symm
  · rw [hsym]; exact hb4.1.symm
  · rw [hsym]; exact hb5.1.symm
  · exact hbIn.2.2.1.symm
  · rw [hsym]; exact hbIn.1.symm
  · exact hirr 1
  · exact hbIn.2.2.2.1.symm
  · rw [hsym]; exact hb3.2.1.symm
  · rw [hsym]; exact hb4.2.1.symm
  · rw [hsym]; exact hb5.2.1.symm
  · exact hbIn.2.2.2.2.1.symm
  · rw [hsym]; exact hbIn.2.1.symm
  · rw [hsym]; exact hbIn.2.2.2.1.symm
  · exact hirr 2
  · rw [hsym]; exact hb3.2.2.1.symm
  · rw [hsym]; exact hb4.2.2.1.symm
  · rw [hsym]; exact hb5.2.2.1.symm
  · exact hbIn.2.2.2.2.2.symm
  · exact hb3.1.symm
  · exact hb3.2.1.symm
  · exact hb3.2.2.1.symm
  · exact hirr 3
  · exact h34
  · exact h35
  · exact hb3.2.2.2.symm
  · exact hb4.1.symm
  · exact hb4.2.1.symm
  · exact hb4.2.2.1.symm
  · rw [hsym]; exact h34
  · exact hirr 4
  · exact h45
  · exact hb4.2.2.2.symm
  · exact hb5.1.symm
  · exact hb5.2.1.symm
  · exact hb5.2.2.1.symm
  · rw [hsym]; exact h35
  · rw [hsym]; exact h45
  · exact hirr 5
  · exact hb5.2.2.2.symm
  · rw [hsym]; exact hbIn.2.2.1.symm
  · rw [hsym]; exact hbIn.2.2.2.2.1.symm
  · rw [hsym]; exact hbIn.2.2.2.2.2.symm
  · rw [hsym]; exact hb3.2.2.2.symm
  · rw [hsym]; exact hb4.2.2.2.symm
  · rw [hsym]; exact hb5.2.2.2.symm
  · exact hirr 6

private lemma c5_triple_li {d : ℕ} {r2 : ℝ} {b : Fin 5 → Space d}
    (hr2 : r2 < (1 : ℝ) / 2)
    (hinj : Function.Injective b)
    (hnorm : ∀ i : Fin 5, ‖b i‖ ^ 2 = r2)
    (hedge : ∀ i : Fin 5, dist (b i) (b (i + 1)) = 1)
    (hnonedge : ∀ i : Fin 5, dist (b i) (b (i + 2)) < 1)
    (k : Fin 5) :
    LinearIndependent ℝ ![liftVec r2 (b k), liftVec r2 (b (k + 1)), liftVec r2 (b (k + 2))] := by
  let u : Fin 5 → Space (d + 1) := fun i => liftVec r2 (b i)
  have hu_norm : ∀ i : Fin 5, ‖u i‖ = 1 := fun i => by
    have h1 := liftVec_norm_sq hr2 (hnorm i); nlinarith [norm_nonneg (u i)]
  have hu_orth : ∀ i : Fin 5, ⟪u i, u (i + 1)⟫ = 0 := fun i => by
    rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm i) (hnorm (i + 1)), hedge i]; norm_num
  have hu_pos : ∀ i : Fin 5, 0 < ⟪u i, u (i + 2)⟫ := fun i => by
    rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm i) (hnorm (i + 2))]
    nlinarith [hnonedge i, dist_nonneg (x := b i) (y := b (i + 2))]
  rw [Fintype.linearIndependent_iff]
  intro α hα
  have hsum : α 0 • u k + α 1 • u (k + 1) + α 2 • u (k + 2) = 0 := by
    simpa [Fin.sum_univ_three] using hα
  have h1 : α 1 = 0 := by
    have h0 : ⟪α 0 • u k + α 1 • u (k + 1) + α 2 • u (k + 2), u (k + 1)⟫ = 0 := by
      rw [hsum, inner_zero_left]
    have h23 : ⟪u (k + 2), u (k + 1)⟫ = 0 := by
      rw [real_inner_comm, show k + 2 = (k + 1) + 1 by rw [add_assoc]; rfl]; exact hu_orth (k + 1)
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, hu_orth k, h23, real_inner_self_eq_norm_sq, hu_norm (k + 1)] at h0
    linarith
  have h02 : α 0 • u k + α 2 • u (k + 2) = 0 := by rw [h1, zero_smul, add_zero] at hsum; exact hsum
  have hsq0 : ‖α 0 • u k + α 2 • u (k + 2)‖ ^ 2 = 0 := by rw [h02, norm_zero]; norm_num
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    hu_norm k, hu_norm (k + 2), mul_one, mul_one, sq_abs, sq_abs,
    real_inner_smul_left, real_inner_smul_right] at hsq0
  have hlt1 : ⟪u k, u (k + 2)⟫ < 1 := by
    rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm k) (hnorm (k + 2))]
    have hne : b k ≠ b (k + 2) := fun h => by
      have h' := hinj h
      have h20 : (2 : Fin 5) = 0 := by
        have := congrArg (fun x => x - k) h'
        simpa using this.symm
      exact absurd h20 (by decide)
    nlinarith [dist_pos.mpr hne]
  have h0 : α 0 = 0 := by
    by_contra hne0
    have h2 := sq_nonneg (α 0 * ⟪u k, u (k + 2)⟫ + α 2)
    have hpos1 : 0 < 1 - ⟪u k, u (k + 2)⟫ ^ 2 := by nlinarith [hu_pos k, hlt1]
    have hpos2 : 0 < α 0 ^ 2 * (1 - ⟪u k, u (k + 2)⟫ ^ 2) := mul_pos (sq_pos_of_ne_zero hne0) hpos1
    nlinarith
  have h2 : α 2 = 0 := by rw [h0] at hsq0; nlinarith
  intro i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma c5_lift_dim_ge_three_and_conePolar {d : ℕ} {r2 : ℝ} {b : Fin 5 → Space d}
    (hr2 : r2 < (1 : ℝ) / 2)
    (hinj : Function.Injective b)
    (hnorm : ∀ i : Fin 5, ‖b i‖ ^ 2 = r2)
    (hedge : ∀ i : Fin 5, dist (b i) (b (i + 1)) = 1)
    (hnonedge : ∀ i : Fin 5, dist (b i) (b (i + 2)) < 1)
    (hdim_le : Module.finrank ℝ
      (Submodule.span ℝ ((liftVec r2) '' ((Finset.univ.image b : Finset (Space d)) : Set (Space d)))) ≤ 3) :
    Module.finrank ℝ
      (Submodule.span ℝ ((liftVec r2) '' ((Finset.univ.image b : Finset (Space d)) : Set (Space d)))) = 3 ∧
    IsConePolar r2 (Finset.univ.image b) := by
  let S : Finset (Space d) := Finset.univ.image b
  let U : Submodule ℝ (Space (d + 1)) := Submodule.span ℝ ((liftVec r2) '' (S : Set (Space d)))
  let u : Fin 5 → Space (d + 1) := fun i => liftVec r2 (b i)
  have hu_mem : ∀ i : Fin 5, u i ∈ U := fun i =>
    Submodule.subset_span ⟨b i, Finset.mem_image_of_mem b (Finset.mem_univ i), rfl⟩
  have hu_norm : ∀ i : Fin 5, ‖u i‖ = 1 := fun i => by
    have h1 := liftVec_norm_sq hr2 (hnorm i); nlinarith [norm_nonneg (u i)]
  have hu_orth : ∀ i : Fin 5, ⟪u i, u (i + 1)⟫ = 0 := fun i => by
    rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm i) (hnorm (i + 1)), hedge i]; norm_num
  have hu_orth_symm : ∀ i : Fin 5, ⟪u (i + 1), u i⟫ = 0 := fun i => by rw [real_inner_comm]; exact hu_orth i
  have hu_pos : ∀ i : Fin 5, 0 < ⟪u i, u (i + 2)⟫ := fun i => by
    rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm i) (hnorm (i + 2))]
    nlinarith [hnonedge i, dist_nonneg (x := b i) (y := b (i + 2))]
  have hu_le_one : ∀ i j : Fin 5, ⟪u i, u j⟫ ≤ 1 := fun i j => by
    have hcs := real_inner_le_norm (u i) (u j); rw [hu_norm i, hu_norm j, mul_one] at hcs; exact hcs
  have htriple_li : ∀ k : Fin 5, LinearIndependent ℝ ![u k, u (k + 1), u (k + 2)] :=
    fun k => c5_triple_li hr2 hinj hnorm hedge hnonedge k
  have hdim_ge : 3 ≤ Module.finrank ℝ U := by
    let V0 : Submodule ℝ (Space (d + 1)) := Submodule.span ℝ (Set.range ![u 0, u (0 + 1), u (0 + 2)])
    have hV0_le : V0 ≤ U := by
      rw [Submodule.span_le]; rintro z ⟨i, rfl⟩; fin_cases i <;> exact hu_mem _
    have hfinV0 : Module.finrank ℝ V0 = 3 := by rw [finrank_span_eq_card (htriple_li 0)]; simp
    rw [← hfinV0]; exact Submodule.finrank_mono hV0_le
  have hdim_eq : Module.finrank ℝ U = 3 := by dsimp only [U, S] at hdim_ge ⊢; omega
  refine ⟨hdim_eq, ?_⟩
  intro w hw hge
  have hge_u : ∀ i : Fin 5, 0 ≤ ⟪w, u i⟫ := fun i =>
    hge (b i) (Finset.mem_image_of_mem b (Finset.mem_univ i))
  obtain ⟨j, -, hj_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 5)) (fun i => ⟪w, u i⟫)
    ⟨0, Finset.mem_univ 0⟩
  let k : Fin 5 := j - 1
  have hk1 : k + 1 = j := sub_add_cancel j 1
  let Vk : Submodule ℝ (Space (d + 1)) := Submodule.span ℝ (Set.range ![u k, u (k + 1), u (k + 2)])
  have hVk_le : Vk ≤ U := by
    rw [Submodule.span_le]; rintro z ⟨i, rfl⟩; fin_cases i <;> exact hu_mem _
  have hVk_eq : Vk = U := by
    apply Submodule.eq_of_le_of_finrank_eq hVk_le
    rw [finrank_span_eq_card (htriple_li k), hdim_eq]; simp
  have hw_Vk : w ∈ Vk := hVk_eq.symm ▸ hw
  rw [Submodule.mem_span_range_iff_exists_fun] at hw_Vk
  rcases hw_Vk with ⟨α, hα⟩
  have hw_eq : w = α 0 • u k + α 1 • u (k + 1) + α 2 • u (k + 2) := by
    simpa [Fin.sum_univ_three] using hα.symm
  have hα1_eq : α 1 = ⟪w, u (k + 1)⟫ := by
    have h23 : ⟪u (k + 2), u (k + 1)⟫ = 0 := by
      rw [show k + 2 = (k + 1) + 1 by rw [add_assoc]; rfl]; exact hu_orth_symm (k + 1)
    rw [hw_eq, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, hu_orth k, h23, real_inner_self_eq_norm_sq, hu_norm (k + 1)]
    ring
  have hα1_nn : 0 ≤ α 1 := by rw [hα1_eq]; exact hge_u (k + 1)
  have hα0_nn : 0 ≤ α 0 := by
    have h23 : ⟪u (k + 2), u (k + 3)⟫ = 0 := by
      rw [show k + 3 = (k + 2) + 1 by rw [add_assoc]; rfl]; exact hu_orth (k + 2)
    have hdot : ⟪w, u (k + 3)⟫ = α 0 * ⟪u k, u (k + 3)⟫ + α 1 * ⟪u (k + 1), u (k + 3)⟫ := by
      rw [hw_eq, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, h23]; ring
    have hmin : α 1 ≤ ⟪w, u (k + 3)⟫ := by
      rw [hα1_eq, hk1]; exact hj_min (k + 3) (Finset.mem_univ _)
    have hpos03 : 0 < ⟪u k, u (k + 3)⟫ := by
      rw [real_inner_comm]
      have h03 : (k + 3) + 2 = k := by rw [add_assoc]; simp
      have h' := hu_pos (k + 3)
      rwa [h03] at h'
    have hle1 : ⟪u (k + 1), u (k + 3)⟫ ≤ 1 := hu_le_one (k + 1) (k + 3)
    nlinarith
  have hα2_nn : 0 ≤ α 2 := by
    have h04 : ⟪u k, u (k + 4)⟫ = 0 := by
      have h41 : (k + 4) + 1 = k := by rw [add_assoc]; simp
      have h' := hu_orth_symm (k + 4)
      rwa [h41] at h'
    have hdot : ⟪w, u (k + 4)⟫ = α 1 * ⟪u (k + 1), u (k + 4)⟫ + α 2 * ⟪u (k + 2), u (k + 4)⟫ := by
      rw [hw_eq, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, h04]; ring
    have hmin : α 1 ≤ ⟪w, u (k + 4)⟫ := by
      rw [hα1_eq, hk1]; exact hj_min (k + 4) (Finset.mem_univ _)
    have hpos24 : 0 < ⟪u (k + 2), u (k + 4)⟫ := by
      rw [show k + 4 = (k + 2) + 2 by rw [add_assoc]; rfl]
      exact hu_pos (k + 2)
    have hle1 : ⟪u (k + 1), u (k + 4)⟫ ≤ 1 := hu_le_one (k + 1) (k + 4)
    nlinarith
  have ht_nn : 0 ≤ Real.sqrt (1 - 2 * r2) := Real.sqrt_nonneg _
  have ht_sq : Real.sqrt (1 - 2 * r2) ^ 2 = 1 - 2 * r2 := Real.sq_sqrt (by linarith)
  have hwe : ⟪w, eLast d⟫ = (α 0 + α 1 + α 2) * Real.sqrt (1 - 2 * r2) := by
    rw [hw_eq, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, liftVec_inner_eLast, liftVec_inner_eLast, liftVec_inner_eLast]
    ring
  have hnorm_le : ‖w‖ ≤ α 0 + α 1 + α 2 := by
    calc
      ‖w‖ = ‖(α 0 • u k + α 1 • u (k + 1)) + α 2 • u (k + 2)‖ := by rw [hw_eq]
      _ ≤ ‖α 0 • u k + α 1 • u (k + 1)‖ + ‖α 2 • u (k + 2)‖ := norm_add_le _ _
      _ ≤ (‖α 0 • u k‖ + ‖α 1 • u (k + 1)‖) + ‖α 2 • u (k + 2)‖ := by linarith [norm_add_le (α 0 • u k) (α 1 • u (k + 1))]
      _ = α 0 + α 1 + α 2 := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα0_nn, abs_of_nonneg hα1_nn,
          abs_of_nonneg hα2_nn, hu_norm, mul_one]
  refine ⟨?_, ?_⟩
  · rw [hwe]; exact mul_nonneg (by linarith) ht_nn
  · rw [hwe, mul_pow, ht_sq]
    have hsq : ‖w‖ ^ 2 ≤ (α 0 + α 1 + α 2) ^ 2 := by nlinarith [norm_nonneg w]
    nlinarith [show 0 ≤ 1 - 2 * r2 by linarith]

private lemma rosenfeld_no_indep3_card_le {d : ℕ} {r2 : ℝ} {X : Finset (Space d)}
    (hr2 : r2 < (1 : ℝ) / 2)
    (hnorm : ∀ x ∈ X, ‖x‖ ^ 2 = r2)
    (hno3 : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X,
      a ≠ b → a ≠ c → b ≠ c → dist a b = 1 ∨ dist a c = 1 ∨ dist b c = 1) :
    X.card ≤ 2 * (d + 1) := by
  by_cases hne : X.Nonempty
  · let t : ℝ := Real.sqrt (1 - 2 * r2)
    have ht_sq : t ^ 2 = 1 - 2 * r2 := Real.sq_sqrt (by linarith)
    let v : Space d → Space (d + 1) := fun x =>
      (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm
        (fun i => if h : i.1 < d then Real.sqrt 2 * x ⟨i.1, h⟩ else t)
    have hv_inner : ∀ x y : Space d, ⟪v x, v y⟫ = 2 * ⟪x, y⟫ + (1 - 2 * r2) := by
      intro x y
      rw [PiLp.inner_apply, PiLp.inner_apply]
      have hsplit :
          (∑ i : Fin (d + 1), v y i * v x i) =
          (∑ i : Fin d, (Real.sqrt 2 * y i) * (Real.sqrt 2 * x i)) + t * t := by
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl (fun i _ => ?_)
          simp only [v, euclid_symm_apply, Fin.val_castSucc, dif_pos i.2, Fin.eta]
        · simp only [v, euclid_symm_apply, Fin.val_last, lt_self_iff_false, dif_neg,
            not_false_eq_true]
      have hR : (∑ i : Fin d, (Real.sqrt 2 * y i) * (Real.sqrt 2 * x i)) =
          2 * ∑ i : Fin d, y i * x i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        calc
          Real.sqrt 2 * y i * (Real.sqrt 2 * x i) = (Real.sqrt 2 * Real.sqrt 2) * (y i * x i) := by ring
          _ = 2 * (y i * x i) := by rw [h2]
      have htt : t * t = 1 - 2 * r2 := by rw [← sq]; exact ht_sq
      simpa only [RCLike.inner_apply, conj_trivial] using by rw [hsplit, hR, htt]
    have hv_norm : ∀ x ∈ X, ‖v x‖ ^ 2 = 1 := by
      intro x hx
      rw [← real_inner_self_eq_norm_sq, hv_inner, real_inner_self_eq_norm_sq, hnorm x hx]
      ring
    have hv_orth : ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 → ⟪v x, v y⟫ = 0 := by
      intro x hx y hy hd
      have h1 : ‖x - y‖ ^ 2 = 1 := by rw [← dist_eq_norm, hd]; norm_num
      have h2 := norm_sub_sq_real x y
      rw [hnorm x hx, hnorm y hy] at h2
      rw [hv_inner]
      linarith
    let S : Fin (d + 1) → Fin (d + 1) → ℝ := fun a b => ∑ x ∈ X, v x a * v x b
    have hFrob_eq :
        (∑ a : Fin (d + 1), ∑ b : Fin (d + 1), (S a b) ^ 2) =
        ∑ x ∈ X, ∑ y ∈ X, ⟪v x, v y⟫ ^ 2 := by
      have hL :
          (∑ a : Fin (d + 1), ∑ b : Fin (d + 1), (S a b) ^ 2) =
          ∑ a : Fin (d + 1), ∑ b : Fin (d + 1),
            ∑ x ∈ X, ∑ y ∈ X, (v x a * v y a) * (v x b * v y b) := by
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
        simp only [S, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
        ring
      rw [hL]
      calc
        (∑ a : Fin (d + 1), ∑ b : Fin (d + 1),
            ∑ x ∈ X, ∑ y ∈ X, (v x a * v y a) * (v x b * v y b))
          = ∑ a : Fin (d + 1), ∑ x ∈ X, ∑ y ∈ X,
              ∑ b : Fin (d + 1), (v x a * v y a) * (v x b * v y b) := by
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
        _ = ∑ x ∈ X, ∑ y ∈ X,
              ∑ a : Fin (d + 1), ∑ b : Fin (d + 1), (v x a * v y a) * (v x b * v y b) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
        _ = ∑ x ∈ X, ∑ y ∈ X, ⟪v x, v y⟫ ^ 2 := by
            refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
            have hfac :
                (∑ a : Fin (d + 1), ∑ b : Fin (d + 1), (v x a * v y a) * (v x b * v y b)) =
                (∑ a : Fin (d + 1), v x a * v y a) ^ 2 := by
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl (fun a _ => ?_)
              rw [Finset.mul_sum]
            rw [hfac, PiLp.inner_apply]
            congr 1
            refine Finset.sum_congr rfl (fun a _ => ?_)
            simp only [RCLike.inner_apply, conj_trivial, mul_comm]
    have hTr : (∑ a : Fin (d + 1), S a a) = (X.card : ℝ) := by
      simp only [S]
      rw [Finset.sum_comm]
      calc
        (∑ x ∈ X, ∑ a : Fin (d + 1), v x a * v x a) = ∑ x ∈ X, ‖v x‖ ^ 2 := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          simp [Real.norm_eq_abs, sq]
        _ = ∑ _x ∈ X, (1 : ℝ) := Finset.sum_congr rfl (fun x hx => hv_norm x hx)
        _ = (X.card : ℝ) := by simp
    have hdiag_le : (∑ a : Fin (d + 1), (S a a) ^ 2) ≤
        ∑ a : Fin (d + 1), ∑ b : Fin (d + 1), (S a b) ^ 2 := by
      refine Finset.sum_le_sum (fun a _ => ?_)
      exact Finset.single_le_sum (f := fun b => (S a b) ^ 2)
        (fun b _ => sq_nonneg _) (Finset.mem_univ a)
    have hcs : ((X.card : ℝ) ^ 2) ≤ ((d + 1 : ℕ) : ℝ) * ∑ a : Fin (d + 1), (S a a) ^ 2 := by
      rw [← hTr]
      simpa using (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (d + 1)))) (f := fun a => S a a))
    have hlower : ((X.card : ℝ) ^ 2) ≤ ((d + 1 : ℕ) : ℝ) * ∑ x ∈ X, ∑ y ∈ X, ⟪v x, v y⟫ ^ 2 := by
      rw [← hFrob_eq]
      exact hcs.trans (mul_le_mul_of_nonneg_left hdiag_le (Nat.cast_nonneg _))
    have hrow : ∀ x ∈ X, ∑ y ∈ X, ⟪v x, v y⟫ ^ 2 ≤ 2 := by
      intro x hx
      let Ax : Finset (Space d) := (X.erase x).filter (fun y => dist x y ≠ 1)
      have hAx_orth : ∀ y ∈ Ax, ∀ z ∈ Ax, y ≠ z → ⟪v y, v z⟫ = 0 := by
        intro y hy z hz hyz
        have hy1 := Finset.mem_filter.mp hy
        have hz1 := Finset.mem_filter.mp hz
        have hyX := Finset.mem_erase.mp hy1.1
        have hzX := Finset.mem_erase.mp hz1.1
        have hor := hno3 x hx y hyX.2 z hzX.2 hyX.1.symm hzX.1.symm hyz
        rcases hor with h1 | h2 | h3
        · exact False.elim (hy1.2 h1)
        · exact False.elim (hz1.2 h2)
        · exact hv_orth y hyX.2 z hzX.2 h3
      let w : Space (d + 1) := ∑ y ∈ Ax, ⟪v x, v y⟫ • v y
      have hxw : ⟪v x, w⟫ = ∑ y ∈ Ax, ⟪v x, v y⟫ ^ 2 := by
        simp only [w, inner_sum, real_inner_smul_right, sq]
      have hww : ‖w‖ ^ 2 = ∑ y ∈ Ax, ⟪v x, v y⟫ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [w, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
        refine Finset.sum_congr rfl (fun y hy => ?_)
        have hyX : y ∈ X := (Finset.mem_erase.mp (Finset.mem_filter.mp hy).1).2
        rw [Finset.sum_eq_single y]
        · rw [real_inner_self_eq_norm_sq, hv_norm y hyX]; ring
        · intro z hz hzy
          rw [hAx_orth z hz y hy hzy, mul_zero, mul_zero]
        · intro hyNot; exact False.elim (hyNot hy)
      have hbessel : ∑ y ∈ Ax, ⟪v x, v y⟫ ^ 2 ≤ 1 := by
        have hnn : 0 ≤ ‖v x - w‖ ^ 2 := sq_nonneg _
        rw [norm_sub_sq_real, hv_norm x hx, hxw, hww] at hnn
        linarith
      have hsum_split : ∑ y ∈ X, ⟪v x, v y⟫ ^ 2 = 1 + ∑ y ∈ Ax, ⟪v x, v y⟫ ^ 2 := by
        rw [← Finset.add_sum_erase X (fun y => ⟪v x, v y⟫ ^ 2) hx]
        have hxx : ⟪v x, v x⟫ ^ 2 = 1 := by
          rw [real_inner_self_eq_norm_sq, hv_norm x hx]; norm_num
        rw [hxx]
        congr 1
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) (fun y hy hyNot => ?_)
        have hyX : y ∈ X := Finset.mem_of_mem_erase hy
        have hdist : dist x y = 1 := by
          by_contra hne1
          exact hyNot (Finset.mem_filter.mpr ⟨hy, hne1⟩)
        rw [hv_orth x hx y hyX hdist]
        norm_num
      linarith
    have hupper : ∑ x ∈ X, ∑ y ∈ X, ⟪v x, v y⟫ ^ 2 ≤ 2 * (X.card : ℝ) := by
      calc
        ∑ x ∈ X, ∑ y ∈ X, ⟪v x, v y⟫ ^ 2 ≤ ∑ _x ∈ X, (2 : ℝ) :=
          Finset.sum_le_sum (fun x hx => hrow x hx)
        _ = 2 * (X.card : ℝ) := by simp [mul_comm]
    have hcomb : ((X.card : ℝ) ^ 2) ≤ ((d + 1 : ℕ) : ℝ) * (2 * (X.card : ℝ)) :=
      hlower.trans (mul_le_mul_of_nonneg_left hupper (Nat.cast_nonneg _))
    have hpos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    have hle_real : (X.card : ℝ) ≤ (2 * (d + 1) : ℕ) := by
      push_cast at hcomb ⊢
      nlinarith
    exact Nat.cast_le.mp hle_real
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

private lemma clique_saturation {d : ℕ} {r2 : ℝ} {X K : Finset (Space d)}
    (hd_pos : 1 ≤ d)
    (hKsub : K ⊆ X) (hKcard : K.card = d + 1)
    (hnorm : ∀ x ∈ X, ‖x‖ ^ 2 = r2)
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 1)
    (hclique : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1) :
    X = K := by
  have hd1_pos : (0 : ℝ) < (d + 1 : ℝ) := by positivity
  have hinner_eq : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → ⟪u, v⟫ = r2 - (1 : ℝ) / 2 := by
    intro u hu v hv huv
    have h1 : ‖u - v‖ ^ 2 = 1 := by rw [← dist_eq_norm, hclique u hu v hv huv]; norm_num
    have h2 := norm_sub_sq_real u v
    rw [hnorm u (hKsub hu), hnorm v (hKsub hv)] at h2
    linarith
  have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u0, hu0⟩ := hKne
  let S : Finset (Space d) := K.erase u0
  have hScard : S.card = d := by rw [Finset.card_erase_of_mem hu0, hKcard]; omega
  let W : Submodule ℝ (Space d) := Submodule.span ℝ (Set.range (fun u : S => u.1 - u0))
  have hli : LinearIndependent ℝ (fun u : S => u.1 - u0) := by
    rw [Fintype.linearIndependent_iff]
    intro α hα
    have hinner_diff : ∀ u v : S,
        ⟪u.1 - u0, v.1 - u0⟫ = if u = v then (1 : ℝ) else (1 : ℝ) / 2 := by
      intro u v
      have huK : u.1 ∈ K := Finset.mem_of_mem_erase u.2
      have hvK : v.1 ∈ K := Finset.mem_of_mem_erase v.2
      have hu0' : u.1 ≠ u0 := (Finset.mem_erase.mp u.2).1
      have hv0' : v.1 ≠ u0 := (Finset.mem_erase.mp v.2).1
      by_cases huv : u = v
      · subst huv
        simp only [ite_true, real_inner_self_eq_norm_sq]
        rw [← dist_eq_norm, hclique u.1 huK u0 hu0 hu0']; norm_num
      · simp only [if_neg huv]
        have huv' : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
        have h1 : ‖u.1 - u0‖ ^ 2 = 1 := by rw [← dist_eq_norm, hclique u.1 huK u0 hu0 hu0']; norm_num
        have h2 : ‖v.1 - u0‖ ^ 2 = 1 := by rw [← dist_eq_norm, hclique v.1 hvK u0 hu0 hv0']; norm_num
        have h3 : ‖(u.1 - u0) - (v.1 - u0)‖ ^ 2 = 1 := by
          have : (u.1 - u0) - (v.1 - u0) = u.1 - v.1 := by abel
          rw [this, ← dist_eq_norm, hclique u.1 huK v.1 hvK huv']; norm_num
        have h4 := norm_sub_sq_real (u.1 - u0) (v.1 - u0)
        linarith
    have hzero : ‖∑ u : S, α u • (u.1 - u0)‖ ^ 2 = 0 := by rw [hα, norm_zero]; norm_num
    rw [← real_inner_self_eq_norm_sq, sum_inner] at hzero
    have hexp :
        (∑ u : S, ⟪α u • (u.1 - u0), ∑ v : S, α v • (v.1 - u0)⟫) =
        ((1 : ℝ) / 2) * (∑ u : S, (α u) ^ 2) + ((1 : ℝ) / 2) * (∑ u : S, α u) ^ 2 := by
      have h1 :
          (∑ u : S, ⟪α u • (u.1 - u0), ∑ v : S, α v • (v.1 - u0)⟫) =
          ∑ u : S, ∑ v : S, α u * α v * (if u = v then (1 : ℝ) else (1 : ℝ) / 2) := by
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [inner_sum]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [real_inner_smul_left, real_inner_smul_right, hinner_diff u v]
        ring
      rw [h1]
      have h2 :
          (∑ u : S, ∑ v : S, α u * α v * (if u = v then (1 : ℝ) else (1 : ℝ) / 2)) =
          ∑ u : S, ∑ v : S,
            (((1 : ℝ) / 2) * (if u = v then (α u) ^ 2 else 0) + ((1 : ℝ) / 2) * (α u * α v)) := by
        refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
        by_cases huv : u = v
        · subst huv; simp; ring
        · simp [if_neg huv]; ring
      rw [h2]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl (fun u _ => ?_)
        simp
      · congr 1
        rw [sq, Finset.sum_mul]
    rw [hexp] at hzero
    have hsum_sq_zero : ∑ u : S, (α u) ^ 2 = 0 := by
      have hnn1 : 0 ≤ ∑ u : S, (α u) ^ 2 := Finset.sum_nonneg (fun u _ => sq_nonneg _)
      have hnn2 : 0 ≤ (∑ u : S, α u) ^ 2 := sq_nonneg _
      linarith
    intro u
    have hle : (α u) ^ 2 ≤ ∑ v : S, (α v) ^ 2 :=
      Finset.single_le_sum (f := fun v => (α v) ^ 2) (fun v _ => sq_nonneg _) (Finset.mem_univ u)
    have hsq0 : (α u) ^ 2 = 0 := le_antisymm (hle.trans hsum_sq_zero.le) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  have hW_top : W = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hfin : Module.finrank ℝ W = Fintype.card S := finrank_span_eq_card hli
    rw [hfin, Fintype.card_coe, hScard, finrank_euclideanSpace_fin]
  let c : Space d := ∑ v ∈ K, v
  have hc_inner : ∀ u ∈ K, ⟪u, c⟫ = (d + 1 : ℝ) * r2 - (d : ℝ) / 2 := by
    intro u hu
    simp only [c, inner_sum]
    rw [← Finset.add_sum_erase K (fun v => ⟪u, v⟫) hu, real_inner_self_eq_norm_sq, hnorm u (hKsub hu)]
    have hrest : ∑ v ∈ K.erase u, ⟪u, v⟫ = (d : ℝ) * (r2 - (1 : ℝ) / 2) := by
      calc
        ∑ v ∈ K.erase u, ⟪u, v⟫ = ∑ _v ∈ K.erase u, (r2 - (1 : ℝ) / 2) :=
          Finset.sum_congr rfl (fun v hv => hinner_eq u hu v (Finset.mem_of_mem_erase hv)
            (Finset.mem_erase.mp hv).1.symm)
        _ = ((K.erase u).card : ℝ) * (r2 - (1 : ℝ) / 2) := by simp; ring
        _ = (d : ℝ) * (r2 - (1 : ℝ) / 2) := by
          rw [Finset.card_erase_of_mem hu, hKcard]; norm_num
    rw [hrest]
    ring
  have hc_orth_W : ∀ w ∈ W, ⟪w, c⟫ = 0 := by
    intro w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨u, rfl⟩
      rw [inner_sub_left, hc_inner u.1 (Finset.mem_of_mem_erase u.2), hc_inner u0 hu0, sub_self]
    · simp
    · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
    · intro r x _ hx; rw [real_inner_smul_left, hx, mul_zero]
  have hc_zero : c = 0 := by
    have hcc : ⟪c, c⟫ = 0 := hc_orth_W c (hW_top.symm ▸ Submodule.mem_top)
    exact inner_self_eq_zero.mp hcc
  have hr2_eq : r2 = (d : ℝ) / (2 * (d + 1 : ℝ)) := by
    have h0 := hc_inner u0 hu0
    rw [hc_zero, inner_zero_right] at h0
    field_simp [hd1_pos.ne']
    linarith
  have hinner_val : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → ⟪u, v⟫ = -((1 : ℝ) / (2 * (d + 1 : ℝ))) := by
    intro u hu v hv huv
    rw [hinner_eq u hu v hv huv, hr2_eq]
    field_simp [hd1_pos.ne']
    ring
  have hframe_vec : ∀ z : Space d, ∑ v ∈ K, ⟪z, v⟫ • v = ((1 : ℝ) / 2) • z := by
    have honK : ∀ u ∈ K, ∑ v ∈ K, ⟪u, v⟫ • v = ((1 : ℝ) / 2) • u := by
      intro u hu
      rw [← Finset.add_sum_erase K (fun v => ⟪u, v⟫ • v) hu,
        real_inner_self_eq_norm_sq, hnorm u (hKsub hu), hr2_eq]
      have hrest :
          ∑ v ∈ K.erase u, ⟪u, v⟫ • v = (-((1 : ℝ) / (2 * (d + 1 : ℝ)))) • ∑ v ∈ K.erase u, v := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl (fun v hv => ?_)
        rw [hinner_val u hu v (Finset.mem_of_mem_erase hv) (Finset.mem_erase.mp hv).1.symm]
      have hsum_er : ∑ v ∈ K.erase u, v = -u := by
        have hadd := Finset.add_sum_erase K (fun v => v) hu
        change u + ∑ v ∈ K.erase u, v = c at hadd
        rw [hc_zero] at hadd
        exact eq_neg_of_add_eq_zero_right hadd
      rw [hrest, hsum_er, smul_neg, ← sub_eq_add_neg, ← sub_smul]
      congr 1
      field_simp [hd1_pos.ne']
      ring
    intro z
    have hzW : z ∈ W := hW_top.symm ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hzW
    · rintro _ ⟨u, rfl⟩
      have huK := Finset.mem_of_mem_erase u.2
      have h1 := honK u.1 huK
      have h2 := honK u0 hu0
      calc
        ∑ v ∈ K, ⟪u.1 - u0, v⟫ • v = ∑ v ∈ K, (⟪u.1, v⟫ • v - ⟪u0, v⟫ • v) := by
          refine Finset.sum_congr rfl (fun v _ => ?_)
          rw [inner_sub_left, sub_smul]
        _ = (∑ v ∈ K, ⟪u.1, v⟫ • v) - (∑ v ∈ K, ⟪u0, v⟫ • v) := by rw [Finset.sum_sub_distrib]
        _ = ((1 : ℝ) / 2) • u.1 - ((1 : ℝ) / 2) • u0 := by rw [h1, h2]
        _ = ((1 : ℝ) / 2) • (u.1 - u0) := (smul_sub _ _ _).symm
    · simp
    · intro x y _ _ hx hy
      calc
        ∑ v ∈ K, ⟪x + y, v⟫ • v = ∑ v ∈ K, (⟪x, v⟫ • v + ⟪y, v⟫ • v) := by
          refine Finset.sum_congr rfl (fun v _ => ?_)
          rw [inner_add_left, add_smul]
        _ = (∑ v ∈ K, ⟪x, v⟫ • v) + (∑ v ∈ K, ⟪y, v⟫ • v) := by rw [Finset.sum_add_distrib]
        _ = ((1 : ℝ) / 2) • x + ((1 : ℝ) / 2) • y := by rw [hx, hy]
        _ = ((1 : ℝ) / 2) • (x + y) := (smul_add _ _ _).symm
    · intro r x _ hx
      calc
        ∑ v ∈ K, ⟪r • x, v⟫ • v = ∑ v ∈ K, r • (⟪x, v⟫ • v) := by
          refine Finset.sum_congr rfl (fun v _ => ?_)
          rw [real_inner_smul_left, mul_smul]
        _ = r • ∑ v ∈ K, ⟪x, v⟫ • v := by rw [Finset.smul_sum]
        _ = r • (((1 : ℝ) / 2) • x) := by rw [hx]
        _ = ((1 : ℝ) / 2) • (r • x) := smul_comm r ((1 : ℝ) / 2) x
  have hframe_sq : ∀ z : Space d, ∑ v ∈ K, ⟪z, v⟫ ^ 2 = ((1 : ℝ) / 2) * ‖z‖ ^ 2 := by
    intro z
    have h1 := congrArg (fun w => ⟪z, w⟫) (hframe_vec z)
    simp only [inner_sum, real_inner_smul_right, real_inner_self_eq_norm_sq] at h1
    simpa only [sq] using h1
  apply Finset.Subset.antisymm _ hKsub
  intro z hz
  let a : Space d → ℝ := fun v => ⟪z, v⟫ + 1 / (2 * (d + 1 : ℝ))
  have ha_nonneg : ∀ v ∈ K, 0 ≤ a v := by
    intro v hv
    have hdle : ‖z - v‖ ^ 2 ≤ 1 := by
      rw [← dist_eq_norm]
      nlinarith [hdiam z hz v (hKsub hv), dist_nonneg (x := z) (y := v)]
    have h2 := norm_sub_sq_real z v
    rw [hnorm z hz, hnorm v (hKsub hv), hr2_eq] at h2
    simp only [a]
    have hfrac : (d : ℝ) / (2 * (d + 1 : ℝ)) - 1 / 2 = -(1 / (2 * (d + 1 : ℝ))) := by
      field_simp [hd1_pos.ne']; ring
    linarith
  have ha_sum : ∑ v ∈ K, a v = (1 : ℝ) / 2 := by
    simp only [a, Finset.sum_add_distrib]
    have h1 : ∑ v ∈ K, ⟪z, v⟫ = 0 := by rw [← inner_sum]; change ⟪z, c⟫ = 0; rw [hc_zero, inner_zero_right]
    rw [h1, zero_add, Finset.sum_const, nsmul_eq_mul, hKcard]
    push_cast
    field_simp [hd1_pos.ne']
  have ha_sq : ∑ v ∈ K, (a v) ^ 2 = (1 : ℝ) / 4 := by
    have hexp : ∑ v ∈ K, (a v) ^ 2 =
        (∑ v ∈ K, ⟪z, v⟫ ^ 2) + (1 / (d + 1 : ℝ)) * (∑ v ∈ K, ⟪z, v⟫) +
        (K.card : ℝ) * (1 / (2 * (d + 1 : ℝ))) ^ 2 := by
      have h1 : ∑ v ∈ K, (a v) ^ 2 =
          ∑ v ∈ K, (⟪z, v⟫ ^ 2 + (1 / (d + 1 : ℝ)) * ⟪z, v⟫ + (1 / (2 * (d + 1 : ℝ))) ^ 2) := by
        refine Finset.sum_congr rfl (fun v _ => ?_)
        simp only [a]; field_simp [hd1_pos.ne']; ring
      rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]
    rw [hexp, hframe_sq z, hnorm z hz, hr2_eq, hKcard]
    have h1 : ∑ v ∈ K, ⟪z, v⟫ = 0 := by rw [← inner_sum]; change ⟪z, c⟫ = 0; rw [hc_zero, inner_zero_right]
    rw [h1, mul_zero, add_zero]
    push_cast
    field_simp [hd1_pos.ne']
    ring
  have hcross_zero : ∑ v ∈ K, ∑ w ∈ K.erase v, a v * a w = 0 := by
    have hsq_sum : (∑ v ∈ K, a v) ^ 2 = (∑ v ∈ K, (a v) ^ 2) + ∑ v ∈ K, ∑ w ∈ K.erase v, a v * a w := by
      rw [sq, Finset.sum_mul]
      calc
        ∑ v ∈ K, a v * ∑ w ∈ K, a w = ∑ v ∈ K, ((a v) ^ 2 + ∑ w ∈ K.erase v, a v * a w) := by
          refine Finset.sum_congr rfl (fun v hv => ?_)
          rw [Finset.mul_sum, ← Finset.add_sum_erase K (fun w => a v * a w) hv, sq]
        _ = (∑ v ∈ K, (a v) ^ 2) + ∑ v ∈ K, ∑ w ∈ K.erase v, a v * a w := Finset.sum_add_distrib
    rw [ha_sum, ha_sq] at hsq_sum
    linarith
  have hex_pos : ∃ v0 ∈ K, 0 < a v0 := by
    by_contra hall
    push Not at hall
    have hle0 : ∑ v ∈ K, a v ≤ 0 := Finset.sum_nonpos (fun v hv => hall v hv)
    linarith
  obtain ⟨v0, hv0, hv0_pos⟩ := hex_pos
  have hother_zero : ∀ w ∈ K.erase v0, a w = 0 := by
    intro w hw
    have hwK := Finset.mem_of_mem_erase hw
    have hterm_le : a v0 * a w ≤ ∑ v ∈ K, ∑ u ∈ K.erase v, a v * a u := by
      have h1 : a v0 * a w ≤ ∑ u ∈ K.erase v0, a v0 * a u :=
        Finset.single_le_sum (f := fun u => a v0 * a u)
          (fun u hu => mul_nonneg (ha_nonneg v0 hv0) (ha_nonneg u (Finset.mem_of_mem_erase hu))) hw
      have h2 : ∑ u ∈ K.erase v0, a v0 * a u ≤ ∑ v ∈ K, ∑ u ∈ K.erase v, a v * a u :=
        Finset.single_le_sum (f := fun v => ∑ u ∈ K.erase v, a v * a u)
          (fun v hv => Finset.sum_nonneg (fun u hu =>
            mul_nonneg (ha_nonneg v hv) (ha_nonneg u (Finset.mem_of_mem_erase hu)))) hv0
      exact h1.trans h2
    have hmul0 : a v0 * a w = 0 :=
      le_antisymm (hterm_le.trans hcross_zero.le) (mul_nonneg (ha_nonneg v0 hv0) (ha_nonneg w hwK))
    exact (mul_eq_zero.mp hmul0).resolve_left hv0_pos.ne'
  have hav0 : a v0 = (1 : ℝ) / 2 := by
    have h1 := Finset.add_sum_erase K a hv0
    rw [ha_sum] at h1
    have h2 : ∑ w ∈ K.erase v0, a w = 0 := Finset.sum_eq_zero hother_zero
    linarith
  have hzv0 : ⟪z, v0⟫ = r2 := by
    simp only [a] at hav0
    rw [hr2_eq]
    field_simp [hd1_pos.ne'] at hav0 ⊢
    linarith
  have hdist0 : ‖z - v0‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hnorm z hz, hnorm v0 (hKsub hv0), hzv0]
    ring
  have hzeq : z = v0 := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdist0))
  rw [hzeq]
  exact hv0

private lemma exists_mk3_of_crit4_card7_sphere3 {ambientDim : ℕ} {X Q : Finset (Space ambientDim)}
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 1)
    (hQX : Q ⊆ X) (hQ7 : Q.card = 7)
    (hcritQ : IsCrit Q 4)
    (hQemb : ∃ (rQ2 : ℝ) (φQ : Space ambientDim → Space 3), 0 ≤ rQ2 ∧ rQ2 < (1 : ℝ) / 2 ∧
      (∀ q ∈ Q, ‖φQ q‖ ^ 2 = rQ2) ∧ (∀ q1 ∈ Q, ∀ q2 ∈ Q, dist (φQ q1) (φQ q2) = dist q1 q2)) :
    ∃ v : Fin 7 → Space ambientDim,
      (∀ i : Fin 7, v i ∈ Q) ∧
      dist (v 0) (v 3) = 1 ∧ dist (v 0) (v 4) = 1 ∧ dist (v 0) (v 6) = 1 ∧
      dist (v 1) (v 3) = 1 ∧ dist (v 1) (v 5) = 1 ∧ dist (v 1) (v 6) = 1 ∧
      dist (v 2) (v 4) = 1 ∧ dist (v 2) (v 5) = 1 ∧ dist (v 2) (v 6) = 1 ∧
      dist (v 3) (v 4) = 1 ∧ dist (v 3) (v 5) = 1 ∧ dist (v 4) (v 5) = 1 ∧
      dist (v 0) (v 5) < 1 ∧ dist (v 1) (v 4) < 1 ∧ dist (v 2) (v 3) < 1 ∧
      dist (v 3) (v 6) < 1 ∧ dist (v 4) (v 6) < 1 ∧ dist (v 5) (v 6) < 1 := by
  by_contra hnoMK3
  rcases hQemb with ⟨rQ2, φQ, _, hrQ_lt, hφQn, hφQd⟩
  have hrQ_pos : 0 < rQ2 := by
    by_contra hle0
    have hcol1 := subColorable_of_r2_lt_quarter (r2 := rQ2) (X := Q.image φQ) (by linarith [not_lt.mp hle0])
      (fun z hz => by rcases Finset.mem_image.mp hz with ⟨q, hq, rfl⟩; exact hφQn q hq)
    exact hcritQ.2.1 (subColorable_le (by omega) (subColorable_of_isom_image φQ hφQd hcol1))
  let eQ : Fin 7 ≃ Q := (Q.equivFin.trans (finCongr hQ7)).symm
  let f : Fin 7 → Space ambientDim := fun i => (eQ i).1
  let g : Fin 7 → Space 3 := fun i => φQ (f i)
  have hf_mem : ∀ i : Fin 7, f i ∈ Q := fun i => (eQ i).2
  have hf_inj : Function.Injective f := fun i j hij => eQ.injective (Subtype.ext hij)
  have hg_norm : ∀ i : Fin 7, ‖g i‖ ^ 2 = rQ2 := fun i => hφQn (f i) (hf_mem i)
  have hg_dist : ∀ i j : Fin 7, dist (g i) (g j) = dist (f i) (f j) := fun i j => hφQd (f i) (hf_mem i) (f j) (hf_mem j)
  have hg_inj : Function.Injective g := fun i j hij =>
    hf_inj (dist_eq_zero.mp (by rw [← hg_dist i j, hij, dist_self]))
  let adj : Fin 7 → Fin 7 → Bool := fun i j => decide (dist (f i) (f j) = 1)
  have hadj_iff : ∀ i j, adj i j = true ↔ dist (f i) (f j) = 1 := fun i j => by
    simp [adj]
  have hadj_sym : ∀ i j, adj i j = adj j i := fun i j => by
    simp only [adj, dist_comm]
  have hadj_irr : ∀ i, adj i i = false := fun i => by
    simp [adj]
  have hdeg_eq : ∀ i : Fin 7, deg7 adj i = (Q.filter (fun y => dist (f i) y = 1)).card := by
    intro i
    rw [deg7, List.countP_eq_length_filter]
    have hcard_f : ((Finset.univ : Finset (Fin 7)).filter (fun j => adj i j = true)).card =
        (Q.filter (fun y => dist (f i) y = 1)).card := by
      refine Finset.card_bij (fun j _ => f j) ?_ ?_ ?_
      · intro j hj
        have hj' := (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨hf_mem j, (hadj_iff i j).mp hj'⟩
      · intro j1 _ j2 _ heq; exact hf_inj heq
      · intro y hy
        have hy' := Finset.mem_filter.mp hy
        refine ⟨eQ.symm ⟨y, hy'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hadj_iff _ _).mpr ?_⟩, ?_⟩
        · dsimp only [f]; simp only [Equiv.apply_symm_apply]; exact hy'.2
        · dsimp only [f]; simp only [Equiv.apply_symm_apply]
    rw [← hcard_f]
    have hnodup : (List.finRange 7).Nodup := List.nodup_finRange 7
    have hto : ((List.finRange 7).filter (fun j => adj i j)).toFinset =
        (Finset.univ : Finset (Fin 7)).filter (fun j => adj i j = true) := by
      ext j; simp [List.mem_filter, List.mem_finRange]
    rw [← hto, List.toFinset_card_of_nodup (hnodup.filter _)]
  have hdeg_ge3 : ∀ i : Fin 7, 3 ≤ deg7 adj i := fun i => by
    rw [hdeg_eq i]; exact crit_deg_ge (by omega) hcritQ (f i) (hf_mem i)
  have hno_K4 : ∀ a b c d : Fin 7, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ¬ (adj a b = true ∧ adj a c = true ∧ adj a d = true ∧ adj b c = true ∧ adj b d = true ∧ adj c d = true) := by
    intro a b c d hab hac had hbc hbd hcd ⟨e1, e2, e3, e4, e5, e6⟩
    let K4 : Finset (Space ambientDim) := {f a, f b, f c, f d}
    have hK4_sub : K4 ⊆ Q := by
      intro z hz; simp only [K4, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> exact hf_mem _
    have hK4_ss : K4 ⊂ Q := by
      rw [Finset.ssubset_iff_subset_ne]; refine ⟨hK4_sub, fun hEq => ?_⟩
      have hc := congrArg Finset.card hEq
      have hle4 : K4.card ≤ 4 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)))
      omega
    obtain ⟨col, hcol⟩ := hcritQ.2.2 K4 hK4_ss
    have c1 := hcol ⟨f a, by simp [K4]⟩ ⟨f b, by simp [K4]⟩ ((hadj_iff a b).mp e1)
    have c2 := hcol ⟨f a, by simp [K4]⟩ ⟨f c, by simp [K4]⟩ ((hadj_iff a c).mp e2)
    have c3 := hcol ⟨f a, by simp [K4]⟩ ⟨f d, by simp [K4]⟩ ((hadj_iff a d).mp e3)
    have c4 := hcol ⟨f b, by simp [K4]⟩ ⟨f c, by simp [K4]⟩ ((hadj_iff b c).mp e4)
    have c5 := hcol ⟨f b, by simp [K4]⟩ ⟨f d, by simp [K4]⟩ ((hadj_iff b d).mp e5)
    have c6 := hcol ⟨f c, by simp [K4]⟩ ⟨f d, by simp [K4]⟩ ((hadj_iff c d).mp e6)
    have := (col ⟨f a, by simp [K4]⟩).2; have := (col ⟨f b, by simp [K4]⟩).2
    have := (col ⟨f c, by simp [K4]⟩).2; have := (col ⟨f d, by simp [K4]⟩).2
    have n1 : (col ⟨f a, by simp [K4]⟩).1 ≠ (col ⟨f b, by simp [K4]⟩).1 := fun h => c1 (Fin.ext h)
    have n2 : (col ⟨f a, by simp [K4]⟩).1 ≠ (col ⟨f c, by simp [K4]⟩).1 := fun h => c2 (Fin.ext h)
    have n3 : (col ⟨f a, by simp [K4]⟩).1 ≠ (col ⟨f d, by simp [K4]⟩).1 := fun h => c3 (Fin.ext h)
    have n4 : (col ⟨f b, by simp [K4]⟩).1 ≠ (col ⟨f c, by simp [K4]⟩).1 := fun h => c4 (Fin.ext h)
    have n5 : (col ⟨f b, by simp [K4]⟩).1 ≠ (col ⟨f d, by simp [K4]⟩).1 := fun h => c5 (Fin.ext h)
    have n6 : (col ⟨f c, by simp [K4]⟩).1 ≠ (col ⟨f d, by simp [K4]⟩).1 := fun h => c6 (Fin.ext h)
    omega
  have hno_K23 : ∀ a b : Fin 7, a ≠ b →
      ((Finset.univ : Finset (Fin 7)).filter (fun z => adj a z = true ∧ adj b z = true)).card ≤ 2 := by
    intro a b hab
    by_contra hgt
    have hge3 : 3 ≤ ((Finset.univ : Finset (Fin 7)).filter (fun z => adj a z = true ∧ adj b z = true)).card := by omega
    obtain ⟨T, hTsub, hT3⟩ := Finset.exists_subset_card_eq hge3
    obtain ⟨z1, z2, z3, h12, h13, h23, hTeq⟩ := Finset.card_eq_three.mp hT3
    have hz1T : z1 ∈ T := by rw [hTeq]; simp
    have hz2T : z2 ∈ T := by rw [hTeq]; simp
    have hz3T : z3 ∈ T := by rw [hTeq]; simp
    have hz1 := (Finset.mem_filter.mp (hTsub hz1T)).2
    have hz2 := (Finset.mem_filter.mp (hTsub hz2T)).2
    have hz3 := (Finset.mem_filter.mp (hTsub hz3T)).2
    exact no_K23_sphere3 hrQ_lt (fun h => hab (hg_inj h))
      (fun h => h12 (hg_inj h)) (fun h => h13 (hg_inj h)) (fun h => h23 (hg_inj h))
      (hg_norm a) (hg_norm b) (hg_norm z1) (hg_norm z2) (hg_norm z3)
      (by rw [hg_dist]; exact (hadj_iff a z1).mp hz1.1)
      (by rw [hg_dist]; exact (hadj_iff a z2).mp hz2.1)
      (by rw [hg_dist]; exact (hadj_iff a z3).mp hz3.1)
      (by rw [hg_dist]; exact (hadj_iff b z1).mp hz1.2)
      (by rw [hg_dist]; exact (hadj_iff b z2).mp hz2.2)
      (by rw [hg_dist]; exact (hadj_iff b z3).mp hz3.2)
  have hnonadj_deg_sum : ∀ a b : Fin 7, a ≠ b → adj a b = false → deg7 adj a + deg7 adj b ≤ 7 := by
    intro a b hab hnab
    let Sa : Finset (Fin 7) := Finset.univ.filter (fun z => adj a z = true)
    let Sb : Finset (Fin 7) := Finset.univ.filter (fun z => adj b z = true)
    have hSa_card : Sa.card = deg7 adj a := by
      rw [deg7, List.countP_eq_length_filter]
      have hto : ((List.finRange 7).filter (fun j => adj a j)).toFinset = Sa := by
        ext j; simp [Sa, List.mem_filter, List.mem_finRange]
      rw [← hto, List.toFinset_card_of_nodup ((List.nodup_finRange 7).filter _)]
    have hSb_card : Sb.card = deg7 adj b := by
      rw [deg7, List.countP_eq_length_filter]
      have hto : ((List.finRange 7).filter (fun j => adj b j)).toFinset = Sb := by
        ext j; simp [Sb, List.mem_filter, List.mem_finRange]
      rw [← hto, List.toFinset_card_of_nodup ((List.nodup_finRange 7).filter _)]
    have hunion_sub : Sa ∪ Sb ⊆ (Finset.univ.erase a).erase b := by
      intro z hz
      have hza : z ≠ a := by
        rintro rfl
        rcases Finset.mem_union.mp hz with h1 | h2
        · simp [Sa, hadj_irr] at h1
        · rw [Finset.mem_filter] at h2; rw [hadj_sym b z, hnab] at h2; cases h2.2
      have hzb : z ≠ b := by
        rintro rfl
        rcases Finset.mem_union.mp hz with h1 | h2
        · simp [Sa, hnab] at h1
        · simp [Sb, hadj_irr] at h2
      exact Finset.mem_erase.mpr ⟨hzb, Finset.mem_erase.mpr ⟨hza, Finset.mem_univ z⟩⟩
    have hunion_le5 : (Sa ∪ Sb).card ≤ 5 := by
      have h1 := Finset.card_le_card hunion_sub
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin] at h1
      exact h1
    have hinter_eq : Sa ∩ Sb = Finset.univ.filter (fun z => adj a z = true ∧ adj b z = true) := by
      ext z; simp [Sa, Sb]
    have hinter_le2 : (Sa ∩ Sb).card ≤ 2 := by rw [hinter_eq]; exact hno_K23 a b hab
    have hcard_eq := Finset.card_union_add_card_inter Sa Sb
    omega
  have hdeg_ne6 : ∀ i : Fin 7, deg7 adj i ≠ 6 := by
    intro i h6
    have hQ_er_sub : Q.erase (f i) ⊆ Q.filter (fun y => dist (f i) y = 1) := by
      have hsub : Q.filter (fun y => dist (f i) y = 1) ⊆ Q.erase (f i) := by
        intro y hy; have hy1 := Finset.mem_filter.mp hy
        exact Finset.mem_erase.mpr ⟨fun h => by rw [h] at hy1; simp at hy1, hy1.1⟩
      have hEq := Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_erase_of_mem (hf_mem i), hQ7, ← hdeg_eq i, h6])
      exact hEq.symm.subset
    have hjoin_i : ∀ y ∈ Q.erase (f i), dist (f i) y = 1 := fun y hy => (Finset.mem_filter.mp (hQ_er_sub hy)).2
    have hnot2 : ¬ SubColorable (Q.erase (f i)) 2 := by
      intro hcol2
      have hU : ({f i} : Finset (Space ambientDim)) ∪ Q.erase (f i) = Q := by
        rw [Finset.singleton_union, Finset.insert_erase (hf_mem i)]
      exact hcritQ.2.1 (subColorable_join hU (subColorable_of_card_le (by simp)) hcol2)
    obtain ⟨M, hMsub, hMnot, hMcrit⟩ := exists_minimal_noncolorable (Q.erase (f i)) 2 hnot2
    have hcritM : IsCrit M 3 := ⟨by omega, hMnot, hMcrit⟩
    
    obtain ⟨rN2, ψN, hrN_lt, hψNn, hψNd⟩ :=
      neighborhood_sphere_embed (d := 3) (by omega) hrQ_pos hrQ_lt (Finset.mem_image_of_mem φQ (hf_mem i))
        (fun z hz => by rcases Finset.mem_image.mp hz with ⟨q, hq, rfl⟩; exact hφQn q hq)
    have hM_in_N : ∀ m ∈ M, φQ m ∈ (Q.image φQ).filter (fun z => dist (φQ (f i)) z = 1) := by
      intro m hm
      have hm_er := hMsub hm
      have hmQ := Finset.mem_of_mem_erase hm_er
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem φQ hmQ, by rw [hφQd (f i) (hf_mem i) m hmQ]; exact hjoin_i m hm_er⟩
    have hψM_dist : ∀ m1 ∈ M, ∀ m2 ∈ M, dist (ψN (φQ m1)) (ψN (φQ m2)) = dist m1 m2 := by
      intro m1 hm1 m2 hm2
      rw [hψNd (φQ m1) (hM_in_N m1 hm1) (φQ m2) (hM_in_N m2 hm2),
        hφQd m1 (Finset.mem_of_mem_erase (hMsub hm1)) m2 (Finset.mem_of_mem_erase (hMsub hm2))]
    have hψM_inj : Set.InjOn (fun x => ψN (φQ x)) (M : Set (Space ambientDim)) := by
      intro x hx y hy hxy
      dsimp only at hxy
      exact dist_eq_zero.mp (by rw [← hψM_dist x hx y hy, hxy, dist_self])
    have hrN_pos : 0 < rN2 := by
      by_contra hle0
      have hcol1 := subColorable_of_r2_lt_quarter (r2 := rN2) (X := M.image (fun x => ψN (φQ x))) (by linarith [not_lt.mp hle0])
        (fun z hz => by rcases Finset.mem_image.mp hz with ⟨m, hm, rfl⟩; exact hψNn (φQ m) (hM_in_N m hm))
      exact hcritM.2.1 (subColorable_le (by omega) (subColorable_of_isom_image (fun x => ψN (φQ x)) hψM_dist hcol1))
    have hM_deg2 : ∀ m ∈ M, (M.filter (fun y => dist m y = 1)).card = 2 := by
      intro m hm
      apply le_antisymm
      · have hsub : (M.filter (fun y => dist m y = 1)).image (fun x => ψN (φQ x)) ⊆
            (M.image (fun x => ψN (φQ x))).filter (fun z => dist (ψN (φQ m)) z = 1) := by
          intro z hz; rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
          have hy1 := Finset.mem_filter.mp hy
          exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hy1.1, by rw [hψM_dist m hm y hy1.1]; exact hy1.2⟩
        have h1 := sphere2_deg_le_two hrN_pos (X := M.image (fun x => ψN (φQ x)))
          (fun z hz => by rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩; exact hψNn (φQ y) (hM_in_N y hy))
          (ψN (φQ m)) (Finset.mem_image_of_mem _ hm)
        have h2 : (M.filter (fun y => dist m y = 1)).card = ((M.filter (fun y => dist m y = 1)).image (fun x => ψN (φQ x))).card :=
          (Finset.card_image_of_injOn (hψM_inj.mono (Finset.filter_subset _ _))).symm
        rw [h2]; exact (Finset.card_le_card hsub).trans h1
      · exact crit_deg_ge (by omega) hcritM m hm
    have hMge3 : 3 ≤ M.card := crit_card_ge hcritM
    have hMle6 : M.card ≤ 6 := by
      have := Finset.card_le_card hMsub; rw [Finset.card_erase_of_mem (hf_mem i), hQ7] at this; exact this
    by_cases hM4 : M.card = 4
    · exact crit3_deg2_card_ne_four hM4 hM_deg2 hcritM
    by_cases hM6 : M.card = 6
    · exact crit3_deg2_card_ne_six hM6 hM_deg2 hcritM
    
    have hfi_notM : f i ∉ M := fun h => (Finset.mem_erase.mp (hMsub h)).1 rfl
    have hins_ss : insert (f i) M ⊂ Q := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.insert_subset (hf_mem i) (hMsub.trans (Finset.erase_subset _ _)), fun hEq => ?_⟩
      have hc := congrArg Finset.card hEq
      rw [Finset.card_insert_of_notMem hfi_notM, hQ7] at hc; omega
    obtain ⟨col, hcol⟩ := hcritQ.2.2 (insert (f i) M) hins_ss
    apply hcritM.2.1
    
    let cM : M → Fin 3 := fun m => col ⟨m.1, Finset.mem_insert_of_mem m.2⟩
    have hcM : ∀ m1 m2 : M, dist m1.1 m2.1 = 1 → cM m1 ≠ cM m2 :=
      fun m1 m2 hd => hcol ⟨m1.1, Finset.mem_insert_of_mem m1.2⟩ ⟨m2.1, Finset.mem_insert_of_mem m2.2⟩ hd
    have himg_sub : Finset.univ.image cM ⊆ Finset.univ.erase (col ⟨f i, Finset.mem_insert_self _ _⟩) := by
      intro c hc; rcases Finset.mem_image.mp hc with ⟨m, -, rfl⟩
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      exact (hcol ⟨f i, Finset.mem_insert_self _ _⟩ ⟨m.1, Finset.mem_insert_of_mem m.2⟩ (hjoin_i m.1 (hMsub m.2))).symm
    have hcard_le2 : (Finset.univ.image cM).card ≤ 2 := by
      have h1 := Finset.card_le_card himg_sub
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h1; exact h1
    exact subColorable_le hcard_le2 (subColorable_of_image_card cM hcM)
  have hdeg_le4 : ∀ i : Fin 7, deg7 adj i ≤ 4 := by
    intro i
    have hle6 : deg7 adj i ≤ 6 := by
      rw [hdeg_eq i]
      have hsub : Q.filter (fun y => dist (f i) y = 1) ⊆ Q.erase (f i) := by
        intro y hy; have hy1 := Finset.mem_filter.mp hy
        exact Finset.mem_erase.mpr ⟨fun h => by rw [h] at hy1; simp at hy1, hy1.1⟩
      have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem (hf_mem i), hQ7] at this; exact this
    by_contra hgt
    have h5 : deg7 adj i = 5 := by have := hdeg_ne6 i; omega
    
    have hex_non : ∃ j : Fin 7, j ≠ i ∧ adj i j = false := by
      by_contra hall; push Not at hall
      have hsub : (Finset.univ : Finset (Fin 7)).erase i ⊆ Finset.univ.filter (fun j => adj i j = true) := by
        intro j hj
        have hji := (Finset.mem_erase.mp hj).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
        cases hb : adj i j
        · exact False.elim (hall j hji hb)
        · rfl
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hle
      have hcard_eq : (Finset.univ.filter (fun j => adj i j = true)).card = deg7 adj i := by
        rw [deg7, List.countP_eq_length_filter]
        have hto : ((List.finRange 7).filter (fun j => adj i j)).toFinset =
            Finset.univ.filter (fun j => adj i j = true) := by
          ext j; simp [List.mem_filter, List.mem_finRange]
        rw [← hto, List.toFinset_card_of_nodup ((List.nodup_finRange 7).filter _)]
      omega
    rcases hex_non with ⟨j, hji, hnij⟩
    have hsum := hnonadj_deg_sum i j hji.symm hnij
    have hj3 := hdeg_ge3 j
    omega
  
  let D4 : Finset (Fin 7) := Finset.univ.filter (fun i => deg7 adj i = 4)
  have hD4_cl : ∀ a ∈ D4, ∀ b ∈ D4, a ≠ b → adj a b = true := by
    intro a ha b hb hab
    cases h : adj a b
    · exfalso
      have hda := (Finset.mem_filter.mp ha).2
      have hdb := (Finset.mem_filter.mp hb).2
      have := hnonadj_deg_sum a b hab h; omega
    · rfl
  have hD4_le3 : D4.card ≤ 3 := by
    by_contra hgt
    have hge4 : 4 ≤ D4.card := by omega
    obtain ⟨T, hTsub, hT4⟩ := Finset.exists_subset_card_eq hge4
    rcases Finset.card_eq_succ.mp hT4 with ⟨a, T1, haT1, hTeq1, hT1c⟩
    obtain ⟨b, c, d, hbc, hbd, hcd, hT1eq⟩ := Finset.card_eq_three.mp hT1c
    have haD : a ∈ D4 := hTsub (hTeq1 ▸ Finset.mem_insert_self _ _)
    have hbT1 : b ∈ T1 := by rw [hT1eq]; simp
    have hcT1 : c ∈ T1 := by rw [hT1eq]; simp
    have hdT1 : d ∈ T1 := by rw [hT1eq]; simp
    have hbD : b ∈ D4 := hTsub (by rw [← hTeq1]; exact Finset.mem_insert_of_mem hbT1)
    have hcD : c ∈ D4 := hTsub (by rw [← hTeq1]; exact Finset.mem_insert_of_mem hcT1)
    have hdD : d ∈ D4 := hTsub (by rw [← hTeq1]; exact Finset.mem_insert_of_mem hdT1)
    have hab : a ≠ b := fun h => haT1 (h ▸ hbT1)
    have hac : a ≠ c := fun h => haT1 (h ▸ hcT1)
    have had : a ≠ d := fun h => haT1 (h ▸ hdT1)
    exact hno_K4 a b c d hab hac had hbc hbd hcd
      ⟨hD4_cl a haD b hbD hab, hD4_cl a haD c hcD hac, hD4_cl a haD d hdD had,
       hD4_cl b hbD c hcD hbc, hD4_cl b hbD d hdD hbd, hD4_cl c hcD d hdD hcd⟩
  have hsum_deg : ∑ i : Fin 7, deg7 adj i = 21 + D4.card := by
    have h1 : ∀ i : Fin 7, deg7 adj i = 3 + if i ∈ D4 then 1 else 0 := by
      intro i
      have h3 := hdeg_ge3 i; have h4 := hdeg_le4 i
      by_cases hi : i ∈ D4
      · have := (Finset.mem_filter.mp hi).2; simp [hi]; omega
      · have hne4 : deg7 adj i ≠ 4 := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        simp [hi]; omega
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp
  have hsum_even : Even (∑ i : Fin 7, deg7 adj i) := by
    have h1 : ∑ i : Fin 7, deg7 adj i = ∑ i : Fin 7, ∑ j : Fin 7, if adj i j then 1 else 0 := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [deg7_eq_sum, sum_fin7]
    rw [h1]
    have hsplit : (∑ i : Fin 7, ∑ j : Fin 7, if adj i j then 1 else 0) =
        (∑ i : Fin 7, ∑ j : Fin 7, if i.1 < j.1 ∧ adj i j = true then 1 else 0) +
        (∑ i : Fin 7, ∑ j : Fin 7, if j.1 < i.1 ∧ adj i j = true then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hij : i = j
      · subst hij; simp [hadj_irr]
      · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hnot : ¬ j.1 < i.1 := not_lt.mpr hlt.le
          cases adj i j <;> simp [hlt, hnot]
        · have hnot : ¬ i.1 < j.1 := not_lt.mpr hgt.le
          cases adj i j <;> simp [hgt, hnot]
    have hsym_sum : (∑ i : Fin 7, ∑ j : Fin 7, if j.1 < i.1 ∧ adj i j = true then 1 else 0) =
        (∑ i : Fin 7, ∑ j : Fin 7, if i.1 < j.1 ∧ adj i j = true then 1 else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      rw [hadj_sym j i]
    rw [hsplit, hsym_sum]
    exact ⟨∑ i : Fin 7, ∑ j : Fin 7, if i.1 < j.1 ∧ adj i j = true then 1 else 0, rfl⟩
  have hD4_odd : D4.card = 1 ∨ D4.card = 3 := by
    rcases hsum_even with ⟨k, hk⟩; omega
  
  have hperm_props : ∀ (σ : Equiv.Perm (Fin 7)),
      let adj' : Fin 7 → Fin 7 → Bool := fun i j => adj (σ i) (σ j)
      (∀ i j, adj' i j = adj' j i) ∧ (∀ i, adj' i i = false) ∧
      (∀ i, deg7 adj' i = deg7 adj (σ i)) ∧
      hasK4Bool adj' = false ∧ hasK23Bool adj' = false ∧ is3ColBool adj' = false := by
    intro σ
    let adj' : Fin 7 → Fin 7 → Bool := fun i j => adj (σ i) (σ j)
    have hsym' : ∀ i j, adj' i j = adj' j i := fun i j => hadj_sym (σ i) (σ j)
    have hirr' : ∀ i, adj' i i = false := fun i => hadj_irr (σ i)
    have hdeg' : ∀ i, deg7 adj' i = deg7 adj (σ i) := by
      intro i
      have hL : deg7 adj' i = (Finset.univ.filter (fun j => adj' i j = true)).card := by
        rw [deg7, List.countP_eq_length_filter]
        have hto : ((List.finRange 7).filter (fun j => adj' i j)).toFinset =
            Finset.univ.filter (fun j => adj' i j = true) := by ext j; simp [List.mem_filter, List.mem_finRange]
        rw [← hto, List.toFinset_card_of_nodup ((List.nodup_finRange 7).filter _)]
      have hR : deg7 adj (σ i) = (Finset.univ.filter (fun j => adj (σ i) j = true)).card := by
        rw [deg7, List.countP_eq_length_filter]
        have hto : ((List.finRange 7).filter (fun j => adj (σ i) j)).toFinset =
            Finset.univ.filter (fun j => adj (σ i) j = true) := by ext j; simp [List.mem_filter, List.mem_finRange]
        rw [← hto, List.toFinset_card_of_nodup ((List.nodup_finRange 7).filter _)]
      rw [hL, hR]
      refine Finset.card_bij (fun j _ => σ j) ?_ ?_ ?_
      · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
      · intro j1 _ j2 _ h; exact σ.injective h
      · intro j hj
        exact ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [adj', (Finset.mem_filter.mp hj).2]⟩,
          Equiv.apply_symm_apply σ j⟩
    have hK4' : hasK4Bool adj' = false := by
      cases h : hasK4Bool adj'
      · rfl
      · exfalso
        simp only [hasK4Bool, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨a, -, b, -, ⟨hab, eab⟩, c, -, ⟨⟨hbc, eac⟩, ebc⟩, d, -, ⟨⟨⟨hcd, ead⟩, ebd⟩, ecd⟩⟩
        exact hno_K4 (σ a) (σ b) (σ c) (σ d)
          (fun h => by have := σ.injective h; omega) (fun h => by have := σ.injective h; omega)
          (fun h => by have := σ.injective h; omega) (fun h => by have := σ.injective h; omega)
          (fun h => by have := σ.injective h; omega) (fun h => by have := σ.injective h; omega)
          ⟨eab, eac, ead, ebc, ebd, ecd⟩
    have hK23' : hasK23Bool adj' = false := by
      cases h : hasK23Bool adj'
      · rfl
      · exfalso
        simp only [hasK23Bool, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨a, -, b, -, hab, hcnt⟩
        have hcard : 3 ≤ (Finset.univ.filter (fun z => adj (σ a) z = true ∧ adj (σ b) z = true)).card := by
          have hL : (List.finRange 7).countP (fun z => adj' a z && adj' b z) =
              (Finset.univ.filter (fun z => adj' a z = true ∧ adj' b z = true)).card := by
            rw [List.countP_eq_length_filter]
            have hto : ((List.finRange 7).filter (fun z => adj' a z && adj' b z)).toFinset =
                Finset.univ.filter (fun z => adj' a z = true ∧ adj' b z = true) := by
              ext z; simp [List.mem_filter, List.mem_finRange]
            rw [← hto, List.toFinset_card_of_nodup ((List.nodup_finRange 7).filter _)]
          rw [hL] at hcnt
          have heq : (Finset.univ.filter (fun z => adj' a z = true ∧ adj' b z = true)).card =
              (Finset.univ.filter (fun z => adj (σ a) z = true ∧ adj (σ b) z = true)).card := by
            refine Finset.card_bij (fun z _ => σ z) ?_ ?_ ?_
            · intro z hz; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
            · intro z1 _ z2 _ he; exact σ.injective he
            · intro z hz; exact ⟨σ.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [adj', (Finset.mem_filter.mp hz).2]⟩, Equiv.apply_symm_apply σ z⟩
          omega
        have hle2 := hno_K23 (σ a) (σ b) (fun h => by have := σ.injective h; omega)
        omega
    have h3col' : is3ColBool adj' = false := by
      cases h : is3ColBool adj'
      · rfl
      · exfalso
        obtain ⟨c, hc⟩ := is3ColBool_sound adj' hsym' hirr' h
        apply hcritQ.2.1
        refine ⟨fun q => c (σ.symm (eQ.symm q)), ?_⟩
        intro q1 q2 hd
        have hadj12 : adj' (σ.symm (eQ.symm q1)) (σ.symm (eQ.symm q2)) = true := by
          dsimp only [adj']; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hadj_iff]
          dsimp only [f]; simp only [Equiv.apply_symm_apply]; exact hd
        exact hc _ _ hadj12
    exact ⟨hsym', hirr', hdeg', hK4', hK23', h3col'⟩
  
  rcases hD4_odd with hD4_1 | hD4_3
  · 
    obtain ⟨u0, hu0_eq⟩ := Finset.card_eq_one.mp hD4_1
    have hu0_mem : u0 ∈ D4 := by rw [hu0_eq]; exact Finset.mem_singleton_self u0
    have hu0_deg4 : deg7 adj u0 = 4 := (Finset.mem_filter.mp hu0_mem).2
    let N0 : Finset (Fin 7) := Finset.univ.filter (fun j => adj u0 j = true)
    have hN0_card : N0.card = 4 := by
      rw [← hu0_deg4, deg7, List.countP_eq_length_filter]
      have hto : ((List.finRange 7).filter (fun j => adj u0 j)).toFinset = N0 := by
        ext j; simp [N0, List.mem_filter, List.mem_finRange]
      rw [← hto, List.toFinset_card_of_nodup ((List.nodup_finRange 7).filter _)]
    have hu0_notN0 : u0 ∉ N0 := by simp [N0, hadj_irr]
    
    have hcard_rest : (Finset.univ.erase u0).card = (Finset.univ.erase (0 : Fin 7)).card := by simp
    let τ0 : Equiv.Perm (Fin 7) := Equiv.swap 0 u0
    have hτ0_0 : τ0 0 = u0 := Equiv.swap_apply_left 0 u0
    let N0' : Finset (Fin 7) := N0.image τ0.symm
    have h0_notN0' : (0 : Fin 7) ∉ N0' := by
      intro hmem; rcases Finset.mem_image.mp hmem with ⟨x, hx, hx0⟩
      have : x = u0 := by rw [← hτ0_0, ← hx0, Equiv.apply_symm_apply]
      exact hu0_notN0 (this ▸ hx)
    let T14 : Finset (Fin 7) := {1, 2, 3, 4}
    have hN0'_card : N0'.card = T14.card := by
      rw [Finset.card_image_of_injective _ τ0.symm.injective, hN0_card]; decide
    
    have hcard_S : (Finset.univ.filter (fun x : Fin 7 => x ∈ T14)).card =
        (Finset.univ.filter (fun x : Fin 7 => x ∈ N0')).card := by
      simp [hN0'_card]
    have h1_c : Fintype.card {x : Fin 7 // x ∈ T14} = Fintype.card {y : Fin 7 // y ∈ N0'} := by
      simp [hN0'_card]
    have h2_c : Fintype.card {x : Fin 7 // x ≠ 0 ∧ x ∉ T14} = Fintype.card {y : Fin 7 // y ≠ 0 ∧ y ∉ N0'} := by
      have hL : (Finset.univ.filter (fun x : Fin 7 => x ≠ 0 ∧ x ∉ T14)).card = 2 := by
        have : Finset.univ.filter (fun x : Fin 7 => x ≠ 0 ∧ x ∉ T14) = ({5, 6} : Finset (Fin 7)) := by decide
        rw [this]; decide
      have hR : (Finset.univ.filter (fun y : Fin 7 => y ≠ 0 ∧ y ∉ N0')).card = 2 := by
        have hsub : insert (0 : Fin 7) N0' ⊆ Finset.univ := Finset.subset_univ _
        have hcomp : Finset.univ.filter (fun y : Fin 7 => y ≠ 0 ∧ y ∉ N0') = Finset.univ \ insert 0 N0' := by
          ext y; simp [and_comm]
        rw [hcomp]
        have h1 := Finset.card_sdiff_add_card_eq_card hsub
        rw [Finset.card_insert_of_notMem h0_notN0', Finset.card_univ, Fintype.card_fin] at h1
        have hN0'4 : N0'.card = 4 := by rw [Finset.card_image_of_injective _ τ0.symm.injective, hN0_card]
        omega
      rw [Fintype.card_subtype, Fintype.card_subtype, hL, hR]
    let e1 : {x : Fin 7 // x ∈ T14} ≃ {y : Fin 7 // y ∈ N0'} := Fintype.equivOfCardEq h1_c
    let e2 : {x : Fin 7 // x ≠ 0 ∧ x ∉ T14} ≃ {y : Fin 7 // y ≠ 0 ∧ y ∉ N0'} := Fintype.equivOfCardEq h2_c
    let p1 : Fin 7 → Fin 7 := fun x =>
      if hx0 : x = 0 then 0
      else if hxT : x ∈ T14 then (e1 ⟨x, hxT⟩).1
      else (e2 ⟨x, ⟨hx0, hxT⟩⟩).1
    let q1 : Fin 7 → Fin 7 := fun y =>
      if hy0 : y = 0 then 0
      else if hyN : y ∈ N0' then (e1.symm ⟨y, hyN⟩).1
      else (e2.symm ⟨y, ⟨hy0, hyN⟩⟩).1
    have h0_notT14 : (0 : Fin 7) ∉ T14 := by decide
    have hpq : Function.LeftInverse q1 p1 := by
      intro x
      by_cases hx0 : x = 0
      · simp [p1, q1, hx0]
      · by_cases hxT : x ∈ T14
        · have hmem := (e1 ⟨x, hxT⟩).2
          have hne0 : (e1 ⟨x, hxT⟩).1 ≠ 0 := fun h => h0_notN0' (h ▸ hmem)
          simp only [p1, dif_neg hx0, dif_pos hxT, q1, dif_neg hne0, dif_pos hmem, Subtype.coe_eta, Equiv.symm_apply_apply]
        · have hspec := (e2 ⟨x, ⟨hx0, hxT⟩⟩).2
          simp only [p1, dif_neg hx0, dif_neg hxT, q1, dif_neg hspec.1, dif_neg hspec.2, Subtype.coe_eta, Equiv.symm_apply_apply]
    have hqp : Function.RightInverse q1 p1 := by
      intro y
      by_cases hy0 : y = 0
      · simp [p1, q1, hy0]
      · by_cases hyN : y ∈ N0'
        · have hmem := (e1.symm ⟨y, hyN⟩).2
          have hne0 : (e1.symm ⟨y, hyN⟩).1 ≠ 0 := fun h => h0_notT14 (h ▸ hmem)
          simp only [q1, dif_neg hy0, dif_pos hyN, p1, dif_neg hne0, dif_pos hmem, Subtype.coe_eta, Equiv.apply_symm_apply]
        · have hspec := (e2.symm ⟨y, ⟨hy0, hyN⟩⟩).2
          simp only [q1, dif_neg hy0, dif_neg hyN, p1, dif_neg hspec.1, dif_neg hspec.2, Subtype.coe_eta, Equiv.apply_symm_apply]
    let τ1 : Equiv.Perm (Fin 7) := ⟨p1, q1, hpq, hqp⟩
    let σ : Equiv.Perm (Fin 7) := τ1.trans τ0
    have hσ0 : σ 0 = u0 := by simp [σ, τ1, p1, hτ0_0]
    let adj' : Fin 7 → Fin 7 → Bool := fun i j => adj (σ i) (σ j)
    obtain ⟨hsym', hirr', hdeg', hK4', hK23', h3col'⟩ := hperm_props σ
    change ∀ i j, adj' i j = adj' j i at hsym'
    change ∀ i, adj' i i = false at hirr'
    change ∀ i, deg7 adj' i = deg7 adj (σ i) at hdeg'
    change hasK4Bool adj' = false at hK4'
    change hasK23Bool adj' = false at hK23'
    change is3ColBool adj' = false at h3col'
    have hadj'0 : ∀ j : Fin 7, adj' 0 j = (j == 1 || j == 2 || j == 3 || j == 4) := by
      intro j
      have hmem_iff : adj' 0 j = true ↔ j ∈ T14 := by
        dsimp only [adj']; rw [hσ0]
        constructor
        · intro h1
          have hN : σ j ∈ N0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
          have hN' : τ1 j ∈ N0' := by
            have : τ0.symm (σ j) = τ1 j := by simp [σ]
            rw [← this]; exact Finset.mem_image_of_mem _ hN
          by_contra hjnot
          by_cases hj0 : j = 0
          · subst hj0; exact h0_notN0' (by simpa [τ1, p1] using hN')
          · have := (e2 ⟨j, ⟨hj0, hjnot⟩⟩).2.2
            exact this (by simpa [τ1, p1, hj0, hjnot] using hN')
        · intro hjT
          have hj0 : j ≠ 0 := fun h => h0_notT14 (h ▸ hjT)
          have hN' : τ1 j ∈ N0' := by simpa [τ1, p1, hj0, hjT] using (e1 ⟨j, hjT⟩).2
          rcases Finset.mem_image.mp hN' with ⟨x, hx, hxeq⟩
          have hσj : σ j = x := by
            dsimp only [σ]; rw [Equiv.trans_apply, ← hxeq, Equiv.apply_symm_apply]
          rw [hσj]; exact (Finset.mem_filter.mp hx).2
      exact Bool.eq_iff_iff.mpr (hmem_iff.trans (by fin_cases j <;> decide))
    have hdeg'3 : ∀ i : Fin 7, i ≠ 0 → deg7 adj' i = 3 := by
      intro i hi0
      rw [hdeg' i]
      have hne_u0 : σ i ≠ u0 := fun h => hi0 (σ.injective (h.trans hσ0.symm))
      have hnotD4 : σ i ∉ D4 := by rw [hu0_eq, Finset.mem_singleton]; exact hne_u0
      have h3 := hdeg_ge3 (σ i); have h4 := hdeg_le4 (σ i)
      have hne4 : deg7 adj (σ i) ≠ 4 := fun h => hnotD4 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega
    
    have hadj'56 : adj' 5 6 = true := by
      cases h56 : adj' 5 6
      · exfalso
        have h50 : adj' 5 0 = false := by rw [hsym']; exact hadj'0 5
        have h55 : adj' 5 5 = false := hirr' 5
        have hd5 : deg7 adj' 5 = 3 := hdeg'3 5 (by decide)
        rw [deg7_eq_sum, h50, h55, h56] at hd5
        have h00 : adj' 0 0 = false := by rw [hadj'0]; decide
        have h01 : adj' 0 1 = true := by rw [hadj'0]; decide
        have h02 : adj' 0 2 = true := by rw [hadj'0]; decide
        have h03 : adj' 0 3 = true := by rw [hadj'0]; decide
        have h04 : adj' 0 4 = true := by rw [hadj'0]; decide
        have h05 : adj' 0 5 = false := by rw [hadj'0]; decide
        have h06 : adj' 0 6 = false := by rw [hadj'0]; decide
        have hpred : (fun z : Fin 7 => adj' 0 z && adj' 5 z) = adj' 5 := by
          funext z
          fin_cases z <;>
            simp [h00, h01, h02, h03, h04, h05, h06, h50, h55, h56]
        have hcnt : (List.finRange 7).countP (fun z => adj' 0 z && adj' 5 z) = 3 := by
          rw [hpred]
          exact hdeg'3 5 (by decide +kernel)
        have hK23_t : hasK23Bool adj' = true := by
          simp only [hasK23Bool, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨0, List.mem_finRange 0, 5, List.mem_finRange 5, by decide, by omega⟩
        rw [hK23'] at hK23_t; cases hK23_t
      · rfl
    
    let m5 : ℕ := (if adj' 5 1 then 1 else 0) + (if adj' 5 2 then 2 else 0) +
                  (if adj' 5 3 then 4 else 0) + (if adj' 5 4 then 8 else 0)
    let m6 : ℕ := (if adj' 6 1 then 1 else 0) + (if adj' 6 2 then 2 else 0) +
                  (if adj' 6 3 then 4 else 0) + (if adj' 6 4 then 8 else 0)
    let m14 : ℕ := (if adj' 1 2 then 1 else 0) + (if adj' 1 3 then 2 else 0) +
                   (if adj' 1 4 then 4 else 0) + (if adj' 2 3 then 8 else 0) +
                   (if adj' 2 4 then 16 else 0) + (if adj' 3 4 then 32 else 0)
    have h00' : adj' 0 0 = false := by rw [hadj'0]; decide
    have h01' : adj' 0 1 = true := by rw [hadj'0]; decide
    have h02' : adj' 0 2 = true := by rw [hadj'0]; decide
    have h03' : adj' 0 3 = true := by rw [hadj'0]; decide
    have h04' : adj' 0 4 = true := by rw [hadj'0]; decide
    have h05' : adj' 0 5 = false := by rw [hadj'0]; decide
    have h06' : adj' 0 6 = false := by rw [hadj'0]; decide
    have hm5 : m5 ∈ pairs4 := by
      apply mem_pairs4_of_sum2
      have hd5 := hdeg'3 5 (by decide)
      rw [deg7_eq_sum, hsym' 5 0, h05', hirr' 5, hadj'56] at hd5
      simp only [Bool.false_eq_true, ↓reduceIte] at hd5; omega
    have hm6 : m6 ∈ pairs4 := by
      apply mem_pairs4_of_sum2
      have hd6 := hdeg'3 6 (by decide)
      rw [deg7_eq_sum, hsym' 6 0, h06', hsym' 6 5, hadj'56, hirr' 6] at hd6
      simp only [Bool.false_eq_true, ↓reduceIte] at hd6; omega
    have hm14 : m14 ∈ pairs6_2 := by
      apply mem_pairs6_2_of_sum2
      have h1 := hdeg'3 1 (by decide); rw [deg7_eq_sum, hsym' 1 0, h01', hirr' 1, hsym' 1 5, hsym' 1 6] at h1
      have h2 := hdeg'3 2 (by decide); rw [deg7_eq_sum, hsym' 2 0, h02', hirr' 2, hsym' 2 1, hsym' 2 5, hsym' 2 6] at h2
      have h3 := hdeg'3 3 (by decide); rw [deg7_eq_sum, hsym' 3 0, h03', hirr' 3, hsym' 3 1, hsym' 3 2, hsym' 3 5, hsym' 3 6] at h3
      have h4 := hdeg'3 4 (by decide); rw [deg7_eq_sum, hsym' 4 0, h04', hirr' 4, hsym' 4 1, hsym' 4 2, hsym' 4 3, hsym' 4 5, hsym' 4 6] at h4
      have hd5 := hdeg'3 5 (by decide); rw [deg7_eq_sum, hsym' 5 0, h05', hirr' 5, hadj'56] at hd5
      have hd6 := hdeg'3 6 (by decide); rw [deg7_eq_sum, hsym' 6 0, h06', hsym' 6 5, hadj'56, hirr' 6] at hd6
      simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 h3 h4 hd5 hd6
      omega
    have hadj'_eq : adj' = mkCase1 m5 m6 m14 :=
      eq_mkCase1 adj' hsym' hirr' h01' h02' h03' h04' h05' h06' hadj'56
    have hmoser : isMoserCase1 adj' = true := by
      have hchk := List.all_eq_true.mp checkCase1_all m5 hm5
      have hchk2 := List.all_eq_true.mp (List.all_eq_true.mp hchk m6 hm6) m14 hm14
      rw [← hadj'_eq] at hchk2
      simp only [hdeg'3 1 (by decide), hdeg'3 2 (by decide), hdeg'3 3 (by decide), hdeg'3 4 (by decide),
        hK4', hK23', h3col', beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte] at hchk2
      exact hchk2
    simp only [isMoserCase1, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hmoser
    rcases hmoser with ⟨a, haL, b, hbL, ⟨⟨⟨hab, eab⟩, e6a⟩, e6b⟩, c, hcL, ⟨hca, hcb⟩, d, hdL, ⟨⟨⟨⟨⟨hda, hdb⟩, hdc⟩, ecd⟩, e5c⟩, e5d⟩⟩
    have h0_of_mem : ∀ x : Fin 7, x ∈ ([1, 2, 3, 4] : List (Fin 7)) → adj' 0 x = true := by
      intro x hx; rw [hadj'0 x]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> decide
    have h0a : adj' 0 a = true := h0_of_mem a haL
    have h0b : adj' 0 b = true := h0_of_mem b hbL
    have h0c : adj' 0 c = true := h0_of_mem c hcL
    have h0d : adj' 0 d = true := h0_of_mem d hdL
    have h06_nadj : dist (g (σ 0)) (g (σ 6)) < 1 := by
      have hle := hdiam (f (σ 0)) (hQX (hf_mem _)) (f (σ 6)) (hQX (hf_mem _))
      rw [← hg_dist] at hle
      refine lt_of_le_of_ne hle (fun hd1 => ?_)
      have h1 : adj' 0 6 = true := (hadj_iff _ _).mpr (by rw [← hg_dist]; exact hd1)
      rw [h06'] at h1; cases h1
    exact no_moser_sphere3 (v0 := g (σ 0)) (v1 := g (σ a)) (v2 := g (σ b)) (v3 := g (σ c))
      (v4 := g (σ d)) (v5 := g (σ 5)) (v6 := g (σ 6)) hrQ_lt
      (fun h => by have := σ.injective (hg_inj h); exact absurd this (by decide))
      (fun h => by have := σ.injective (hg_inj h); exact absurd this (by decide))
      (fun h => hca (σ.injective (hg_inj h)).symm)
      (fun h => hda (σ.injective (hg_inj h)).symm)
      (fun h => hcb (σ.injective (hg_inj h)).symm)
      (fun h => hdb (σ.injective (hg_inj h)).symm)
      (hg_norm _) (hg_norm _) (hg_norm _) (hg_norm _) (hg_norm _) (hg_norm _) (hg_norm _)
      (by rw [hg_dist]; exact (hadj_iff _ _).mp h0a)
      (by rw [hg_dist]; exact (hadj_iff _ _).mp h0b)
      (by rw [hg_dist]; exact (hadj_iff _ _).mp h0c)
      (by rw [hg_dist]; exact (hadj_iff _ _).mp h0d)
      (by rw [hg_dist]; exact (hadj_iff _ _).mp eab)
      (by rw [hg_dist, dist_comm]; exact (hadj_iff _ _).mp e6a)
      (by rw [hg_dist, dist_comm]; exact (hadj_iff _ _).mp e6b)
      (by rw [hg_dist]; exact (hadj_iff _ _).mp ecd)
      (by rw [hg_dist, dist_comm]; exact (hadj_iff _ _).mp e5c)
      (by rw [hg_dist, dist_comm]; exact (hadj_iff _ _).mp e5d)
      (by rw [hg_dist]; exact (hadj_iff _ _).mp hadj'56)
      h06_nadj
      (by rw [hg_dist]; exact hdiam _ (hQX (hf_mem _)) _ (hQX (hf_mem _)))
      (by rw [hg_dist]; exact hdiam _ (hQX (hf_mem _)) _ (hQX (hf_mem _)))
      (by rw [hg_dist]; exact hdiam _ (hQX (hf_mem _)) _ (hQX (hf_mem _)))
      (by rw [hg_dist]; exact hdiam _ (hQX (hf_mem _)) _ (hQX (hf_mem _)))
      (by rw [hg_dist]; exact hdiam _ (hQX (hf_mem _)) _ (hQX (hf_mem _)))
      (by rw [hg_dist]; exact hdiam _ (hQX (hf_mem _)) _ (hQX (hf_mem _)))
  · 
    let T35 : Finset (Fin 7) := {3, 4, 5}
    obtain ⟨σ, hσ_img⟩ := exists_perm_image_eq T35 D4 (by rw [hD4_3]; decide)
    let adj' : Fin 7 → Fin 7 → Bool := fun i j => adj (σ i) (σ j)
    obtain ⟨hsym', hirr', hdeg', hK4', hK23', h3col'⟩ := hperm_props σ
    change ∀ i j, adj' i j = adj' j i at hsym'
    change ∀ i, adj' i i = false at hirr'
    change ∀ i, deg7 adj' i = deg7 adj (σ i) at hdeg'
    change hasK4Bool adj' = false at hK4'
    change hasK23Bool adj' = false at hK23'
    change is3ColBool adj' = false at h3col'
    have hmemD4 : ∀ i : Fin 7, σ i ∈ D4 ↔ i ∈ T35 := by
      intro i; rw [← hσ_img, Finset.mem_image]
      exact ⟨fun ⟨j, hj, hjeq⟩ => σ.injective hjeq ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
    have hd4_3 : deg7 adj' 3 = 4 := by rw [hdeg' 3]; exact (Finset.mem_filter.mp ((hmemD4 3).mpr (by decide))).2
    have hd4_4 : deg7 adj' 4 = 4 := by rw [hdeg' 4]; exact (Finset.mem_filter.mp ((hmemD4 4).mpr (by decide))).2
    have hd4_5 : deg7 adj' 5 = 4 := by rw [hdeg' 5]; exact (Finset.mem_filter.mp ((hmemD4 5).mpr (by decide))).2
    have hdeg3_other : ∀ i : Fin 7, i ∉ T35 → deg7 adj' i = 3 := by
      intro i hi; rw [hdeg' i]
      have hnotD4 : σ i ∉ D4 := fun h => hi ((hmemD4 i).mp h)
      have h3 := hdeg_ge3 (σ i); have h4 := hdeg_le4 (σ i)
      have hne4 : deg7 adj (σ i) ≠ 4 := fun h => hnotD4 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega
    have hd3_0 : deg7 adj' 0 = 3 := hdeg3_other 0 (by decide)
    have hd3_1 : deg7 adj' 1 = 3 := hdeg3_other 1 (by decide)
    have hd3_2 : deg7 adj' 2 = 3 := hdeg3_other 2 (by decide)
    have hd3_6 : deg7 adj' 6 = 3 := hdeg3_other 6 (by decide)
    have he34 : adj' 3 4 = true := hD4_cl (σ 3) ((hmemD4 3).mpr (by decide)) (σ 4) ((hmemD4 4).mpr (by decide)) (fun h => by have := σ.injective h; exact absurd this (by decide))
    have he35 : adj' 3 5 = true := hD4_cl (σ 3) ((hmemD4 3).mpr (by decide)) (σ 5) ((hmemD4 5).mpr (by decide)) (fun h => by have := σ.injective h; exact absurd this (by decide))
    have he45 : adj' 4 5 = true := hD4_cl (σ 4) ((hmemD4 4).mpr (by decide)) (σ 5) ((hmemD4 5).mpr (by decide)) (fun h => by have := σ.injective h; exact absurd this (by decide))
    let m3 : ℕ := (if adj' 3 0 then 1 else 0) + (if adj' 3 1 then 2 else 0) + (if adj' 3 2 then 4 else 0) + (if adj' 3 6 then 8 else 0)
    let m4 : ℕ := (if adj' 4 0 then 1 else 0) + (if adj' 4 1 then 2 else 0) + (if adj' 4 2 then 4 else 0) + (if adj' 4 6 then 8 else 0)
    let m5 : ℕ := (if adj' 5 0 then 1 else 0) + (if adj' 5 1 then 2 else 0) + (if adj' 5 2 then 4 else 0) + (if adj' 5 6 then 8 else 0)
    let mIn : ℕ := (if adj' 0 1 then 1 else 0) + (if adj' 0 2 then 2 else 0) + (if adj' 0 6 then 4 else 0) +
                   (if adj' 1 2 then 8 else 0) + (if adj' 1 6 then 16 else 0) + (if adj' 2 6 then 32 else 0)
    have hm3 : m3 ∈ pairs4 := by
      apply mem_pairs4_of_sum2
      have h := hd4_3; rw [deg7_eq_sum, hirr' 3, he34, he35] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h; omega
    have hm4 : m4 ∈ pairs4 := by
      apply mem_pairs4_of_sum2
      have h := hd4_4; rw [deg7_eq_sum, hsym' 4 3, he34, hirr' 4, he45] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h; omega
    have hm5 : m5 ∈ pairs4 := by
      apply mem_pairs4_of_sum2
      have h := hd4_5; rw [deg7_eq_sum, hsym' 5 3, he35, hsym' 5 4, he45, hirr' 5] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h; omega
    have hmIn : mIn ∈ triples6_3 := by
      apply mem_triples6_3_of_sum3
      have h0 := hd3_0; rw [deg7_eq_sum, hirr' 0, hsym' 0 3, hsym' 0 4, hsym' 0 5] at h0
      have h1 := hd3_1; rw [deg7_eq_sum, hirr' 1, hsym' 1 0, hsym' 1 3, hsym' 1 4, hsym' 1 5] at h1
      have h2 := hd3_2; rw [deg7_eq_sum, hirr' 2, hsym' 2 0, hsym' 2 1, hsym' 2 3, hsym' 2 4, hsym' 2 5] at h2
      have h6 := hd3_6; rw [deg7_eq_sum, hirr' 6, hsym' 6 0, hsym' 6 1, hsym' 6 2, hsym' 6 3, hsym' 6 4, hsym' 6 5] at h6
      have h3 := hd4_3; rw [deg7_eq_sum, hirr' 3, he34, he35] at h3
      have h4 := hd4_4; rw [deg7_eq_sum, hsym' 4 3, he34, hirr' 4, he45] at h4
      have h5 := hd4_5; rw [deg7_eq_sum, hsym' 5 3, he35, hsym' 5 4, he45, hirr' 5] at h5
      simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1 h2 h6 h3 h4 h5
      omega
    have hadj'_eq : adj' = mkCase2 m3 m4 m5 mIn :=
      eq_mkCase2 adj' hsym' hirr' he34 he35 he45
    have hdisj_res : hasGraph1Bool adj' = true ∨ hasMK3Bool adj' = true := by
      have hchk := checkCase2_all m3 hm3
      have hchk2 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hchk m4 hm4) m5 hm5) mIn hmIn
      rw [← hadj'_eq] at hchk2
      simp only [hd3_0, hd3_1, hd3_2, hd3_6, hK4', hK23', h3col', beq_self_eq_true, Bool.and_self,
        Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hchk2
      exact hchk2
    rcases hdisj_res with hG1 | hMK3
    · simp only [hasGraph1Bool, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hG1
      rcases hG1 with ⟨v3, -, v4, -, ⟨h34, e34⟩, v2, -, ⟨⟨⟨h23, h24⟩, e23⟩, e24⟩,
        v0, -, ⟨⟨⟨⟨h02, h03⟩, h04⟩, e03⟩, e04⟩,
        v1, -, ⟨⟨⟨⟨h13, h12⟩, h14⟩, e12⟩, e14⟩,
        v6, -, ⟨⟨⟨⟨h64, h60⟩, h63⟩, e06⟩, e36⟩⟩
      have h02_lt : dist (g (σ v0)) (g (σ v2)) < 1 := by
        have hle := hdiam (f (σ v0)) (hQX (hf_mem _)) (f (σ v2)) (hQX (hf_mem _))
        rw [← hg_dist] at hle
        refine lt_of_le_of_ne hle (fun hd1 => ?_)
        have e02 : adj (σ v0) (σ v2) = true := (hadj_iff _ _).mpr (by rw [← hg_dist]; exact hd1)
        exact hno_K4 (σ v0) (σ v2) (σ v3) (σ v4)
          (fun h => h02 (σ.injective h)) (fun h => h03 (σ.injective h)) (fun h => h04 (σ.injective h))
          (fun h => h23 (σ.injective h)) (fun h => h24 (σ.injective h)) (fun h => h34 (σ.injective h))
          ⟨e02, e03, e04, e23, e24, e34⟩
      exact no_graph1_sphere3 hrQ_lt
        (fun h => h02 (σ.injective (hg_inj h)))
        (fun h => h13 (σ.injective (hg_inj h)))
        (fun h => h64 (σ.injective (hg_inj h)).symm)
        (hg_norm _) (hg_norm _) (hg_norm _) (hg_norm _) (hg_norm _) (hg_norm _)
        (by rw [hg_dist]; exact (hadj_iff _ _).mp e34)
        (by rw [hg_dist]; exact (hadj_iff _ _).mp e23)
        (by rw [hg_dist]; exact (hadj_iff _ _).mp e24)
        (by rw [hg_dist]; exact (hadj_iff _ _).mp e03)
        (by rw [hg_dist]; exact (hadj_iff _ _).mp e04)
        (by rw [hg_dist]; exact (hadj_iff _ _).mp e12)
        (by rw [hg_dist]; exact (hadj_iff _ _).mp e14)
        (by rw [hg_dist]; exact (hadj_iff _ _).mp e06)
        (by rw [hg_dist]; exact (hadj_iff _ _).mp e36)
        h02_lt
        (by rw [hg_dist]; exact hdiam _ (hQX (hf_mem _)) _ (hQX (hf_mem _)))
    · 
      have hlt_of_false : ∀ i j : Fin 7, adj' i j = false → dist (f (σ i)) (f (σ j)) < 1 := by
        intro i j hf
        refine lt_of_le_of_ne (hdiam _ (hQX (hf_mem _)) _ (hQX (hf_mem _))) (fun hd1 => ?_)
        have ht : adj' i j = true := (hadj_iff _ _).mpr hd1
        rw [hf] at ht; cases ht
      simp only [hasMK3Bool, List.any_eq_true] at hMK3
      rcases hMK3 with ⟨p, hpL, hp_ok⟩
      have hkill_mk3 : ∀ (x0 x1 x2 : Fin 7),
          (adj' p x0 && adj' p x1 && adj' p x2 &&
          !adj' p 3 && !adj' p 4 && !adj' p 5 &&
          !adj' x0 x1 && !adj' x0 x2 && !adj' x1 x2 &&
          ([3, 4, 5] : List (Fin 7)).any (fun t3 =>
          ([3, 4, 5] : List (Fin 7)).any (fun t4 => t4 != t3 &&
          ([3, 4, 5] : List (Fin 7)).any (fun t5 => t5 != t3 && t5 != t4 &&
            adj' x0 t3 && adj' x0 t4 && !adj' x0 t5 &&
            adj' x1 t3 && adj' x1 t5 && !adj' x1 t4 &&
            adj' x2 t4 && adj' x2 t5 && !adj' x2 t3)))) = true → False := by
        intro x0 x1 x2 hcond
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, bne_iff_ne, ne_eq] at hcond
        rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨ep0, ep1⟩, ep2⟩, np3⟩, np4⟩, np5⟩, _⟩, _⟩, _⟩,
          t3, ht3L, t4, ht4L, ht43, t5, ht5L, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ht53, ht54⟩, e0t3⟩, e0t4⟩, n0t5⟩, e1t3⟩, e1t5⟩, n1t4⟩, e2t4⟩, e2t5⟩, n2t3⟩⟩
        have ht_adj : ∀ a b : Fin 7, a ∈ ([3, 4, 5] : List (Fin 7)) → b ∈ ([3, 4, 5] : List (Fin 7)) → a ≠ b → adj' a b = true := by
          intro a b ha hb hab
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact absurd rfl hab
          · exact he34
          · exact he35
          · rw [hsym']; exact he34
          · exact absurd rfl hab
          · exact he45
          · rw [hsym']; exact he35
          · rw [hsym']; exact he45
          · exact absurd rfl hab
        have hp_nadj : ∀ t : Fin 7, t ∈ ([3, 4, 5] : List (Fin 7)) → adj' t p = false := by
          intro t ht; rw [hsym']
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl <;> assumption
        let v : Fin 7 → Space ambientDim := ![f (σ x0), f (σ x1), f (σ x2), f (σ t3), f (σ t4), f (σ t5), f (σ p)]
        exact hnoMK3 ⟨v,
          fun i => by fin_cases i <;> exact hf_mem _,
          (hadj_iff _ _).mp e0t3, (hadj_iff _ _).mp e0t4, (hadj_iff _ _).mp (by rw [hadj_sym]; exact ep0),
          (hadj_iff _ _).mp e1t3, (hadj_iff _ _).mp e1t5, (hadj_iff _ _).mp (by rw [hadj_sym]; exact ep1),
          (hadj_iff _ _).mp e2t4, (hadj_iff _ _).mp e2t5, (hadj_iff _ _).mp (by rw [hadj_sym]; exact ep2),
          (hadj_iff _ _).mp (ht_adj t3 t4 ht3L ht4L (fun h => ht43 h.symm)),
          (hadj_iff _ _).mp (ht_adj t3 t5 ht3L ht5L (fun h => ht53 h.symm)),
          (hadj_iff _ _).mp (ht_adj t4 t5 ht4L ht5L (fun h => ht54 h.symm)),
          hlt_of_false x0 t5 n0t5, hlt_of_false x1 t4 n1t4, hlt_of_false x2 t3 n2t3,
          hlt_of_false t3 p (hp_nadj t3 ht3L), hlt_of_false t4 p (hp_nadj t4 ht4L), hlt_of_false t5 p (hp_nadj t5 ht5L)⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpL
      rcases hpL with rfl | rfl | rfl | rfl <;> exact hkill_mk3 _ _ _ hp_ok

private lemma isConePolar_join {d : ℕ} {r2 : ℝ} {A B : Finset (Space d)}
    (hr2 : r2 < (1 : ℝ) / 2)
    (hnormA : ∀ a ∈ A, ‖a‖ ^ 2 = r2) (hnormB : ∀ b ∈ B, ‖b‖ ^ 2 = r2)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, dist a b = 1)
    (hpolA : IsConePolar r2 A) (hpolB : IsConePolar r2 B) :
    IsConePolar r2 (A ∪ B) := by
  let UA : Submodule ℝ (Space (d + 1)) := Submodule.span ℝ ((liftVec r2) '' (A : Set (Space d)))
  let UB : Submodule ℝ (Space (d + 1)) := Submodule.span ℝ ((liftVec r2) '' (B : Set (Space d)))
  have hUA_UB_orth : ∀ u ∈ UA, ∀ v ∈ UB, ⟪u, v⟫ = 0 := by
    intro u hu v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨a, ha, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨b, hb, rfl⟩
        rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnormA a ha) (hnormB b hb), hAB a ha b hb]
        norm_num
      · simp
      · intro y1 y2 _ _ h1 h2; rw [inner_add_right, h1, h2, add_zero]
      · intro r y _ h1; rw [real_inner_smul_right, h1, mul_zero]
    · simp
    · intro x1 x2 _ _ h1 h2; rw [inner_add_left, h1, h2, add_zero]
    · intro r x _ h1; rw [real_inner_smul_left, h1, mul_zero]
  intro w hw hge
  have hspan_eq : Submodule.span ℝ ((liftVec r2) '' ((A ∪ B : Finset (Space d)) : Set (Space d))) = UA ⊔ UB := by
    rw [Finset.coe_union, Set.image_union, Submodule.span_union]
  rw [hspan_eq] at hw
  rcases Submodule.mem_sup.mp hw with ⟨wA, hwA, wB, hwB, hwEq⟩
  have hA_ge : ∀ a ∈ A, 0 ≤ ⟪wA, liftVec r2 a⟫ := by
    intro a ha
    have h0 : ⟪wB, liftVec r2 a⟫ = 0 := by
      rw [real_inner_comm]
      exact hUA_UB_orth (liftVec r2 a) (Submodule.subset_span ⟨a, ha, rfl⟩) wB hwB
    have h1 := hge a (Finset.mem_union_left B ha)
    rw [← hwEq, inner_add_left, h0, add_zero] at h1
    exact h1
  have hB_ge : ∀ b ∈ B, 0 ≤ ⟪wB, liftVec r2 b⟫ := by
    intro b hb
    have h0 : ⟪wA, liftVec r2 b⟫ = 0 :=
      hUA_UB_orth wA hwA (liftVec r2 b) (Submodule.subset_span ⟨b, hb, rfl⟩)
    have h1 := hge b (Finset.mem_union_right A hb)
    rw [← hwEq, inner_add_left, h0, zero_add] at h1
    exact h1
  obtain ⟨hAe_nn, hAnorm⟩ := hpolA wA hwA hA_ge
  obtain ⟨hBe_nn, hBnorm⟩ := hpolB wB hwB hB_ge
  have hwe : ⟪w, eLast d⟫ = ⟪wA, eLast d⟫ + ⟪wB, eLast d⟫ := by
    rw [← hwEq, inner_add_left]
  have hwnorm : ‖w‖ ^ 2 = ‖wA‖ ^ 2 + ‖wB‖ ^ 2 := by
    rw [← hwEq, norm_add_sq_real, hUA_UB_orth wA hwA wB hwB]; ring
  refine ⟨by rw [hwe]; linarith, ?_⟩
  rw [hwe, hwnorm]
  nlinarith

private lemma lift_dim_join {d : ℕ} {r2 : ℝ} {A B : Finset (Space d)}
    (hr2 : r2 < (1 : ℝ) / 2)
    (hnormA : ∀ a ∈ A, ‖a‖ ^ 2 = r2) (hnormB : ∀ b ∈ B, ‖b‖ ^ 2 = r2)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, dist a b = 1) :
    Module.finrank ℝ (Submodule.span ℝ ((liftVec r2) '' ((A ∪ B : Finset (Space d)) : Set (Space d)))) =
    Module.finrank ℝ (Submodule.span ℝ ((liftVec r2) '' (A : Set (Space d)))) +
    Module.finrank ℝ (Submodule.span ℝ ((liftVec r2) '' (B : Set (Space d)))) := by
  let UA : Submodule ℝ (Space (d + 1)) := Submodule.span ℝ ((liftVec r2) '' (A : Set (Space d)))
  let UB : Submodule ℝ (Space (d + 1)) := Submodule.span ℝ ((liftVec r2) '' (B : Set (Space d)))
  have hUA_UB_orth : ∀ u ∈ UA, ∀ v ∈ UB, ⟪u, v⟫ = 0 := by
    intro u hu v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨a, ha, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨b, hb, rfl⟩
        rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnormA a ha) (hnormB b hb), hAB a ha b hb]
        norm_num
      · simp
      · intro y1 y2 _ _ h1 h2; rw [inner_add_right, h1, h2, add_zero]
      · intro r y _ h1; rw [real_inner_smul_right, h1, mul_zero]
    · simp
    · intro x1 x2 _ _ h1 h2; rw [inner_add_left, h1, h2, add_zero]
    · intro r x _ h1; rw [real_inner_smul_left, h1, mul_zero]
  have hdisj : Disjoint UA UB := by
    rw [Submodule.disjoint_def]
    intro z hzA hzB; exact inner_self_eq_zero.mp (hUA_UB_orth z hzA z hzB)
  have hspan_eq : Submodule.span ℝ ((liftVec r2) '' ((A ∪ B : Finset (Space d)) : Set (Space d))) = UA ⊔ UB := by
    rw [Finset.coe_union, Set.image_union, Submodule.span_union]
  rw [hspan_eq]
  have h := Submodule.finrank_sup_add_finrank_inf_eq UA UB
  rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at h
  exact h

private lemma c7_triple_li {d : ℕ} {r2 : ℝ} {b : Fin 7 → Space d}
    (hr2 : r2 < (1 : ℝ) / 2)
    (hinj : Function.Injective b)
    (hnorm : ∀ i : Fin 7, ‖b i‖ ^ 2 = r2)
    (hedge : ∀ i : Fin 7, dist (b i) (b (i + 1)) = 1)
    (hnonedge2 : ∀ i : Fin 7, dist (b i) (b (i + 2)) < 1)
    (k : Fin 7) :
    LinearIndependent ℝ ![liftVec r2 (b k), liftVec r2 (b (k + 1)), liftVec r2 (b (k + 2))] := by
  let u : Fin 7 → Space (d + 1) := fun i => liftVec r2 (b i)
  have hu_norm : ∀ i : Fin 7, ‖u i‖ = 1 := fun i => by
    have h1 := liftVec_norm_sq hr2 (hnorm i); nlinarith [norm_nonneg (u i)]
  have hu_orth : ∀ i : Fin 7, ⟪u i, u (i + 1)⟫ = 0 := fun i => by
    rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm i) (hnorm (i + 1)), hedge i]; norm_num
  have hu_pos : ∀ i : Fin 7, 0 < ⟪u i, u (i + 2)⟫ := fun i => by
    rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm i) (hnorm (i + 2))]
    nlinarith [hnonedge2 i, dist_nonneg (x := b i) (y := b (i + 2))]
  rw [Fintype.linearIndependent_iff]
  intro α hα
  have hsum : α 0 • u k + α 1 • u (k + 1) + α 2 • u (k + 2) = 0 := by
    simpa [Fin.sum_univ_three] using hα
  have h1 : α 1 = 0 := by
    have h0 : ⟪α 0 • u k + α 1 • u (k + 1) + α 2 • u (k + 2), u (k + 1)⟫ = 0 := by
      rw [hsum, inner_zero_left]
    have h23 : ⟪u (k + 2), u (k + 1)⟫ = 0 := by
      rw [real_inner_comm, show k + 2 = (k + 1) + 1 by rw [add_assoc]; rfl]; exact hu_orth (k + 1)
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, hu_orth k, h23, real_inner_self_eq_norm_sq, hu_norm (k + 1)] at h0
    linarith
  have h02 : α 0 • u k + α 2 • u (k + 2) = 0 := by rw [h1, zero_smul, add_zero] at hsum; exact hsum
  have hsq0 : ‖α 0 • u k + α 2 • u (k + 2)‖ ^ 2 = 0 := by rw [h02, norm_zero]; norm_num
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    hu_norm k, hu_norm (k + 2), mul_one, mul_one, sq_abs, sq_abs,
    real_inner_smul_left, real_inner_smul_right] at hsq0
  have hlt1 : ⟪u k, u (k + 2)⟫ < 1 := by
    rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm k) (hnorm (k + 2))]
    have hne : b k ≠ b (k + 2) := fun h => by
      have h' := hinj h
      have h20 : (2 : Fin 7) = 0 := by
        have := congrArg (fun x => x - k) h'
        simpa using this.symm
      exact absurd h20 (by decide)
    nlinarith [dist_pos.mpr hne]
  have h0 : α 0 = 0 := by
    by_contra hne0
    have h2 := sq_nonneg (α 0 * ⟪u k, u (k + 2)⟫ + α 2)
    have hpos1 : 0 < 1 - ⟪u k, u (k + 2)⟫ ^ 2 := by nlinarith [hu_pos k, hlt1]
    have hpos2 : 0 < α 0 ^ 2 * (1 - ⟪u k, u (k + 2)⟫ ^ 2) := mul_pos (sq_pos_of_ne_zero hne0) hpos1
    nlinarith
  have h2 : α 2 = 0 := by rw [h0] at hsq0; nlinarith
  intro i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma c7_lift_dim_ge_three_and_conePolar {d : ℕ} {r2 : ℝ} {b : Fin 7 → Space d}
    (hr2 : r2 < (1 : ℝ) / 2)
    (hinj : Function.Injective b)
    (hnorm : ∀ i : Fin 7, ‖b i‖ ^ 2 = r2)
    (hedge : ∀ i : Fin 7, dist (b i) (b (i + 1)) = 1)
    (hnonedge2 : ∀ i : Fin 7, dist (b i) (b (i + 2)) < 1)
    (hnonedge3 : ∀ i : Fin 7, dist (b i) (b (i + 3)) < 1)
    (hdim_le : Module.finrank ℝ
      (Submodule.span ℝ ((liftVec r2) '' ((Finset.univ.image b : Finset (Space d)) : Set (Space d)))) ≤ 3) :
    Module.finrank ℝ
      (Submodule.span ℝ ((liftVec r2) '' ((Finset.univ.image b : Finset (Space d)) : Set (Space d)))) = 3 ∧
    IsConePolar r2 (Finset.univ.image b) := by
  let S : Finset (Space d) := Finset.univ.image b
  let U : Submodule ℝ (Space (d + 1)) := Submodule.span ℝ ((liftVec r2) '' (S : Set (Space d)))
  let u : Fin 7 → Space (d + 1) := fun i => liftVec r2 (b i)
  have hu_mem : ∀ i : Fin 7, u i ∈ U := fun i =>
    Submodule.subset_span ⟨b i, Finset.mem_image_of_mem b (Finset.mem_univ i), rfl⟩
  have hu_norm : ∀ i : Fin 7, ‖u i‖ = 1 := fun i => by
    have h1 := liftVec_norm_sq hr2 (hnorm i); nlinarith [norm_nonneg (u i)]
  have hu_orth : ∀ i : Fin 7, ⟪u i, u (i + 1)⟫ = 0 := fun i => by
    rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm i) (hnorm (i + 1)), hedge i]; norm_num
  have hu_orth_symm : ∀ i : Fin 7, ⟪u (i + 1), u i⟫ = 0 := fun i => by rw [real_inner_comm]; exact hu_orth i
  have hu_pos3 : ∀ i : Fin 7, 0 < ⟪u i, u (i + 3)⟫ := fun i => by
    rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm i) (hnorm (i + 3))]
    nlinarith [hnonedge3 i, dist_nonneg (x := b i) (y := b (i + 3))]
  have hu_le_one : ∀ i j : Fin 7, ⟪u i, u j⟫ ≤ 1 := fun i j => by
    have hcs := real_inner_le_norm (u i) (u j); rw [hu_norm i, hu_norm j, mul_one] at hcs; exact hcs
  have htriple_li : ∀ k : Fin 7, LinearIndependent ℝ ![u k, u (k + 1), u (k + 2)] :=
    fun k => c7_triple_li hr2 hinj hnorm hedge hnonedge2 k
  have hdim_ge : 3 ≤ Module.finrank ℝ U := by
    let V0 : Submodule ℝ (Space (d + 1)) := Submodule.span ℝ (Set.range ![u 0, u (0 + 1), u (0 + 2)])
    have hV0_le : V0 ≤ U := by
      rw [Submodule.span_le]; rintro z ⟨i, rfl⟩; fin_cases i <;> exact hu_mem _
    have hfinV0 : Module.finrank ℝ V0 = 3 := by rw [finrank_span_eq_card (htriple_li 0)]; simp
    rw [← hfinV0]; exact Submodule.finrank_mono hV0_le
  have hdim_eq : Module.finrank ℝ U = 3 := by dsimp only [U, S] at hdim_ge ⊢; omega
  refine ⟨hdim_eq, ?_⟩
  intro w hw hge
  have hge_u : ∀ i : Fin 7, 0 ≤ ⟪w, u i⟫ := fun i =>
    hge (b i) (Finset.mem_image_of_mem b (Finset.mem_univ i))
  obtain ⟨j, -, hj_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 7)) (fun i => ⟪w, u i⟫)
    ⟨0, Finset.mem_univ 0⟩
  let k : Fin 7 := j - 1
  have hk1 : k + 1 = j := sub_add_cancel j 1
  let Vk : Submodule ℝ (Space (d + 1)) := Submodule.span ℝ (Set.range ![u k, u (k + 1), u (k + 2)])
  have hVk_le : Vk ≤ U := by
    rw [Submodule.span_le]; rintro z ⟨i, rfl⟩; fin_cases i <;> exact hu_mem _
  have hVk_eq : Vk = U := by
    apply Submodule.eq_of_le_of_finrank_eq hVk_le
    rw [finrank_span_eq_card (htriple_li k), hdim_eq]; simp
  have hw_Vk : w ∈ Vk := hVk_eq.symm ▸ hw
  rw [Submodule.mem_span_range_iff_exists_fun] at hw_Vk
  rcases hw_Vk with ⟨α, hα⟩
  have hw_eq : w = α 0 • u k + α 1 • u (k + 1) + α 2 • u (k + 2) := by
    simpa [Fin.sum_univ_three] using hα.symm
  have hα1_eq : α 1 = ⟪w, u (k + 1)⟫ := by
    have h23 : ⟪u (k + 2), u (k + 1)⟫ = 0 := by
      rw [show k + 2 = (k + 1) + 1 by rw [add_assoc]; rfl]; exact hu_orth_symm (k + 1)
    rw [hw_eq, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, hu_orth k, h23, real_inner_self_eq_norm_sq, hu_norm (k + 1)]
    ring
  have hα1_nn : 0 ≤ α 1 := by rw [hα1_eq]; exact hge_u (k + 1)
  have hα0_nn : 0 ≤ α 0 := by
    have h23 : ⟪u (k + 2), u (k + 3)⟫ = 0 := by
      rw [show k + 3 = (k + 2) + 1 by rw [add_assoc]; rfl]; exact hu_orth (k + 2)
    have hdot : ⟪w, u (k + 3)⟫ = α 0 * ⟪u k, u (k + 3)⟫ + α 1 * ⟪u (k + 1), u (k + 3)⟫ := by
      rw [hw_eq, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, h23]; ring
    have hmin : α 1 ≤ ⟪w, u (k + 3)⟫ := by
      rw [hα1_eq, hk1]; exact hj_min (k + 3) (Finset.mem_univ _)
    have hpos03 : 0 < ⟪u k, u (k + 3)⟫ := hu_pos3 k
    have hle1 : ⟪u (k + 1), u (k + 3)⟫ ≤ 1 := hu_le_one (k + 1) (k + 3)
    nlinarith
  have hα2_nn : 0 ≤ α 2 := by
    have h06 : ⟪u k, u (k + 6)⟫ = 0 := by
      have h61 : (k + 6) + 1 = k := by rw [add_assoc]; simp
      have h' := hu_orth_symm (k + 6)
      rwa [h61] at h'
    have hdot : ⟪w, u (k + 6)⟫ = α 1 * ⟪u (k + 1), u (k + 6)⟫ + α 2 * ⟪u (k + 2), u (k + 6)⟫ := by
      rw [hw_eq, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, h06]; ring
    have hmin : α 1 ≤ ⟪w, u (k + 6)⟫ := by
      rw [hα1_eq, hk1]; exact hj_min (k + 6) (Finset.mem_univ _)
    have hpos26 : 0 < ⟪u (k + 2), u (k + 6)⟫ := by
      rw [real_inner_comm]
      have h63 : (k + 6) + 3 = k + 2 := by rw [add_assoc]; rfl
      have h' := hu_pos3 (k + 6)
      rwa [h63] at h'
    have hle1 : ⟪u (k + 1), u (k + 6)⟫ ≤ 1 := hu_le_one (k + 1) (k + 6)
    nlinarith
  have ht_nn : 0 ≤ Real.sqrt (1 - 2 * r2) := Real.sqrt_nonneg _
  have ht_sq : Real.sqrt (1 - 2 * r2) ^ 2 = 1 - 2 * r2 := Real.sq_sqrt (by linarith)
  have hwe : ⟪w, eLast d⟫ = (α 0 + α 1 + α 2) * Real.sqrt (1 - 2 * r2) := by
    rw [hw_eq, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, liftVec_inner_eLast, liftVec_inner_eLast, liftVec_inner_eLast]
    ring
  have hnorm_le : ‖w‖ ≤ α 0 + α 1 + α 2 := by
    calc
      ‖w‖ = ‖(α 0 • u k + α 1 • u (k + 1)) + α 2 • u (k + 2)‖ := by rw [hw_eq]
      _ ≤ ‖α 0 • u k + α 1 • u (k + 1)‖ + ‖α 2 • u (k + 2)‖ := norm_add_le _ _
      _ ≤ (‖α 0 • u k‖ + ‖α 1 • u (k + 1)‖) + ‖α 2 • u (k + 2)‖ := by linarith [norm_add_le (α 0 • u k) (α 1 • u (k + 1))]
      _ = α 0 + α 1 + α 2 := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα0_nn, abs_of_nonneg hα1_nn,
          abs_of_nonneg hα2_nn, hu_norm, mul_one]
  refine ⟨?_, ?_⟩
  · rw [hwe]; exact mul_nonneg (by linarith) ht_nn
  · rw [hwe, mul_pow, ht_sq]
    have hsq : ‖w‖ ^ 2 ≤ (α 0 + α 1 + α 2) ^ 2 := by nlinarith [norm_nonneg w]
    nlinarith [show 0 ≤ 1 - 2 * r2 by linarith]

private lemma exists_c7_of_crit3_card7 {d : ℕ} {B : Finset (Space d)}
    (hcard : B.card = 7)
    (hdiam : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ 1)
    (hdeg2 : ∀ x ∈ B, (B.filter (fun y => dist x y = 1)).card = 2)
    (hcrit : IsCrit B 3) :
    ∃ b : Fin 7 → Space d,
      Function.Injective b ∧
      Finset.univ.image b = B ∧
      (∀ i : Fin 7, dist (b i) (b (i + 1)) = 1) ∧
      (∀ i : Fin 7, dist (b i) (b (i + 2)) < 1) ∧
      (∀ i : Fin 7, dist (b i) (b (i + 3)) < 1) := by
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hno_k3 : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, dist x y = 1 → dist y z = 1 → dist x z = 1 → False := by
    intro x hx y hy z hz hxy hyz hxz
    let T : Finset (Space d) := {x, y, z}
    have hTB : T ⊆ B := by
      intro w hw; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have hTcard : T.card ≤ 3 := by
      dsimp only [T]
      calc ({x, y, z} : Finset (Space d)).card ≤ ({y, z} : Finset (Space d)).card + 1 := Finset.card_insert_le _ _
        _ ≤ 3 := by
          have := Finset.card_insert_le y {z}
          simp at this; omega
    have hTss : T ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨hTB, fun h => by rw [h] at hTcard; omega⟩
    rcases hcrit.2.2 T hTss with ⟨c, hc⟩
    have hxT : x ∈ T := by simp [T]
    have hyT : y ∈ T := by simp [T]
    have hzT : z ∈ T := by simp [T]
    have h1 := hc ⟨x, hxT⟩ ⟨y, hyT⟩ hxy
    have h2 := hc ⟨y, hyT⟩ ⟨z, hzT⟩ hyz
    have h3 := hc ⟨x, hxT⟩ ⟨z, hzT⟩ hxz
    have c1 := (c ⟨x, hxT⟩).2; have c2 := (c ⟨y, hyT⟩).2; have c3 := (c ⟨z, hzT⟩).2
    have h1' : (c ⟨x, hxT⟩).1 ≠ (c ⟨y, hyT⟩).1 := fun h => h1 (Fin.ext h)
    have h2' : (c ⟨y, hyT⟩).1 ≠ (c ⟨z, hzT⟩).1 := fun h => h2 (Fin.ext h)
    have h3' : (c ⟨x, hxT⟩).1 ≠ (c ⟨z, hzT⟩).1 := fun h => h3 (Fin.ext h)
    omega
  have hno_c5 : ∀ (a0 a1 a2 a3 a4 : Space d), a0 ∈ B → a1 ∈ B → a2 ∈ B → a3 ∈ B → a4 ∈ B →
      dist a0 a1 = 1 → dist a1 a2 = 1 → dist a2 a3 = 1 → dist a3 a4 = 1 → dist a4 a0 = 1 → False := by
    intro a0 a1 a2 a3 a4 h0 h1 h2 h3 h4 e01 e12 e23 e34 e40
    let T : Finset (Space d) := {a0, a1, a2, a3, a4}
    have hTB : T ⊆ B := by
      intro w hw; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hTcard : T.card ≤ 5 := by
      dsimp only [T]
      have c1 := Finset.card_insert_le a0 {a1, a2, a3, a4}
      have c2 := Finset.card_insert_le a1 {a2, a3, a4}
      have c3 := Finset.card_insert_le a2 {a3, a4}
      have c4 := Finset.card_insert_le a3 {a4}
      simp at c4; omega
    have hTss : T ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨hTB, fun h => by rw [h] at hTcard; omega⟩
    rcases hcrit.2.2 T hTss with ⟨c, hc⟩
    have m0 : a0 ∈ T := by simp [T]
    have m1 : a1 ∈ T := by simp [T]
    have m2 : a2 ∈ T := by simp [T]
    have m3 : a3 ∈ T := by simp [T]
    have m4 : a4 ∈ T := by simp [T]
    have d01 : (c ⟨a0, m0⟩).1 ≠ (c ⟨a1, m1⟩).1 := fun h => hc ⟨a0, m0⟩ ⟨a1, m1⟩ e01 (Fin.ext h)
    have d12 : (c ⟨a1, m1⟩).1 ≠ (c ⟨a2, m2⟩).1 := fun h => hc ⟨a1, m1⟩ ⟨a2, m2⟩ e12 (Fin.ext h)
    have d23 : (c ⟨a2, m2⟩).1 ≠ (c ⟨a3, m3⟩).1 := fun h => hc ⟨a2, m2⟩ ⟨a3, m3⟩ e23 (Fin.ext h)
    have d34 : (c ⟨a3, m3⟩).1 ≠ (c ⟨a4, m4⟩).1 := fun h => hc ⟨a3, m3⟩ ⟨a4, m4⟩ e34 (Fin.ext h)
    have d40 : (c ⟨a4, m4⟩).1 ≠ (c ⟨a0, m0⟩).1 := fun h => hc ⟨a4, m4⟩ ⟨a0, m0⟩ e40 (Fin.ext h)
    have b0 := (c ⟨a0, m0⟩).2; have b1 := (c ⟨a1, m1⟩).2; have b2 := (c ⟨a2, m2⟩).2
    have b3 := (c ⟨a3, m3⟩).2; have b4 := (c ⟨a4, m4⟩).2
    omega
  
  have hnext : ∀ u ∈ B, ∀ p ∈ B, dist u p = 1 →
      ∃ q ∈ B, dist u q = 1 ∧ q ≠ p ∧ B.filter (fun y => dist u y = 1) = {p, q} := by
    intro u hu p hp hup
    obtain ⟨a, b, hab, hNu⟩ := Finset.card_eq_two.mp (hdeg2 u hu)
    have hp_mem : p ∈ ({a, b} : Finset (Space d)) := hNu ▸ Finset.mem_filter.mpr ⟨hp, hup⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem
    rcases hp_mem with rfl | rfl
    · have hb := Finset.mem_filter.mp (hNu.symm ▸ (by simp : b ∈ ({p, b} : Finset (Space d))))
      exact ⟨b, hb.1, hb.2, hab.symm, hNu⟩
    · have ha := Finset.mem_filter.mp (hNu.symm ▸ (by simp : a ∈ ({a, p} : Finset (Space d))))
      exact ⟨a, ha.1, ha.2, hab, by rw [hNu, Finset.pair_comm]⟩
  have hne_of_d1 : ∀ {x y : Space d}, dist x y = 1 → x ≠ y := fun h heq => by rw [heq] at h; simp at h
  obtain ⟨v0, hv0⟩ := hBne
  obtain ⟨v1, v6, hv16, hN0⟩ := Finset.card_eq_two.mp (hdeg2 v0 hv0)
  have hv1_f := Finset.mem_filter.mp (hN0.symm ▸ (by simp : v1 ∈ ({v1, v6} : Finset (Space d))))
  have hv6_f := Finset.mem_filter.mp (hN0.symm ▸ (by simp : v6 ∈ ({v1, v6} : Finset (Space d))))
  have hv1 : v1 ∈ B := hv1_f.1; have he01 : dist v0 v1 = 1 := hv1_f.2
  have hv6 : v6 ∈ B := hv6_f.1; have he06 : dist v0 v6 = 1 := hv6_f.2
  have hv01 : v0 ≠ v1 := hne_of_d1 he01; have hv06 : v0 ≠ v6 := hne_of_d1 he06
  obtain ⟨v2, hv2, he12, hv20, hN1⟩ := hnext v1 hv1 v0 hv0 (by rw [dist_comm]; exact he01)
  have hv12 : v1 ≠ v2 := hne_of_d1 he12
  have hv26 : v2 ≠ v6 := fun h => hno_k3 v0 hv0 v1 hv1 v6 hv6 he01 (h ▸ he12) he06
  obtain ⟨v3, hv3, he23, hv31, hN2⟩ := hnext v2 hv2 v1 hv1 (by rw [dist_comm]; exact he12)
  have hv23 : v2 ≠ v3 := hne_of_d1 he23
  have hv30 : v3 ≠ v0 := fun h => hno_k3 v0 hv0 v1 hv1 v2 hv2 he01 he12 (by rw [dist_comm]; exact h ▸ he23)
  have hv36 : v3 ≠ v6 := by
    intro h
    
    let C4 : Finset (Space d) := {v0, v1, v2, v6}
    have hC4_sub : C4 ⊆ B := by
      intro w hw; simp only [C4, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> assumption
    have hC4_card : C4.card = 4 := by
      simp only [C4]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hv26]
      · simp [hv12, hv16]
      · simp [hv01, hv20.symm, hv06]
    let R : Finset (Space d) := B \ C4
    have hRcard : R.card = 3 := by
      have := Finset.card_sdiff_add_card_eq_card hC4_sub; dsimp only [R]; omega
    obtain ⟨r1, r2', r3, h12, h13, h23, hReq⟩ := Finset.card_eq_three.mp hRcard
    have hr_in : ∀ r ∈ R, ∀ y ∈ B, dist r y = 1 → y ∈ R := by
      intro r hr y hy hry
      refine Finset.mem_sdiff.mpr ⟨hy, fun hyC => ?_⟩
      have hrnot : r ∉ C4 := (Finset.mem_sdiff.mp hr).2
      have hrmem : r ∈ B.filter (fun z => dist y z = 1) := Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hr).1, by rw [dist_comm]; exact hry⟩
      simp only [C4, Finset.mem_insert, Finset.mem_singleton] at hyC
      rcases hyC with rfl | rfl | rfl | rfl
      · rw [hN0] at hrmem; simp at hrmem; rcases hrmem with rfl | rfl <;> exact hrnot (by simp [C4])
      · rw [hN1] at hrmem; simp at hrmem; rcases hrmem with rfl | rfl <;> exact hrnot (by simp [C4])
      · rw [hN2, h] at hrmem; simp at hrmem; rcases hrmem with rfl | rfl <;> exact hrnot (by simp [C4])
      · 
        have hsub6 : ({v0, v2} : Finset (Space d)) ⊆ B.filter (fun z => dist y z = 1) := by
          intro z hz; simp at hz; rcases hz with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hv0, by rw [dist_comm]; exact he06⟩
          · exact Finset.mem_filter.mpr ⟨hv2, by rw [dist_comm, ← h]; exact he23⟩
        have hEq6 : ({v0, v2} : Finset (Space d)) = B.filter (fun z => dist y z = 1) :=
          Finset.eq_of_subset_of_card_le hsub6 (by rw [hdeg2 y hv6, Finset.card_pair hv20.symm])
        rw [← hEq6] at hrmem; simp at hrmem; rcases hrmem with rfl | rfl <;> exact hrnot (by simp [C4])
    have hr1R : r1 ∈ R := hReq ▸ by simp
    have hr2R : r2' ∈ R := hReq ▸ by simp
    have hr3R : r3 ∈ R := hReq ▸ by simp
    have hr_all : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → dist a b = 1 := by
      intro a ha b hb hab
      have hsub : B.filter (fun y => dist a y = 1) ⊆ R.erase a := by
        intro y hy; have hy1 := Finset.mem_filter.mp hy
        exact Finset.mem_erase.mpr ⟨(hne_of_d1 hy1.2).symm, hr_in a ha y hy1.1 hy1.2⟩
      have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem ha, hRcard, hdeg2 a (Finset.mem_sdiff.mp ha).1])
      have hb_f : b ∈ B.filter (fun y => dist a y = 1) := hEq.symm ▸ Finset.mem_erase.mpr ⟨hab.symm, hb⟩
      exact (Finset.mem_filter.mp hb_f).2
    exact hno_k3 r1 (Finset.mem_sdiff.mp hr1R).1 r2' (Finset.mem_sdiff.mp hr2R).1 r3 (Finset.mem_sdiff.mp hr3R).1
      (hr_all r1 hr1R r2' hr2R h12) (hr_all r2' hr2R r3 hr3R h23) (hr_all r1 hr1R r3 hr3R h13)
  obtain ⟨v4, hv4, he34, hv42, hN3⟩ := hnext v3 hv3 v2 hv2 (by rw [dist_comm]; exact he23)
  have hv34 : v3 ≠ v4 := hne_of_d1 he34
  have hv40 : v4 ≠ v0 := by
    intro h
    have h4_f : v3 ∈ B.filter (fun y => dist v0 y = 1) := Finset.mem_filter.mpr ⟨hv3, by rw [dist_comm, ← h]; exact he34⟩
    rw [hN0] at h4_f; simp at h4_f; rcases h4_f with h' | h'
    · exact hv31 h'
    · exact hv36 h'
  have hv41 : v4 ≠ v1 := by
    intro h
    have h4_f : v3 ∈ B.filter (fun y => dist v1 y = 1) := Finset.mem_filter.mpr ⟨hv3, by rw [dist_comm, ← h]; exact he34⟩
    rw [hN1] at h4_f; simp at h4_f; rcases h4_f with h' | h'
    · exact hv30 h'
    · exact hv23 h'.symm
  have hv46 : v4 ≠ v6 := fun h =>
    hno_c5 v0 v1 v2 v3 v6 hv0 hv1 hv2 hv3 hv6 he01 he12 he23 (h ▸ he34) (by rw [dist_comm]; exact he06)
  obtain ⟨v5, hv5, he45, hv53, hN4⟩ := hnext v4 hv4 v3 hv3 (by rw [dist_comm]; exact he34)
  have hv45 : v4 ≠ v5 := hne_of_d1 he45
  have hv50 : v5 ≠ v0 := by
    intro h
    have h5_f : v4 ∈ B.filter (fun y => dist v0 y = 1) := Finset.mem_filter.mpr ⟨hv4, by rw [dist_comm, ← h]; exact he45⟩
    rw [hN0] at h5_f; simp at h5_f; rcases h5_f with h' | h'
    · exact hv41 h'
    · exact hv46 h'
  have hv51 : v5 ≠ v1 := by
    intro h
    have h5_f : v4 ∈ B.filter (fun y => dist v1 y = 1) := Finset.mem_filter.mpr ⟨hv4, by rw [dist_comm, ← h]; exact he45⟩
    rw [hN1] at h5_f; simp at h5_f; rcases h5_f with h' | h'
    · exact hv40 h'
    · exact hv42 h'
  have hv52 : v5 ≠ v2 := by
    intro h
    have h5_f : v4 ∈ B.filter (fun y => dist v2 y = 1) := Finset.mem_filter.mpr ⟨hv4, by rw [dist_comm, ← h]; exact he45⟩
    rw [hN2] at h5_f; simp at h5_f; rcases h5_f with h' | h'
    · exact hv41 h'
    · exact hv34 h'.symm
  have hv56 : v5 ≠ v6 := by
    intro h
    
    let C6 : Finset (Space d) := {v0, v1, v2, v3, v4, v6}
    have hC6_sub : C6 ⊆ B := by
      intro w hw; simp only [C6, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hC6_card : C6.card = 6 := by
      simp only [C6]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hv46]
      · simp [hv34, hv36]
      · simp [hv23, hv42.symm, hv26]
      · simp [hv12, hv31.symm, hv41.symm, hv16]
      · simp [hv01, hv20.symm, hv30.symm, hv40.symm, hv06]
    have hR1 : (B \ C6).card = 1 := by have := Finset.card_sdiff_add_card_eq_card hC6_sub; omega
    obtain ⟨w, hwEq⟩ := Finset.card_eq_one.mp hR1
    have hwR : w ∈ B \ C6 := hwEq ▸ Finset.mem_singleton_self w
    have hwB : w ∈ B := (Finset.mem_sdiff.mp hwR).1
    have hwNot : w ∉ C6 := (Finset.mem_sdiff.mp hwR).2
    have hNw_pos : 0 < (B.filter (fun y => dist w y = 1)).card := by rw [hdeg2 w hwB]; omega
    obtain ⟨z, hzF⟩ := Finset.card_pos.mp hNw_pos
    have hzB := (Finset.mem_filter.mp hzF).1
    have hwz := (Finset.mem_filter.mp hzF).2
    have hzw : z ≠ w := (hne_of_d1 hwz).symm
    have hzC6 : z ∈ C6 := by
      by_contra hzNot
      have hzR : z ∈ B \ C6 := Finset.mem_sdiff.mpr ⟨hzB, hzNot⟩
      exact hzw (Finset.mem_singleton.mp (hwEq ▸ hzR))
    have hwm : w ∈ B.filter (fun y => dist z y = 1) := Finset.mem_filter.mpr ⟨hwB, by rw [dist_comm]; exact hwz⟩
    simp only [C6, Finset.mem_insert, Finset.mem_singleton] at hzC6
    rcases hzC6 with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hN0] at hwm; simp at hwm; rcases hwm with rfl | rfl <;> exact hwNot (by simp [C6])
    · rw [hN1] at hwm; simp at hwm; rcases hwm with rfl | rfl <;> exact hwNot (by simp [C6])
    · rw [hN2] at hwm; simp at hwm; rcases hwm with rfl | rfl <;> exact hwNot (by simp [C6])
    · rw [hN3] at hwm; simp at hwm; rcases hwm with rfl | rfl <;> exact hwNot (by simp [C6])
    · rw [hN4, h] at hwm; simp at hwm; rcases hwm with rfl | rfl <;> exact hwNot (by simp [C6])
    · have hsub6 : ({v0, v4} : Finset (Space d)) ⊆ B.filter (fun y => dist z y = 1) := by
        intro y hy; simp at hy; rcases hy with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hv0, by rw [dist_comm]; exact he06⟩
        · exact Finset.mem_filter.mpr ⟨hv4, by rw [dist_comm, ← h]; exact he45⟩
      have hEq6 := Finset.eq_of_subset_of_card_le hsub6 (by rw [hdeg2 z hv6, Finset.card_pair hv40.symm])
      rw [← hEq6] at hwm; simp at hwm; rcases hwm with rfl | rfl <;> exact hwNot (by simp [C6])
  
  let b : Fin 7 → Space d := ![v0, v1, v2, v3, v4, v5, v6]
  have hbinj : Function.Injective b := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [b] at hij ⊢
    all_goals first
      | exact absurd hij hv01 | exact absurd hij hv20.symm | exact absurd hij hv30.symm
      | exact absurd hij hv40.symm | exact absurd hij hv50.symm | exact absurd hij hv06
      | exact absurd hij.symm hv01 | exact absurd hij hv12 | exact absurd hij hv31.symm
      | exact absurd hij hv41.symm | exact absurd hij hv51.symm | exact absurd hij hv16
      | exact absurd hij.symm hv20.symm | exact absurd hij.symm hv12 | exact absurd hij hv23
      | exact absurd hij hv42.symm | exact absurd hij hv52.symm | exact absurd hij hv26
      | exact absurd hij.symm hv30.symm | exact absurd hij.symm hv31.symm | exact absurd hij.symm hv23
      | exact absurd hij hv34 | exact absurd hij hv53.symm | exact absurd hij hv36
      | exact absurd hij.symm hv40.symm | exact absurd hij.symm hv41.symm | exact absurd hij.symm hv42.symm
      | exact absurd hij.symm hv34 | exact absurd hij hv45 | exact absurd hij hv46
      | exact absurd hij.symm hv50.symm | exact absurd hij.symm hv51.symm | exact absurd hij.symm hv52.symm
      | exact absurd hij.symm hv53.symm | exact absurd hij.symm hv45 | exact absurd hij hv56
      | exact absurd hij.symm hv06 | exact absurd hij.symm hv16 | exact absurd hij.symm hv26
      | exact absurd hij.symm hv36 | exact absurd hij.symm hv46 | exact absurd hij.symm hv56
  have hbsub : Finset.univ.image b ⊆ B := by
    intro z hz; rcases Finset.mem_image.mp hz with ⟨i, -, rfl⟩
    fin_cases i <;> simp [b] <;> assumption
  have hbimg : Finset.univ.image b = B := by
    apply Finset.eq_of_subset_of_card_le hbsub
    rw [Finset.card_image_of_injective _ hbinj, Finset.card_fin, hcard]
  
  obtain ⟨v6', hv6', he56', hv6'4, hN5⟩ := hnext v5 hv5 v4 hv4 (by rw [dist_comm]; exact he45)
  have hv6'_eq : v6' = v6 := by
    have hmem : v6' ∈ Finset.univ.image b := hbimg.symm ▸ hv6'
    rcases Finset.mem_image.mp hmem with ⟨i, -, hi⟩
    have h5n : ∀ u ∈ B, dist v5 u = 1 → u ∈ ({v0, v1, v2, v3, v4} : Finset (Space d)) → u = v4 := by
      intro u hu h5u hu5
      have h5m : v5 ∈ B.filter (fun y => dist u y = 1) := Finset.mem_filter.mpr ⟨hv5, by rw [dist_comm]; exact h5u⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu5
      rcases hu5 with rfl | rfl | rfl | rfl | rfl
      · rw [hN0] at h5m; simp at h5m; rcases h5m with h | h; exact absurd h hv51; exact absurd h hv56
      · rw [hN1] at h5m; simp at h5m; rcases h5m with h | h; exact absurd h hv50; exact absurd h hv52
      · rw [hN2] at h5m; simp at h5m; rcases h5m with h | h; exact absurd h hv51; exact absurd h hv53
      · rw [hN3] at h5m; simp at h5m; rcases h5m with h | h; exact absurd h hv52; exact absurd h hv45.symm
      · rfl
    fin_cases i <;> simp [b] at hi
    · exact absurd (h5n v6' hv6' he56' (by rw [← hi]; simp)) hv6'4
    · exact absurd (h5n v6' hv6' he56' (by rw [← hi]; simp)) hv6'4
    · exact absurd (h5n v6' hv6' he56' (by rw [← hi]; simp)) hv6'4
    · exact absurd (h5n v6' hv6' he56' (by rw [← hi]; simp)) hv6'4
    · exact absurd hi.symm hv6'4
    · exact absurd hi.symm (hne_of_d1 he56').symm
    · exact hi.symm
  have he56 : dist v5 v6 = 1 := hv6'_eq ▸ he56'
  have hN6 : B.filter (fun y => dist v6 y = 1) = {v0, v5} := by
    have hsub6 : ({v0, v5} : Finset (Space d)) ⊆ B.filter (fun y => dist v6 y = 1) := by
      intro y hy; simp at hy; rcases hy with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hv0, by rw [dist_comm]; exact he06⟩
      · exact Finset.mem_filter.mpr ⟨hv5, by rw [dist_comm]; exact he56⟩
    exact (Finset.eq_of_subset_of_card_le hsub6 (by rw [hdeg2 v6 hv6, Finset.card_pair hv50.symm])).symm
  have hN5' : B.filter (fun y => dist v5 y = 1) = {v4, v6} := hv6'_eq ▸ hN5
  have hlt : ∀ i j : Fin 7, j ≠ i + 1 → i ≠ j + 1 → dist (b i) (b j) < 1 := by
    intro i j h1 h2
    refine lt_of_le_of_ne (hdiam (b i) (hbsub (Finset.mem_image_of_mem b (Finset.mem_univ i)))
      (b j) (hbsub (Finset.mem_image_of_mem b (Finset.mem_univ j)))) (fun heq => ?_)
    have hmem : b j ∈ B.filter (fun y => dist (b i) y = 1) :=
      Finset.mem_filter.mpr ⟨hbsub (Finset.mem_image_of_mem b (Finset.mem_univ j)), heq⟩
    have hpair : ∀ k : Fin 7, B.filter (fun y => dist (b k) y = 1) = {b (k - 1), b (k + 1)} := by
      intro k; fin_cases k
      · change B.filter (fun y => dist v0 y = 1) = {v6, v1}; exact hN0.trans (Finset.pair_comm v1 v6)
      · change B.filter (fun y => dist v1 y = 1) = {v0, v2}; exact hN1
      · change B.filter (fun y => dist v2 y = 1) = {v1, v3}; exact hN2
      · change B.filter (fun y => dist v3 y = 1) = {v2, v4}; exact hN3
      · change B.filter (fun y => dist v4 y = 1) = {v3, v5}; exact hN4
      · change B.filter (fun y => dist v5 y = 1) = {v4, v6}; exact hN5'
      · change B.filter (fun y => dist v6 y = 1) = {v5, v0}; exact hN6.trans (Finset.pair_comm v0 v5)
    rw [hpair i] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hm | hm
    · have hj := hbinj hm
      exact h2 (by rw [hj, sub_add_cancel])
    · exact h1 (hbinj hm)
  refine ⟨b, hbinj, hbimg, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact he01
    · exact he12
    · exact he23
    · exact he34
    · exact he45
    · exact he56
    · rw [dist_comm]; exact he06
  · intro i; exact hlt i (i + 2) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
  · intro i; exact hlt i (i + 3) (by fin_cases i <;> decide) (by fin_cases i <;> decide)

private lemma gallai_split {d k : ℕ} {F : Finset (Space d)}
    (hk : 2 ≤ k) (hcard : F.card ≤ 2 * k - 2) (hcrit : IsCrit F k) :
    ∃ A B : Finset (Space d), A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = F ∧
      ∀ a ∈ A, ∀ b ∈ B, dist a b = 1 := by
  classical
  let G : SimpleGraph F :=
    { Adj := fun u v => dist u.1 v.1 = 1
      symm := ⟨fun u v h => by rw [dist_comm]; exact h⟩
      loopless := ⟨fun u h => by simp at h⟩ }
  have hcardF : Fintype.card F ≤ 2 * k - 2 := by simpa using hcard
  have hcritF : ∀ S : Finset F, S ≠ Finset.univ →
      ∃ c : F → Fin (k - 1), ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v := by
    intro S hSne
    let F_sub : Finset (Space d) := S.map ⟨Subtype.val, Subtype.val_injective⟩
    have hFss : F_sub ⊂ F := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro x hx
        rcases Finset.mem_map.mp hx with ⟨u, -, rfl⟩
        exact u.2
      · intro hEq
        apply hSne
        ext u
        simp only [Finset.mem_univ, iff_true]
        have huF : u.1 ∈ F_sub := hEq.symm ▸ u.2
        rcases Finset.mem_map.mp huF with ⟨v, hvS, hval⟩
        exact (Subtype.ext hval) ▸ hvS
    obtain ⟨c, hc⟩ := (subColorable_iff_ext (by omega)).mp (hcrit.2.2 F_sub hFss)
    refine ⟨fun u => c u.1, ?_⟩
    intro u hu v hv hdist
    exact hc u.1 (Finset.mem_map.mpr ⟨u, hu, rfl⟩) v.1 (Finset.mem_map.mpr ⟨v, hv, rfl⟩) hdist
  obtain ⟨A, B, hAne, hBne, hdisj, hunion, hjoin⟩ :=
    LocalGallai.gallai_join G k hk hcardF hcrit.2.1 hcritF
  let A_out : Finset (Space d) := A.map ⟨Subtype.val, Subtype.val_injective⟩
  let B_out : Finset (Space d) := B.map ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨A_out, B_out, hAne.map, hBne.map, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases Finset.mem_map.mp hxA with ⟨u, huA, rfl⟩
    rcases Finset.mem_map.mp hxB with ⟨v, hvB, hval⟩
    exact Finset.disjoint_left.mp hdisj huA ((Subtype.ext hval) ▸ hvB)
  · ext x
    simp only [Finset.mem_union, A_out, B_out, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro (⟨u, -, rfl⟩ | ⟨u, -, rfl⟩) <;> exact u.2
    · intro hxF
      rcases Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ (⟨x, hxF⟩ : F)) with hA | hB
      · exact Or.inl ⟨⟨x, hxF⟩, hA, rfl⟩
      · exact Or.inr ⟨⟨x, hxF⟩, hB, rfl⟩
  · intro a ha b hb
    rcases Finset.mem_map.mp ha with ⟨u, huA, rfl⟩
    rcases Finset.mem_map.mp hb with ⟨v, hvB, rfl⟩
    exact hjoin u huA v hvB

private lemma unit_on_line {u v w : Space 8} (hu : ‖u‖ ^ 2 = 1)
    (hv : ‖v‖ ^ 2 = 1) (hw : ‖w‖ ^ 2 = 1) (hvw : v ≠ w)
    {t : ℝ} (hline : u - w = t • (v - w)) : u = w ∨ u = v := by
  have hu' : ‖u - w‖ ^ 2 = -2 * ⟪u - w, w⟫ := by
    rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, hu, hw]
    ring
  have hv' : ‖v - w‖ ^ 2 = -2 * ⟪v - w, w⟫ := by
    rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, hv, hw]
    ring
  rw [hline, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left] at hu'
  have ht : t ^ 2 = t := by
    apply mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hvw)))
    calc
      t ^ 2 * ‖v - w‖ ^ 2 = -2 * (t * ⟪v - w, w⟫) := hu'
      _ = t * ‖v - w‖ ^ 2 := by rw [hv']; ring
  have ht' : t * (t - 1) = 0 := by nlinarith only [ht]
  rcases mul_eq_zero.mp ht' with rfl | heq
  · left
    rw [zero_smul, sub_eq_zero] at hline
    exact hline
  · right
    have ht1 : t = 1 := sub_eq_zero.mp heq
    rw [ht1, one_smul] at hline
    exact sub_left_inj.mp hline

private lemma affine_relation_three {u v w : Space 8}
    (hu : ‖u‖ ^ 2 = 1) (hv : ‖v‖ ^ 2 = 1) (hw : ‖w‖ ^ 2 = 1)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (a b c : ℝ) (habc : a + b + c = 0) (h : a • u + b • v + c • w = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hc : c = -(a + b) := by linarith
  have hdiff : a • (u - w) + b • (v - w) = 0 := by
    rw [hc] at h
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, sub_eq_add_neg, ← neg_smul]
    exact h
  have ha : a = 0 := by
    by_contra hane
    have hline : u - w = (a⁻¹ * -b) • (v - w) := by
      have hswap : a • (u - w) = (-b) • (v - w) := by
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_left hdiff
      calc
        u - w = a⁻¹ • (a • (u - w)) := by rw [smul_smul, inv_mul_cancel₀ hane, one_smul]
        _ = (a⁻¹ * -b) • (v - w) := by rw [hswap, smul_smul]
    exact (unit_on_line hu hv hw hvw hline).elim huw huv
  have hb : b = 0 := by
    rw [ha, zero_smul, zero_add] at hdiff
    exact (smul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hvw)
  exact ⟨ha, hb, by linarith⟩

private lemma small_block_li {m : ℕ} (hm : m ≤ 3) {u : Fin m → Space 8}
    (hn : ∀ i, ‖u i‖ ^ 2 = 1) (hinj : Function.Injective u)
    (p : Space 8) {t : ℝ} (ht : t ≠ 0) (hp : ∀ i, ⟪u i, p⟫ = t) :
    LinearIndependent ℝ u := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have hsum : ∑ i, a i = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_right ht
    rw [Finset.sum_mul]
    simpa only [sum_inner, real_inner_smul_left, hp, inner_zero_left] using
      congrArg (fun z : Space 8 => ⟪z, p⟫) ha
  interval_cases m
  · intro i
    exact Fin.elim0 i
  · intro i
    fin_cases i
    simpa using hsum
  · rw [Fin.sum_univ_two] at hsum ha
    have h1 : a 1 = -a 0 := by linarith
    rw [h1, neg_smul, ← sub_eq_add_neg, ← smul_sub] at ha
    have hne : u 0 - u 1 ≠ 0 := sub_ne_zero.mpr (fun h => (by decide +kernel : (0 : Fin 2) ≠ 1) (hinj h))
    have h0 := (smul_eq_zero.mp ha).resolve_right hne
    intro i
    fin_cases i
    · exact h0
    · change a 1 = 0; linarith
  · rw [Fin.sum_univ_three] at hsum ha
    have h := affine_relation_three (hn 0) (hn 1) (hn 2)
      (fun h => (by decide +kernel : (0 : Fin 3) ≠ 1) (hinj h))
      (fun h => (by decide +kernel : (0 : Fin 3) ≠ 2) (hinj h))
      (fun h => (by decide +kernel : (1 : Fin 3) ≠ 2) (hinj h)) _ _ _ hsum ha
    intro i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2

private lemma lift_injective (r2 : ℝ) : Function.Injective (liftVec (d := 7) r2) := by
  intro x y h
  ext i
  have hxy := congrArg (fun z : Space 8 => z i.castSucc) h
  simp only [liftVec, euclid_symm_apply, Fin.val_castSucc, dif_pos i.2, Fin.eta] at hxy
  exact mul_left_cancel₀ (ne_of_gt (Real.sqrt_pos.2 (by norm_num))) hxy

private theorem color_of_large_clique {d : ℕ} {r2 : ℝ} {X K : Finset (Space d)}
    (hr2 : r2 < (1 : ℝ) / 2) (hKX : K ⊆ X) (hKcard : K.card = d)
    (hnorm : ∀ x ∈ X, ‖x‖ ^ 2 = r2)
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 1)
    (hclique : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1) :
    ∃ c : Space d → Fin (d + 1), ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 → c x ≠ c y := by
  classical
  let v : Option K → Space (d + 1) := fun i =>
    i.elim 0 (fun k => liftVec r2 k.1)
  let s : Set (Option K) := {i | i.isSome}
  have hcard : Module.finrank ℝ (Space (d + 1)) = Fintype.card (Option K) := by
    simp [hKcard]
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    cases i with
    | none => simp [s] at hi
    | some k =>
      cases j with
      | none => simp [s] at hj
      | some l =>
        by_cases heq : k = l
        · subst l
          simp [v, Set.domRestrict,
            liftVec_norm_sq hr2 (hnorm k.1 (hKX k.2))]
        · have hkl : k.1 ≠ l.1 := fun h => heq (Subtype.ext h)
          have hsub : (⟨some k, hi⟩ : s) ≠ ⟨some l, hj⟩ := by
            intro hh
            exact heq (Option.some.inj (congrArg Subtype.val hh))
          rw [if_neg hsub]
          change ⟪liftVec r2 k.1, liftVec r2 l.1⟫ = 0
          rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm k.1 (hKX k.2))
            (hnorm l.1 (hKX l.2)), hclique k.1 k.2 l.1 l.2 hkl]
          norm_num
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard hv
  have hb_some (k : K) : b (some k) = liftVec r2 k.1 := hb (some k) (by simp [s])
  let a (x : Space d) (i : Option K) : ℝ := b.repr (liftVec r2 x) i
  let t (i : Option K) : ℝ := b.repr (eLast d) i
  have hsome (x : Space d) (hx : x ∈ X) (k : K) : 0 ≤ a x (some k) := by
    dsimp [a]
    rw [b.repr_apply_apply, hb_some,
      liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm k.1 (hKX k.2)) (hnorm x hx)]
    nlinarith [hdiam k.1 (hKX k.2) x hx, dist_nonneg (x := k.1) (y := x)]
  have hdot (x y : Space d) :
      ⟪liftVec r2 x, liftVec r2 y⟫ =
        a x none * a y none + ∑ k : K, a x (some k) * a y (some k) := by
    rw [← b.repr.inner_map_map, PiLp.inner_apply, Fintype.sum_option]
    simp [a, mul_comm]
  have hheight (x : Space d) : 0 < a x none * t none +
      ∑ k : K, a x (some k) * t (some k) := by
    have heq : ⟪liftVec r2 x, eLast d⟫ =
        a x none * t none + ∑ k : K, a x (some k) * t (some k) := by
      rw [← b.repr.inner_map_map, PiLp.inner_apply, Fintype.sum_option]
      simp [a, t, mul_comm]
    rw [← heq, liftVec_inner_eLast]
    exact Real.sqrt_pos.2 (by linarith)
  let sign : ℝ := if 0 ≤ t none then 1 else -1
  have hsign_sq : sign * sign = 1 := by dsimp [sign]; split <;> norm_num
  have hsign_t : 0 ≤ sign * t none := by dsimp [sign]; split <;> linarith
  let good (x : Space d) := 0 < sign * a x none
  have hchoose (x : Space d) (hx : x ∈ X) (hbad : ¬ good x) :
      ∃ k : K, 0 < a x (some k) := by
    by_contra! h
    have hzero (k : K) : a x (some k) * t (some k) = 0 := by
      rw [le_antisymm (h k) (hsome x hx k), zero_mul]
    have hp := hheight x
    simp only [hzero, sum_const_zero, add_zero] at hp
    have hn : sign * a x none ≤ 0 := le_of_not_gt hbad
    have hm := mul_nonpos_of_nonpos_of_nonneg hn hsign_t
    exact (show (0 : ℝ) < 0 from calc
      (0 : ℝ) < a x none * t none := hp
      _ = (sign * a x none) * (sign * t none) := by linear_combination -(a x none * t none) * hsign_sq
      _ ≤ 0 := hm).false
  let col (x : Space d) : Option K :=
    if h : x ∈ X ∧ ¬ good x then some (Classical.choose (hchoose x h.1 h.2)) else none
  have hcount : Fintype.card (Option K) = d + 1 := by simp [hKcard]
  let e : Option K ≃ Fin (d + 1) := (Fintype.equivFin _).trans (finCongr hcount)
  refine ⟨fun x => e (col x), ?_⟩
  intro x hx y hy hd heq
  have hc := e.injective heq
  have hz := hdot x y
  rw [liftVec_inner_eq_one_sub_dist_sq hr2 (hnorm x hx) (hnorm y hy), hd] at hz
  rw [show (1 : ℝ) - 1 ^ 2 = 0 by norm_num] at hz
  have hnonneg (k : K) (_ : k ∈ (univ : Finset K)) :
      0 ≤ a x (some k) * a y (some k) := mul_nonneg (hsome x hx k) (hsome y hy k)
  have hprod : a x none * a y none = (sign * a x none) * (sign * a y none) := by
    linear_combination -(a x none * a y none) * hsign_sq
  by_cases hgx : good x
  · have hgy : good y := by
      by_contra hn
      simp [col, hx, hy, hgx, hn] at hc
    have hp : 0 < a x none * a y none := by
      rw [hprod]
      exact mul_pos hgx hgy
    linarith [Finset.sum_nonneg hnonneg]
  · have hgy : ¬ good y := by
      intro hg
      simp [col, hx, hy, hgx, hg] at hc
    let k := Classical.choose (hchoose x hx hgx)
    have hk : 0 < a x (some k) := Classical.choose_spec (hchoose x hx hgx)
    have hl : 0 < a y (some k) := by
      have he : k = Classical.choose (hchoose y hy hgy) := by
        simpa [col, hx, hy, hgx, hgy, k] using hc
      rw [he]
      exact Classical.choose_spec (hchoose y hy hgy)
    have hp : 0 ≤ a x none * a y none := by
      rw [hprod]
      exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt hgx) (le_of_not_gt hgy)
    have hterm := single_le_sum hnonneg (mem_univ k)
    linarith [mul_pos hk hl]

private noncomputable def blockSpan (r : ℝ) (B : Finset (Space 7)) : Submodule ℝ (Space 8) :=
  Submodule.span ℝ (liftVec r '' (B : Set (Space 7)))

private noncomputable abbrev blockRank (r : ℝ) (B : Finset (Space 7)) :=
  Module.finrank ℝ (blockSpan r B)

private lemma lift_mem_block {r : ℝ} {B : Finset (Space 7)} {b : Space 7} (hb : b ∈ B) :
    liftVec r b ∈ blockSpan r B := Submodule.subset_span ⟨b, hb, rfl⟩

private lemma blockRank_mono {r : ℝ} {A B : Finset (Space 7)} (h : A ⊆ B) :
    blockRank r A ≤ blockRank r B :=
  Submodule.finrank_mono (Submodule.span_mono (Set.image_mono h))

private lemma blockRank_ge {r : ℝ} {B : Finset (Space 7)} (hr : r < 1 / 2)
    (hn : ∀ b ∈ B, ‖b‖ ^ 2 = r) :
    min 3 B.card ≤ blockRank r B := by
  obtain ⟨A, hA, hc⟩ := Finset.exists_subset_card_eq (min_le_right 3 B.card)
  let e : Fin (min 3 B.card) ≃ A := (finCongr hc.symm).trans A.equivFin.symm
  let v (i : Fin (min 3 B.card)) : blockSpan r B :=
    ⟨liftVec r (e i).1, lift_mem_block (hA (e i).2)⟩
  have hli : LinearIndependent ℝ (fun i => (v i : Space 8)) :=
    small_block_li (min_le_left _ _) (fun i => liftVec_norm_sq hr (hn _ (hA (e i).2)))
      ((lift_injective r).comp (Subtype.val_injective.comp e.injective))
      (eLast 7) (ne_of_gt (Real.sqrt_pos.2 (by linarith))) (fun i => liftVec_inner_eLast _ _)
  have hv : LinearIndependent ℝ v := LinearIndependent.of_comp (blockSpan r B).subtype hli
  simpa using hv.fintype_card_le_finrank

private lemma blockRank_cross {r : ℝ} {A B : Finset (Space 7)}
    (hr : r < 1 / 2) (hnA : ∀ a ∈ A, ‖a‖ ^ 2 = r) (hnB : ∀ b ∈ B, ‖b‖ ^ 2 = r)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, dist a b = 1) :
    blockRank r A + blockRank r B ≤ 8 := by
  have he := lift_dim_join hr hnA hnB hAB
  change blockRank r (A ∪ B) = blockRank r A + blockRank r B at he
  rw [← he]
  simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le (blockSpan r (A ∪ B))

private lemma full_contacts {r : ℝ} {X B : Finset (Space 7)} (hBX : B ⊆ X)
    (hr : r < 1 / 2) (hn : ∀ b ∈ X, ‖b‖ ^ 2 = r)
    {x : Space 7} (hx : x ∈ X) (hB : blockRank r B ≤ 3)
    (hc : 3 ≤ (B.filter (fun y => dist x y = 1)).card) :
    ∀ b ∈ B, dist x b = 1 := by
  let A := B.filter (fun y => dist x y = 1)
  have hAB : A ⊆ B := Finset.filter_subset _ _
  have hk := blockRank_ge (B := A) hr (fun z hz => hn _ (hBX (hAB hz)))
  have he : blockSpan r A = blockSpan r B := by
    apply Submodule.eq_of_le_of_finrank_le (Submodule.span_mono (Set.image_mono hAB))
    change blockRank r B ≤ blockRank r A
    change 3 ≤ A.card at hc
    omega
  intro b hb
  have hzero : ⟪liftVec r x, liftVec r b⟫ = 0 := by
    have hm := lift_mem_block (r := r) hb
    rw [← he] at hm
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
    · rintro _ ⟨a, ha, rfl⟩
      rw [liftVec_inner_eq_one_sub_dist_sq hr (hn x hx) (hn _ (hBX (hAB ha))),
        (Finset.mem_filter.mp ha).2]
      norm_num
    · simp
    · intro u v _ _ hu hv
      rw [inner_add_right, hu, hv, add_zero]
    · intro a u _ hu
      rw [real_inner_smul_right, hu, mul_zero]
  rw [liftVec_inner_eq_one_sub_dist_sq hr (hn x hx) (hn b (hBX hb))] at hzero
  nlinarith [dist_nonneg (x := x) (y := b)]

private lemma no_large_low_rank {r : ℝ} {X I B : Finset (Space 7)}
    (hIX : I ⊆ X) (hI : I.card = 3) (hXI : X.card = 17)
    (hBY : B ⊆ X \ I) (hlarge : 9 ≤ B.card)
    (hIshort : ∀ a ∈ I, ∀ b ∈ I, dist a b < 1)
    (hdeg : ∀ a ∈ X, 8 ≤ (X.filter (fun b => dist a b = 1)).card)
    (hn : ∀ b ∈ X, ‖b‖ ^ 2 = r) (hr : r < 1 / 2)
    (hcross : ∀ a ∈ B, ∀ b ∈ (X \ I) \ B, dist a b = 1)
    (hnj : ¬ ∃ A D : Finset (Space 7), A.Nonempty ∧ D.Nonempty ∧ Disjoint A D ∧ A ∪ D = X ∧
      ∀ a ∈ A, ∀ b ∈ D, dist a b = 1) :
    4 ≤ blockRank r B := by
  by_contra! hRank
  have hBX : B ⊆ X := hBY.trans Finset.sdiff_subset
  have hSize : ((X \ I) \ B).card ≤ 5 := by
    rw [Finset.card_sdiff_of_subset hBY, Finset.card_sdiff_of_subset hIX, hXI, hI]
    omega
  have hAll (x : Space 7) (hx : x ∈ I) : ∀ b ∈ B, dist x b = 1 := by
    apply full_contacts hBX hr hn (hIX hx) (by omega)
    have hsub : X.filter (fun b => dist x b = 1) ⊆
        B.filter (fun b => dist x b = 1) ∪ ((X \ I) \ B) := by
      intro y hy
      obtain ⟨hyX, hxy⟩ := Finset.mem_filter.mp hy
      by_cases hyB : y ∈ B
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyB, hxy⟩)
      · have hyI : y ∉ I := fun h => (hIshort x hx y h).ne hxy
        exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hyX, hyI⟩, hyB⟩)
    have hh := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hd := hdeg x (hIX hx)
    omega
  apply hnj
  refine ⟨B, X \ B, Finset.card_pos.mp (by omega), Finset.card_pos.mp ?_,
    Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hBX, ?_⟩
  · rw [Finset.card_sdiff_of_subset hBX, hXI]
    have h := Finset.card_le_card hBY
    rw [Finset.card_sdiff_of_subset hIX, hXI, hI] at h
    omega
  · intro a ha b hb
    obtain ⟨hbX, hbB⟩ := Finset.mem_sdiff.mp hb
    by_cases hbI : b ∈ I
    · rw [dist_comm]
      exact hAll b hbI a ha
    · exact hcross a ha b (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hbX, hbI⟩, hbB⟩)

private lemma rank_model {r : ℝ} {B : Finset (Space 7)} {d : ℕ}
    (hr : r < 1 / 2) (hn : ∀ b ∈ B, ‖b‖ ^ 2 = r)
    (hne : B.Nonempty) (hk : blockRank r B = d + 1) :
    ∃ s : ℝ, ∃ f : Space 7 → Space d, 0 ≤ s ∧ s ≤ r ∧
      (∀ b ∈ B, ‖f b‖ ^ 2 = s) ∧
      ∀ a ∈ B, ∀ b ∈ B, dist (f a) (f b) = dist a b := by
  let U := blockSpan r B
  let h : U →ₗ[ℝ] ℝ := ((innerSL ℝ (eLast 7)).toLinearMap).comp U.subtype
  let D := h.ker
  let u (b : Space 7) (hb : b ∈ B) : U := ⟨liftVec r b, lift_mem_block hb⟩
  have hh (b) (hb : b ∈ B) : h (u b hb) = Real.sqrt (1 - 2 * r) := by
    change ⟪eLast 7, liftVec r b⟫ = _
    rw [real_inner_comm, liftVec_inner_eLast]
  obtain ⟨b, hb⟩ := hne
  have ht : 0 < Real.sqrt (1 - 2 * r) := Real.sqrt_pos.mpr (by linarith)
  have hsurj : Function.Surjective h := by
    intro y
    refine ⟨(y / Real.sqrt (1 - 2 * r)) • u b hb, ?_⟩
    rw [map_smul, hh b hb, smul_eq_mul, div_mul_cancel₀ _ ht.ne']
  have hD : Module.finrank ℝ D = d := by
    have heq := h.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at heq
    change 1 + Module.finrank ℝ D = blockRank r B at heq
    omega
  let c : U := u b hb - D.starProjection (u b hb)
  have hcD : c ∈ Dᗮ := D.sub_starProjection_mem_orthogonal (u b hb)
  have hc : h c = Real.sqrt (1 - 2 * r) := by
    have hz : h (D.starProjection (u b hb)) = 0 :=
      (D.orthogonalProjectionOnto (u b hb)).2
    rw [show c = _ from rfl, map_sub, hh b hb, hz, sub_zero]
  have hc_sq : 1 - 2 * r ≤ ‖c‖ ^ 2 := by
    have he : ‖eLast 7‖ = 1 := by simp [eLast]
    have hle := real_inner_le_norm (eLast 7) (c : Space 8)
    change ⟪eLast 7, (c : Space 8)⟫ ≤ ‖eLast 7‖ * ‖c‖ at hle
    rw [he, one_mul, show ⟪eLast 7, (c : Space 8)⟫ = h c from rfl, hc] at hle
    nlinarith [Real.sq_sqrt (show 0 ≤ 1 - 2 * r by linarith), norm_nonneg c]
  have huD (a) (ha : a ∈ B) : u a ha - c ∈ D := by
    change h (u a ha - c) = 0
    rw [map_sub, hh a ha, hc, sub_self]
  let w (a) (ha : a ∈ B) : D := ⟨u a ha - c, huD a ha⟩
  have hw_sq (a) (ha : a ∈ B) : ‖w a ha‖ ^ 2 = 1 - ‖c‖ ^ 2 := by
    have ho := (Submodule.mem_orthogonal _ _).mp hcD _ (huD a ha)
    have he : (w a ha : U) + c = u a ha := sub_add_cancel _ _
    have hh := norm_add_sq_real (w a ha : U) c
    rw [he, ho, mul_zero, add_zero] at hh
    change ‖liftVec r a‖ ^ 2 = ‖w a ha‖ ^ 2 + ‖c‖ ^ 2 at hh
    rw [liftVec_norm_sq hr (hn a ha)] at hh
    linarith
  let e := ((stdOrthonormalBasis ℝ D).reindex (finCongr hD)).repr
  let f (a : Space 7) : Space d :=
    if ha : a ∈ B then (Real.sqrt 2)⁻¹ • e (w a ha) else 0
  have hsq : ((Real.sqrt 2)⁻¹) ^ 2 = (1 : ℝ) / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hf (a) (ha : a ∈ B) : ‖f a‖ ^ 2 = (1 - ‖c‖ ^ 2) / 2 := by
    change ‖(if h : a ∈ B then (Real.sqrt 2)⁻¹ • e (w a h) else 0)‖ ^ 2 = _
    rw [dif_pos ha, norm_smul, e.norm_map, mul_pow,
      Real.norm_eq_abs, sq_abs, hsq, hw_sq a ha]
    ring
  refine ⟨(1 - ‖c‖ ^ 2) / 2, f, ?_, by linarith, hf, ?_⟩
  · rw [← hf b hb]
    positivity
  · intro a ha a' ha'
    have hl : ‖liftVec r a - liftVec r a'‖ ^ 2 = 2 * dist a a' ^ 2 := by
      rw [norm_sub_sq_real, liftVec_norm_sq hr (hn a ha), liftVec_norm_sq hr (hn a' ha'),
        liftVec_inner_eq_one_sub_dist_sq hr (hn a ha) (hn a' ha')]
      ring
    have he : dist (f a) (f a') ^ 2 = dist a a' ^ 2 := by
      rw [dist_eq_norm (f a) (f a')]
      change ‖(if h : a ∈ B then (Real.sqrt 2)⁻¹ • e (w a h) else 0) -
        (if h : a' ∈ B then (Real.sqrt 2)⁻¹ • e (w a' h) else 0)‖ ^ 2 = _
      rw [dif_pos ha, dif_pos ha', ← smul_sub, ← e.map_sub, norm_smul, e.norm_map, mul_pow, Real.norm_eq_abs, sq_abs, hsq]
      change (1 / 2 : ℝ) * ‖(liftVec r a - (c : Space 8)) -
        (liftVec r a' - (c : Space 8))‖ ^ 2 = _
      rw [sub_sub_sub_cancel_right, hl]
      ring
    nlinarith [dist_nonneg (x := f a) (y := f a'), dist_nonneg (x := a) (y := a')]

private lemma block_deg_le_two {r : ℝ} {B : Finset (Space 7)}
    (hr : r < 1 / 2) (hn : ∀ b ∈ B, ‖b‖ ^ 2 = r) (hB : blockRank r B ≤ 3) :
    ∀ b ∈ B, (B.filter (fun y => dist b y = 1)).card ≤ 2 := by
  intro b hb
  by_contra! hd
  have he := full_contacts Subset.rfl hr hn hb hB (by omega) b hb
  simpa using he

private def UnitClique (K : Finset (Space 7)) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, a ≠ b → dist a b = 1

private lemma unitClique_union {A B : Finset (Space 7)}
    (hA : UnitClique A) (hB : UnitClique B)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, dist a b = 1) : UnitClique (A ∪ B) := by
  intro x hx y hy hxy
  rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
  · exact hA x hx y hy hxy
  · exact hAB x hx y hy
  · rw [dist_comm]
    exact hAB y hy x hx
  · exact hB x hx y hy hxy

private lemma noncolorable_has_edge {B : Finset (Space 7)} (h : ¬ SubColorable B 1) :
    ∃ K ⊆ B, K.card = 2 ∧ UnitClique K := by
  by_contra! hc
  apply h
  refine ⟨fun _ => 0, ?_⟩
  intro a b hab
  exfalso
  have hne : a.val ≠ b.val := by
    intro he
    rw [he, dist_self] at hab
    norm_num at hab
  let K : Finset (Space 7) := {a.val, b.val}
  have hK : K ⊆ B := by simp [K, Finset.insert_subset_iff, Finset.singleton_subset_iff, a.2, b.2]
  apply hc K hK (Finset.card_pair hne)
  intro x hx y hy hxy
  simp only [K, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (hxy rfl).elim
  · exact hab
  · rwa [dist_comm]
  · exact (hxy rfl).elim

private lemma short_color {B : Finset (Space 7)}
    (h : ∀ a ∈ B, ∀ b ∈ B, dist a b < 1) : SubColorable B 1 :=
  ⟨fun _ => 0, fun a b hab => ((h a a.2 b b.2).ne hab).elim⟩

private lemma triangle_free_small {B : Finset (Space 7)} {k : ℕ}
    (hk : 3 ≤ k) (hB : B.card ≤ 2 * k + 1)
    (htri : ∀ K ⊆ B, UnitClique K → K.card ≤ 2) : SubColorable B k := by
  by_contra hnc
  obtain ⟨Q, hQB, hQ4, hcrit⟩ := exists_minimal_noncolorable B k hnc
  have hcrit5 : IsCrit Q (k + 1) :=
    ⟨by omega, by simpa using hQ4, by simpa using hcrit⟩
  have hQcard := Finset.card_le_card hQB
  have hQne : Q.Nonempty := Finset.card_pos.mp (by have := crit_card_ge hcrit5; omega)
  obtain ⟨x, hx⟩ := hQne
  let N := Q.filter (fun y => dist x y = 1)
  let R := Q \ (insert x N)
  have hN : N ⊆ Q := Finset.filter_subset _ _
  have hxN : x ∉ N := by simp [N]
  have hin : insert x N ⊆ Q := Finset.insert_subset hx hN
  have hNg := crit_deg_ge (by omega : 2 ≤ k + 1) hcrit5 x hx
  have hNg' : k ≤ N.card := by simpa [N] using hNg
  have hR : R.card ≤ k := by
    dsimp [R]
    rw [Finset.card_sdiff_of_subset hin, Finset.card_insert_of_notMem hxN]
    omega
  have hNR : (insert x N) ∪ R = Q := Finset.union_sdiff_of_subset hin
  have hNs : SubColorable N 1 := by
    refine ⟨fun _ => 0, ?_⟩
    intro a b hab
    exfalso
    have ha := Finset.mem_filter.mp a.2
    have hb := Finset.mem_filter.mp b.2
    have hxa : x ≠ a.1 := by intro he; simpa [he] using ha.2
    have hxb : x ≠ b.1 := by intro he; simpa [he] using hb.2
    have habne : a.1 ≠ b.1 := by intro he; simpa [he] using hab
    let K : Finset (Space 7) := {x, a.1, b.1}
    have hc : K.card = 3 := Finset.card_eq_three.mpr ⟨_, _, _, hxa, hxb, habne, rfl⟩
    have hK : K ⊆ B := by simp [K, Finset.insert_subset_iff, Finset.singleton_subset_iff, hQB hx, hQB ha.1, hQB hb.1]
    have hcl := unitClique_union (A := {x}) (B := {a.1,b.1}) (by simp [UnitClique])
      (by
        intro u hu v hv huv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact (huv rfl).elim
        · exact hab
        · rwa [dist_comm]
        · exact (huv rfl).elim)
      (by
        intro u hu v hv
        rw [Finset.mem_singleton.mp hu]
        rcases Finset.mem_insert.mp hv with he | he
        · rw [he]; exact ha.2
        · rw [Finset.mem_singleton.mp he]; exact hb.2)
    have hset : ({x} : Finset (Space 7)) ∪ {a.1,b.1} = K := by
      ext z
      simp [K, or_left_comm]
    have hh := htri K hK (hset ▸ hcl)
    omega
  have hrest : SubColorable (insert x R) (k - 1) := by
    have hRcol : SubColorable R (k - 1) := by
      by_cases hs : R.card ≤ k - 1
      · exact subColorable_of_card_le hs
      · have hmissing : ¬ UnitClique R := fun h =>
          (by omega : ¬ R.card ≤ 2) (htri R ((Finset.sdiff_subset : R ⊆ Q).trans hQB) h)
        unfold UnitClique at hmissing
        push Not at hmissing
        obtain ⟨a, ha, b, hb, hne, hab⟩ := hmissing
        let P : Finset (Space 7) := {a,b}
        have hP : P ⊆ R := by simp [P, Finset.insert_subset_iff, Finset.singleton_subset_iff, ha, hb]
        have hpc : P.card = 2 := Finset.card_pair hne
        have hc : SubColorable P 1 := by
          refine ⟨fun _ => 0, ?_⟩
          intro u v huv
          have hu := u.2; have hv := v.2
          simp only [P, Finset.mem_insert, Finset.mem_singleton] at hu hv
          change dist u.val v.val = 1 at huv
          rcases hu with he | he <;> rcases hv with he' | he' <;>
            rw [he, he'] at huv
          · simp at huv
          · exact (hab huv).elim
          · rw [dist_comm] at huv; exact (hab huv).elim
          · simp at huv
        have hh : (R \ P).card ≤ k - 2 := by rw [Finset.card_sdiff_of_subset hP, hpc]; omega
        exact subColorable_le (by omega) (subColorable_join (Finset.union_sdiff_of_subset hP) hc
          (subColorable_of_card_le hh))
    obtain ⟨c, hc⟩ := (subColorable_iff_ext (by omega : 1 ≤ k - 1)).mp hRcol
    apply (subColorable_iff_ext (by omega : 1 ≤ k - 1)).mpr
    refine ⟨c, ?_⟩
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | ha <;> rcases Finset.mem_insert.mp hb with rfl | hb
    · simp at hab
    · exact ((Finset.mem_sdiff.mp hb).2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp hb).1, hab⟩))).elim
    · rw [dist_comm] at hab
      exact ((Finset.mem_sdiff.mp ha).2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp ha).1, hab⟩))).elim
    · exact hc a ha b hb hab
  exact hQ4 (subColorable_le (by omega) (subColorable_join (by rw [Finset.insert_union, Finset.union_comm R N, ← Finset.insert_union, hNR])
    hrest hNs))

private lemma k4_free_small {B : Finset (Space 7)} {k : ℕ}
    (hk : k = 4 ∨ k = 5) (hB : B.card ≤ 2 * k)
    (hcl : ∀ K ⊆ B, UnitClique K → K.card ≤ 3) : SubColorable B k := by
  by_contra hnc
  obtain ⟨Q, hQB, hQ, hdel⟩ := exists_minimal_noncolorable B k hnc
  have hcrit : IsCrit Q (k + 1) := by
    refine ⟨by omega, ?_, ?_⟩ <;> simpa
  have hQcard := Finset.card_le_card hQB
  obtain ⟨A, D, hA, hD, hdisj, hu, hAD⟩ :=
    gallai_split (by omega) (by omega) hcrit
  obtain ⟨a, b, hab, ha, hb⟩ := crit_join_split hcrit hA hD hdisj hu hAD
  have hAQ : A ⊆ Q := hu ▸ Finset.subset_union_left
  have hDQ : D ⊆ Q := hu ▸ Finset.subset_union_right
  have ha1 := ha.1
  have hb1 := hb.1
  have hsmall {U V : Finset (Space 7)} (hUQ : U ⊆ Q) (hVQ : V ⊆ Q)
      (hV : V.Nonempty) (hUV : ∀ u ∈ U, ∀ v ∈ V, dist u v = 1)
      (hUcard : U.card ≤ 2 * k - 1) (hc : IsCrit U k) : False := by
    obtain ⟨v, hv⟩ := hV
    apply hc.2.1
    have hk3 : 3 ≤ k - 1 := by omega
    apply triangle_free_small hk3 (by omega)
    intro K hKU hK
    have hnv : v ∉ K := fun hvK => by simpa using hUV v (hKU hvK) v hv
    have hq := hcl (K ∪ {v}) (Finset.union_subset (hKU.trans (hUQ.trans hQB))
      (by simp [hQB (hVQ hv)]))
      (unitClique_union hK (by simp [UnitClique]) (fun u hu w hw => by
        rw [Finset.mem_singleton.mp hw]; exact hUV u (hKU hu) v hv))
    rw [Finset.union_singleton, Finset.card_insert_of_notMem hnv] at hq
    omega
  have hsum : A.card + D.card ≤ 2 * k := by
    rw [← Finset.card_union_of_disjoint hdisj, hu]
    omega
  by_cases h1 : a = 1
  · have hbk : b = k := by omega
    exact hsmall hDQ hAQ hA (fun u hu v hv => by rw [dist_comm]; exact hAD v hv u hu)
      (by have := hA.card_pos; omega) (hbk ▸ hb)
  by_cases h2 : b = 1
  · have hak : a = k := by omega
    exact hsmall hAQ hDQ hD hAD (by have := hD.card_pos; omega) (hak ▸ ha)
  obtain ⟨P, hPA, hP, hPc⟩ := noncolorable_has_edge
    (fun h => ha.2.1 (subColorable_le (by omega) h))
  obtain ⟨R, hRD, hR, hRc⟩ := noncolorable_has_edge
    (fun h => hb.2.1 (subColorable_le (by omega) h))
  have hpr := hcl (P ∪ R) (Finset.union_subset (hPA.trans (hAQ.trans hQB))
    (hRD.trans (hDQ.trans hQB)))
    (unitClique_union hPc hRc (fun p hp z hz => hAD p (hPA hp) z (hRD hz)))
  rw [Finset.card_union_of_disjoint (hdisj.mono hPA hRD), hP, hR] at hpr
  omega

private lemma model_clique_col {r : ℝ} {B K : Finset (Space 7)} {d : ℕ}
    (hr : r < 1 / 2) (hn : ∀ b ∈ B, ‖b‖ ^ 2 = r)
    (hd : ∀ a ∈ B, ∀ b ∈ B, dist a b ≤ 1)
    (hne : B.Nonempty) (hk : blockRank r B = d + 1)
    (hK : K ⊆ B) (hc : K.card = d) (hKc : UnitClique K) :
    SubColorable B (d + 1) := by
  obtain ⟨s, f, _, hs, hf, hfd⟩ := rank_model hr hn hne hk
  have hfi : Set.InjOn f (B : Set (Space 7)) := fun a ha b hb he =>
    dist_eq_zero.mp (by rw [← hfd a ha b hb, he, dist_self])
  apply subColorable_of_isom_image f hfd
  apply (subColorable_iff_ext (by omega : 1 ≤ d + 1)).mpr
  refine color_of_large_clique (X := B.image f) (K := K.image f) (hs.trans_lt hr)
    (Finset.image_subset_image hK) ?_ ?_ ?_ ?_
  · rwa [Finset.card_image_of_injOn (hfi.mono hK)]
  · intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    exact hf a ha
  · intro z hz y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    rw [hfd a ha b hb]
    exact hd a ha b hb
  · intro z hz y hy hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    rw [hfd a (hK ha) b (hK hb)]
    exact hKc a ha b hb (fun h => hne (congrArg f h))

private lemma low_rank_col {r : ℝ} {B : Finset (Space 7)} (hr : r < 1 / 2)
    (hn : ∀ b ∈ B, ‖b‖ ^ 2 = r) (hd : ∀ a ∈ B, ∀ b ∈ B, dist a b ≤ 1)
    (hB : B.card ≤ 9) (hk : blockRank r B ≤ 4) : SubColorable B (blockRank r B) := by
  have hp := blockRank_ge hr hn
  by_cases h3 : blockRank r B ≤ 2
  · exact subColorable_of_card_le (by omega)
  by_cases h4 : blockRank r B = 3
  · rw [h4]
    exact subColorable_of_deg_le 2 B (block_deg_le_two hr hn (by omega))
  have h4' : blockRank r B = 4 := by omega
  by_cases hc : ∃ K ⊆ B, K.card = 3 ∧ UnitClique K
  · obtain ⟨K, hK, hKc, hKcl⟩ := hc
    have hne : B.Nonempty := (Finset.card_pos.mp (by omega : 0 < K.card)).mono hK
    rw [h4']
    exact model_clique_col hr hn hd hne h4' hK hKc hKcl
  · rw [h4']
    apply triangle_free_small (by omega) (by omega)
    intro K hK hKc
    by_contra! hgt
    obtain ⟨L, hL, hcL⟩ := Finset.exists_subset_card_eq (show 3 ≤ K.card by omega)
    exact hc ⟨L, hL.trans hK, hcL, fun x hx y hy => hKc x (hL hx) y (hL hy)⟩

private lemma rank_five_col {r : ℝ} {B : Finset (Space 7)}
    (hr : r < 1 / 2) (hn : ∀ b ∈ B, ‖b‖ ^ 2 = r)
    (hd : ∀ a ∈ B, ∀ b ∈ B, dist a b ≤ 1)
    (hk : blockRank r B ≤ 5) (hB : B.card ≤ 11) : SubColorable B 5 := by
  by_cases hk3 : blockRank r B ≤ 3
  · exact subColorable_le (by omega) (subColorable_of_deg_le 2 B (block_deg_le_two hr hn hk3))
  by_cases hEmpty : B = ∅
  · exact subColorable_of_card_le (by simp [hEmpty])
  have hne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
  by_cases hk4 : blockRank r B = 4
  · by_cases hc : ∃ K ⊆ B, K.card = 3 ∧ UnitClique K
    · obtain ⟨K, hK, hKc, hKcl⟩ := hc
      exact subColorable_le (by omega) (model_clique_col hr hn hd hne hk4 hK hKc hKcl)
    · apply triangle_free_small (by omega) (by omega)
      intro K hK hKc
      by_contra! hgt
      obtain ⟨L, hL, hcL⟩ := Finset.exists_subset_card_eq (show 3 ≤ K.card by omega)
      exact hc ⟨L, hL.trans hK, hcL, fun x hx y hy => hKc x (hL hx) y (hL hy)⟩
  have hrank : blockRank r B = 5 := by omega
  obtain ⟨s, f, _, hs, hf, hfd⟩ := rank_model hr hn hne (d := 4) hrank
  have hfi : Set.InjOn f (B : Set (Space 7)) := fun a ha b hb he =>
    dist_eq_zero.mp (by rw [← hfd a ha b hb, he, dist_self])
  by_cases hcl : ∃ K ⊆ B, K.card = 4 ∧ UnitClique K
  · obtain ⟨K, hK, hc, hKc⟩ := hcl
    exact model_clique_col hr hn hd hne hrank hK hc hKc
  have hsmall (K) (hK : K ⊆ B) (hc : UnitClique K) : K.card ≤ 3 := by
    by_contra! hgt
    obtain ⟨L, hL, hLc⟩ := Finset.exists_subset_card_eq (show 4 ≤ K.card by omega)
    exact hcl ⟨L, hL.trans hK, hLc, fun a ha b hb => hc a (hL ha) b (hL hb)⟩
  by_cases h10 : B.card ≤ 10
  · exact k4_free_small (Or.inr rfl) h10 hsmall
  have hshort : ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ dist a b < 1 ∧ dist a c < 1 ∧ dist b c < 1 := by
    by_contra hnot
    have hle := rosenfeld_no_indep3_card_le (X := B.image f) (hs.trans_lt hr)
      (fun z hz => by obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz; exact hf a ha) (by
        intro x hx y hy z hz h12 h13 h23
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
        rw [hfd a ha b hb, hfd a ha c hc, hfd b hb c hc]
        by_contra! hh
        exact hnot ⟨a, ha, b, hb, c, hc, (fun h => h12 (congrArg f h)),
          (fun h => h13 (congrArg f h)), (fun h => h23 (congrArg f h)),
          lt_of_le_of_ne (hd a ha b hb) hh.1, lt_of_le_of_ne (hd a ha c hc) hh.2.1,
          lt_of_le_of_ne (hd b hb c hc) hh.2.2⟩)
    rw [Finset.card_image_of_injOn hfi] at hle
    omega
  obtain ⟨a, ha, b, hb, c, hc, h12, h13, h23, hab, hac, hbc⟩ := hshort
  let J : Finset (Space 7) := {a,b,c}
  have hJ : J ⊆ B := by simp [J, Finset.insert_subset_iff, Finset.singleton_subset_iff, ha, hb, hc]
  have hJc : J.card = 3 := Finset.card_eq_three.mpr ⟨a, b, c, h12, h13, h23, rfl⟩
  have hJcol : SubColorable J 1 := by
    apply short_color
    intro x hx y hy
    simp only [J, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact hab | exact hac | exact hbc | rwa [dist_comm] | simp
  have h4 : SubColorable (B \ J) 4 :=
    k4_free_small (Or.inl rfl) (by rw [Finset.card_sdiff_of_subset hJ, hJc]; omega)
      (fun K hK => hsmall K (hK.trans Finset.sdiff_subset))
  exact subColorable_join (Finset.union_sdiff_of_subset hJ) hJcol h4

private lemma clique_card_le_colors {B : Finset (Space 7)} {k : ℕ}
    (hB : UnitClique B) (hc : SubColorable B k) : B.card ≤ k := by
  obtain ⟨c, hc⟩ := hc
  have hh : Function.Injective c := by
    intro a b he
    by_contra hn
    exact hc a b (hB a a.2 b b.2 (fun h => hn (Subtype.ext h))) he
  simpa using Fintype.card_le_of_injective c hh

private lemma crit_is_clique {Q : Finset (Space 7)} {k : ℕ} (hc : IsCrit Q k)
    {K : Finset (Space 7)} (hK : K ⊆ Q) (hk : K.card = k) (hcl : UnitClique K) :
    Q = K := by
  by_contra hne
  have hs : K ⊂ Q := Finset.ssubset_iff_subset_ne.mpr ⟨hK, Ne.symm hne⟩
  have h := clique_card_le_colors hcl (hc.2.2 K hs)
  have := hc.1
  omega

private lemma crit_has_clique_small {Q : Finset (Space 7)} {k : ℕ}
    (hc : IsCrit Q k) (hQ : Q.card ≤ k + 1) : Q.card = k ∧ UnitClique Q := by
  induction k using Nat.strong_induction_on generalizing Q with
  | h k ih =>
    have hk := hc.1
    have hcq := crit_card_ge hc
    by_cases h1 : k = 1
    · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
      have hh := crit_is_clique hc (K := {x}) (Finset.singleton_subset_iff.mpr hx)
        (by simp [h1]) (by simp [UnitClique])
      simp [hh, h1, UnitClique]
    by_cases h2 : k = 2
    · obtain ⟨K, hK, hKc, hcl⟩ := noncolorable_has_edge (by simpa [h2] using hc.2.1)
      have hh := crit_is_clique hc hK (hKc.trans h2.symm) hcl
      exact ⟨hh.symm ▸ (hKc.trans h2.symm), hh.symm ▸ hcl⟩
    obtain ⟨A, B, hA, hB, hdisj, hU, hAB⟩ :=
      gallai_split (by omega) (by omega) hc
    obtain ⟨a, b, hab, ha, hb⟩ := crit_join_split hc hA hB hdisj hU hAB
    have hsum : A.card + B.card ≤ k + 1 := by rwa [← Finset.card_union_of_disjoint hdisj, hU]
    have ha' := crit_card_ge ha
    have hb' := crit_card_ge hb
    obtain ⟨hAc, hAcl⟩ := ih a (by have := hb.1; omega) ha (by omega)
    obtain ⟨hBc, hBcl⟩ := ih b (by have := ha.1; omega) hb (by omega)
    rw [← hU, Finset.card_union_of_disjoint hdisj, hAc, hBc, hab]
    exact ⟨rfl, unitClique_union hAcl hBcl hAB⟩

private lemma crit_rank_ge {r : ℝ} {Q : Finset (Space 7)} {k : ℕ}
    (hr : r < 1 / 2) (hn : ∀ b ∈ Q, ‖b‖ ^ 2 = r)
    (hd : ∀ a ∈ Q, ∀ b ∈ Q, dist a b ≤ 1)
    (hQ : Q.card ≤ 9) (hc : IsCrit Q k) (hk : k ≤ 5) : k ≤ blockRank r Q := by
  by_contra! hg
  exact hc.2.1 (subColorable_le (by omega) (low_rank_col hr hn hd hQ (by omega)))

private lemma crit_deg_eq_two {r : ℝ} {Q : Finset (Space 7)}
    (hr : r < 1 / 2) (hn : ∀ b ∈ Q, ‖b‖ ^ 2 = r)
    (hk : blockRank r Q ≤ 3) (hc : IsCrit Q 3) :
    ∀ x ∈ Q, (Q.filter (fun y => dist x y = 1)).card = 2 := by
  intro x hx
  have hlo := crit_deg_ge (by decide +kernel : 2 ≤ 3) hc x hx
  have hhi := block_deg_le_two hr hn hk x hx
  omega

private lemma critical_polar_small {r : ℝ} {Q : Finset (Space 7)} {k : ℕ}
    (hr : r < 1 / 2) (hn : ∀ b ∈ Q, ‖b‖ ^ 2 = r)
    (hd : ∀ a ∈ Q, ∀ b ∈ Q, dist a b ≤ 1)
    (hc : IsCrit Q k) (hQ : Q.card ≤ 7) (hk : k ≤ 5) (hRank : blockRank r Q ≤ k) :
    blockRank r Q = k ∧ IsConePolar r Q := by
  induction k using Nat.strong_induction_on generalizing Q with
  | h k ih =>
    have hkpos := hc.1
    have hqc := crit_card_ge hc
    have hrank : blockRank r Q = k := le_antisymm hRank (crit_rank_ge hr hn hd (by omega) hc hk)
    refine ⟨hrank, ?_⟩
    by_cases hshort : Q.card ≤ k + 1
    · exact (clique_lift_dim_and_conePolar hr hn (crit_has_clique_small hc hshort).2).2
    by_cases h3 : k = 3
    · rw [h3] at hc hRank
      have hd2 := crit_deg_eq_two hr hn hRank hc
      by_cases h5 : Q.card = 5
      · obtain ⟨f, hfi, hfQ, he, hne⟩ := exists_c5_of_crit3_card5 h5 hd hd2 hc
        rw [← hfQ]
        refine (c5_lift_dim_ge_three_and_conePolar hr hfi
          (fun i => hn _ (hfQ ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))) he hne ?_).2
        rw [hfQ]
        exact hRank
      have h7 : Q.card = 7 := by
        by_contra h7
        exact crit3_deg2_card_ne_six (by omega) hd2 hc
      obtain ⟨f, hfi, hfQ, he, hn2, hn3⟩ := exists_c7_of_crit3_card7 h7 hd hd2 hc
      rw [← hfQ]
      refine (c7_lift_dim_ge_three_and_conePolar hr hfi
        (fun i => hn _ (hfQ ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))) he hn2 hn3 ?_).2
      rw [hfQ]
      exact hRank
    have h4 : 4 ≤ k := by
      have hp := blockRank_ge hr hn
      omega
    by_cases hg : Q.card ≤ 2 * k - 2
    · obtain ⟨A, B, hA, hB, hdisj, hU, hAB⟩ :=
        gallai_split (by omega) hg hc
      obtain ⟨a, b, hab, ha, hb⟩ := crit_join_split hc hA hB hdisj hU hAB
      have haQ : A ⊆ Q := hU ▸ Finset.subset_union_left
      have hbQ : B ⊆ Q := hU ▸ Finset.subset_union_right
      have hnA x hx := hn x (haQ hx)
      have hnB x hx := hn x (hbQ hx)
      have hdA x hx y hy := hd x (haQ hx) y (haQ hy)
      have hdB x hx y hy := hd x (hbQ hx) y (hbQ hy)
      have hca := Finset.card_le_card haQ
      have hcb := Finset.card_le_card hbQ
      have hra := crit_rank_ge hr hnA hdA (by omega) ha (by have := hb.1; omega)
      have hrb := crit_rank_ge hr hnB hdB (by omega) hb (by have := ha.1; omega)
      have hrs := lift_dim_join hr hnA hnB hAB
      change blockRank r (A ∪ B) = blockRank r A + blockRank r B at hrs
      rw [hU, hrank] at hrs
      have hpa := (ih a (by have := hb.1; omega) hnA hdA ha (by omega)
        (by omega) (by omega)).2
      have hpb := (ih b (by have := ha.1; omega) hnB hdB hb (by omega)
        (by omega) (by omega)).2
      exact hU ▸ isConePolar_join hr hnA hnB hAB hpa hpb
    have hk4 : k = 4 := by omega
    have hrank4 := hrank.trans hk4
    rw [hk4] at hc
    have hc7 : Q.card = 7 := by omega
    obtain ⟨s, f, hs0, hs, hfn, hfd⟩ := rank_model hr hn (Finset.card_pos.mp (by omega))
      (d := 3) hrank4
    obtain ⟨v, hv, he03, he04, he06, he13, he15, he16, he24, he25, he26, he34, he35, he45,
      hn05, hn14, hn23, hn36, hn46, hn56⟩ :=
      exists_mk3_of_crit4_card7_sphere3 hd (Subset.rfl : Q ⊆ Q) hc7 hc
        ⟨s, f, hs0, hs.trans_lt hr, hfn, hfd⟩
    let M : Finset (Space 7) := Finset.univ.image v
    have hMQ : M ⊆ Q := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact hv i
    have hM := blockRank_mono (r := r) hMQ
    have hp := mk3_lift_dim_and_conePolar hr (fun i => hn _ (hv i))
      he03 he04 he06 he13 he15 he16 he24 he25 he26 he34 he35 he45
      hn05 hn14 hn23 hn36 hn46 hn56 (hM.trans hrank4.le)
    have he : blockSpan r M = blockSpan r Q :=
      Submodule.eq_of_le_of_finrank_le (Submodule.span_mono (Set.image_mono hMQ))
        (by change blockRank r Q ≤ blockRank r M; rw [hrank4]; exact hp.1.ge)
    unfold IsConePolar at hp ⊢
    intro w hw hwQ
    have hw' : w ∈ blockSpan r M := by rw [he]; exact hw
    exact hp.2 w hw' (fun x hx => hwQ x (hMQ hx))

private lemma adjacent_c5_contacts {r : ℝ} {A : Finset (Space 7)} {x : Space 7}
    {f : Fin 5 → Space 7} (hr : r < 1 / 2) (hx : ‖x‖ ^ 2 = r)
    (hfA : Finset.univ.image f = A) (hfi : Function.Injective f)
    (hn : ∀ a ∈ A, ‖a‖ ^ 2 = r) (hd : ∀ a ∈ A, dist x a ≤ 1)
    (he : ∀ i : Fin 5, dist (f i) (f (i + 1)) = 1)
    (hne : ∀ i : Fin 5, dist (f i) (f (i + 2)) < 1)
    (hrk : blockRank r A ≤ 3) (h0 : dist x (f 0) = 1) (h1 : dist x (f 1) = 1) :
    ∀ a ∈ A, dist x a = 1 := by
  let u (i : Fin 5) := liftVec r (f i)
  let w := liftVec r x
  have hf (i : Fin 5) : f i ∈ A := hfA ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)
  have hu (i) : ‖u i‖ ^ 2 = 1 := liftVec_norm_sq hr (hn _ (hf i))
  have hh (i j) : ⟪u i, u j⟫ = 1 - dist (f i) (f j) ^ 2 :=
    liftVec_inner_eq_one_sub_dist_sq hr (hn _ (hf i)) (hn _ (hf j))
  have hw (i) : ⟪w, u i⟫ = 1 - dist x (f i) ^ 2 :=
    liftVec_inner_eq_one_sub_dist_sq hr hx (hn _ (hf i))
  have ho (i) : ⟪u i, u (i + 1)⟫ = 0 := by rw [hh, he]; norm_num
  have hp (i) : 0 < ⟪u i, u (i + 2)⟫ := by
    rw [hh]
    nlinarith [hne i, dist_nonneg (x := f i) (y := f (i + 2))]
  let a := ⟪u 0, u 2⟫
  let v := u 2 - a • u 0
  have ha : 0 < a := hp 0
  have hw0 : ⟪w, u 0⟫ = 0 := by rw [hw, h0]; norm_num
  have hw1 : ⟪w, u 1⟫ = 0 := by rw [hw, h1]; norm_num
  have hv0 : ⟪v, u 0⟫ = 0 := by
    rw [show v = _ from rfl, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu]
    rw [real_inner_comm (u 0) (u 2)]
    dsimp [a]
    ring
  have hv1 : ⟪v, u 1⟫ = 0 := by
    have e01 : ⟪u 0, u 1⟫ = 0 := ho 0
    have e12 : ⟪u 1, u 2⟫ = 0 := ho 1
    rw [show v = _ from rfl, inner_sub_left, real_inner_smul_left, e01,
      real_inner_comm (u 1) (u 2), e12]
    ring
  let P : Finset (Space 7) := {f 0, f 1, f 2}
  have hPA : P ⊆ A := by simp [P, Finset.insert_subset_iff, Finset.singleton_subset_iff, hf]
  have hPc : P.card = 3 := Finset.card_eq_three.mpr ⟨_, _, _,
    fun h => (by decide +kernel : (0 : Fin 5) ≠ 1) (hfi h),
    fun h => (by decide +kernel : (0 : Fin 5) ≠ 2) (hfi h),
    fun h => (by decide +kernel : (1 : Fin 5) ≠ 2) (hfi h), rfl⟩
  have hp3 := blockRank_ge hr (B := P) (fun z hz => hn _ (hPA hz))
  rw [hPc] at hp3
  have hspan : blockSpan r P = blockSpan r A :=
    Submodule.eq_of_le_of_finrank_le (Submodule.span_mono (Set.image_mono hPA))
      (by change blockRank r A ≤ blockRank r P; omega)
  have hvne : v ≠ 0 := by
    intro hv
    have hv' : u 2 = a • u 0 := sub_eq_zero.mp hv
    have ht : a = 1 := by
      have hz := congrArg (fun z : Space 8 => ⟪z, eLast 7⟫) hv'
      change ⟪liftVec r (f 2), eLast 7⟫ = ⟪a • liftVec r (f 0), eLast 7⟫ at hz
      rw [real_inner_smul_left, liftVec_inner_eLast, liftVec_inner_eLast] at hz
      have ht0 : Real.sqrt (1 - 2 * r) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      apply mul_right_cancel₀ ht0
      simpa using hz.symm
    rw [ht, one_smul] at hv'
    exact (by decide +kernel : (2 : Fin 5) ≠ 0) (hfi (lift_injective r hv'))
  have hvv : 0 < ⟪v,v⟫ := real_inner_self_pos.mpr hvne
  let t := ⟪w,v⟫ / ⟪v,v⟫
  have hdot (z) (hz : z ∈ blockSpan r P) : ⟪w,z⟫ = t * ⟪v,z⟫ := by
    have ht : ⟪w,v⟫ = t * ⟪v,v⟫ := (div_mul_cancel₀ _ hvv.ne').symm
    have hu2 : u 2 = v + a • u 0 := by simp [v]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨p, hpP, rfl⟩
      simp only [P, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hpP
      rcases hpP with rfl | rfl | rfl
      · change ⟪w,u 0⟫ = t * ⟪v,u 0⟫
        rw [hw0, hv0, mul_zero]
      · change ⟪w,u 1⟫ = t * ⟪v,u 1⟫
        rw [hw1, hv1, mul_zero]
      · change ⟪w,u 2⟫ = t * ⟪v,u 2⟫
        rw [hu2, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          hw0, hv0, mul_zero, add_zero, add_zero]
        exact ht
    · simp
    · intro z y _ _ hz hy
      rw [inner_add_right, inner_add_right, hz, hy]
      ring
    · intro b z _ hz
      rw [real_inner_smul_right, real_inner_smul_right, hz]
      ring
  have hzA (i) : u i ∈ blockSpan r P := hspan.symm ▸ lift_mem_block (hf i)
  have h4pos : 0 < ⟪v, u 4⟫ := by
    have e40 : ⟪u 4, u 0⟫ = 0 := ho 4
    rw [show v = _ from rfl, inner_sub_left, real_inner_smul_left,
      real_inner_comm (u 4) (u 0), e40, mul_zero, sub_zero]
    exact hp 2
  have h3neg : ⟪v, u 3⟫ < 0 := by
    have e23 : ⟪u 2, u 3⟫ = 0 := ho 2
    have h30 : 0 < ⟪u 3, u 0⟫ := hp 3
    rw [show v = _ from rfl, inner_sub_left, real_inner_smul_left, e23,
      real_inner_comm (u 3) (u 0), zero_sub]
    exact neg_neg_of_pos (mul_pos ha h30)
  have hnon (i : Fin 5) : 0 ≤ t * ⟪v,u i⟫ := by
    rw [← hdot _ (hzA i), hw]
    nlinarith [hd _ (hf i), dist_nonneg (x := x) (y := f i)]
  have ht0 : t = 0 := le_antisymm
    (nonpos_of_mul_nonneg_left (hnon 3) h3neg)
    (nonneg_of_mul_nonneg_left (hnon 4) h4pos)
  intro z hz
  rw [← hfA] at hz
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
  have h := hdot _ (hzA i)
  rw [ht0, zero_mul, hw] at h
  nlinarith [dist_nonneg (x := x) (y := f i)]

private lemma c5_no_active_contact {r : ℝ} {X A : Finset (Space 7)} {x : Space 7}
    {f : Fin 5 → Space 7} (hr : r < 1 / 2) (hx : x ∈ X) (hxA : x ∉ A)
    (hAX : A ⊆ X) (hfA : Finset.univ.image f = A) (hfi : Function.Injective f)
    (hn : ∀ y ∈ X, ‖y‖ ^ 2 = r) (hd : ∀ a ∈ X, ∀ b ∈ X, dist a b ≤ 1)
    (he : ∀ i : Fin 5, dist (f i) (f (i + 1)) = 1)
    (hne : ∀ i : Fin 5, dist (f i) (f (i + 2)) < 1)
    (hrk : blockRank r A ≤ 3) (hactive : ∃ a ∈ A, dist x a < 1)
    (hout : ∀ a ∈ A, ∀ b ∈ X \ A, dist x b = 1 → dist a b = 1) :
    ∃ a ∈ A, ∀ b ∈ X, dist x b = 1 → dist a b = 1 := by
  let Z := (Finset.univ : Finset (Fin 5)).filter (fun i => dist x (f i) = 1)
  have hf (i : Fin 5) : f i ∈ A := hfA ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)
  have hz (i j : Fin 5) (hi : i ∈ Z) (hj : j ∈ Z) : j ≠ i + 1 := by
    rintro rfl
    let g : Fin 5 → Space 7 := fun j => f (i + j)
    have hgA : Finset.univ.image g = A := by
      rw [← hfA]
      ext a
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨i + j, rfl⟩
      · rintro ⟨j, rfl⟩
        exact ⟨j - i, by simp [g, add_comm i]⟩
    have hgi : Function.Injective g := fun _ _ h => add_left_cancel (hfi h)
    have hAll := adjacent_c5_contacts hr (hn x hx) hgA hgi
      (fun a ha => hn a (hAX ha)) (fun a ha => hd x hx a (hAX ha))
      (fun j => by simpa only [g, ← add_assoc] using he (i+j))
      (fun j => by simpa only [g, ← add_assoc] using hne (i+j))
      hrk (by simpa [g] using (Finset.mem_filter.mp hi).2)
      ((Finset.mem_filter.mp hj).2)
    obtain ⟨a, ha, hxa⟩ := hactive
    exact hxa.ne (hAll a ha)
  have hZ : Z.card ≤ 2 := by
    by_contra! hc
    have hfZ : Z.image f = A.filter (fun b => dist x b = 1) := by
      ext a
      simp only [Z, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨hf i, hi⟩
      · rintro ⟨ha, hxa⟩
        rw [← hfA] at ha
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
        exact ⟨i, hxa, rfl⟩
    have hc' : 3 ≤ (A.filter (fun b => dist x b = 1)).card := by
      rw [← hfZ, Finset.card_image_of_injective _ hfi]
      omega
    obtain ⟨a, ha, hxa⟩ := hactive
    exact hxa.ne (full_contacts hAX hr hn hx hrk hc' a ha)
  have hpair : ∃ k : Fin 5, ∀ i ∈ Z, i = k + 1 ∨ k = i + 1 := by
    interval_cases h : Z.card
    · refine ⟨0, ?_⟩
      simp [Finset.card_eq_zero.mp h]
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
      refine ⟨i+1, ?_⟩
      intro j hj
      rw [hi, Finset.mem_singleton] at hj
      exact Or.inr (congrArg (· + 1) hj.symm)
    · obtain ⟨i, j, hij, heq⟩ := Finset.card_eq_two.mp h
      have hex : ∀ p q : Fin 5, q ≠ p + 1 → p ≠ q + 1 →
          ∃ k, (p = k + 1 ∨ k = p + 1) ∧ (q = k + 1 ∨ k = q + 1) := by decide +kernel
      obtain ⟨k, hi, hj⟩ := hex i j (hz i j (by simp [heq]) (by simp [heq]))
        (hz j i (by simp [heq]) (by simp [heq]))
      refine ⟨k, ?_⟩
      intro l hl
      rw [heq, Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact hi
      · exact hj
  obtain ⟨k, hk⟩ := hpair
  refine ⟨f k, hf k, ?_⟩
  intro b hb hxb
  by_cases hbA : b ∈ A
  · rw [← hfA] at hbA
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hbA
    rcases hk i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxb⟩) with hi | hi
    · rw [hi]
      exact he k
    · rw [hi, dist_comm]
      exact he i
  · exact hout _ (hf k) _ (Finset.mem_sdiff.mpr ⟨hb, hbA⟩) hxb


open SimpleGraph

private def ShortGraph (Y : Finset (Space 7)) : SimpleGraph Y where
  Adj x y := x ≠ y ∧ dist x.1 y.1 < 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [_root_.dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def HasNoShortTriangle {d : ℕ} (X : Finset (Space d)) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X,
    a ≠ b → a ≠ c → b ≠ c → dist a b = 1 ∨ dist a c = 1 ∨ dist b c = 1

private def HasSmallOrthogonalBlock {d : ℕ} (X : Finset (Space d)) : Prop :=
  ∃ A B : Finset (Space d), A ⊆ X ∧ B ⊆ X ∧ 1 ≤ A.card ∧ 14 - 5 ≤ A.card ∧
    3 ≤ B.card ∧ HasNoShortTriangle A ∧ HasNoShortTriangle B ∧
    (∀ a ∈ A, ∀ b ∈ B, dist a b = 1) ∧
    (∀ x ∈ X \ B, 3 ≤ (B.filter (fun y => dist x y = 1)).card)



private def IsShortSet {d : ℕ} (I : Finset (Space d)) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, dist x y < 1


private def HasCliqueCycle {d : ℕ} (X : Finset (Space d)) : Prop :=
  ∃ (K : Finset (Space d)) (b : Fin 5 → Space d),
    K ⊆ X ∧ K.card = d - 2 ∧
    (∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1) ∧
    Function.Injective b ∧
    (∀ i : Fin 5, b i ∈ X) ∧
    (∀ i : Fin 5, dist (b i) (b (i + 1)) = 1) ∧
    (∀ i : Fin 5, dist (b i) (b (i + 2)) < 1) ∧
    (∀ x ∈ K, ∀ i : Fin 5, dist x (b i) = 1)

private def IsShortTriple {d : ℕ} (X I : Finset (Space d)) : Prop :=
  I ⊆ X ∧ I.card = 3 ∧ ∀ x ∈ I, ∀ y ∈ I, dist x y < 1

-- A counterexample must satisfy a Tutte obstruction after each short triple
-- is deleted. Both clique sizes and short class sizes are strictly below d.
private structure Residual (r2 : ℝ) (X : Finset (Space 7)) : Prop where
  radius_ge : (1 : ℝ) / 3 ≤ r2
  radius_lt : r2 < (1 : ℝ) / 2
  card_eq : X.card = 17
  norm_sq : ∀ x ∈ X, ‖x‖ ^ 2 = r2
  diam_le : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 1
  degree_bounds : ∀ x ∈ X, 8 ≤ (X.filter (fun y => dist x y = 1)).card ∧
    (X.filter (fun y => dist x y = 1)).card ≤ 14
  no_dominated : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬ (∀ z ∈ X, dist x z = 1 → dist y z = 1)
  small_cliques : ∀ K ⊆ X, (∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1) → K.card < 7
  small_short_sets : ∀ I ⊆ X, IsShortSet I → I.card < 7
  short_triple : ∃ I, IsShortTriple X I
  no_join : ¬ ∃ A B : Finset (Space 7),
    A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = X ∧
      ∀ a ∈ A, ∀ b ∈ B, dist a b = 1
  deletions_colorable : ∀ X' ⊂ X,
    ∃ c : Space 7 → Fin 8, ∀ x ∈ X', ∀ y ∈ X', dist x y = 1 → c x ≠ c y
  no_clique_cycle : ¬ HasCliqueCycle X
  no_small_block : ¬ HasSmallOrthogonalBlock X
  tutte_obstructions : ∀ I, IsShortTriple X I →
    ∃ S : Set ↥(X \ I), (ShortGraph (X \ I)).IsTutteViolator S
  triple_deletions_hard : ∀ I, IsShortTriple X I →
    ¬ ∃ c : Space 7 → Fin 7, ∀ x ∈ X \ I, ∀ y ∈ X \ I, dist x y = 1 → c x ≠ c y

private abbrev Remainder {Y : Finset (Space 7)} (S : Set Y) :=
  ((⊤ : (ShortGraph Y).Subgraph).deleteVerts S).coe

private noncomputable def BlockCost {Y : Finset (Space 7)} (S : Set Y) : ℕ :=
  letI := Fintype.ofFinite (Remainder S).ConnectedComponent
  ∑ C : (Remainder S).ConnectedComponent, min 3 C.supp.ncard

private lemma across_components {Y : Finset (Space 7)} {S : Set Y}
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

private def profiles0 : List (List ℕ) :=
  [[2, 3, 9], [2, 5, 7], [3, 11], [5, 9], [7, 7]]

private def RemainingCase (s : ℕ) (profiles : List (List ℕ)) : Prop :=
  ∀ (r2 : ℝ) (X I : Finset (Space 7)), Residual r2 X → IsShortTriple X I →
    ∀ S : Set ↥(X \ I), (ShortGraph (X \ I)).IsTutteViolator S → S.ncard = s →
      ∀ l ∈ profiles,
        (l : Multiset ℕ) = (letI := Fintype.ofFinite (Remainder S).ConnectedComponent;
          (Finset.univ :
          Finset (Remainder S).ConnectedComponent).val.map (fun C => C.supp.ncard)) → False

private def LocalTarget : Prop := RemainingCase 0 profiles0


private def Cross (A B : Finset (Space 7)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, dist a b = 1

private lemma Cross.symm {A B : Finset (Space 7)} (h : Cross A B) : Cross B A :=
  fun b hb a ha => by rw [_root_.dist_comm]; exact h a ha b hb

private lemma Cross.disjoint {A B : Finset (Space 7)} (h : Cross A B) : Disjoint A B := by
  exact Finset.disjoint_left.mpr (fun x hx hy => by simpa using h x hx x hy)

private lemma Cross.union_left {A B C : Finset (Space 7)} (hA : Cross A C) (hB : Cross B C) :
    Cross (A ∪ B) C := by
  intro x hx y hy
  rcases Finset.mem_union.mp hx with hx | hx
  · exact hA x hx y hy
  · exact hB x hx y hy

private def HasShortPair (A : Finset (Space 7)) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ dist a b < 1

private lemma short_pair_color {A : Finset (Space 7)} (hA : HasShortPair A) :
    SubColorable A (1 + (A.card - 2)) := by
  obtain ⟨a, ha, b, hb, hab, hdist⟩ := hA
  let P : Finset (Space 7) := {a,b}
  have hP : P ⊆ A := by simp [P, Finset.insert_subset_iff, Finset.singleton_subset_iff, ha, hb]
  have hPc : P.card = 2 := Finset.card_pair hab
  refine subColorable_join (Finset.union_sdiff_of_subset hP) (short_color ?_)
    (subColorable_of_card_le (by rw [Finset.card_sdiff_of_subset hP, hPc]))
  intro x hx y hy
  simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    first | exact hdist | rwa [_root_.dist_comm] | simp

private lemma rank_full_clique {r : ℝ} {A K : Finset (Space 7)} {d : ℕ}
    (hd : 1 ≤ d) (hr : r < 1 / 2)
    (hn : ∀ a ∈ A, ‖a‖ ^ 2 = r) (hdiam : ∀ a ∈ A, ∀ b ∈ A, dist a b ≤ 1)
    (hA : A.Nonempty) (hrank : blockRank r A = d + 1) (hK : K ⊆ A)
    (hKc : K.card = d + 1) (hcl : UnitClique K) :
    A = K := by
  obtain ⟨s, f, _, hs, hfn, hfd⟩ := rank_model hr hn hA hrank
  have hfi : Set.InjOn f (A : Set (Space 7)) := fun a ha b hb he =>
    dist_eq_zero.mp (by rw [← hfd a ha b hb, he, _root_.dist_self])
  have hh := clique_saturation (X := A.image f) (K := K.image f) hd
    (Finset.image_subset_image hK) (by rwa [Finset.card_image_of_injOn (hfi.mono hK)])
    (fun _ hx => by obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hx; exact hfn x hxA)
    (by
      intro z hz y hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      rw [hfd a ha b hb]
      exact hdiam a ha b hb)
    (by
      intro z hz y hy hne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      rw [hfd a (hK ha) b (hK hb)]
      exact hcl a ha b hb (fun h => hne (congrArg f h)))
  apply Finset.Subset.antisymm _ hK
  intro a ha
  obtain ⟨b, hb, he⟩ := Finset.mem_image.mp (hh ▸ Finset.mem_image_of_mem f ha)
  exact hfi (hK hb) ha he ▸ hb

private lemma some_active_contact {r : ℝ} {X I A B : Finset (Space 7)}
    (hr : Residual r X) (hIX : I ⊆ X) (hA : A.Nonempty) (hB : B.Nonempty)
    (hAB : Cross A B) (hU : A ∪ B = X \ I) :
    ∃ x ∈ I, ∃ a ∈ A, dist x a < 1 := by
  by_contra! hnot
  have hAX : A ⊆ X := (hU ▸ (Finset.subset_union_left : A ⊆ A ∪ B)).trans Finset.sdiff_subset
  have hBX : B ⊆ X := (hU ▸ (Finset.subset_union_right : B ⊆ A ∪ B)).trans Finset.sdiff_subset
  have hAI : Disjoint A I := (Finset.disjoint_sdiff.symm).mono_left (hU ▸ Finset.subset_union_left)
  apply hr.no_join
  refine ⟨A, B ∪ I, hA, hB.mono Finset.subset_union_left, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_union_right]
    exact ⟨hAB.disjoint, hAI⟩
  · rw [← Finset.union_assoc, hU, Finset.sdiff_union_of_subset hIX]
  · intro a ha b hb
    rcases Finset.mem_union.mp hb with hb | hb
    · exact hAB a ha b hb
    · rw [_root_.dist_comm]
      exact le_antisymm (hr.diam_le b (hIX hb) a (hAX ha)) (hnot b hb a ha)

private lemma five_low_rank_two_colors {r : ℝ} {X I A B : Finset (Space 7)}
    (hr : Residual r X) (hI : IsShortTriple X I) (hU : A ∪ B = X \ I)
    (hAB : Cross A B) (hA5 : A.card = 5) (hB : B.Nonempty) (hRank : blockRank r A ≤ 3) :
    SubColorable A 2 := by
  by_contra hna
  obtain ⟨Q, hQA, hQ2, hdel⟩ := exists_minimal_noncolorable A 2 hna
  have hc : IsCrit Q 3 := ⟨by omega, hQ2, hdel⟩
  have hAQ : A ⊆ X \ I := hU ▸ Finset.subset_union_left
  have hAX : A ⊆ X := hAQ.trans Finset.sdiff_subset
  have hQ5 := Finset.card_le_card hQA
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hAr : blockRank r A = 3 := le_antisymm hRank
    (by have hp := blockRank_ge hr.radius_lt (fun x hx => hr.norm_sq x (hAX hx)); omega)
  have hQe : Q = A := by
    by_contra hne
    have hh := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hQA, hne⟩)
    obtain ⟨hq, hcl⟩ := crit_has_clique_small hc (by omega)
    have he := rank_full_clique (d := 2) (by omega) hr.radius_lt
      (fun x hx => hr.norm_sq x (hAX hx)) (fun x hx y hy => hr.diam_le x (hAX hx) y (hAX hy))
      hAne hAr hQA hq hcl
    exact hne he.symm
  subst Q
  obtain ⟨f, hf, hfA, he, hn⟩ := exists_c5_of_crit3_card5 hA5
    (fun a ha b hb => hr.diam_le a (hAX ha) b (hAX hb))
    (crit_deg_eq_two hr.radius_lt (fun a ha => hr.norm_sq a (hAX ha)) hRank hc) hc
  obtain ⟨x, hxI, hactive⟩ := some_active_contact hr hI.1 hAne hB hAB hU
  have hxA : x ∉ A := fun hx => (Finset.mem_sdiff.mp (hAQ hx)).2 hxI
  have hx := hI.1 hxI
  obtain ⟨a, ha, hdom⟩ := c5_no_active_contact hr.radius_lt hx hxA
    hAX hfA hf hr.norm_sq hr.diam_le he hn hRank hactive (by
      intro a ha b hb hxb
      obtain ⟨hbX, hbA⟩ := Finset.mem_sdiff.mp hb
      have hbI : b ∉ I := fun hh => (hI.2.2 x hxI b hh).ne hxb
      have hbU : b ∈ A ∪ B := hU.symm ▸ Finset.mem_sdiff.mpr ⟨hbX, hbI⟩
      exact hAB a ha b ((Finset.mem_union.mp hbU).resolve_left hbA))
  exact hr.no_dominated x hx a (hAX ha) (fun h => hxA (h ▸ ha)) hdom

private lemma minimal_coloring {B : Finset (Space 7)} {k : ℕ} (hB : B.Nonempty)
    (hc : SubColorable B k) :
    ∃ m ≤ k, 1 ≤ m ∧ SubColorable B m ∧
      ∃ Q ⊆ B, IsCrit Q m := by
  let p (n : ℕ) := SubColorable B n
  have hp : ∃ n, p n := ⟨k, hc⟩
  let m := Nat.find hp
  have hmc : SubColorable B m := Nat.find_spec hp
  have hmpos : 1 ≤ m := by
    by_contra! h
    have hm0 : m = 0 := by omega
    rw [hm0] at hmc
    obtain ⟨b, hb⟩ := hB
    obtain ⟨c, _⟩ := hmc
    exact Fin.elim0 (c ⟨b, hb⟩)
  have hmnot : ¬ SubColorable B (m - 1) := Nat.find_min hp (by omega)
  obtain ⟨Q, hQB, hn, hmin⟩ := exists_minimal_noncolorable B (m - 1) hmnot
  exact ⟨m, Nat.find_min' hp hc, hmpos, hmc, Q, hQB, hmpos, hn, hmin⟩

private lemma two_sevens {r : ℝ} {X A B : Finset (Space 7)}
    (hr : Residual r X) (hAX : A ⊆ X) (hBX : B ⊆ X)
    (hA : A.card = 7) (hB : B.card = 7) (hAB : Cross A B) :
    SubColorable (A ∪ B) 7 := by
  have hnA x hx := hr.norm_sq x (hAX hx)
  have hnB x hx := hr.norm_sq x (hBX hx)
  have hdA x hx y hy := hr.diam_le x (hAX hx) y (hAX hy)
  have hdB x hx y hy := hr.diam_le x (hBX hx) y (hBX hy)
  have hkA := blockRank_ge hr.radius_lt hnA
  have hkB := blockRank_ge hr.radius_lt hnB
  have hsum := blockRank_cross hr.radius_lt hnA hnB hAB
  have col (P : Finset (Space 7)) (hP : P ⊆ X) (hc : P.card = 7)
      (hrP : blockRank r P ≤ 5) : SubColorable P (blockRank r P) := by
    by_cases hh : blockRank r P ≤ 4
    · exact low_rank_col hr.radius_lt (fun x hx => hr.norm_sq x (hP hx))
        (fun x hx y hy => hr.diam_le x (hP hx) y (hP hy)) (by omega) hh
    · rw [show blockRank r P = 5 by omega]
      exact rank_five_col hr.radius_lt (fun x hx => hr.norm_sq x (hP hx))
        (fun x hx y hy => hr.diam_le x (hP hx) y (hP hy)) hrP (by omega)
  obtain ⟨a, ha, ha1, haCol, A', hA', haC⟩ :=
    minimal_coloring (Finset.card_pos.mp (by omega)) (col A hAX hA (by omega))
  obtain ⟨b, hb, hb1, hbCol, B', hB', hbC⟩ :=
    minimal_coloring (Finset.card_pos.mp (by omega)) (col B hBX hB (by omega))
  by_cases h7 : a + b ≤ 7
  · exact subColorable_le h7 (subColorable_join rfl haCol hbCol)
  exfalso
  have hAc := Finset.card_le_card hA'
  have hBc := Finset.card_le_card hB'
  have haRank := blockRank_mono (r := r) hA'
  have hbRank := blockRank_mono (r := r) hB'
  obtain ⟨haR, haP⟩ := critical_polar_small hr.radius_lt
    (fun x hx => hnA x (hA' hx)) (fun x hx y hy => hdA x (hA' hx) y (hA' hy))
    haC (by omega) (by omega) (by omega)
  obtain ⟨hbR, hbP⟩ := critical_polar_small hr.radius_lt
    (fun x hx => hnB x (hB' hx)) (fun x hx y hy => hdB x (hB' hx) y (hB' hy))
    hbC (by omega) (by omega) (by omega)
  apply hr.no_join
  apply cone_polar_join_saturation hr.radius_lt (hA'.trans hAX) (hB'.trans hBX)
    (Finset.card_pos.mp (by have := crit_card_ge haC; omega))
    (Finset.card_pos.mp (by have := crit_card_ge hbC; omega))
    hr.norm_sq hr.diam_le (fun x hx y hy => hAB x (hA' hx) y (hB' hy)) _ haP hbP
  change blockRank r A' + blockRank r B' = 8
  omega

private lemma solve_two_blocks {r : ℝ} {X I A B : Finset (Space 7)}
    (hr : Residual r X) (hI : IsShortTriple X I)
    (hU : A ∪ B = X \ I) (hAB : Cross A B)
    (hAs : HasShortPair A)
    (hprofile : (A.card = 3 ∧ B.card = 11) ∨ (A.card = 5 ∧ B.card = 9) ∨
      (A.card = 7 ∧ B.card = 7)) : False := by
  have hAY : A ⊆ X \ I := hU ▸ Finset.subset_union_left
  have hBY : B ⊆ X \ I := hU ▸ Finset.subset_union_right
  have hAX : A ⊆ X := hAY.trans Finset.sdiff_subset
  have hBX : B ⊆ X := hBY.trans Finset.sdiff_subset
  have hnA x hx := hr.norm_sq x (hAX hx)
  have hnB x hx := hr.norm_sq x (hBX hx)
  have hdA x hx y hy := hr.diam_le x (hAX hx) y (hAX hy)
  have hdB x hx y hy := hr.diam_le x (hBX hx) y (hBX hy)
  have hsum := blockRank_cross hr.radius_lt hnA hnB hAB
  have hrA := blockRank_ge hr.radius_lt hnA
  have hrB := blockRank_ge hr.radius_lt hnB
  apply hr.triple_deletions_hard I hI
  apply (subColorable_iff_ext (by decide +kernel : 1 ≤ 7)).mp
  rw [← hU]
  rcases hprofile with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hA : SubColorable A 2 := by simpa [ha] using short_pair_color hAs
    exact subColorable_join rfl hA (rank_five_col hr.radius_lt hnB hdB (by omega) (by omega))
  · have hBr : 4 ≤ blockRank r B :=
      no_large_low_rank hI.1 hI.2.1 hr.card_eq hBY (by omega) hI.2.2
        (fun x hx => (hr.degree_bounds x hx).1) hr.norm_sq hr.radius_lt
        (by
          intro b hb a ha
          rw [← hU] at ha
          exact hAB.symm b hb a
            ((Finset.mem_union.mp (Finset.mem_sdiff.mp ha).1).resolve_right (Finset.mem_sdiff.mp ha).2))
        hr.no_join
    by_cases h3 : blockRank r A ≤ 3
    · exact subColorable_join rfl (five_low_rank_two_colors hr hI hU hAB ha
        (Finset.card_pos.mp (by omega)) h3)
        (rank_five_col hr.radius_lt hnB hdB (by omega) (by omega))
    · have hAr : blockRank r A = 4 := by omega
      have hAcol : SubColorable A 3 := by
        by_contra hn
        obtain ⟨Q, hQ, hnc, hdel⟩ := exists_minimal_noncolorable A 3 hn
        obtain ⟨hQc, hQcl⟩ := crit_has_clique_small (k := 4) ⟨by omega, hnc, hdel⟩
          (by have := Finset.card_le_card hQ; omega)
        have he := rank_full_clique (d := 3) (by omega) hr.radius_lt hnA hdA
          (Finset.card_pos.mp (by omega)) hAr hQ hQc hQcl
        rw [he, hQc] at ha
        omega
      exact subColorable_le (by omega) (subColorable_join rfl hAcol
        (low_rank_col hr.radius_lt hnB hdB (by omega) (by omega)))
  · exact two_sevens hr hAX hBX ha hb hAB

private lemma solve_three_blocks {r : ℝ} {X I A B C : Finset (Space 7)}
    (hr : Residual r X) (hI : IsShortTriple X I)
    (hU : (A ∪ B) ∪ C = X \ I) (hAB : Cross A B) (hAC : Cross A C) (hBC : Cross B C)
    (hA : A.card = 2) (hAs : HasShortPair A)
    (hprofile : (B.card = 3 ∧ C.card = 9) ∨ (B.card = 5 ∧ C.card = 7)) : False := by
  have hABY : A ∪ B ⊆ X \ I := hU ▸ Finset.subset_union_left
  have hAY : A ⊆ X \ I := Finset.subset_union_left.trans hABY
  have hBY : B ⊆ X \ I := Finset.subset_union_right.trans hABY
  have hCY : C ⊆ X \ I := hU ▸ Finset.subset_union_right
  have hAX : A ⊆ X := hAY.trans Finset.sdiff_subset
  have hBX : B ⊆ X := hBY.trans Finset.sdiff_subset
  have hCX : C ⊆ X := hCY.trans Finset.sdiff_subset
  have hnA x hx := hr.norm_sq x (hAX hx)
  have hnB x hx := hr.norm_sq x (hBX hx)
  have hnC x hx := hr.norm_sq x (hCX hx)
  have hABX := hABY.trans Finset.sdiff_subset
  have hsum := blockRank_cross hr.radius_lt (fun x hx => hr.norm_sq x (hABX hx))
    hnC (hAC.union_left hBC)
  have he := lift_dim_join hr.radius_lt hnA hnB hAB
  change blockRank r (A ∪ B) = blockRank r A + blockRank r B at he
  rw [he] at hsum
  have hrA := blockRank_ge hr.radius_lt hnA
  have hrB := blockRank_ge hr.radius_lt hnB
  have hrC := blockRank_ge hr.radius_lt hnC
  have hrBC : blockRank r B ≤ 3 ∧ blockRank r C ≤ 3 := by
    rcases hprofile with ⟨hb, hc⟩ | ⟨hb, hc⟩ <;> constructor <;> omega
  rcases hprofile with ⟨hb, hc⟩ | ⟨hb, hc⟩
  · have hh := no_large_low_rank hI.1 hI.2.1 hr.card_eq hCY (by omega) hI.2.2
        (fun x hx => (hr.degree_bounds x hx).1) hr.norm_sq hr.radius_lt
        (by
          intro c hc x hx
          rw [← hU] at hx
          exact (hAC.union_left hBC).symm c hc x
            ((Finset.mem_union.mp (Finset.mem_sdiff.mp hx).1).resolve_right (Finset.mem_sdiff.mp hx).2))
        hr.no_join
    omega
  · apply hr.triple_deletions_hard I hI
    apply (subColorable_iff_ext (by decide +kernel : 1 ≤ 7)).mp
    rw [← hU]
    have hA1 : SubColorable A 1 := by simpa [hA] using short_pair_color hAs
    exact subColorable_join rfl (subColorable_join rfl hA1
      (subColorable_of_deg_le 2 B (block_deg_le_two hr.radius_lt hnB hrBC.1)))
      (subColorable_of_deg_le 2 C (block_deg_le_two hr.radius_lt hnC hrBC.2))

private lemma list_lift_multiset_map {α β : Type} [DecidableEq α]
    (f : α → β) (l : List β) (m : Multiset α) (h : m.map f = (l : Multiset β)) :
    ∃ a : List α, (a : Multiset α) = m ∧ a.map f = l := by
  induction l generalizing m with
  | nil =>
    have he : m = 0 := Multiset.map_eq_zero.mp h
    exact ⟨[], he.symm, rfl⟩
  | cons b l ih =>
    change m.map f = b ::ₘ (l : Multiset β) at h
    obtain ⟨x, hx, hfx, htail⟩ := (Multiset.map_eq_cons f m _ b).mpr h
    obtain ⟨a, ha, hfa⟩ := ih _ htail
    refine ⟨x :: a, ?_, by simp [hfx, hfa]⟩
    change x ::ₘ (a : Multiset α) = m
    rw [ha, Multiset.cons_erase hx]

private lemma profile_lists {Y : Finset (Space 7)} (hdY : ∀ a ∈ Y, ∀ b ∈ Y, dist a b ≤ 1)
    (l : List ℕ)
    (he : (l : Multiset ℕ) = (letI := Fintype.ofFinite (Remainder (∅ : Set Y)).ConnectedComponent;
      (univ : Finset (Remainder (∅ : Set Y)).ConnectedComponent).val.map (fun C => C.supp.ncard))) :
    ∃ L : List (Finset (Space 7)), L.map Finset.card = l ∧
      L.foldr (· ∪ ·) ∅ = Y ∧ L.Pairwise Cross ∧
      ∀ A ∈ L, 2 ≤ A.card → HasShortPair A := by
  let G := Remainder (∅ : Set Y)
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let V := ↥(((⊤ : (ShortGraph Y).Subgraph).deleteVerts (∅ : Set Y)).verts)
  let f (x : V) : Space 7 := x.val.val
  have hfi : Function.Injective f := fun _ _ h => Subtype.ext (Subtype.ext h)
  let block (C : G.ConnectedComponent) : Finset (Space 7) := (Set.toFinite C.supp).toFinset.image f
  have hmem (C : G.ConnectedComponent) (z : Space 7) :
      z ∈ block C ↔ ∃ v : V, v ∈ C.supp ∧ f v = z := by
    change z ∈ (Set.toFinite C.supp).toFinset.image f ↔ _
    simp only [Finset.mem_image, Set.Finite.mem_toFinset] <;> rfl
  have hc (C : G.ConnectedComponent) : (block C).card = C.supp.ncard := by
    change ((Set.toFinite C.supp).toFinset.image f).card = _
    rw [Finset.card_image_of_injective _ hfi, ← Set.ncard_eq_toFinset_card]
  obtain ⟨K, hK, hKc⟩ := list_lift_multiset_map (fun C : G.ConnectedComponent => C.supp.ncard)
    l (univ : Finset G.ConnectedComponent).val he.symm
  have hKnd : K.Nodup := by
    change (K : Multiset G.ConnectedComponent).Nodup
    rw [hK]
    exact Finset.nodup _
  have hKm (C : G.ConnectedComponent) : C ∈ K := by
    change C ∈ (K : Multiset G.ConnectedComponent)
    rw [hK]
    simp
  refine ⟨K.map block, ?_, ?_, ?_, ?_⟩
  · simpa [List.map_map, Function.comp_def, hc] using hKc
  · have hfold (L : List (Finset (Space 7))) (z : Space 7) :
        z ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ B ∈ L, z ∈ B := by
      induction L with
      | nil => simp
      | cons B L ih => simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]; aesop
    ext z
    rw [hfold]
    constructor
    · rintro ⟨B, hB, hz⟩
      obtain ⟨C, -, rfl⟩ := List.mem_map.mp hB
      obtain ⟨v, -, rfl⟩ := (hmem C z).mp hz
      exact v.val.prop
    · intro hz
      let v : V := ⟨⟨z,hz⟩, by simp⟩
      let C := G.connectedComponentMk v
      exact ⟨block C, List.mem_map.mpr ⟨C, hKm C, rfl⟩,
        (hmem C z).mpr ⟨v, ConnectedComponent.connectedComponentMk_mem, rfl⟩⟩
  · rw [List.pairwise_map]
    apply hKnd.imp
    intro C D hCD x hx y hy
    obtain ⟨v, hv, rfl⟩ := (hmem C x).mp hx
    obtain ⟨w, hw, rfl⟩ := (hmem D y).mp hy
    exact across_components hdY hCD hv hw
  · intro B hB hBc
    obtain ⟨C, -, rfl⟩ := List.mem_map.mp hB
    obtain ⟨P, hP, hPc⟩ := Finset.exists_subset_card_eq hBc
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hPc
    obtain ⟨u, hu, rfl⟩ := (hmem C a).mp (hP (by simp))
    obtain ⟨v, hv, rfl⟩ := (hmem C b).mp (hP (by simp))
    have hne : u ≠ v := fun h => hab (congrArg f h)
    have hreach : G.Reachable u v := ConnectedComponent.exact (hu.trans hv.symm)
    obtain ⟨p⟩ := hreach
    cases p with
    | nil => exact (hne rfl).elim
    | cons h p =>
      have hw := (C.mem_supp_congr_adj h).mp hu
      have he := SimpleGraph.Subgraph.coe_adj_sub
        (((⊤ : (ShortGraph Y).Subgraph).deleteVerts (∅ : Set Y))) _ _ h
      refine ⟨_, (hmem C _).mpr ⟨_, hu, rfl⟩, _, (hmem C _).mpr ⟨_, hw, rfl⟩,
        fun heq => he.1 (Subtype.ext heq), he.2⟩

set_option maxHeartbeats 1500000 in
theorem result : LocalTarget := by
  classical
  intro r X I hX hI S hT hS l hl he
  change Residual r X at hX
  change IsShortTriple X I at hI
  change l ∈ profiles0 at hl
  change Set.ncard S = 0 at hS
  have hSe : S = ∅ := (Set.ncard_eq_zero (Set.toFinite S)).mp hS
  subst S
  change _ = (letI := Fintype.ofFinite (Remainder (∅ : Set ↥(X \ I))).ConnectedComponent;
    (univ : Finset (Remainder (∅ : Set ↥(X \ I))).ConnectedComponent).val.map
      (fun C => C.supp.ncard)) at he
  obtain ⟨L, hL, hU, hcross, hs⟩ := profile_lists
    (fun a ha b hb => hX.diam_le a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1) l he
  have hprofiles : l = [2,3,9] ∨ l = [2,5,7] ∨ l = [3,11] ∨ l = [5,9] ∨ l = [7,7] := by
    simpa [profiles0] using hl
  cases L with
  | nil => simpa [hL.symm] using hprofiles
  | cons A L =>
    cases L with
    | nil => simpa [hL.symm] using hprofiles
    | cons B L =>
      cases L with
      | nil =>
        have hp : (A.card = 3 ∧ B.card = 11) ∨ (A.card = 5 ∧ B.card = 9) ∨
            (A.card = 7 ∧ B.card = 7) := by simpa [hL.symm] using hprofiles
        have hcAB : Cross A B := (List.pairwise_cons.mp hcross).1 B (by simp)
        exact solve_two_blocks hX hI (by simpa using hU) hcAB
          (hs A (by simp) (by rcases hp with h | h | h <;> omega)) hp
      | cons C L =>
        cases L with
        | nil =>
          have hp : A.card = 2 ∧ ((B.card = 3 ∧ C.card = 9) ∨ (B.card = 5 ∧ C.card = 7)) := by
            have hh : (A.card = 2 ∧ B.card = 3 ∧ C.card = 9) ∨
                (A.card = 2 ∧ B.card = 5 ∧ C.card = 7) := by simpa [hL.symm] using hprofiles
            exact hh.elim (fun h => ⟨h.1, Or.inl h.2⟩) (fun h => ⟨h.1, Or.inr h.2⟩)
          have hcAB : Cross A B := (List.pairwise_cons.mp hcross).1 B (by simp)
          have hcAC : Cross A C := (List.pairwise_cons.mp hcross).1 C (by simp)
          have hcBC : Cross B C :=
            (List.pairwise_cons.mp (List.pairwise_cons.mp hcross).2).1 C (by simp)
          exact solve_three_blocks hX hI (by simpa [Finset.union_assoc] using hU)
            hcAB hcAC hcBC hp.1 (hs A (by simp) (by omega)) hp.2
        | cons D L => simpa [hL.symm] using hprofiles


end OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
  classical
  intro r X I hX hI S hT hS l hl he
  obtain ⟨a, b, c, d, e, f, g, h, i, j, k, m, n, p, q, u⟩ := hX
  exact OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1.result r X I
    ⟨a, b, c, d, e, f, g, h, i, j, k, m, n, p, q, u⟩ hI S hT hS l hl he
