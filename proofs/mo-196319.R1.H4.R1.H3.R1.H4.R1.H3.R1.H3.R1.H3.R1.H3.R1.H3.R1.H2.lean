import OMAReductions.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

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

-- Lemma 1.2: Tutte-Berge barrier existence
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

-- Lemma 1.3: Factor-criticality of odd components of max barrier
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

-- Lemma 1.4: Min factor-critical barrier satisfies strict Hall condition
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

-- Lemma 1.5: Matching exposing x ∈ K₀ and matching K₀ \ {x} internally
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

-- Helper for Step 6(a): no Gᶜ-edge from an exposed vertex x of a max matching on V₀ to V₁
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

-- Helper for Step 6(b): lower bound on colors used on an odd component K₀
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

end OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  classical
  intro k F hk hcard hnot hcrit
  let G : SimpleGraph F :=
    { Adj := fun u v => dist u.1 v.1 = 1
      symm := ⟨fun u v h => by rw [dist_comm]; exact h⟩
      loopless := ⟨fun u h => by simp at h⟩ }
  have hcardF : Fintype.card F ≤ 2 * k - 2 := by simpa using hcard
  have hnotF : ¬ ∃ c : F → Fin (k - 1), ∀ u v : F, G.Adj u v → c u ≠ c v := by
    rintro ⟨c, hc⟩
    apply hnot
    refine ⟨fun x => if hx : x ∈ F then c ⟨x, hx⟩ else ⟨0, by omega⟩, ?_⟩
    intro x hx y hy hdist
    simp only [dif_pos hx, dif_pos hy]
    exact hc ⟨x, hx⟩ ⟨y, hy⟩ hdist
  have hcritF : ∀ S : Finset F, S ≠ Finset.univ →
      ∃ c : F → Fin (k - 1), ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v := by
    intro S hSne
    let F_sub : Finset (OMA.S_mo_196319.Space 9) := S.map ⟨Subtype.val, Subtype.val_injective⟩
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
    obtain ⟨c, hc⟩ := hcrit F_sub hFss
    refine ⟨fun u => c u.1, ?_⟩
    intro u hu v hv hdist
    exact hc u.1 (Finset.mem_map.mpr ⟨u, hu, rfl⟩) v.1 (Finset.mem_map.mpr ⟨v, hv, rfl⟩) hdist
  obtain ⟨A, B, hAne, hBne, hdisj, hunion, hjoin⟩ :=
    OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.gallai_join G k hk hcardF hnotF hcritF
  let A_out : Finset (OMA.S_mo_196319.Space 9) := A.map ⟨Subtype.val, Subtype.val_injective⟩
  let B_out : Finset (OMA.S_mo_196319.Space 9) := B.map ⟨Subtype.val, Subtype.val_injective⟩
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
