import OMAReductions.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1

open Metric Finset OMA.S_mo_196319 SimpleGraph
open scoped RealInnerProductSpace Classical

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

private lemma components_le_six {X Y : Finset (Space 7)} (hYX : Y ⊆ X)
    (hdiam : ∀ a ∈ X, ∀ b ∈ X, dist a b ≤ 1)
    (hcl : ∀ K ⊆ X, (∀ a ∈ K, ∀ b ∈ K, a ≠ b → dist a b = 1) → K.card < 7)
    (S : Set Y) : Nat.card (Remainder S).ConnectedComponent ≤ 6 := by
  let G := Remainder S
  letI := Fintype.ofFinite G.ConnectedComponent
  let v (C : G.ConnectedComponent) := C.nonempty_supp.choose
  have hv (C : G.ConnectedComponent) : v C ∈ C.supp := C.nonempty_supp.choose_spec
  let f (C : G.ConnectedComponent) : Space 7 := (v C).val.val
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
  change Nat.card G.ConnectedComponent ≤ 6
  rw [Nat.card_eq_fintype_card]
  omega

private lemma remainder_card {Y : Finset (Space 7)} (hY : Y.card = 14) (S : Set Y) :
    Nat.card ↥(((⊤ : (ShortGraph Y).Subgraph).deleteVerts S).verts) = 14 - S.ncard := by
  change ((⊤ : (ShortGraph Y).Subgraph).deleteVerts S).verts.ncard = _
  rw [Subgraph.deleteVerts_verts]
  rw [show (⊤ : (ShortGraph Y).Subgraph).verts = Set.univ from rfl]
  rw [← Set.compl_eq_univ_sdiff]
  rw [Set.ncard_compl]
  simp [Nat.card_eq_fintype_card, hY]

private lemma separator_le_four {Y : Finset (Space 7)} (hY : Y.card = 14) {S : Set Y}
    (hbad : (ShortGraph Y).IsTutteViolator S)
    (hcomponents : Nat.card (Remainder S).ConnectedComponent ≤ 6) : S.ncard ≤ 4 := by
  have hlt : S.ncard < (Remainder S).oddComponents.ncard := hbad
  have hle := (Set.ncard_le_card (Remainder S).oddComponents).trans hcomponents
  have hv := remainder_card hY S
  have hpar := SimpleGraph.odd_ncard_oddComponents (Remainder S)
  rw [hv] at hpar
  by_contra! h
  have hs : S.ncard = 5 := by omega
  have hodd : (Remainder S).oddComponents.ncard = 6 := by omega
  rw [hs, hodd] at hpar
  have hodd6 : ¬ Odd (6 : ℕ) := by norm_num [Nat.odd_iff]
  exact hodd6 (hpar.mpr (by norm_num [Nat.odd_iff]))

private lemma component_cost (h1 : ∀ (n : ℕ) (r2 : ℝ) (B : Fin n → Finset (Space 7)),
    r2 < (1 : ℝ) / 2 →
    (∀ i, ∀ x ∈ B i, ‖x‖ ^ 2 = r2) →
    (∀ i j, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j, dist x y = 1) →
    (∑ i, min 3 (B i).card) ≤ 8) {X Y : Finset (Space 7)} (hYX : Y ⊆ X)
    {r2 : ℝ} (hr : r2 < (1 : ℝ) / 2)
    (hn : ∀ a ∈ X, ‖a‖ ^ 2 = r2)
    (hd : ∀ a ∈ X, ∀ b ∈ X, dist a b ≤ 1)
    (S : Set Y) : BlockCost S ≤ 8 := by
  let G := Remainder S
  letI := Fintype.ofFinite G.ConnectedComponent
  let e := (Fintype.equivFin G.ConnectedComponent).symm
  let f (x : ((⊤ : (ShortGraph Y).Subgraph).deleteVerts S).verts) : Space 7 := x.val.val
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (Subtype.ext h)
  let B (i : Fin (Fintype.card G.ConnectedComponent)) := (Set.toFinite (e i).supp).toFinset.image f
  have hcard (i) : (B i).card = (e i).supp.ncard := by
    rw [Finset.card_image_of_injective _ hf, ← Set.ncard_eq_toFinset_card]
  have hB := h1 _ r2 B hr (by
    intro i x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    exact hn _ (hYX a.val.prop)) (by
    intro i j hij x hx y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact across_components (fun a ha b hb => hd a (hYX ha) b (hYX hb))
      (fun h => hij (e.injective h)) (by simpa only [Set.Finite.mem_toFinset] using ha)
      (by simpa only [Set.Finite.mem_toFinset] using hb))
  simp only [hcard] at hB
  change (∑ C : G.ConnectedComponent, min 3 C.supp.ncard) ≤ 8
  rwa [← e.sum_comp (fun C => min 3 C.supp.ncard)]

private lemma component_profile {α : Type} [Fintype α] (f : α → ℕ) (s : ℕ)
    (hs : 3 ≤ s) (hs' : s ≤ 4) (hpos : ∀ a, 0 < f a)
    (hcard : Fintype.card α ≤ 6) (hodd : s < {a | Odd (f a)}.ncard)
    (hsum : ∑ a, f a = 14 - s) (hcost : (∑ a, min 3 (f a)) ≤ 8) :
    ∃ a, (s = 4 ∧ f a = 5 ∨ s = 3 ∧ (f a = 6 ∨ f a = 7)) ∧
      ∀ b, b ≠ a → f b = 1 := by
  let O : Set α := {a | Odd (f a)}
  let q := O.ncard
  let k := Fintype.card α
  change s < q at hodd
  change k ≤ 6 at hcard
  have hqk : q ≤ k := by
    simpa only [q, k, Nat.card_eq_fintype_card] using Set.ncard_le_card O
  have hqpar : (∑ a, f a) % 2 = q % 2 := by
    have hqcard : ((univ : Finset α).filter fun a => Odd (f a)).card = q := by
      rw [← Set.ncard_coe_finset, Finset.coe_filter]
      simp [q, O]
    have hp := Finset.odd_sum_iff_odd_card_odd (s := (univ : Finset α)) f
    rw [hqcard, Nat.odd_iff, Nat.odd_iff] at hp
    omega
  have hs4 : s = 4 → q = 6 ∧ k = 6 := by omega
  have hs3 : s = 3 → q = 5 ∧ (k = 5 ∨ k = 6) := by omega
  let e (a : α) := min 3 (f a) - 1
  have hc' : (∑ a, e a) + k ≤ 8 := by
    calc
      (∑ a, e a) + k = ∑ a, (e a + 1) := by simp [Finset.sum_add_distrib, k]
      _ = ∑ a, min 3 (f a) := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        dsimp [e]
        have := hpos a
        omega
      _ ≤ 8 := hcost
  have htwo (a b : α) (hab : a ≠ b) : e a + e b + k ≤ 8 := by
    have ht : ({a, b} : Finset α) ⊆ univ := subset_univ _
    have he := Finset.sum_le_sum_of_subset (f := e) ht
    rw [Finset.sum_insert (by simpa using hab), Finset.sum_singleton] at he
    omega
  have hsome : ∃ a, f a ≠ 1 := by
    by_contra! h
    simp [h] at hsum
    omega
  have ex : ∃ a, ∀ b, b ≠ a → f b = 1 := by
    by_cases hEq : q = k
    · obtain ⟨a, ha⟩ := hsome
      have hO : O = Set.univ := by
        by_contra hne
        have hlt := Set.ncard_lt_card hne
        rw [Nat.card_eq_fintype_card] at hlt
        omega
      have ho (b) : Odd (f b) := by
        change b ∈ O
        rw [hO]
        exact Set.mem_univ _
      refine ⟨a, fun b hba => ?_⟩
      by_contra hb
      have hoa := ho a
      have hob := ho b
      rw [Nat.odd_iff] at hoa hob
      have htwo' := htwo b a hba
      dsimp [e] at htwo'
      omega
    · have hk6 : k = 6 := by omega
      have hOc : Oᶜ.ncard = 1 := by
        rw [Set.ncard_compl, Nat.card_eq_fintype_card]
        omega
      obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hOc
      have heven : ¬ Odd (f a) := by
        change a ∈ Oᶜ
        rw [ha]
        exact Set.mem_singleton _
      refine ⟨a, fun b hba => ?_⟩
      have hob : Odd (f b) := by
        change b ∈ O
        by_contra hn
        have hn' : b ∈ Oᶜ := hn
        rw [ha] at hn'
        exact hba (Set.mem_singleton_iff.mp hn')
      by_contra hb
      rw [Nat.odd_iff] at heven hob
      have htwo' := htwo b a hba
      have hpa := hpos a
      dsimp [e] at htwo'
      omega
  obtain ⟨a, ha⟩ := ex
  have ha' : f a + (k - 1) = 14 - s := by
    rw [← hsum, ← Finset.add_sum_erase univ f (mem_univ a)]
    congr 1
    simp [Finset.sum_congr rfl (fun b hb => ha b (Finset.mem_erase.mp hb).1),
      Finset.card_erase_of_mem (mem_univ a), k]
  exact ⟨a, by omega, ha⟩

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
private lemma singleton_near_separator {X I : Finset (Space 7)} {r2 : ℝ}
    (hX : Residual r2 X) (hI : I ⊆ X) (hshort : ∀ x ∈ I, ∀ y ∈ I, dist x y < 1)
    {S : Set ↥(X \ I)} (C : (Remainder S).ConnectedComponent)
    {a : ((⊤ : (ShortGraph (X \ I)).Subgraph).deleteVerts S).verts} (ha : C.supp = {a}) :
    ∃ s ∈ S, dist a.val.val s.val < 1 := by
  by_contra! hS
  let v : Space 7 := a.val.val
  have hv : v ∈ X \ I := a.val.prop
  have hvX := (Finset.mem_sdiff.mp hv).1
  have hvI := (Finset.mem_sdiff.mp hv).2
  have hcross (z : Space 7) (hz : z ∈ X \ I) (hzS : (⟨z, hz⟩ : ↥(X \ I)) ∉ S) (hne : z ≠ v) : dist v z = 1 := by
    let b : ((⊤ : (ShortGraph (X \ I)).Subgraph).deleteVerts S).verts :=
      ⟨⟨z, hz⟩, ⟨by trivial, hzS⟩⟩
    have hba : b ≠ a := fun e => hne (congrArg (fun t => t.val.val) e)
    have hb : b ∉ C.supp := by
      rw [ha]
      exact fun h => hba (Set.mem_singleton_iff.mp h)
    have hd : C ≠ (Remainder S).connectedComponentMk b := fun h =>
      hb (by rw [h]; exact ConnectedComponent.connectedComponentMk_mem (G := Remainder S) (v := b))
    have hxa : a ∈ C.supp := by rw [ha]; exact Set.mem_singleton _
    have hyb : b ∈ ((Remainder S).connectedComponentMk b).supp :=
      ConnectedComponent.connectedComponentMk_mem
    have hdist : ∀ x ∈ X \ I, ∀ y ∈ X \ I, dist x y ≤ 1 :=
      fun x hx y hy => hX.diam_le x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1
    change dist a.val.val b.val.val = 1
    exact across_components (Y := X \ I) (S := S) (C := C)
      (D := (Remainder S).connectedComponentMk b) (x := a) (y := b) hdist hd hxa hyb
  have hcrossY (y : Space 7) (hy : y ∈ X \ I) (hne : y ≠ v) : dist v y = 1 := by
    let y' : ↥(X \ I) := ⟨y, hy⟩
    by_cases hys : y' ∈ S
    · have hlow := hS y' hys
      change 1 ≤ dist v y at hlow
      exact le_antisymm (hX.diam_le v hvX y (Finset.mem_sdiff.mp hy).1) hlow
    · exact hcross y hy hys hne
  have ht : ∃ t ∈ I, dist v t < 1 := by
    by_contra! habs
    have hsub : X.erase v ⊆ X.filter (fun y => dist v y = 1) := by
      intro y hy
      obtain ⟨hyv, hyX⟩ := Finset.mem_erase.mp hy
      refine Finset.mem_filter.mpr ⟨hyX, ?_⟩
      by_cases hyI : y ∈ I
      · exact le_antisymm (hX.diam_le v hvX y hyX) (habs y hyI)
      · exact hcrossY y (Finset.mem_sdiff.mpr ⟨hyX, hyI⟩) hyv
    have hupper := (hX.degree_bounds v hvX).2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hvX, hX.card_eq] at hle
    omega
  obtain ⟨t, htI, ht⟩ := ht
  apply hX.no_dominated t (hI htI) v hvX (fun h => hvI (h ▸ htI))
  intro z hz htz
  have hzI : z ∉ I := fun h => (hshort t htI z h).ne htz
  have hzv : z ≠ v := by
    rintro rfl
    rw [_root_.dist_comm] at htz
    exact ht.ne htz
  exact hcrossY z (Finset.mem_sdiff.mpr ⟨hz, hzI⟩) hzv

private def FiveBlockColoring : Prop :=
  ∀ X B C U : Finset (Space 7),
    B ⊆ X → C ⊆ X → U ⊆ X → Disjoint B U → Disjoint C U →
    B.card = 5 → 5 ≤ C.card → U.card ≤ 4 →
    (∀ a ∈ X, ∀ b ∈ X, dist a b ≤ 1) →
    (∀ K ⊆ X, (∀ a ∈ K, ∀ b ∈ K, a ≠ b → dist a b = 1) → K.card < 7) →
    (∀ K ⊆ X, (∀ a ∈ K, ∀ b ∈ K, dist a b < 1) → K.card < 7) →
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → dist a b = 1) →
    (∀ a ∈ B, ∀ c ∈ C, dist a c = 1) →
    (∀ b ∈ B, ∃ u ∈ U, dist u b < 1) →
    ∃ f : Space 7 → Fin 7, ∀ a ∈ (B ∪ C) ∪ U, ∀ b ∈ (B ∪ C) ∪ U, dist a b = 1 → f a ≠ f b

set_option maxHeartbeats 1000000 in
private lemma color_five_singletons (hC5 : FiveBlockColoring) {r2 : ℝ} {X I : Finset (Space 7)}
    (hX : Residual r2 X) (hI : IsShortTriple X I) {S : Set ↥(X \ I)}
    (hS : S.ncard ≤ 4) (hY : (X \ I).card = 14)
    (C : (Remainder S).ConnectedComponent)
    (hCcard : S.ncard + C.supp.ncard = 9) (hCmin : 5 ≤ C.supp.ncard)
    (hrest : ∀ D, D ≠ C → D.supp.ncard = 1) : False := by
  let Y := X \ I
  let G := Remainder S
  let f (a : ((⊤ : (ShortGraph Y).Subgraph).deleteVerts S).verts) : Space 7 := a.val.val
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (Subtype.ext h)
  let A := (Set.toFinite C.supp).toFinset.image f
  let U := (Set.toFinite S).toFinset.image (Subtype.val : Y → Space 7)
  let B := Y \ (A ∪ U)
  have hUY : U ⊆ Y := by
    intro x hx
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
    exact u.prop
  have hAY : A ⊆ Y := by
    intro x hx
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
    exact u.val.prop
  have hAU : Disjoint A U := by
    rw [Finset.disjoint_left]
    intro x hx hu
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u, hm, he⟩ := Finset.mem_image.mp hu
    have he' : u = a.val := Subtype.ext he
    exact a.prop.2 (he' ▸ (by simpa only [Set.Finite.mem_toFinset] using hm : u ∈ S))
  have hAcard : A.card = C.supp.ncard := by
    rw [Finset.card_image_of_injective _ hf, ← Set.ncard_eq_toFinset_card]
  have hUcard : U.card = S.ncard := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, ← Set.ncard_eq_toFinset_card]
  have hBcard : B.card = 5 := by
    rw [Finset.card_sdiff_of_subset (Finset.union_subset hAY hUY),
      Finset.card_union_of_disjoint hAU, hAcard, hUcard, hY]
    omega
  have hBnot (b : Space 7) (hb : b ∈ B) : b ∉ A ∧ b ∉ U := by
    simpa only [Finset.mem_union, not_or] using (Finset.mem_sdiff.mp hb).2
  let a (b : B) : ((⊤ : (ShortGraph Y).Subgraph).deleteVerts S).verts :=
    ⟨⟨b.val, Finset.sdiff_subset b.prop⟩, ⟨by trivial, fun hs =>
      (hBnot _ b.prop).2 (Finset.mem_image.mpr ⟨_, by simpa only [Set.Finite.mem_toFinset] using hs, rfl⟩)⟩⟩
  have hac (b : B) : G.connectedComponentMk (a b) ≠ C := fun h =>
    (hBnot _ b.prop).1 (Finset.mem_image.mpr ⟨a b, by
      simp only [Set.Finite.mem_toFinset, ConnectedComponent.mem_supp_iff]
      exact h, rfl⟩)
  have hsingle (b : B) : (G.connectedComponentMk (a b)).supp = {a b} := by
    obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp (hrest _ (hac b))
    have ha : a b ∈ (G.connectedComponentMk (a b)).supp := (ConnectedComponent.connectedComponentMk_mem (G := G))
    rw [hu] at ha
    exact hu.trans (congrArg (fun x => ({x} : Set _)) (Set.mem_singleton_iff.mp ha).symm)
  have hdY : ∀ x ∈ Y, ∀ y ∈ Y, dist x y ≤ 1 :=
    fun x hx y hy => hX.diam_le x (Finset.sdiff_subset hx) y (Finset.sdiff_subset hy)
  have hBB (x : Space 7) (hx : x ∈ B) (y : Space 7) (hy : y ∈ B) (hxy : x ≠ y) : dist x y = 1 := by
    let x' : B := ⟨x, hx⟩
    let y' : B := ⟨y, hy⟩
    have hdiff : G.connectedComponentMk (a x') ≠ G.connectedComponentMk (a y') := by
      intro he
      have hm : a y' ∈ (G.connectedComponentMk (a x')).supp := by rw [he]; exact (ConnectedComponent.connectedComponentMk_mem (G := G))
      rw [hsingle x'] at hm
      exact hxy (congrArg f (Set.mem_singleton_iff.mp hm)).symm
    change dist (a x').val.val (a y').val.val = 1
    exact across_components (Y := Y) (S := S) (C := G.connectedComponentMk (a x'))
      (D := G.connectedComponentMk (a y')) (x := a x') (y := a y') hdY hdiff
      ConnectedComponent.connectedComponentMk_mem ConnectedComponent.connectedComponentMk_mem
  have hBA (x : Space 7) (hx : x ∈ B) (y : Space 7) (hy : y ∈ A) : dist x y = 1 := by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    let x' : B := ⟨x, hx⟩
    have hqC : q ∈ C.supp := by simpa only [Set.Finite.mem_toFinset] using hq
    change dist (a x').val.val q.val.val = 1
    exact across_components (Y := Y) (S := S) (C := G.connectedComponentMk (a x'))
      (D := C) (x := a x') (y := q) hdY (hac x') ConnectedComponent.connectedComponentMk_mem hqC
  have hnear (b : Space 7) (hb : b ∈ B) : ∃ u ∈ U, dist u b < 1 := by
    let b' : B := ⟨b, hb⟩
    obtain ⟨u, hu, hdu⟩ := singleton_near_separator hX hI.1 hI.2.2 _ (hsingle b')
    exact ⟨u.val, Finset.mem_image.mpr ⟨u, by simpa only [Set.Finite.mem_toFinset] using hu, rfl⟩,
      by rwa [_root_.dist_comm]⟩
  have hBU : Disjoint B U := Finset.disjoint_left.mpr (fun b hb hu => (hBnot b hb).2 hu)
  obtain ⟨g, hg⟩ := hC5 X B A U (Finset.sdiff_subset.trans Finset.sdiff_subset)
    (hAY.trans Finset.sdiff_subset) (hUY.trans Finset.sdiff_subset) hBU hAU hBcard
    (hAcard ▸ hCmin) (hUcard ▸ hS) hX.diam_le hX.small_cliques hX.small_short_sets hBB hBA hnear
  have hcover : (B ∪ A) ∪ U = Y := by
    rw [Finset.union_assoc, Finset.union_comm B (A ∪ U), Finset.union_sdiff_of_subset (Finset.union_subset hAY hUY)]
  exact hX.triple_deletions_hard I hI ⟨g, by rwa [hcover] at hg⟩

def H1 : Prop :=
  ∀ (n : ℕ) (r2 : ℝ) (B : Fin n → Finset (Space 7)),
    r2 < (1 : ℝ) / 2 →
    (∀ i, ∀ x ∈ B i, ‖x‖ ^ 2 = r2) →
    (∀ i j, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j, dist x y = 1) →
    (∑ i, min 3 (B i).card) ≤ 8

def H2 : Prop :=
  ∀ (r2 : ℝ) (X I : Finset (Space 7)),
    Residual r2 X → I ⊆ X → I.card = 3 → (∀ x ∈ I, ∀ y ∈ I, dist x y < 1) →
    ∀ S : Set ↥(X \ I), (ShortGraph (X \ I)).IsTutteViolator S →
      S.ncard ≤ 2 → BlockCost S ≤ 8 → False

def H3 : Prop :=
  ∀ X B C U : Finset (Space 7),
    B ⊆ X → C ⊆ X → U ⊆ X → Disjoint B U → Disjoint C U →
    B.card = 5 → 5 ≤ C.card → U.card ≤ 4 →
    (∀ a ∈ X, ∀ b ∈ X, dist a b ≤ 1) →
    (∀ K ⊆ X, (∀ a ∈ K, ∀ b ∈ K, a ≠ b → dist a b = 1) → K.card < 7) →
    (∀ K ⊆ X, (∀ a ∈ K, ∀ b ∈ K, dist a b < 1) → K.card < 7) →
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → dist a b = 1) →
    (∀ a ∈ B, ∀ c ∈ C, dist a c = 1) →
    (∀ b ∈ B, ∃ u ∈ U, dist u b < 1) →
    ∃ f : Space 7 → Fin 7, ∀ a ∈ (B ∪ C) ∪ U, ∀ b ∈ (B ∪ C) ∪ U, dist a b = 1 → f a ≠ f b


def H4 : Prop :=
  ∀ (r2 : ℝ) (X I : Finset (Space 7)),
    Residual r2 X → I ⊆ X → I.card = 3 → (∀ x ∈ I, ∀ y ∈ I, dist x y < 1) →
    ∀ S : Set ↥(X \ I), (ShortGraph (X \ I)).IsTutteViolator S →
      S.ncard = 3 →
      (∃ C : (Remainder S).ConnectedComponent, C.supp.ncard = 7 ∧
        ∀ D, D ≠ C → D.supp.ncard = 1) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 r2 X hX
  obtain ⟨hrge, hrlt, hcardX, hnorm, hdiam, hdeg, hndom, hcl, hs, ht, hj, hdel, hcyc,
    hsmall, _, hbar, hhard⟩ := hX
  have hX' : Residual r2 X :=
    ⟨hrge, hrlt, hcardX, hnorm, hdiam, hdeg, hndom, hcl, hs, ht, hj, hdel, hcyc, hsmall, hbar, hhard⟩
  obtain ⟨I, hI⟩ := hX'.short_triple
  obtain ⟨S, hS⟩ := hX'.tutte_obstructions I hI
  have hcard : (X \ I).card = 14 := by
    rw [Finset.card_sdiff_of_subset hI.1, hX'.card_eq, hI.2.1]
  have hcomp := components_le_six (sdiff_subset (s := X) (t := I)) hdiam hcl S
  have hle := separator_le_four hcard hS hcomp
  have hcost := component_cost h1 (sdiff_subset (s := X) (t := I)) hrlt hnorm hdiam S
  by_cases hs : S.ncard ≤ 2
  · exact h2 r2 X I hX' hI.1 hI.2.1 hI.2.2 S hS hs hcost
  · let G := Remainder S
    letI := Fintype.ofFinite G.ConnectedComponent
    letI := Fintype.ofFinite ↥(((⊤ : (ShortGraph (X \ I)).Subgraph).deleteVerts S).verts)
    have hsum := support_sum G
    rw [← Nat.card_eq_fintype_card, remainder_card hcard S] at hsum
    have hfincomp : Fintype.card G.ConnectedComponent ≤ 6 := by
      rw [← Nat.card_eq_fintype_card]
      exact hcomp
    obtain ⟨C, hC, hrest⟩ := component_profile (fun C : G.ConnectedComponent => C.supp.ncard)
      S.ncard (by omega) hle (fun D => D.nonempty_supp.ncard_pos) hfincomp hS hsum hcost
    rcases hC with ⟨hS4, hC5⟩ | ⟨hS3, hC6 | hC7⟩
    · exact color_five_singletons h3 hX' hI hle hcard C (by omega) (by omega) hrest
    · exact color_five_singletons h3 hX' hI hle hcard C (by omega) (by omega) hrest
    · exact h4 r2 X I hX' hI.1 hI.2.1 hI.2.2 S hS hS3 ⟨C, hC7, hrest⟩

end OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1
