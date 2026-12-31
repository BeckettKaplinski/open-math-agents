import OMAReductions.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1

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
private def partitions : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, n => if n = 0 then [[]] else []
  | fuel + 1, b, n =>
    if n = 0 then [[]] else
      ((List.range (n + 1)).filter (fun k => decide (b ≤ k))).flatMap
        (fun k => (partitions fuel k (n - k)).map (List.cons k))

private lemma sum_partition (l : List ℕ) (fuel b : ℕ) (hb : 0 < b)
    (hlo : ∀ x ∈ l, b ≤ x) (hord : l.Pairwise (· ≤ ·)) (hlen : l.length ≤ fuel) :
    l ∈ partitions fuel b l.sum := by
  induction l generalizing fuel b with
  | nil => cases fuel <;> simp [partitions]
  | cons a l ih =>
    have hba := hlo a (by simp)
    have ha : 0 < a := hb.trans_le hba
    obtain ⟨hord, hsort⟩ := List.pairwise_cons.mp hord
    cases fuel with
    | zero => simp at hlen
    | succ fuel =>
      have hpos : a + l.sum ≠ 0 := by omega
      have he : a + l.sum - a = l.sum := by omega
      have haR : a < a + l.sum + 1 := by omega
      rw [List.sum_cons, partitions, if_neg hpos, List.mem_flatMap]
      refine ⟨a, by simp [haR, hba], ?_⟩
      rw [he]
      exact List.mem_map.mpr ⟨l, ih fuel a ha hord hsort (by simpa using hlen), rfl⟩

private lemma sums {α : Type} [Fintype α] (f : α → ℕ) :
    ∃ l : List ℕ, l.Pairwise (· ≤ ·) ∧
      (∀ x ∈ l, ∃ a, f a = x) ∧
      (∀ a, f a ∈ l) ∧
      l.length = Fintype.card α ∧
      l.sum = ∑ a, f a ∧
      (l.map (min 3)).sum = ∑ a, min 3 (f a) ∧
      l.countP (fun x => x % 2 == 1) = {a | Odd (f a)}.ncard ∧
      (l : Multiset ℕ) = (univ : Finset α).val.map f := by
  classical
  let t : List α := (univ : Finset α).toList
  let l := (t.map f).mergeSort (fun a b => decide (a ≤ b))
  have hp : l.Perm (t.map f) := List.mergeSort_perm _ _
  refine ⟨l, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact List.pairwise_mergeSort' (r := (· ≤ ·)) _
  · intro x hx
    exact (List.mem_map.mp (hp.mem_iff.mp hx))
      |>.imp (fun a h => h.2)
  · intro a
    exact hp.mem_iff.mpr (List.mem_map.mpr ⟨a, by simp [t], rfl⟩)
  · rw [hp.length_eq, List.length_map]
    simp [t]
  · rw [hp.sum_eq]
    simpa [t] using (List.sum_toFinset f (Finset.nodup_toList (s := (univ : Finset α)))).symm
  · rw [(hp.map (min 3)).sum_eq, List.map_map]
    simpa [t, Function.comp_def] using
      (List.sum_toFinset (fun a => min 3 (f a)) (Finset.nodup_toList (s := (univ : Finset α)))).symm
  · rw [hp.countP_eq, List.countP_map, List.countP_eq_length_filter]
    have hc : {a | Odd (f a)}.ncard = (univ.filter (fun a => Odd (f a))).card := by
      rw [← Set.ncard_coe_finset, Finset.coe_filter]
      simp
    have ht : (t.filter (fun a => f a % 2 == 1)).toFinset =
        univ.filter (fun a => Odd (f a)) := by
      ext a
      simp [t, Nat.odd_iff]
    rw [hc]
    rw [← ht, List.toFinset_card_of_nodup ((Finset.nodup_toList _).filter _)]
    rfl

  · have ht : (t : Multiset α) = (univ : Finset α).val := Finset.coe_toList _
    calc
      (l : Multiset ℕ) = (t.map f : List ℕ) := Quot.sound hp
      _ = (univ : Finset α).val.map f :=
        (Multiset.map_coe f t).symm.trans (congrArg (Multiset.map f) ht)


private def profilesWithBounds (s : ℕ) : List (List ℕ) :=
  (partitions 6 1 (14 - s)).filter fun l =>
    decide ((s = 0 → 1 ∉ l) ∧ s < l.countP (fun x => x % 2 == 1) ∧
      (l.map (min 3)).sum ≤ 8)

private def profiles0 : List (List ℕ) :=
  [[2, 3, 9], [2, 5, 7], [3, 11], [5, 9], [7, 7]]

private def profiles1 : List (List ℕ) :=
  [[1, 1, 1, 1, 9], [1, 1, 1, 2, 8], [1, 1, 1, 10], [1, 1, 2, 9],
   [1, 1, 3, 8], [1, 1, 4, 7], [1, 1, 5, 6], [1, 1, 11], [1, 3, 9], [1, 5, 7]]

private def profiles2 : List (List ℕ) :=
  [[1, 1, 1, 1, 8], [1, 1, 1, 2, 7], [1, 1, 1, 9], [1, 1, 3, 7], [1, 1, 5, 5]]

private lemma profiles0_computed : profilesWithBounds 0 = profiles0 := by
  decide +kernel

private lemma profiles1_computed :
    profilesWithBounds 1 = [1, 1, 1, 1, 1, 8] :: profiles1 := by
  decide +kernel

private lemma profiles2_computed :
    profilesWithBounds 2 = [1, 1, 1, 1, 1, 7] :: profiles2 := by
  decide +kernel

private def RemainingCase (s : ℕ) (profiles : List (List ℕ)) : Prop :=
  ∀ (r2 : ℝ) (X I : Finset (Space 7)), Residual r2 X → IsShortTriple X I →
    ∀ S : Set ↥(X \ I), (ShortGraph (X \ I)).IsTutteViolator S → S.ncard = s →
      ∀ l ∈ profiles,
        (l : Multiset ℕ) = (letI := Fintype.ofFinite (Remainder S).ConnectedComponent;
          (Finset.univ :
          Finset (Remainder S).ConnectedComponent).val.map (fun C => C.supp.ncard)) → False

def H1 : Prop := RemainingCase 0 profiles0

def H2 : Prop := RemainingCase 1 profiles1

def H3 : Prop := RemainingCase 2 profiles2

-- Five components outside a large component supply five pairwise unit distances.
def H4 : Prop :=
  ∀ (X Y : Finset (Space 7)), Y ⊆ X →
    (∀ a ∈ X, ∀ b ∈ X, dist a b ≤ 1) →
    (∀ K ⊆ X, (∀ a ∈ K, ∀ b ∈ K, a ≠ b → dist a b = 1) → K.card < 7) →
    (∀ K ⊆ X, (∀ a ∈ K, ∀ b ∈ K, dist a b < 1) → K.card < 7) →
    ∀ (S : Set ↥Y), 6 ≤ Nat.card (Remainder S).ConnectedComponent →
      (∃ C : (Remainder S).ConnectedComponent, 7 ≤ C.supp.ncard) → False

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1.H2 := by
  classical
  intro h0 h1 h2 hlarge r2 X I hr hIX hIcard hshort S hT hs hcost
  change (ShortGraph (X \ I)).IsTutteViolator S at hT
  change BlockCost S ≤ 8 at hcost
  have hX : Residual r2 X := by
    obtain ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p⟩ := hr
    exact ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p⟩
  have hI : IsShortTriple X I := ⟨hIX, hIcard, hshort⟩
  let Y := X \ I
  let G := Remainder S
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  letI : Fintype (↥(((⊤ : (ShortGraph Y).Subgraph).deleteVerts S).verts)) :=
    Fintype.ofFinite _
  have hY : Y.card = 14 := by
    rw [Finset.card_sdiff_of_subset hIX, hX.card_eq, hIcard]
  have hK := components_le_six (sdiff_subset (s := X) (t := I)) hX.diam_le hX.small_cliques S
  rw [Nat.card_eq_fintype_card] at hK
  have hsum := support_sum G
  rw [← Nat.card_eq_fintype_card, remainder_card hY S] at hsum
  let f (C : G.ConnectedComponent) := C.supp.ncard
  obtain ⟨l, hord, hmem, _, hlen, hls, hlc, hlo, hperm⟩ := sums f
  have hofs : S.ncard = 0 → 1 ∉ l := by
    intro hz hone
    obtain ⟨C, hC⟩ := hmem 1 hone
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hC
    obtain ⟨u, hu, _⟩ := singleton_near_separator hX hIX hshort C ha
    have hSempty : S = ∅ := (Set.ncard_eq_zero (Set.toFinite S)).mp hz
    simpa [hSempty] using hu
  have hl0 : ∀ x ∈ l, 1 ≤ x := by
    intro x hx
    obtain ⟨C, hC⟩ := hmem x hx
    rw [← hC]
    exact C.nonempty_supp.ncard_pos
  have hls' : l.sum = 14 - S.ncard := hls.trans hsum
  have hbel : l ∈ profilesWithBounds S.ncard := by
    have hpart := sum_partition l 6 1 (by decide +kernel) hl0 hord (hlen.trans_le hK)
    rw [hls'] at hpart
    have hodd : S.ncard < {C : G.ConnectedComponent | Odd (f C)}.ncard := hT
    have hc : (∑ C : G.ConnectedComponent, min 3 (f C)) ≤ 8 := hcost
    refine List.mem_filter.mpr ⟨hpart, decide_eq_true ⟨hofs, ?_, ?_⟩⟩
    · rw [hlo]; exact hodd
    · rw [hlc]; exact hc
  have elimLarge (n : ℕ) (hn : 7 ≤ n) (he : l = [1, 1, 1, 1, 1, n]) : False := by
    apply hlarge X Y sdiff_subset hX.diam_le hX.small_cliques hX.small_short_sets S
    · rw [Nat.card_eq_fintype_card, ← hlen, he]
      exact le_rfl
    · obtain ⟨C, hC⟩ := hmem n (by simp [he])
      exact ⟨C, by change 7 ≤ f C; rwa [hC]⟩
  have hcases : S.ncard = 0 ∨ S.ncard = 1 ∨ S.ncard = 2 := by omega
  rcases hcases with he | he | he
  · rw [he, profiles0_computed] at hbel
    exact h0 r2 X I hX hI S hT he l hbel hperm
  · rw [he, profiles1_computed, List.mem_cons] at hbel
    exact hbel.elim (elimLarge 8 (by decide +kernel)) (fun h => h1 r2 X I hX hI S hT he l h hperm)
  · rw [he, profiles2_computed, List.mem_cons] at hbel
    exact hbel.elim (elimLarge 7 (by decide +kernel)) (fun h => h2 r2 X I hX hI S hT he l h hperm)

end OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1
