import OMAReductions.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1

open Metric Finset OMA.S_mo_196319
open scoped RealInnerProductSpace Classical
open SimpleGraph

private def ShortGraph {d : ℕ} (Y : Finset (Space d)) : SimpleGraph Y where
  Adj x y := x ≠ y ∧ dist x.1 y.1 < 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [_root_.dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem color_of_matching {d : ℕ} {X I : Finset (Space d)}
    (hI : I ⊆ X) (hIcard : I.card = 3) (hXcard : X.card = 2 * d + 3)
    (hind : ∀ x ∈ I, ∀ y ∈ I, dist x y < 1)
    (hM : ∃ M : (ShortGraph (X \ I)).Subgraph, M.IsPerfectMatching) :
    ∃ c : Space d → Fin (d + 1), ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 → c x ≠ c y := by
  classical
  obtain ⟨M, hM⟩ := hM
  let Y := X \ I
  have hYcard : Fintype.card Y = 2 * d := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset hI, hXcard, hIcard]
    omega
  let G := M.spanningCoe
  have hp (y : Y) : ∃! z, G.Adj y z := Subgraph.isPerfectMatching_iff.mp hM y
  have hdeg (y : Y) : G.degree y = 1 := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr (hp y)
  have hEcard : G.edgeFinset.card = d := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    simp only [hdeg, sum_const, card_univ, smul_eq_mul, mul_one] at hsum
    change Fintype.card Y = 2 * G.edgeFinset.card at hsum
    rw [hYcard] at hsum
    omega
  let p (y : Y) : Y := (hp y).exists.choose
  have hpy (y : Y) : G.Adj y (p y) := (hp y).exists.choose_spec
  let edge (y : Y) : G.edgeFinset := ⟨s(y, p y), G.mem_edgeFinset.mpr (hpy y)⟩
  let B := Option G.edgeFinset
  have hB : Fintype.card B = d + 1 := by
    change Fintype.card (Option ↥G.edgeFinset) = d + 1
    rw [Fintype.card_option, Fintype.card_coe, hEcard]
  let e : B ≃ Fin (d + 1) := (Fintype.equivFin B).trans (finCongr hB)
  let f (x : Space d) : B := if h : x ∈ Y then some (edge ⟨x, h⟩) else none
  refine ⟨fun x => e (f x), ?_⟩
  intro x hx y hy hd heq
  have hcol := e.injective heq
  by_cases hxY : x ∈ Y
  · by_cases hyY : y ∈ Y
    · let u : Y := ⟨x, hxY⟩
      let v : Y := ⟨y, hyY⟩
      have huv : u ≠ v := by
        intro he
        have he' : x = y := congrArg Subtype.val he
        rw [he', _root_.dist_self] at hd
        norm_num at hd
      have he : edge u = edge v := Option.some.inj (by simpa only [f, dif_pos hxY, dif_pos hyY, u, v] using hcol)
      have hs : (edge u : Sym2 Y) = s(u, v) := (Sym2.mem_and_mem_iff huv).mp
        ⟨by simp [edge], by rw [he]; simp [edge]⟩
      have hm : G.Adj u v := G.mem_edgeSet.mp (hs ▸ G.mem_edgeFinset.mp (edge u).2)
      have hadj : (ShortGraph Y).Adj u v := M.adj_sub hm
      exact (ne_of_lt hadj.2) hd
    · simp [f, hxY, hyY] at hcol
  · by_cases hyY : y ∈ Y
    · simp [f, hxY, hyY] at hcol
    · have hxi : x ∈ I := by simpa [Y, hx] using hxY
      have hyi : y ∈ I := by simpa [Y, hy] using hyY
      exact (ne_of_lt (hind x hxi y hyi)) hd


private def HasNoShortTriangle {d : ℕ} (X : Finset (Space d)) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X,
    a ≠ b → a ≠ c → b ≠ c → dist a b = 1 ∨ dist a c = 1 ∨ dist b c = 1

private def HasSmallOrthogonalBlock {d : ℕ} (X : Finset (Space d)) : Prop :=
  ∃ A B : Finset (Space d), A ⊆ X ∧ B ⊆ X ∧ 1 ≤ A.card ∧ 2 * d - 5 ≤ A.card ∧
    3 ≤ B.card ∧ HasNoShortTriangle A ∧ HasNoShortTriangle B ∧
    (∀ a ∈ A, ∀ b ∈ B, dist a b = 1) ∧
    (∀ x ∈ X \ B, 3 ≤ (B.filter (fun y => dist x y = 1)).card)


-- W is a union of components of the graph of short pairs on the white vertices.
-- A black vertex with one neighbor in W forces that neighbor to become black.
private inductive ShortForces {d : ℕ} (X : Finset (Space d)) : Finset X → Prop
  | full : ShortForces X Finset.univ
  | step (B W : Finset X) (v w : X)
      (hBW : Disjoint B W) (hv : v ∈ B) (hw : w ∈ W)
      (hclosed : ∀ a ∈ W, ∀ b : X, b ∉ B → b ∉ W → dist a.1 b.1 = 1)
      (hshort : dist v.1 w.1 < 1)
      (hunique : ∀ z ∈ W, z ≠ w → dist v.1 z.1 = 1)
      (hnext : ShortForces X (insert w B)) : ShortForces X B
private def IsShortSet {d : ℕ} (I : Finset (Space d)) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, dist x y < 1

private def ColorableOn {d : ℕ} (Y : Finset (Space d)) (k : ℕ) : Prop :=
  ∃ c : Space d → Fin k, ∀ x ∈ Y, ∀ y ∈ Y, dist x y = 1 → c x ≠ c y

private theorem color_of_card_le {d k : ℕ} {Y : Finset (Space d)}
    (hk : 1 ≤ k) (hY : Y.card ≤ k) : ColorableOn Y k := by
  classical
  let e := Y.equivFin
  refine ⟨fun x => if hx : x ∈ Y then ⟨e ⟨x, hx⟩, (e ⟨x, hx⟩).isLt.trans_le hY⟩
    else ⟨0, hk⟩, ?_⟩
  intro x hx y hy hdist heq
  simp only [dif_pos hx, dif_pos hy, Fin.mk.injEq] at heq
  have hxy : x = y := congrArg Subtype.val (e.injective (Fin.ext heq))
  rw [hxy, _root_.dist_self] at hdist
  norm_num at hdist

private theorem add_short_class {d k : ℕ} {Y I : Finset (Space d)}
    (hI : IsShortSet I) (hcol : ColorableOn (Y \ I) k) : ColorableOn Y (k + 1) := by
  classical
  obtain ⟨c, hc⟩ := hcol
  let c' (x : Space d) : Fin (k + 1) := if x ∈ I then Fin.last k else (c x).castSucc
  refine ⟨c', ?_⟩
  intro x hx y hy hxy heq
  by_cases hxi : x ∈ I <;> by_cases hyi : y ∈ I
  · exact (ne_of_lt (hI x hxi y hyi)) hxy
  · exact Fin.castSucc_ne_last (c y) (by simpa [c', hxi, hyi] using heq.symm)
  · simp [c', hxi, hyi] at heq
  · have hc' : c x ≠ c y := hc x (Finset.mem_sdiff.mpr ⟨hx, hxi⟩)
      y (Finset.mem_sdiff.mpr ⟨hy, hyi⟩) hxy
    exact hc' (by simpa [c', hxi, hyi] using heq)

private theorem short_pair {d : ℕ} {a b : Space d} (hab : dist a b < 1) :
    IsShortSet {a, b} := by
  intro x hx y hy
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · simp
  · exact hab
  · rwa [_root_.dist_comm]
  · simp

private theorem short_triple {d : ℕ} {a b c : Space d}
    (hab : dist a b < 1) (hac : dist a c < 1) (hbc : dist b c < 1) :
    IsShortSet {a, b, c} := by
  intro x hx y hy
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  all_goals first | assumption | (rw [_root_.dist_comm]; assumption) | simp

private theorem color_of_three_pairs {d : ℕ} {Y : Finset (Space d)}
    (hd : 4 ≤ d) (hY : Y.card = d + 3)
    {P Q R : Finset (Space d)}
    (hP : P ⊆ Y) (hQ : Q ⊆ Y \ P) (hR : R ⊆ (Y \ P) \ Q)
    (hp : P.card = 2) (hq : Q.card = 2) (hr : R.card = 2)
    (hsP : IsShortSet P) (hsQ : IsShortSet Q) (hsR : IsShortSet R) : ColorableOn Y d := by
  have hc : ColorableOn (((Y \ P) \ Q) \ R) (d - 3) := by
    apply color_of_card_le (by omega)
    rw [card_sdiff_of_subset hR, hr, card_sdiff_of_subset hQ, hq,
      card_sdiff_of_subset hP, hp, hY]
    omega
  have h := add_short_class hsP (add_short_class hsQ (add_short_class hsR hc))
  rwa [show d - 3 + 1 + 1 + 1 = d by omega] at h

private theorem color_of_short_triple_and_pair {d : ℕ} {Y : Finset (Space d)}
    (hd : 4 ≤ d) (hY : Y.card = d + 3)
    {P Q : Finset (Space d)} (hP : P ⊆ Y) (hQ : Q ⊆ Y \ P)
    (hp : P.card = 3) (hq : Q.card = 2) (hsP : IsShortSet P) (hsQ : IsShortSet Q) :
    ColorableOn Y d := by
  have hc : ColorableOn ((Y \ P) \ Q) (d - 2) := by
    apply color_of_card_le (by omega)
    rw [card_sdiff_of_subset hQ, hq, card_sdiff_of_subset hP, hp, hY]
    omega
  have h := add_short_class hsP (add_short_class hsQ hc)
  rwa [show d - 2 + 1 + 1 = d by omega] at h

private theorem short_pair_exists {d : ℕ} {Y : Finset (Space d)}
    (hdiam : ∀ x ∈ Y, ∀ y ∈ Y, dist x y ≤ 1)
    (hnc : ¬ ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → dist x y = 1) :
    ∃ a ∈ Y, ∃ b ∈ Y, a ≠ b ∧ dist a b < 1 := by
  push Not at hnc
  obtain ⟨a, ha, b, hb, hn, hd⟩ := hnc
  exact ⟨a, ha, b, hb, hn, lt_of_le_of_ne (hdiam a ha b hb) hd⟩

private theorem ne_of_mem_of_notMem {α : Type*} {U : Finset α} {u v : α}
    (hu : u ∈ U) (hv : v ∉ U) : u ≠ v := fun h => hv (h ▸ hu)

private theorem color_of_large_short_set {d : ℕ} {X I : Finset (Space d)}
    (hd : 4 ≤ d) (hcard : X.card = 2 * d + 3)
    (hI : I ⊆ X) (hIc : I.card = d) (hsI : IsShortSet I)
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 1)
    (hsmall : ∀ K ⊆ X, (∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1) → K.card < d) :
    ColorableOn X (d + 1) := by
  classical
  apply add_short_class hsI
  let Y := X \ I
  have hYc : Y.card = d + 3 := by rw [card_sdiff_of_subset hI, hcard, hIc]; omega
  have hYX : Y ⊆ X := sdiff_subset
  have hextract (U : Finset (Space d)) (hUX : U ⊆ X) (hc : d ≤ U.card) :
      ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ dist a b < 1 :=
    short_pair_exists (fun a ha b hb => hdiam a (hUX ha) b (hUX hb))
      (fun hcl => (not_lt_of_ge hc) (hsmall U hUX hcl))
  by_cases ht : HasNoShortTriangle Y
  · obtain ⟨a, ha, b, hb, hab, dab⟩ := hextract Y hYX (by omega)
    let P : Finset (Space d) := {a, b}
    have hP : P ⊆ Y := by simp [P, insert_subset_iff, singleton_subset_iff, ha, hb]
    have hPc : P.card = 2 := card_eq_two.mpr ⟨a, b, hab, rfl⟩
    let Z := Y \ P
    have hZY : Z ⊆ Y := sdiff_subset
    have hZc : Z.card = d + 1 := by rw [card_sdiff_of_subset hP, hYc, hPc]; omega
    obtain ⟨c, hc, e, he, hce, dce⟩ := hextract Z (hZY.trans hYX) (by omega)
    let Q : Finset (Space d) := {c, e}
    have hQ : Q ⊆ Z := by simp [Q, insert_subset_iff, singleton_subset_iff, hc, he]
    have hQc : Q.card = 2 := card_eq_two.mpr ⟨c, e, hce, rfl⟩
    let W := Z \ Q
    have hWZ : W ⊆ Z := sdiff_subset
    have hWX : W ⊆ X := hWZ.trans (hZY.trans hYX)
    have hWc : W.card = d - 1 := by rw [card_sdiff_of_subset hQ, hZc, hQc]; omega
    by_cases hw : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → dist u v = 1
    · have hfind (x : Space d) (hx : x ∈ Y) (hxW : x ∉ W) : ∃ z ∈ W, dist x z < 1 := by
        by_contra! hn
        have hcard' : (insert x W).card = d := by rw [card_insert_of_notMem hxW, hWc]; omega
        have hsub : insert x W ⊆ X := insert_subset (hYX hx) hWX
        have hcl : ∀ u ∈ insert x W, ∀ v ∈ insert x W, u ≠ v → dist u v = 1 := by
          intro u hu v hv huv
          rcases mem_insert.mp hu with rfl | huW
          · rcases mem_insert.mp hv with rfl | hv
            · exact (huv rfl).elim
            · exact le_antisymm (hdiam u (hYX hx) v (hWX hv)) (hn v hv)
          · rcases mem_insert.mp hv with rfl | hv
            · rw [_root_.dist_comm]
              exact le_antisymm (hdiam v (hYX hx) u (hWX huW)) (hn u huW)
            · exact hw u huW v hv huv
        exact (ne_of_lt (hsmall _ hsub hcl)) hcard'
      have han : a ∉ W := fun h => (mem_sdiff.mp (hWZ h)).2 (by simp [P])
      have hbn : b ∉ W := fun h => (mem_sdiff.mp (hWZ h)).2 (by simp [P])
      obtain ⟨u, hu, hau⟩ := hfind a ha han
      obtain ⟨v, hv, hbv⟩ := hfind b hb hbn
      have huv : u ≠ v := by
        intro hh
        subst v
        rcases ht a ha b hb u (hZY (hWZ hu)) hab (ne_of_mem_of_notMem hu han).symm
            (ne_of_mem_of_notMem hu hbn).symm with h | h | h
        · exact (ne_of_lt dab) h
        · exact (ne_of_lt hau) h
        · exact (ne_of_lt hbv) h
      let A : Finset (Space d) := {a, u}
      let B : Finset (Space d) := {b, v}
      have hA : A ⊆ Y := by simp [A, insert_subset_iff, singleton_subset_iff, ha, hZY (hWZ hu)]
      have hBb : b ∈ Y \ A := by
        refine mem_sdiff.mpr ⟨hb, ?_⟩
        simp [A, hab.symm, (ne_of_mem_of_notMem hu hbn).symm]
      have hBv : v ∈ Y \ A := by
        refine mem_sdiff.mpr ⟨hZY (hWZ hv), ?_⟩
        simp [A, ne_of_mem_of_notMem hv han, huv.symm]
      have hB : B ⊆ Y \ A := by simp [B, insert_subset_iff, singleton_subset_iff, hBb, hBv]
      have hQ' : Q ⊆ (Y \ A) \ B := by
        intro x hx
        have hxZ := hQ hx
        have hxan : x ≠ a := fun hh => (mem_sdiff.mp hxZ).2 (hh ▸ (by simp [P] : a ∈ P))
        have hxbn : x ≠ b := fun hh => (mem_sdiff.mp hxZ).2 (hh ▸ (by simp [P] : b ∈ P))
        have hxun : x ≠ u := fun hh => (mem_sdiff.mp hu).2 (hh ▸ hx)
        have hxvn : x ≠ v := fun hh => (mem_sdiff.mp hv).2 (hh ▸ hx)
        refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hZY hxZ, ?_⟩, ?_⟩
        · simp [A, hxan, hxun]
        · simp [B, hxbn, hxvn]
      exact color_of_three_pairs hd hYc hA hB hQ'
        (card_eq_two.mpr ⟨a, u, (ne_of_mem_of_notMem hu han).symm, rfl⟩)
        (card_eq_two.mpr ⟨b, v, (ne_of_mem_of_notMem hv hbn).symm, rfl⟩) hQc
        (short_pair hau) (short_pair hbv) (short_pair dce)
    · obtain ⟨u, hu, v, hv, huv, duv⟩ := short_pair_exists
        (fun a ha b hb => hdiam a (hWX ha) b (hWX hb)) hw
      exact color_of_three_pairs hd hYc hP hQ
        (by simpa only [insert_subset_iff, singleton_subset_iff] using And.intro hu hv) hPc hQc (card_eq_two.mpr ⟨u, v, huv, rfl⟩)
        (short_pair dab) (short_pair dce) (short_pair duv)
  · unfold HasNoShortTriangle at ht
    push Not at ht
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, dab, dac, dbc⟩ := ht
    let P : Finset (Space d) := {a, b, c}
    have hP : P ⊆ Y := by simp [P, insert_subset_iff, singleton_subset_iff, ha, hb, hc]
    have hPc : P.card = 3 := card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
    let Z := Y \ P
    have hZX : Z ⊆ X := sdiff_subset.trans hYX
    have hZc : Z.card = d := by rw [card_sdiff_of_subset hP, hYc, hPc]; omega
    obtain ⟨u, hu, v, hv, huv, duv⟩ := hextract Z hZX (by omega)
    exact color_of_short_triple_and_pair hd hYc hP (by simpa only [insert_subset_iff, singleton_subset_iff] using And.intro hu hv) hPc
      (card_eq_two.mpr ⟨u, v, huv, rfl⟩)
      (short_triple (lt_of_le_of_ne (hdiam a (hYX ha) b (hYX hb)) dab)
        (lt_of_le_of_ne (hdiam a (hYX ha) c (hYX hc)) dac)
        (lt_of_le_of_ne (hdiam b (hYX hb) c (hYX hc)) dbc))
      (short_pair duv)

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
private structure ResidualConfiguration {d : ℕ} (r2 : ℝ) (X : Finset (Space d)) : Prop where
  radius_ge : (1 : ℝ) / 3 ≤ r2
  radius_lt : r2 < (1 : ℝ) / 2
  card_eq : X.card = 2 * d + 3
  norm_sq : ∀ x ∈ X, ‖x‖ ^ 2 = r2
  diam_le : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 1
  degree_bounds : ∀ x ∈ X, d + 1 ≤ (X.filter (fun y => dist x y = 1)).card ∧
    (X.filter (fun y => dist x y = 1)).card ≤ 2 * d
  no_dominated : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬ (∀ z ∈ X, dist x z = 1 → dist y z = 1)
  small_cliques : ∀ K ⊆ X, (∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1) → K.card < d
  small_short_sets : ∀ I ⊆ X, IsShortSet I → I.card < d
  short_triple : ∃ I, IsShortTriple X I
  no_join : ¬ ∃ A B : Finset (Space d),
    A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = X ∧
      ∀ a ∈ A, ∀ b ∈ B, dist a b = 1
  deletions_colorable : ∀ X' ⊂ X,
    ∃ c : Space d → Fin (d + 1), ∀ x ∈ X', ∀ y ∈ X', dist x y = 1 → c x ≠ c y
  no_clique_cycle : ¬ HasCliqueCycle X
  no_small_block : ¬ HasSmallOrthogonalBlock X
  forcing_seeds_large : ∀ B : Finset X, ShortForces X B → d + 1 < B.card
  tutte_obstructions : ∀ I, IsShortTriple X I →
    ∃ S : Set ↥(X \ I), (ShortGraph (X \ I)).IsTutteViolator S
  triple_deletions_hard : ∀ I, IsShortTriple X I →
    ¬ ∃ c : Space d → Fin d, ∀ x ∈ X \ I, ∀ y ∈ X \ I, dist x y = 1 → c x ≠ c y

-- A unit-distance clique of size d gives d orthogonal lifted directions.
-- The remaining coordinate separates the extra color class.
def H1 : Prop :=
  ∀ (d : ℕ) (r2 : ℝ) (X K : Finset (Space d)),
    r2 < (1 : ℝ) / 2 → K ⊆ X → K.card = d →
    (∀ x ∈ X, ‖x‖ ^ 2 = r2) →
    (∀ x ∈ X, ∀ y ∈ X, dist x y ≤ 1) →
    (∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1) →
    ∃ c : Space d → Fin (d + 1), ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 → c x ≠ c y

-- Orthogonal block rank bounds and positive semidefinite zero forcing
-- exclude candidate graphs before solving the two dimension-specific cases.
def H2 : Prop :=
  (∀ (d : ℕ) (r2 : ℝ) (X : Finset (Space d)),
    r2 < (1 : ℝ) / 2 → (∀ x ∈ X, ‖x‖ ^ 2 = r2) → HasSmallOrthogonalBlock X →
    ∃ A B : Finset (Space d), A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = X ∧
      ∀ a ∈ A, ∀ b ∈ B, dist a b = 1) ∧
  (∀ (d : ℕ) (r2 : ℝ) (X : Finset (Space d)) (B : Finset X),
    r2 < (1 : ℝ) / 2 → (∀ x ∈ X, ‖x‖ ^ 2 = r2) → ShortForces X B →
    X.card ≤ d + 1 + B.card)

def H3 : Prop :=
  ∀ (r2 : ℝ) (X : Finset (Space 7)), ResidualConfiguration r2 X → False

def H4 : Prop :=
  ∀ (r2 : ℝ) (X : Finset (Space 8)), ResidualConfiguration r2 X → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H4 := by
  classical
  intro h1 h2 h3 h4 d r2 X hd7 hd8 hrge hrlt hcard hnorm hdiam hdeg hndom
    hcl hind hjoin hcrit hcycle
  by_contra hnot
  have hsmall (K : Finset (Space d)) (hK : K ⊆ X)
      (hKK : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y = 1) : K.card < d := by
    have hle := hcl K hK hKK
    by_contra! hge
    exact hnot (h1 d r2 X K hrlt hK (by omega) hnorm hdiam hKK)
  have hshort (I : Finset (Space d)) (hI : I ⊆ X) (hs : IsShortSet I) : I.card < d := by
    by_contra! hge
    obtain ⟨J, hJI, hJ⟩ := Finset.exists_subset_card_eq hge
    exact hnot (color_of_large_short_set (by omega) hcard (hJI.trans hI) hJ
      (fun x hx y hy => hs x (hJI hx) y (hJI hy)) hdiam hsmall)
  have htriple : ∃ I, IsShortTriple X I := by
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, dab, dac, dbc⟩ := hind
    refine ⟨{a, b, c}, ?_, ?_, ?_⟩
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · exact Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
    · intro x hx y hy
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      all_goals first | assumption | (rw [_root_.dist_comm]; assumption) | simp
  have hbarrier (I : Finset (Space d)) (hI : IsShortTriple X I) :
      ∃ S : Set ↥(X \ I), (ShortGraph (X \ I)).IsTutteViolator S := by
    by_contra! hno
    have hM := (SimpleGraph.tutte).mpr hno
    exact hnot (color_of_matching hI.1 hI.2.1 hcard hI.2.2 hM)
  have hforce (B : Finset X) (hB : ShortForces X B) : d + 1 < B.card := by
    have hdim := h2.2 d r2 X B hrlt hnorm hB
    omega
  have hR : ResidualConfiguration r2 X :=
    ⟨hrge, hrlt, hcard, hnorm, hdiam, hdeg, hndom, hsmall, hshort, htriple, hjoin, hcrit, hcycle,
      fun hblock => hjoin (h2.1 d r2 X hrlt hnorm hblock), hforce, hbarrier,
      fun I hI hc => hnot (add_short_class hI.2.2 hc)⟩
  rcases (show d = 7 ∨ d = 8 by omega) with rfl | rfl
  · exact h3 r2 X hR
  · exact h4 r2 X hR

end OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
