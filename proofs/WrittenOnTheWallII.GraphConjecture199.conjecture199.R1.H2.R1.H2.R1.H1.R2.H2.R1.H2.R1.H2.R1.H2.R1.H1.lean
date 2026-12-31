import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1

/-!
# One-toughness of the triangle-free residual

A cut violating toughness has exactly one more component than deleted
vertices. The induced-tree bound constrains how far the sets of components
seen by deleted vertices can differ. Diameter three propagates this bound
to every component. A count of incidences near a maximal row then forces
the graph to be bipartite.
-/

open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1

/-
Suppose deleting m vertices leaves m+1 components. Let a row be the set of
components seen by one deleted vertex, and k the connectivity. Incidence
forces some row A of size k+1. Its components are singletons. Rows hitting
A have large intersection with A; rows missing A lose at least three slots.
We count the lost slots separately from the intersection bound.
-/

namespace Toughness199

section Counts

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]

omit [Fintype I] in
private lemma countHits (R : X → Finset I) (A : Finset I) :
    ∑ u, (R u ∩ A).card = ∑ i ∈ A, (univ.filter fun u => i ∈ R u).card := by
  classical
  have h (u : X) : (R u ∩ A).card = ∑ i ∈ A, if i ∈ R u then 1 else 0 := by
    rw [← sum_filter]
    simp [filter_mem_eq_inter, inter_comm]
  simp_rw [h]
  rw [sum_comm]
  simp

private lemma totalHits (R : X → Finset I) (k : ℕ) (hc : Fintype.card I = Fintype.card X + 1)
    (hcol : ∀ i, k ≤ (univ.filter fun u => i ∈ R u).card) :
    k * Fintype.card X + k ≤ ∑ u, (R u).card := by
  have hh := countHits R univ
  simp only [inter_univ] at hh
  rw [hh]
  calc
    _ = ∑ _i : I, k := by simp [hc, Nat.mul_add, Nat.mul_comm]
    _ ≤ _ := sum_le_sum (fun i _ => hcol i)

private lemma fullRow (R : X → Finset I) (k : ℕ) (hk : 2 ≤ k)
    (hc : Fintype.card I = Fintype.card X + 1)
    (hcol : ∀ i, k ≤ (univ.filter fun u => i ∈ R u).card)
    (hrow : ∀ u, (R u).card ≤ k + 1) :
    ∃ u, (R u).card = k + 1 := by
  by_contra! hn
  have hle : ∑ u, (R u).card ≤ ∑ _u : X, k := sum_le_sum fun u _ => by
    have := hrow u
    have := hn u
    omega
  simp only [sum_const, card_univ, smul_eq_mul, mul_comm (Fintype.card X)] at hle
  have := totalHits R k hc hcol
  omega

omit [Fintype I] in
private lemma rowDiff {A B : Finset I} (k : ℕ)
    (h : ((A \ B) ∪ (B \ A)).card ≤ k) :
    A.card + B.card ≤ k + 2 * (A ∩ B).card := by
  have hd : Disjoint (A \ B) (B \ A) :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  rw [card_union_of_disjoint hd] at h
  have h₁ := card_sdiff_add_card_inter A B
  have h₂ := card_sdiff_add_card_inter B A
  rw [inter_comm B] at h₂
  omega

private lemma rowContradiction [DecidableEq X] (R : X → Finset I) (k : ℕ)
    (hk : 2 ≤ k) (hc : Fintype.card I = Fintype.card X + 1)
    (hcol : ∀ i, k ≤ (univ.filter fun u => i ∈ R u).card)
    (p : X) (hp : (R p).card = k + 1)
    (hcol' : ∀ i ∈ R p, (univ.filter fun u => i ∈ R u).card ≤ k + 1)
    (hover : ∀ u, (R u ∩ R p).Nonempty → (R u).card + 2 ≤ 2 * (R u ∩ R p).card)
    (hloss : ∀ u, ¬ (R u ∩ R p).Nonempty → (R u).card + 2 ≤ k)
    (hcharge : ∀ t : X → ℕ, (∀ u, t u ≤ 1) →
      (∀ u, (R u ∩ R p).Nonempty → t u = 0) →
      (∀ u, ¬ (R u ∩ R p).Nonempty → t u = 1) →
      (∑ u, (R u).card) + (∑ u, t u) + k ≤ (k+1) * Fintype.card X) :
    False := by
  classical
  let t (u : X) : ℕ := if (R u ∩ R p).Nonempty then 0 else 1
  have htot := totalHits R k hc hcol
  have hslack := hcharge t (by intro u; unfold t; split <;> omega)
    (by intro u h; simp [t,h]) (by intro u h; simp [t,h])
  have hm : 2*k + ∑ u, t u ≤ Fintype.card X := by
    rw [add_mul, one_mul] at hslack
    omega
  have hA : (∑ u, (R u ∩ R p).card) ≤ (k+1)*(k+1) := by
    rw [countHits]
    calc
      _ ≤ ∑ _i ∈ R p, (k+1) := sum_le_sum fun i hi => hcol' i hi
      _ = _ := by simp [hp]
  have hlocal (u : X) :
      (R u).card + 2 + (if u = p then k - 1 else 0) ≤
      2 * (R u ∩ R p).card + (k+1) * t u := by
    by_cases he : u = p
    · subst u
      rw [if_pos rfl, inter_self, hp]
      omega
    rw [if_neg he]
    by_cases h : (R u ∩ R p).Nonempty
    · simpa [t,h] using hover u h
    · have := hloss u h
      simp only [t, if_neg h, mul_one]
      omega
  have hs := sum_le_sum (s := univ) (fun u _ => hlocal u)
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, sum_ite_eq',
    mem_univ, if_true, ← mul_sum] at hs
  have hm' := Nat.mul_le_mul_left (k+1) hm
  rw [mul_add] at hm'
  rw [add_mul (a := k) (b := 1) (c := Fintype.card X), one_mul] at hm'
  have he : 2 * ((k+1)*(k+1)) = 2*k*k + 4*k + 2 := by ring
  have he' : (k+1)*(2*k) = 2*k*k + 2*k := by ring
  omega

end Counts


section Charge

variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]

/-- Charge a unit for a row missing A. Either one whole column has a spare
unit at each of its rows, or an internal edge forces at least k spare units. -/
private lemma chargeBound (R : X → Finset I) (k : ℕ) (hk : 2 ≤ k)
    (p : X) (hrow : ∀ u, (R u).card ≤ k+1)
    (hloss : ∀ u, ¬ (R u ∩ R p).Nonempty → (R u).card + 2 ≤ k)
    (halt : (∃ E : Finset X, k ≤ E.card ∧ ∀ u ∈ E, (R u).card ≤ k) ∨
      (∃ q : X, ∃ E : Finset X, q ∉ E ∧
        2*(R q).card ≤ k ∧ k ≤ E.card + (R q).card ∧
        ∀ u ∈ E, (R u).card + (R q).card ≤ k))
    (t : X → ℕ) (ht : ∀ u, t u ≤ 1)
    (ht0 : ∀ u, (R u ∩ R p).Nonempty → t u = 0)
    (_ht1 : ∀ u, ¬ (R u ∩ R p).Nonempty → t u = 1) :
    (∑ u, (R u).card) + (∑ u, t u) + k ≤ (k+1) * Fintype.card X := by
  have h : ∃ f : X → ℕ, k ≤ ∑ u, f u ∧ ∀ u,
      (R u).card + t u + f u ≤ k+1 := by
    rcases halt with ⟨E,hE,hE'⟩ | ⟨q,E,hq,hr,hsize,hE⟩
    · refine ⟨fun u => if u ∈ E then 1 else 0, by simpa using hE, ?_⟩
      intro u
      dsimp only
      have := hrow u
      by_cases hu : u ∈ E
      · have hu' := hE' u hu
        by_cases ho : (R u ∩ R p).Nonempty
        · rw [if_pos hu, ht0 u ho]
          omega
        · rw [if_pos hu]
          have := hloss u ho
          have := ht u
          omega
      · rw [if_neg hu]
        by_cases ho : (R u ∩ R p).Nonempty
        · rw [ht0 u ho]
          omega
        · have := hloss u ho
          have := ht u
          omega
    · let r := (R q).card
      refine ⟨fun u => (if u ∈ E then r else 0) + (if u = q then k-r else 0), ?_, ?_⟩
      · rw [sum_add_distrib, ← sum_filter]
        simp only [filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul,
          sum_ite_eq', mem_univ, if_true]
        change 2*r ≤ k at hr
        change k ≤ E.card + r at hsize
        have h1 : r ≤ E.card := by omega
        have h2 : 1 ≤ E.card := by omega
        have h3 := Nat.mul_le_mul_right r h2
        omega
      · intro u
        dsimp only
        have := ht u
        by_cases he : u = q
        · subst u
          rw [if_neg hq, if_pos rfl]
          unfold r
          omega
        rw [if_neg he]
        by_cases hu : u ∈ E
        · rw [if_pos hu]
          have := hE u hu
          unfold r
          omega
        rw [if_neg hu]
        by_cases ho : (R u ∩ R p).Nonempty
        · rw [ht0 u ho]
          have := hrow u
          omega
        · have := hloss u ho
          omega
  obtain ⟨f,hf,hf'⟩ := h
  have hh := sum_le_sum (s := univ) (fun u _ => hf' u)
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_comm (Fintype.card X)] at hh
  rw [add_mul, one_mul]
  omega

end Charge


section Geometry

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {G : SimpleGraph V} {U : Finset V}

omit [Fintype V] [DecidableEq V] in
private lemma noTri (hf : G.CliqueFree 3) {x y z : V}
    (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) : False := by
  classical
  apply hf {x, y, z}
  constructor
  · intro a ha b hb hn
    simp only [mem_coe, mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact (hn rfl).elim | exact xy | exact xy.symm | exact xz | exact xz.symm |
        exact yz | exact yz.symm
  · simp [xy.ne, xz.ne, yz.ne]

-- Use the same neighbor-cut argument as the bipartite reduction.

private lemma minDegree [DecidableRel G.Adj] (v : V) :
    vertexConnectivity G ≤ (G.neighborFinset v).card := by
  classical
  let N := G.neighborFinset v
  let K := G.induce ((N : Set V)ᶜ)
  let x : ↥((N : Set V)ᶜ) := ⟨v, by simp [N]⟩
  unfold vertexConnectivity
  split_ifs
  · omega
  apply csInf_le'
  refine ⟨N, rfl, ?_⟩
  by_cases hK : K.Connected
  · right
    have hx (y : ↥((N : Set V)ᶜ)) : x = y := by
      have hreach := (K.reachable_iff_reflTransGen x y).mp (hK x y)
      induction hreach with
      | refl => rfl
      | tail _ he ih =>
        rename_i a b hab
        rw [← ih] at he
        have hadj : G.Adj v b.val := he
        exact (b.property ((G.mem_neighborFinset v b.val).mpr hadj)).elim
    have hset : insert v N = univ := by
      ext y
      simp only [mem_insert, mem_univ, iff_true]
      by_cases hy : y ∈ N
      · exact Or.inr hy
      · exact Or.inl (congrArg Subtype.val (hx ⟨y,hy⟩)).symm
    have hv : v ∉ N := by simp [N]
    have hcard := congrArg Finset.card hset
    rw [card_insert_of_notMem hv, card_univ] at hcard
    omega
  · exact Or.inl hK



/-- Incidence data for the assumed cut. -/
private structure Cut (G : SimpleGraph V) (U : Finset V) (I : Type)
    [Fintype I] [DecidableEq I] where
  C : I → Set V
  R : U → Finset I
  hn : ∀ i, (C i).Nonempty
  hout : ∀ i x, x ∈ C i → x ∉ U
  cover : ∀ x ∉ U, ∃ i, x ∈ C i
  sep : ∀ {i j : I} {x y : V}, i ≠ j → x ∈ C i → y ∈ C j → x ≠ y ∧ ¬ G.Adj x y
  conn : ∀ i, (G.induce (C i)).Connected
  touch : ∀ u i, i ∈ R u ↔ ∃ x ∈ C i, G.Adj u.val x
  lower : ∀ i, vertexConnectivity G ≤ (univ.filter fun u => i ∈ R u).card
  upper : ∀ u, (R u).card ≤ vertexConnectivity G + 1
  diff : ∀ u v, u ≠ v → (R u ∩ R v).Nonempty →
    ((R u \ R v) ∪ (R v \ R u)).card ≤ vertexConnectivity G

variable (D : Cut G U I)

private lemma Cut.singletonAt (hf : G.CliqueFree 3)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (u : U) (hu : (D.R u).card = vertexConnectivity G + 1)
    (i : I) (hi : i ∈ D.R u) : (D.C i).Subsingleton := by
  let C' (j : D.R u) := D.C j.val
  have hsep : ∀ {a b : D.R u} {x y : V}, a ≠ b → x ∈ C' a → y ∈ C' b →
      x ≠ y ∧ ¬ G.Adj x y := fun h hx hy => D.sep (fun e => h (Subtype.ext e)) hx hy
  have hsize : largestInducedTreeSize G ≤ Fintype.card (D.R u) + 1 := by
    rw [Fintype.card_coe, hu]
    omega
  obtain ⟨hfull,hcl⟩ := tight_cut_component_structure u.val C' hsep
    (fun j h => D.hout _ _ h u.property) (fun j => D.conn j.val)
    (fun j => (D.touch u j.val).mp j.property) hsize
  intro x hx y hy
  by_contra hn
  exact noTri hf (hfull ⟨i,hi⟩ x hx) (hfull ⟨i,hi⟩ y hy) (hcl ⟨i,hi⟩ x y hx hy hn)

private lemma Cut.chooseLeaves (u v : U) :
    ∃ S : Finset V, S.card = (D.R u \ D.R v).card ∧ G.IsIndepSet (S : Set V) ∧
      (∀ x ∈ S, ∃ i ∈ D.R u \ D.R v, x ∈ D.C i) ∧
      (∀ x ∈ S, G.Adj u.val x ∧ ¬ G.Adj v.val x) := by
  let J := D.R u \ D.R v
  have hex (i : J) : ∃ x ∈ D.C i.val, G.Adj u.val x :=
    (D.touch _ _).mp (mem_sdiff.mp i.property).1
  choose f hf ha using hex
  have hinj : Function.Injective f := by
    intro i j he
    apply Subtype.ext
    by_contra hn
    exact (D.sep hn (hf i) (hf j)).1 he
  refine ⟨J.attach.image f, by simp [J,card_image_of_injective _ hinj],?_,?_,?_⟩
  · intro x hx y hy hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact (D.sep (fun h => hne (congrArg f (Subtype.ext h))) (hf i) (hf j)).2
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ⟨i.val,i.property,hf i⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ⟨ha i,fun h => (mem_sdiff.mp i.property).2
      ((D.touch _ _).mpr ⟨_,hf i,h⟩)⟩

/-- A common singleton supplies the third vertex of the central tree.
This saves one unit over the unrestricted separator difference estimate. -/
private lemma Cut.overlap (hk : 2 ≤ vertexConnectivity G) (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hf : G.CliqueFree 3) (p : U) (hp : (D.R p).card = vertexConnectivity G + 1)
    (u : U) (ho : (D.R u ∩ D.R p).Nonempty) :
    (D.R u).card + 2 ≤ 2 * (D.R u ∩ D.R p).card := by
  classical
  by_cases he : u = p
  · subst u
    rw [inter_self,hp]
    omega
  obtain ⟨i,hi⟩ := ho
  obtain ⟨hiu,hip⟩ := mem_inter.mp hi
  have hs := D.singletonAt hf ht p hp i hip
  have hnu : ¬ G.Adj u.val p.val := by
    obtain ⟨x,hx,hux⟩ := (D.touch u i).mp hiu
    obtain ⟨y,hy,hpy⟩ := (D.touch p i).mp hip
    rw [hs hy hx] at hpy
    exact fun h => noTri hf h hux hpy
  obtain ⟨B,hBc,hBu,hBp,hBC,hBtree⟩ :=
    connector_tree_of_common_component u.val p.val (D.C i)
      (fun e => he (Subtype.ext e)) hnu (D.conn i)
      ((D.touch u i).mp hiu) ((D.touch p i).mp hip)
  obtain ⟨S,hSc,hSi,hSF,hSa⟩ := D.chooseLeaves u p
  obtain ⟨T,hTc,hTi,hTF,hTa⟩ := D.chooseLeaves p u
  have sides {a b : U} {Z : Finset V}
      (hF : ∀ x ∈ Z, ∃ j ∈ D.R a \ D.R b, x ∈ D.C j)
      (ha : ∀ x ∈ Z, G.Adj a.val x ∧ ¬ G.Adj b.val x)
      (hcover : ∀ y ∈ B, y = a.val ∨ y = b.val ∨ y ∈ D.C i)
      (hb : i ∈ D.R b) :
      Disjoint Z B ∧ ∀ x ∈ Z, ∀ y ∈ B, G.Adj x y → y = a.val := by
    have far (x : V) (hx : x ∈ Z) (y : V) (hy : y ∈ D.C i) : x ≠ y ∧ ¬G.Adj x y := by
      obtain ⟨j,hj,hx'⟩ := hF x hx
      exact D.sep (fun e : j = i => (mem_sdiff.mp hj).2 (e.symm ▸ hb)) hx' hy
    constructor
    · apply Finset.disjoint_left.mpr
      intro x hx hxb
      obtain ⟨j,_,hx'⟩ := hF x hx
      rcases hcover x hxb with e | e | h
      · exact D.hout j x hx' (e.symm ▸ a.property)
      · exact D.hout j x hx' (e.symm ▸ b.property)
      · exact (far x hx x h).1 rfl
    · intro x hx y hy hxy
      rcases hcover y hy with e | e | h
      · exact e
      · exact ((ha x hx).2 (e ▸ hxy.symm)).elim
      · exact ((far x hx y h).2 hxy).elim
  obtain ⟨hSB,hSu⟩ := sides hSF hSa hBC hip
  obtain ⟨hTB,hTp⟩ := sides hTF hTa (by
    intro y hy
    rcases hBC y hy with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)) hiu
  have hST (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ T) : x ≠ y ∧ ¬G.Adj x y := by
    obtain ⟨a,ha,hxa⟩ := hSF x hx
    obtain ⟨b,hb,hyb⟩ := hTF y hy
    exact D.sep (fun e : a = b => (mem_sdiff.mp ha).2 (e.symm ▸ (mem_sdiff.mp hb).1)) hxa hyb
  have hh := leaf_sets_on_induced_tree B S T u.val p.val hBtree hBu hBp hSB hTB
    hSi hTi hST (fun x hx => (hSa x hx).1.symm) (fun x hx => (hTa x hx).1.symm) hSu hTp
  rw [hSc,hTc] at hh
  have h₁ := card_sdiff_add_card_inter (D.R u) (D.R p)
  have h₂ := card_sdiff_add_card_inter (D.R p) (D.R u)
  rw [inter_comm (D.R p)] at h₂
  omega


private lemma Cut.oneNeighbor [DecidableRel G.Adj] (u : U)
    (hmax : (G.neighborFinset u.val).card ≤ vertexConnectivity G + 1)
    (hp : (D.R u).card = vertexConnectivity G + 1) :
    ∀ x, G.Adj u.val x → x ∉ U := by
  -- Pick a representative for every component of the row.
  have hex (i : D.R u) : ∃ x ∈ D.C i.val, G.Adj u.val x :=
    (D.touch _ _).mp i.property
  choose f hf ha using hex
  have hinj : Function.Injective f := by
    intro i j he
    apply Subtype.ext
    by_contra hn
    exact (D.sep hn (hf i) (hf j)).1 he
  have hsub : univ.image f ⊆ G.neighborFinset u.val := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (G.mem_neighborFinset _ _).mpr (ha i)
  have heq := eq_of_subset_of_card_le hsub (by
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe, hp]
    exact hmax)
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp (heq.symm ▸ (G.mem_neighborFinset _ _).mpr hx :
    x ∈ univ.image f)
  exact D.hout _ _ (hf i)

/-- Every column has a witness row overlapping the full row. A shortest
walk to its component starts with a singleton and then returns to U. -/
private lemma Cut.coverByOverlap [DecidableRel G.Adj] (hc : G.Connected)
    (hd : ∀ x y, G.dist x y ≤ 3)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hf : G.CliqueFree 3) (hm : ∀ x, (G.neighborFinset x).card ≤ vertexConnectivity G + 1)
    (p : U) (hp : (D.R p).card = vertexConnectivity G + 1) (i : I) :
    ∃ w : U, i ∈ D.R w ∧ (D.R w ∩ D.R p).Nonempty := by
  obtain ⟨x,hx⟩ := D.hn i
  obtain ⟨P,hP⟩ := hc.exists_walk_length_eq_dist p.val x
  have hl : P.length ≤ 3 := hP.trans_le (hd _ _)
  cases P with
  | nil => exact (D.hout _ _ hx p.property).elim
  | cons hpa Q =>
    rename_i a
    obtain ⟨j,hj⟩ := D.cover a (D.oneNeighbor p (hm _) hp a hpa)
    have hjp := (D.touch p j).mpr ⟨a,hj,hpa⟩
    have hsingle := D.singletonAt hf ht p hp j hjp
    cases Q with
    | nil =>
      have hix := (D.touch p i).mpr ⟨_,hx,hpa⟩
      exact ⟨p,hix,i,mem_inter.mpr ⟨hix,hix⟩⟩
    | cons haw L =>
      rename_i w
      have hw : w ∈ U := by
        by_contra hn
        obtain ⟨j',hj'⟩ := D.cover w hn
        by_cases he : j = j'
        · subst j'
          exact haw.ne (hsingle hj hj')
        exact (D.sep he hj hj').2 haw
      have hjw := (D.touch ⟨w,hw⟩ j).mpr ⟨a,hj,haw.symm⟩
      cases L with
      | nil => exact (D.hout _ _ hx hw).elim
      | cons hwx W =>
        have hw0 : W.length = 0 := by simp only [Walk.length_cons] at hl; omega
        cases W with
        | nil => exact ⟨⟨w,hw⟩,(D.touch _ i).mpr ⟨_,hx,hwx⟩,j,mem_inter.mpr ⟨hjw,hjp⟩⟩
        | cons => simp at hw0

private lemma Cut.missLoss [DecidableRel G.Adj] (hc : G.Connected)
    (hd : ∀ x y, G.dist x y ≤ 3) (hk : 2 ≤ vertexConnectivity G)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hf : G.CliqueFree 3) (hm : ∀ x, (G.neighborFinset x).card ≤ vertexConnectivity G + 1)
    (p : U) (hp : (D.R p).card = vertexConnectivity G + 1)
    (u : U) (hu : ¬ (D.R u ∩ D.R p).Nonempty) :
    (D.R u).card + 2 ≤ vertexConnectivity G := by
  by_cases h : (D.R u).Nonempty
  · obtain ⟨i,hi⟩ := h
    obtain ⟨w,hiw,hw⟩ := D.coverByOverlap hc hd ht hf hm p hp i
    have hne : u ≠ w := by rintro rfl; exact hu hw
    have hb := rowDiff (vertexConnectivity G) (D.diff u w hne
      ⟨i,mem_inter.mpr ⟨hi,hiw⟩⟩)
    have hsub : D.R u ∩ D.R w ⊆ D.R w \ D.R p := by
      intro x hx
      exact mem_sdiff.mpr ⟨(mem_inter.mp hx).2,
        fun hxp => hu ⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).1,hxp⟩⟩⟩
    have hs := card_le_card hsub
    have hh := D.overlap hk ht hf p hp w hw
    have he := card_sdiff_add_card_inter (D.R w) (D.R p)
    omega
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
    exact hk


/-- If all remaining components are singletons, the non-cut neighbors
are in bijection with the contacts of the row. -/
private lemma Cut.outsideSize [DecidableRel G.Adj]
    (hsing : ∀ i, (D.C i).Subsingleton) (u : U) :
    (G.neighborFinset u.val \ U).card = (D.R u).card := by
  have hex (i : D.R u) : ∃ x ∈ D.C i.val, G.Adj u.val x :=
    (D.touch _ _).mp i.property
  choose f hf ha using hex
  have hinj : Function.Injective f := by
    intro i j he
    apply Subtype.ext
    by_contra hn
    exact (D.sep hn (hf i) (hf j)).1 he
  have heq : G.neighborFinset u.val \ U = univ.image f := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxn,hx'⟩ := mem_sdiff.mp hx
      obtain ⟨i,hi⟩ := D.cover x hx'
      have hir := (D.touch u i).mpr ⟨x,hi,(G.mem_neighborFinset _ _).mp hxn⟩
      exact mem_image.mpr ⟨⟨i,hir⟩,mem_univ _,hsing i (hf ⟨i,hir⟩) hi⟩
    · intro hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr (ha i),D.hout _ _ (hf i)⟩
  rw [heq, card_image_of_injective _ hinj, card_univ, Fintype.card_coe]

private lemma Cut.insideSize [DecidableRel G.Adj]
    (hsing : ∀ i, (D.C i).Subsingleton) (u : U) :
    vertexConnectivity G ≤ (univ.filter fun v : U => G.Adj u.val v.val).card + (D.R u).card := by
  let emb : U ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have he : (univ.filter fun v : U => G.Adj u.val v.val).map emb =
      G.neighborFinset u.val ∩ U := by
    ext x
    constructor
    · intro hx
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_filter.mp hv).2,v.property⟩
    · intro hx
      obtain ⟨hx,hxu⟩ := mem_inter.mp hx
      exact mem_map.mpr ⟨⟨x,hxu⟩,mem_filter.mpr ⟨mem_univ _,(G.mem_neighborFinset _ _).mp hx⟩,rfl⟩
  have hc := card_sdiff_add_card_inter (G.neighborFinset u.val) U
  rw [← card_map emb, he, add_comm, ← D.outsideSize hsing u, hc]
  exact minDegree _

private lemma Cut.adjRows (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hf : G.CliqueFree 3) (hsing : ∀ i, (D.C i).Subsingleton)
    (u v : U) (hadj : G.Adj u.val v.val) :
    (D.R u).card + (D.R v).card ≤ vertexConnectivity G := by
  have hd : Disjoint (D.R u) (D.R v) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨x,hx,hux⟩ := (D.touch u i).mp hi
    obtain ⟨y,hy,hvy⟩ := (D.touch v i).mp hj
    rw [hsing i hy hx] at hvy
    exact noTri hf hadj hux hvy
  obtain ⟨S,hSc,hSi,hSF,hSa⟩ := D.chooseLeaves u v
  obtain ⟨T,hTc,hTi,hTF,hTa⟩ := D.chooseLeaves v u
  have hST (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ T) : x ≠ y ∧ ¬G.Adj x y := by
    obtain ⟨a,ha,hxa⟩ := hSF x hx
    obtain ⟨b,hb,hyb⟩ := hTF y hy
    exact D.sep (fun e : a = b => (mem_sdiff.mp ha).2 (e.symm ▸ (mem_sdiff.mp hb).1)) hxa hyb
  have hv : v.val ∉ S := by
    intro h
    obtain ⟨a,_,ha⟩ := hSF _ h
    exact D.hout _ _ ha v.property
  have hu : u.val ∉ T := by
    intro h
    obtain ⟨a,_,ha⟩ := hTF _ h
    exact D.hout _ _ ha u.property
  have hh := double_star_bound u.val v.val hadj S T hSi hTi hST hSa hTa hv hu
  rw [hSc,hTc,sdiff_eq_self_of_disjoint hd,sdiff_eq_self_of_disjoint hd.symm] at hh
  omega

private lemma Cut.internalEdge (hnb : ¬G.IsBipartite)
    (hsing : ∀ i, (D.C i).Subsingleton) :
    ∃ u v : U, G.Adj u.val v.val := by
  by_contra! hn
  apply hnb
  apply isBipartite_iff_exists_isBipartiteWith.mpr
  refine ⟨U, (U : Set V)ᶜ, disjoint_compl_right, ?_⟩
  intro x y hxy
  by_cases hx : x ∈ U
  · by_cases hy : y ∈ U
    · exact (hn ⟨x,hx⟩ ⟨y,hy⟩ hxy).elim
    · exact Or.inl ⟨hx,hy⟩
  · by_cases hy : y ∈ U
    · exact Or.inr ⟨hx,hy⟩
    obtain ⟨i,hi⟩ := D.cover x hx
    obtain ⟨j,hj⟩ := D.cover y hy
    by_cases he : i = j
    · subst j
      exact (hxy.ne (hsing i hi hj)).elim
    exact ((D.sep he hi hj).2 hxy).elim

private lemma Cut.charging [DecidableRel G.Adj]
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hf : G.CliqueFree 3) (hnb : ¬G.IsBipartite) :
    (∃ E : Finset U, vertexConnectivity G ≤ E.card ∧ ∀ u ∈ E, (D.R u).card ≤ vertexConnectivity G) ∨
    (∃ q : U, ∃ E : Finset U, q ∉ E ∧ 2*(D.R q).card ≤ vertexConnectivity G ∧
      vertexConnectivity G ≤ E.card + (D.R q).card ∧
      ∀ u ∈ E, (D.R u).card + (D.R q).card ≤ vertexConnectivity G) := by
  by_cases hs : ∀ i, (D.C i).Subsingleton
  · right
    obtain ⟨u,v,ha⟩ := D.internalEdge hnb hs
    have hsum := D.adjRows ht hf hs u v ha
    have hq : ∃ q : U, 2*(D.R q).card ≤ vertexConnectivity G := by
      by_cases h : (D.R u).card ≤ (D.R v).card
      · exact ⟨u,by omega⟩
      · exact ⟨v,by omega⟩
    obtain ⟨q,hq⟩ := hq
    refine ⟨q,univ.filter (fun v => G.Adj q.val v.val),by simp,hq,D.insideSize hs q,?_⟩
    intro w hw
    exact D.adjRows ht hf hs w q (mem_filter.mp hw).2.symm
  · left
    rw [not_forall] at hs
    obtain ⟨i,hn⟩ := hs
    refine ⟨_,D.lower i,?_⟩
    intro u hu
    have he : (D.R u).card ≠ vertexConnectivity G + 1 :=
      fun he => hn (D.singletonAt hf ht u he i (mem_filter.mp hu).2)
    have := D.upper u
    omega

omit [DecidableEq V] in
private lemma Cut.columnBound [DecidableRel G.Adj]
    (hm : ∀ x, (G.neighborFinset x).card ≤ vertexConnectivity G + 1)
    (p : U) (hp : ∀ i ∈ D.R p, (D.C i).Subsingleton)
    (i : I) (hi : i ∈ D.R p) :
    (univ.filter fun u => i ∈ D.R u).card ≤ vertexConnectivity G + 1 := by
  obtain ⟨x,hx⟩ := D.hn i
  let emb : U ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have hsub : (univ.filter fun u => i ∈ D.R u).map emb ⊆ G.neighborFinset x := by
    intro y hy
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hy
    obtain ⟨z,hz,huz⟩ := (D.touch u i).mp (mem_filter.mp hu).2
    rw [hp i hi hz hx] at huz
    exact (G.mem_neighborFinset _ _).mpr huz.symm
  rw [← card_map emb]
  exact (card_le_card hsub).trans (hm x)

end Geometry


end Toughness199

open Toughness199

theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ _ G _ hc hk ht hscatter hnb hf hd hm U hU
  have hupper := hscatter U
  have hpos := card_pos.mpr hU
  let W := ↥((U : Set V)ᶜ)
  let K := G.induce ((U : Set V)ᶜ)
  let I := K.ConnectedComponent
  let _ : Finite I := Finite.of_surjective K.connectedComponentMk Quot.mk_surjective
  let _ : Fintype I := Fintype.ofFinite I
  change Nat.card I ≤ _ at hupper ⊢
  rw [Nat.card_eq_fintype_card] at hupper ⊢
  by_contra! hbad
  have hsize : Fintype.card I = Fintype.card U + 1 := by rw [Fintype.card_coe]; omega
  rcases subsingleton_or_nontrivial I with hs | hi
  · have h : Fintype.card I ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hs
    omega
  let C (i : I) : Set V := Subtype.val '' i.supp
  have hCn (i : I) : (C i).Nonempty := ⟨i.out.val,i.out,i.out_eq,rfl⟩
  have hCo (i : I) (x : V) (hx : x ∈ C i) : x ∉ U := by
    obtain ⟨y,_,rfl⟩ := hx
    exact y.property
  have hCc (x : V) (hx : x ∉ U) : ∃ i, x ∈ C i := by
    let y : W := ⟨x,hx⟩
    exact ⟨K.connectedComponentMk y,y,rfl,rfl⟩
  have hCs {i j : I} {x y : V} (hij : i ≠ j)
      (hx : x ∈ C i) (hy : y ∈ C j) : x ≠ y ∧ ¬ G.Adj x y := by
    obtain ⟨a,ha,rfl⟩ := hx
    obtain ⟨b,hb,rfl⟩ := hy
    change K.connectedComponentMk a = i at ha
    change K.connectedComponentMk b = j at hb
    have hne : K.connectedComponentMk a ≠ K.connectedComponentMk b := by rwa [ha,hb]
    exact ⟨fun he => hne (congrArg K.connectedComponentMk (Subtype.ext he)),
      fun he => hne (ConnectedComponent.connectedComponentMk_eq_of_adj (show K.Adj a b from he))⟩
  have hconn (i : I) : (G.induce (C i)).Connected := by
    let e : i.supp → C i := fun x => ⟨x.val.val,x.val,x.property,rfl⟩
    have hinj : Function.Injective e := by
      intro a b h
      exact Subtype.ext (Subtype.ext (congrArg (fun x : C i => x.val) h))
    have hsurj : Function.Surjective e := by
      rintro ⟨x,y,hy,rfl⟩
      exact ⟨⟨y,hy⟩,rfl⟩
    let iso : K.induce i.supp ≃g G.induce (C i) :=
      ⟨Equiv.ofBijective e ⟨hinj,hsurj⟩,by intro a b; rfl⟩
    exact iso.connected_iff.mp i.maximal_connected_induce_supp.1
  obtain ⟨R,hR,hcol,hrow,hdist⟩ := separator_incidence_partial U C hCn hCo hCc
    (fun he hx hy => hCs he hx hy) ht

  let D : Cut G U I :=
    { C := C
      R := R
      hn := hCn
      hout := hCo
      cover := hCc
      sep := fun he hx hy => hCs he hx hy
      conn := hconn
      touch := hR
      lower := hcol
      upper := hrow
      diff := by
        intro u v hne ho
        obtain ⟨i,hi⟩ := ho
        obtain ⟨hu,hv⟩ := mem_inter.mp hi
        exact hdist u v hne (Or.inr ⟨i,hconn i,(hR u i).mp hu,(hR v i).mp hv⟩) }
  obtain ⟨p,hp⟩ := fullRow D.R _ hk hsize D.lower D.upper
  have hloss := D.missLoss hc hd hk ht hf hm p hp
  exact rowContradiction D.R _ hk hsize D.lower p hp
    (D.columnBound hm p (D.singletonAt hf ht p hp))
    (D.overlap hk ht hf p hp) hloss
    (chargeBound D.R _ hk p D.upper hloss (D.charging ht hf hnb))

