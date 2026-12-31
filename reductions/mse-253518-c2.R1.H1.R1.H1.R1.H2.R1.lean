import OMAReductions.R_mse_253518_c2_R1_H1_R1_H1_R1
import Mathlib

-- Copyright 2026 Dirac-sea1. Licensed under the Apache License, Version 2.0.
-- Credit: @Dirac-sea1, with OpenAI Codex (GPT-6).
-- Source: https://math.stackexchange.com/questions/253518 by Apple
-- Source: @jgsuresh (PR #422169), reductions/mse-253518-c2.R1.H1.R1.H1.R1.lean
-- for the corner convention and the residual packing criterion.
-- Source: @mikkolaaks0 for the earlier checkerboard flag reduction.

open Finset OMA.S_mse_253518_c2

namespace OMA.R_mse_253518_c2_R1_H1_R1_H1_R1_H2_R1

/-!
A certificate on directed cell edges for sparse polyominoes.

The topology enters in the first step only. For a sparse, hole-free
shape the set of unit-cell corners has at least 2A+2 elements.
The other direction follows by growing a tree and is not needed here.

The second step asks for one donor flag per directed target edge.
Reversing an edge must reverse the donor diagonal. At its initial
target cell the edge forces an entire source corner and its rotation.
Check conflicts pairwise among these forced placements. No variables
are needed for unused corners, free arcs or their eventual positions.

The required budget is two, independent of area. At a target cell
credit one for each sector beyond the first in each forced fan, and
one for each free interval threshold (2,3) met. Count a deficit from
two using truncated subtraction. Also count triple seats, including
the triples already fixed. The excess of seats over source triples
must be nonnegative and together with all deficits must fit the budget.
The proof derives both residual Hall inequalities and reconstructs
the cyclic packing. Both steps are open assumptions of this file.
-/

-- Given a gap, take a consecutive part keeping exactly the two thresholds.
set_option maxHeartbeats 1200000 in
private lemma gapFacts :
    ∀ G : Finset (Fin 4),
    let C := if ∀ i ∈ G, i+2 ∈ G → i+1 ∈ G ∨ i+3 ∈ G then G else ∅
    C ⊆ G ∧ (∀ i ∈ C, i+2 ∈ C → i+1 ∈ C ∨ i+3 ∈ C) ∧
    (2 ≤ C.card ↔ ∃ i ∈ G, i+1 ∈ G) ∧ (3 ≤ C.card ↔ 3 ≤ G.card) := by
  decide

private lemma sourceWeight (A : Finset Cell) (u : Fin 4 → Cell)
    (V : Finset Cell) (hV : V = A.biUnion fun p => (univ : Finset (Fin 4)).image fun i => p + u i)
    (sz : 2*A.card + 2 ≤ V.card) :
    let F := fun z : Cell => univ.filter fun i => z - u i ∈ A
    (∑ z ∈ V, ((F z).card - 1)) + 2 ≤ 2*A.card := by
  intro F
  have h1 (z) (hz : z ∈ V) : 1 ≤ (F z).card := by
    rw [hV] at hz
    obtain ⟨p,hp,hi⟩ := mem_biUnion.mp hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hi
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by simpa using hp⟩⟩
  have h2 : (∑ z ∈ V, (F z).card) ≤ 4*A.card := by
    calc
      _ = ∑ i : Fin 4, ∑ z ∈ V, if z - u i ∈ A then 1 else 0 := by
        simp only [F, card_filter]
        rw [sum_comm]
      _ ≤ ∑ _i : Fin 4, A.card := by
        refine sum_le_sum fun i _ => ?_
        rw [← card_filter]
        refine card_le_card_of_injOn (fun z => z - u i) ?_ ?_
        · exact fun _ hz => (mem_filter.mp hz).2
        · exact fun _ _ _ _ e => sub_left_inj.mp e
      _ = _ := by simp
  have h3 : (∑ z ∈ V, ((F z).card - 1)) + V.card = ∑ z ∈ V, (F z).card := by
    calc
      _ = (∑ z ∈ V, ((F z).card - 1)) + ∑ _z ∈ V, 1 := by simp
      _ = _ := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun z hz => Nat.sub_add_cancel (h1 z hz)
  omega

private lemma forcedSum (A : Finset Cell) (W : Cell → Finset (Cell × Fin 4))
    (uniq : ∀ p ∈ A, ∀ x ∈ W p, ∀ t ∈ A, ∀ y ∈ W t,
      x.1 = y.1 → p = t ∧ x = y) (v : Cell → ℕ) :
    let U := A.biUnion fun p => (W p).image Prod.fst
    ∑ z ∈ U, v z = ∑ p ∈ A, ∑ x ∈ W p, v x.1 := by
  intro U
  have pair : (A : Set Cell).PairwiseDisjoint fun p => (W p).image Prod.fst := by
    intro p hp t ht ne
    apply disjoint_left.mpr
    intro z hz hs
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,e⟩ := mem_image.mp hs
    exact ne (uniq p hp x hx t ht y hy e.symm).1
  unfold U
  rw [sum_biUnion pair]
  refine sum_congr rfl fun p hp => sum_image ?_
  exact fun x hx y hy eq => (uniq p hp x hx p hp y hy eq).2


-- The expected scalar toll splits into two distinct Hall constraints.
private lemma accounting (A V : Finset Cell) (s : Cell → ℕ)
    (W : Cell → Finset (Cell × Fin 4)) (C : Cell → Finset (Fin 4))
    (weight : (∑ z ∈ V, (s z - 1)) + 2 ≤ 2*A.card)
    (inV : ∀ p ∈ A, ∀ x ∈ W p, x.1 ∈ V)
    (uniq : ∀ p ∈ A, ∀ x ∈ W p, ∀ t ∈ A, ∀ y ∈ W t, x.1 = y.1 → p = t ∧ x = y)
    (b c : Cell → ℕ)
    (hb : ∀ p, b p = if 3 ≤ (C p).card then 1 else 0)
    (hc : ∀ p, c p = if 2 ≤ (C p).card then 1 else 0) :
    let T := (V.filter fun z => 3 ≤ s z).card
    let L := ∑ p ∈ A, (((W p).filter fun x => 3 ≤ s x.1).card + b p)
    let D := ∑ p ∈ A, (2 - ((∑ x ∈ W p, (s x.1 - 1)) + b p + c p))
    let U := A.biUnion fun p => (W p).image Prod.fst
    T ≤ L ∧ L + D ≤ T + 2 →
      ∀ m ∈ ({2,3} : Finset ℕ), ((V \ U).filter fun z => m ≤ s z).card ≤
        (A.filter fun p => m ≤ (C p).card).card := by
  intro T L D U bd
  have us : U ⊆ V := by
    intro z hz
    obtain ⟨p,hp,hz⟩ := mem_biUnion.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact inV p hp x hx
  let need := fun m : ℕ => ((V \ U).filter fun z => m ≤ s z).card
  let room := fun m : ℕ => (A.filter fun p => m ≤ (C p).card).card
  have hT : T + room 3 = need 3 + L := by
    have hz := forcedSum A W uniq (fun z => if 3 ≤ s z then 1 else 0)
    have hx := sum_sdiff us (f := fun z => if 3 ≤ s z then 1 else 0)
    simp only [T,L,room,need,card_filter,sum_add_distrib,hb]
    unfold U at hx ⊢
    rw [← hx, hz, add_assoc]
  have hD : 2*A.card ≤ D + ((∑ z ∈ U, (s z - 1)) + room 3 + room 2) := by
    have hz := forcedSum A W uniq (fun z => s z - 1)
    have hR : room 3 = ∑ p ∈ A, b p := by simp only [room,hb,card_filter]
    have hS : room 2 = ∑ p ∈ A, c p := by simp only [room,hc,card_filter]
    rw [hR,hS]
    unfold U D
    rw [hz, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    calc
      _ = ∑ _p ∈ A, (2 : ℕ) := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun p _ => by omega
  have hN : need 2 + need 3 ≤ ∑ z ∈ V \ U, (s z - 1) := by
    simp only [need,card_filter,← sum_add_distrib]
    exact sum_le_sum fun z _ => by split_ifs <;> omega
  have hW := sum_sdiff us (f := fun z => s z - 1)
  intro m hm
  change need m ≤ room m
  simp only [mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl <;> omega


private lemma representatives (A : Finset Cell) (W : Cell → Finset (Cell × Fin 4))
    (uniq : ∀ p ∈ A, ∀ x ∈ W p, ∀ t ∈ A, ∀ y ∈ W t, x.1 = y.1 → p = t ∧ x = y) :
    let U := A.biUnion fun p => (W p).image Prod.fst
    ∃ (f : Cell → Cell) (k : Cell → Fin 4),
      (∀ z ∈ U, f z ∈ A ∧ (z,k z) ∈ W (f z)) ∧
      ∀ p ∈ A, ∀ x ∈ W p, f x.1 = p ∧ k x.1 = x.2 := by
  intro U
  have get (z : Cell) : ∃ v : Cell × Fin 4, z ∈ U → v.1 ∈ A ∧ (z,v.2) ∈ W v.1 := by
    by_cases hz : z ∈ U
    · obtain ⟨p,hp,hz'⟩ := mem_biUnion.mp hz
      obtain ⟨⟨w,i⟩,hi,e⟩ := mem_image.mp hz'
      change w = z at e
      subst z
      exact ⟨(p,i),fun _ => ⟨hp,hi⟩⟩
    · exact ⟨(0,0),fun h => (hz h).elim⟩
  choose v hv using get
  refine ⟨fun z => (v z).1,fun z => (v z).2, hv, ?_⟩
  intro p hp x hx
  have h := hv x.1 (mem_biUnion.mpr ⟨p,hp,mem_image_of_mem _ hx⟩)
  obtain ⟨e,a⟩ := uniq _ h.1 _ h.2 p hp x hx rfl
  exact ⟨e,(Prod.mk.inj a).2⟩

private lemma flagCells (A : Finset Cell) (u : Fin 4 → Cell) :
    let tag := fun x : ℤ × ℤ × Fin 4 => ((x.1,x.2.1) : Cell) + u x.2.2
    let flags := A.biUnion fun p =>
      {(p.1,p.2,(0 : Fin 4)),(p.1,p.2,1),(p.1,p.2,2),(p.1,p.2,3)}
    let F := fun z : Cell => univ.filter fun i => z - u i ∈ A
    flags.image tag = (A.biUnion fun p => (univ : Finset (Fin 4)).image fun i => p + u i) ∧
      ∀ x ∈ flags, x.2.2 ∈ F (tag x) := by
  intro tag flags F
  have test (x : ℤ × ℤ × Fin 4) : x ∈ flags ↔ (x.1,x.2.1) ∈ A := by
    rcases x with ⟨a,b,j⟩
    have hh (p : Cell) : (a,b,j) ∈
        ({(p.1,p.2,(0 : Fin 4)),(p.1,p.2,1),(p.1,p.2,2),(p.1,p.2,3)} :
          Finset (ℤ × ℤ × Fin 4)) ↔ (a,b) = p := by
      rcases p with ⟨s,t⟩
      fin_cases j <;> simp
    simp [flags,mem_biUnion,hh]
  constructor
  · ext z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact mem_biUnion.mpr ⟨_,(test x).mp hx,mem_image.mpr ⟨x.2.2,mem_univ _,rfl⟩⟩
    · intro hz
      obtain ⟨p,hp,hz'⟩ := mem_biUnion.mp hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz'
      exact mem_image.mpr ⟨(p.1,p.2,i),(test _).mpr hp,rfl⟩
  · intro x hx
    simpa [F,tag] using (test x).mp hx


private lemma flagEq {x y : ℤ × ℤ × Fin 4} (u : Fin 4 → Cell)
    (ht : ((x.1,x.2.1) : Cell) + u x.2.2 = ((y.1,y.2.1) : Cell) + u y.2.2)
    (hi : x.2.2 = y.2.2) : x = y := by
  rw [hi] at ht
  have e := add_right_cancel ht
  exact Prod.ext (Prod.mk.inj e).1 (Prod.ext (Prod.mk.inj e).2 hi)

private lemma pickDirection (p t : Cell) (hc : |p.1-t.1| + |p.2-t.2| = 1) :
    let d := fun i : Fin 4 => match i with
      | 0 => ((1,0) : Cell) | 1 => (0,1) | 2 => (-1,0) | 3 => (0,-1)
    ∃ i, t = p + d i := by
  intro d
  rcases p with ⟨a,b⟩
  rcases t with ⟨c,e⟩
  change |a-c| + |b-e| = 1 at hc
  rw [abs_eq_max_neg, abs_eq_max_neg] at hc
  have h : (c = a+1 ∧ e = b) ∨ (c = a ∧ e = b+1) ∨
      (c = a-1 ∧ e = b) ∨ (c = a ∧ e = b-1) := by omega
  rcases h with h|h|h|h
  · exact ⟨0,by simp [d,h]⟩
  · exact ⟨1,by simp [d,h]⟩
  · exact ⟨2,by simp [d,h,sub_eq_add_neg]⟩
  · exact ⟨3,by simp [d,h,sub_eq_add_neg]⟩

def H1 : Prop :=
  ∀ A : Finset Cell, A.Nonempty → edgeConnected A → IsConnected (shape A)ᶜ →
    (¬ ∃ x y : ℤ, {(x,y),(x+1,y),(x,y+1),(x+1,y+1)} ⊆ A) →
    let u := fun i : Fin 4 =>
      ((if i = 1 ∨ i = 2 then 1 else 0, if i = 2 ∨ i = 3 then 1 else 0) : Cell)
    let V := A.biUnion fun p => (univ : Finset (Fin 4)).image fun i => p + u i
    2*A.card+2 ≤ V.card

def H2 : Prop :=
  ∀ A : Finset Cell, 2 ≤ A.card → edgeConnected A →
    (∀ p ∈ A, ∀ t ∈ A, |p.1-t.1| = 1 → |p.2-t.2| = 1 → (p.1,t.2) ∈ A ∨ (t.1,p.2) ∈ A) →
    (¬ ∃ x y : ℤ, {(x,y),(x+1,y),(x,y+1),(x+1,y+1)} ⊆ A) →
    let u := fun i : Fin 4 =>
      ((if i = 1 ∨ i = 2 then 1 else 0, if i = 2 ∨ i = 3 then 1 else 0) : Cell)
    let V := A.biUnion fun p => (univ : Finset (Fin 4)).image fun i => p + u i
    2*A.card+2 ≤ V.card →
    let d := fun i : Fin 4 => match i with
      | 0 => ((1,0) : Cell) | 1 => (0,1) | 2 => (-1,0) | 3 => (0,-1)
    let E := fun p : Cell => univ.filter fun i => p + d i ∈ A
    let F := fun z : Cell => univ.filter fun i => z - u i ∈ A
    ∃ g : Cell → Fin 4 → Cell × Fin 4,
      (∀ p ∈ A, ∀ i ∈ E p,
        let a := g p i
        a.1 ∈ A ∧ g (p + d i) (i+2) = (a.1,a.2+2)) ∧
      let W := fun p => (E p).image fun i => ((g p i).1 + u (g p i).2, i - (g p i).2)
      let S := fun x : Cell × Fin 4 => (F x.1).image fun i => i + x.2
      (∀ p ∈ A, ∀ x ∈ W p, ∀ t ∈ A, ∀ y ∈ W t,
        (x.1 = y.1 → p = t ∧ x = y) ∧ (p = t → x ≠ y → Disjoint (S x) (S y))) ∧
      let G := fun p => univ \ (W p).biUnion S
      let b := fun p => if (G p).card ≥ 3 then 1 else 0
      let c := fun p => if ∃ i ∈ G p, i+1 ∈ G p then 1 else 0
      let T := (V.filter fun z => 3 ≤ (F z).card).card
      let L := ∑ p ∈ A, (((W p).filter fun x => 3 ≤ (F x.1).card).card + b p)
      let D := ∑ p ∈ A, (2 - ((∑ x ∈ W p, ((F x.1).card - 1)) + b p + c p))
      T ≤ L ∧ L + D ≤ T + 2

section
set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_mse_253518_c2_R1_H1_R1_H1_R1.H2 := by
  intro corners color
  unfold OMA.R_mse_253518_c2_R1_H1_R1_H1_R1.H2
  intro A hn he hh hr hs corner ray tag flags F
  unfold H1 at corners
  unfold H2 at color
  have hne : A.Nonempty := card_pos.mp (by omega)
  have sz := corners A hne he hh hs
  let u := fun i : Fin 4 =>
    ((if i = 1 ∨ i = 2 then 1 else 0, if i = 2 ∨ i = 3 then 1 else 0) : Cell)
  let V := A.biUnion fun p => (univ : Finset (Fin 4)).image fun i => p + u i
  change 2*A.card+2 ≤ V.card at sz
  let E := fun p : Cell => (univ : Finset (Fin 4)).filter fun i => p + ray i ∈ A
  obtain ⟨g, hg, compat, budget⟩ := color A hn he hr hs sz
  let W := fun p => (E p).image fun i => ((g p i).1 + u (g p i).2, i - (g p i).2)
  let S := fun x : Cell × Fin 4 => (F x.1).image fun i => i + x.2
  let U := A.biUnion fun p => (W p).image Prod.fst
  let G := fun p => (univ : Finset (Fin 4)) \ (W p).biUnion S
  let C := fun p => if ∀ i ∈ G p, i+2 ∈ G p → i+1 ∈ G p ∨ i+3 ∈ G p then G p else ∅
  have uniq : ∀ p ∈ A, ∀ x ∈ W p, ∀ t ∈ A, ∀ y ∈ W t,
      x.1 = y.1 → p = t ∧ x = y :=
    fun p hp x hx t ht y hy => (compat p hp x hx t ht y hy).1
  have inV : ∀ p ∈ A, ∀ x ∈ W p, x.1 ∈ V := by
    intro p hp x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_biUnion.mpr ⟨(g p i).1,(hg p hp i hi).1,
      mem_image.mpr ⟨(g p i).2,mem_univ _,rfl⟩⟩
  obtain ⟨f,k,hfk,spec⟩ := representatives A W uniq
  let slot := fun x : ℤ × ℤ × Fin 4 => (f (tag x),x.2.2 + k (tag x))
  let fixed := flags.filter fun x => tag x ∈ U
  have ver : flags.image tag = V := (flagCells A u).1
  have loc (x) (hx : x ∈ fixed) :
      f (tag x) ∈ A ∧ (tag x,k (tag x)) ∈ W (f (tag x)) ∧
      (slot x).2 ∈ S (tag x,k (tag x)) := by
    obtain ⟨h,h'⟩ := mem_filter.mp hx
    exact ⟨(hfk _ h').1,(hfk _ h').2,mem_image_of_mem _ ((flagCells A u).2 _ h)⟩
  refine ⟨U,f,k,C,fun x hx => (loc x hx).1, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy eq
    change slot x = slot y at eq
    obtain ⟨hp,hx',hi⟩ := loc x hx
    obtain ⟨ht,hy',hj⟩ := loc y hy
    have same : (tag x,k (tag x)) = (tag y,k (tag y)) := by
      by_contra ne
      have sep : Disjoint (S (tag x,k (tag x))) (S (tag y,k (tag y))) :=
        (compat _ hp _ hx' _ ht _ hy').2 (congrArg Prod.fst eq) ne
      exact disjoint_left.mp sep hi (by rw [eq]; exact hj)
    apply flagEq u (congrArg Prod.fst same)
    have dir : x.2.2 + k (tag x) = y.2.2 + k (tag y) := congrArg Prod.snd eq
    rw [show k (tag x) = k (tag y) from congrArg Prod.snd same] at dir
    exact add_right_cancel dir
  · intro p hp t ht touch
    obtain ⟨i,rfl⟩ := pickDirection p t touch
    have hi : i ∈ E p := mem_filter.mpr ⟨mem_univ _,ht⟩
    obtain ⟨ha,rev⟩ := hg p hp i hi
    let a := (g p i).1
    let q := (g p i).2
    let z := a + u q
    let w := a + u (q+2)
    have hj : i+2 ∈ E (p + ray i) := by
      have e : p + ray i + ray (i+2) = p := by
        fin_cases i <;> simp [ray,Prod.ext_iff]
      exact mem_filter.mpr ⟨mem_univ _,e.symm ▸ hp⟩
    have h1 : (z,i-q) ∈ W p := mem_image.mpr ⟨i,hi,rfl⟩
    have h2 : (w,i-q) ∈ W (p + ray i) := by
      refine mem_image.mpr ⟨i+2,hj,?_⟩
      change g (p + ray i) (i+2) = (a,q+2) at rev
      rw [rev]
      exact Prod.ext rfl (show i+2-(q+2) = i-q by abel)
    obtain ⟨fz,kz⟩ := spec _ hp _ h1
    obtain ⟨fw,kw⟩ := spec _ ht _ h2
    refine ⟨a,ha,q,mem_biUnion.mpr ⟨p,hp,mem_image_of_mem _ h1⟩,
      mem_biUnion.mpr ⟨_,ht,mem_image_of_mem _ h2⟩,fz,fw,kz.trans kw.symm,?_⟩
    change p + ray i = p + ray (q + k z)
    rw [show k z = i-q from kz,show q+(i-q) = i by abel]
  · exact fun p _ => (gapFacts (G p)).2.1
  · intro p _ i hi him
    have hf := (mem_sdiff.mp ((gapFacts (G p)).1 hi)).2
    obtain ⟨x,hx,eq⟩ := mem_image.mp him
    change slot x = (p,i) at eq
    apply hf
    obtain ⟨_,hx',hslot⟩ := loc x hx
    exact mem_biUnion.mpr ⟨_,(show f (tag x) = p from congrArg Prod.fst eq) ▸ hx',
      (show (slot x).2 = i from congrArg Prod.snd eq) ▸ hslot⟩
  · rw [ver]
    let b := fun p => if (G p).card ≥ 3 then 1 else 0
    let c := fun p => if ∃ i ∈ G p, i+1 ∈ G p then 1 else 0
    have hb (p) : b p = if 3 ≤ (C p).card then 1 else 0 :=
      if_congr (gapFacts (G p)).2.2.2.symm rfl rfl
    have hc (p) : c p = if 2 ≤ (C p).card then 1 else 0 :=
      if_congr (gapFacts (G p)).2.2.1.symm rfl rfl
    exact accounting A V (fun z => (F z).card) W C (sourceWeight A u V rfl sz)
      inV uniq b c hb hc budget

end

end OMA.R_mse_253518_c2_R1_H1_R1_H1_R1_H2_R1
