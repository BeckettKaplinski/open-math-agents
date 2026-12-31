import OMAReductions.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4

open Metric Finset OMA.S_mo_196319 SimpleGraph
open scoped Classical

private def ShortGraph (Y : Finset (Space 7)) : SimpleGraph Y where
  Adj x y := x ≠ y ∧ dist x.1 y.1 < 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [_root_.dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private abbrev Remainder {Y : Finset (Space 7)} (S : Set Y) :=
  ((⊤ : (ShortGraph Y).Subgraph).deleteVerts S).coe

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

set_option maxHeartbeats 1500000 in
private lemma singleton_near_separator {X I : Finset (Space 7)} 
    (hcard : X.card = 17)
    (hdiam : ∀ a ∈ X, ∀ b ∈ X, dist a b ≤ 1)
    (hdeg : ∀ a ∈ X, (X.filter (fun b => dist a b = 1)).card ≤ 14)
    (hndom : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → ¬ (∀ z ∈ X, dist a z = 1 → dist b z = 1)) (hI : I ⊆ X) (hshort : ∀ x ∈ I, ∀ y ∈ I, dist x y < 1)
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
      fun x hx y hy => hdiam x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1
    change dist a.val.val b.val.val = 1
    exact across_components (Y := X \ I) (S := S) (C := C)
      (D := (Remainder S).connectedComponentMk b) (x := a) (y := b) hdist hd hxa hyb
  have hcrossY (y : Space 7) (hy : y ∈ X \ I) (hne : y ≠ v) : dist v y = 1 := by
    let y' : ↥(X \ I) := ⟨y, hy⟩
    by_cases hys : y' ∈ S
    · have hlow := hS y' hys
      change 1 ≤ dist v y at hlow
      exact le_antisymm (hdiam v hvX y (Finset.mem_sdiff.mp hy).1) hlow
    · exact hcross y hy hys hne
  have ht : ∃ t ∈ I, dist v t < 1 := by
    by_contra! habs
    have hsub : X.erase v ⊆ X.filter (fun y => dist v y = 1) := by
      intro y hy
      obtain ⟨hyv, hyX⟩ := Finset.mem_erase.mp hy
      refine Finset.mem_filter.mpr ⟨hyX, ?_⟩
      by_cases hyI : y ∈ I
      · exact le_antisymm (hdiam v hvX y hyX) (habs y hyI)
      · exact hcrossY y (Finset.mem_sdiff.mpr ⟨hyX, hyI⟩) hyv
    have hupper := hdeg v hvX
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hvX, hcard] at hle
    omega
  obtain ⟨t, htI, ht⟩ := ht
  apply hndom t (hI htI) v hvX (fun h => hvI (h ▸ htI))
  intro z hz htz
  have hzI : z ∉ I := fun h => (hshort t htI z h).ne htz
  have hzv : z ≠ v := by
    rintro rfl
    rw [_root_.dist_comm] at htz
    exact ht.ne htz
  exact hcrossY z (Finset.mem_sdiff.mpr ⟨hz, hzI⟩) hzv

private abbrev Bits := Nat × Nat

private def Satisfied (g : Nat → Bool) (b : Bits) : Prop :=
  (∃ i, b.1.testBit i = true ∧ g i = true) ∨
    (∃ i, b.2.testBit i = true ∧ g i = false)

private def AssignedOpposite (g : Nat → Bool) (b : Bits) : Prop :=
  (∀ i, b.1.testBit i = true → g i = false) ∧
    (∀ i, b.2.testBit i = true → g i = true)

private def maskSubset (m n : Nat) : Bool := (m &&& n) == m

private theorem bit_of_subset {m n : Nat} (h : maskSubset m n = true)
    {i : Nat} (hi : m.testBit i = true) : n.testBit i = true := by
  have h' := congrArg (fun m : Nat => m.testBit i) (beq_iff_eq.mp h : (m &&& n) = m)
  simpa [hi] using h'

private def subset (m n : Bits) : Bool := maskSubset m.1 n.1 && maskSubset m.2 n.2

private theorem sat_of_subset {g : Nat → Bool} {m n : Bits}
    (h : subset m n = true) (hs : Satisfied g m) : Satisfied g n := by
  have h' := Bool.and_eq_true_iff.mp h
  rcases hs with ⟨i, hi, hg⟩ | ⟨i, hi, hg⟩
  · exact Or.inl ⟨i, bit_of_subset h'.1 hi, hg⟩
  · exact Or.inr ⟨i, bit_of_subset h'.2 hi, hg⟩

private theorem contradict_assignment {g : Nat → Bool} {m n : Bits}
    (h : subset m n = true) (hs : Satisfied g m) (ha : AssignedOpposite g n) : False := by
  rcases sat_of_subset h hs with ⟨i, hi, hg⟩ | ⟨i, hi, hg⟩
  · exact Bool.noConfusion (hg.symm.trans (ha.1 i hi))
  · exact Bool.noConfusion (hg.symm.trans (ha.2 i hi))

private def addLiteral (b : Bits) (i : Nat) (sign : Bool) : Bits :=
  if sign then (b.1 ||| 2 ^ i, b.2) else (b.1, b.2 ||| 2 ^ i)

private theorem assign_of_unit {g : Nat → Bool} {m n : Bits} {i : Nat} {sign : Bool}
    (h : subset m (addLiteral n i sign) = true) (hs : Satisfied g m)
    (ha : AssignedOpposite g n) : AssignedOpposite g (addLiteral n i (!sign)) := by
  have hgi : g i = sign := by
    by_contra! hn
    have he : g i = !sign := by cases sign <;> cases hi : g i <;> simp_all
    have hbad : AssignedOpposite g (addLiteral n i sign) := by
      cases sign
      · refine ⟨ha.1, fun j hj => ?_⟩
        simp [addLiteral, Nat.testBit_two_pow] at hj
        rcases hj with hj | rfl
        · exact ha.2 j hj
        · simpa using he
      · refine ⟨fun j hj => ?_, ha.2⟩
        simp [addLiteral, Nat.testBit_two_pow] at hj
        rcases hj with hj | rfl
        · exact ha.1 j hj
        · simpa using he
    exact contradict_assignment h hs hbad
  cases sign
  · refine ⟨fun j hj => ?_, ha.2⟩
    simp [addLiteral, Nat.testBit_two_pow] at hj
    rcases hj with hj | rfl
    · exact ha.1 j hj
    · exact hgi
  · refine ⟨ha.1, fun j hj => ?_⟩
    simp [addLiteral, Nat.testBit_two_pow] at hj
    rcases hj with hj | rfl
    · exact ha.2 j hj
    · exact hgi

private abbrev UnitHint := Nat × Nat × Bool

private def rup (lookup : Nat → Bits) (bound : Nat) (b : Bits)
    (last : Nat) : List UnitHint → Bool
  | [] => decide (last < bound) && subset (lookup last) b
  | (j, i, sign) :: hs =>
    decide (j < bound) && subset (lookup j) (addLiteral b i sign) &&
      rup lookup bound (addLiteral b i (!sign)) last hs

private theorem rup_false {g : Nat → Bool} {lookup : Nat → Bits}
    {bound : Nat} (hlookup : ∀ j < bound, Satisfied g (lookup j)) {last : Nat}
    (hs : List UnitHint) {b : Bits} (h : rup lookup bound b last hs = true)
    (ha : AssignedOpposite g b) : False := by
  induction hs generalizing b with
  | nil =>
    obtain ⟨hj, hsub⟩ := Bool.and_eq_true_iff.mp h
    exact contradict_assignment hsub (hlookup last (of_decide_eq_true hj)) ha
  | cons head hs ih =>
    rcases head with ⟨j, i, sign⟩
    have hh := Bool.and_eq_true_iff.mp h
    obtain ⟨hj, hsub⟩ := Bool.and_eq_true_iff.mp hh.1
    exact ih hh.2 (assign_of_unit hsub (hlookup j (of_decide_eq_true hj)) ha)

private theorem rup_sound {g : Nat → Bool} {lookup : Nat → Bits}
    {bound : Nat} (hlookup : ∀ j < bound, Satisfied g (lookup j)) {last : Nat}
    {hs : List UnitHint} {b : Bits} (h : rup lookup bound b last hs = true) :
    Satisfied g b := by
  classical
  by_contra hn
  apply rup_false hlookup hs h
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · cases hg : g i
    · rfl
    · exact (hn (Or.inl ⟨i, hi, hg⟩)).elim
  · cases hg : g i
    · exact (hn (Or.inr ⟨i, hi, hg⟩)).elim
    · rfl


private abbrev Graph9 := Fin 9 → Fin 9 → Bool
private def edgeCode (i j : Fin 9) : Nat := i.val * 9 + j.val
private def graphAssignment (g : Graph9) (k : Nat) : Bool :=
  g (Fin.ofNat 9 (k / 9)) (Fin.ofNat 9 (k % 9))

private theorem graphAssignment_edge (g : Graph9) (i j : Fin 9) :
    graphAssignment g (edgeCode i j) = g i j := by
  have hi := i.isLt
  have hj := j.isLt
  have h1 : (i.val * 9 + j.val) / 9 = i.val := by omega
  have h2 : (i.val * 9 + j.val) % 9 = j.val := by omega
  unfold graphAssignment edgeCode
  rw [h1, h2]
  congr <;> exact Fin.ext (by simp [Fin.ofNat, Nat.mod_eq_of_lt, *])

private def pairCodes (ok : Fin 9 → Fin 9 → Bool) : List Nat :=
  (List.finRange 9).flatMap fun i =>
    ((List.finRange 9).filter fun j => decide (i < j) && ok i j).map (edgeCode i)

private theorem code_mem {ok : Fin 9 → Fin 9 → Bool} {i j : Fin 9}
    (hij : i < j) (h : ok i j = true) : edgeCode i j ∈ pairCodes ok := by
  apply List.mem_flatMap.mpr
  exact ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j,
    List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hij, h]⟩, rfl⟩⟩

private def mask : List Nat → Nat
  | [] => 0
  | i :: is => 2 ^ i ||| mask is

private theorem bit_of_mem_mask {i : Nat} {is : List Nat} (h : i ∈ is) :
    (mask is).testBit i = true := by
  induction is with
  | nil => simp at h
  | cons j is ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · simp [mask, Nat.testBit_two_pow_self]
    · simp [mask, ih hm]

private def coloring (m : Nat) (i : Fin 9) : Fin 3 :=
  ⟨m / 3 ^ i.val % 3, Nat.mod_lt _ (by decide +kernel)⟩

private def onSide (a i : Fin 9) : Prop := i.val < 7 ∨ i = a

private instance (a i : Fin 9) : Decidable (onSide a i) :=
  inferInstanceAs (Decidable (i.val < 7 ∨ i = a))

private def Good (g : Graph9) (a : Fin 9) : Prop :=
  ∃ c : Fin 9 → Fin 3, ∀ i j, i < j → onSide a i → onSide a j → c i = c j → g i j = true

private def Tri (g : Graph9) : Prop :=
  ∀ i j k : Fin 9, k.val < 7 → i < j → j < k →
    g i j = true ∨ g i k = true ∨ g j k = true

private def Common (g : Graph9) : Prop :=
  ∀ i j : Fin 9, j.val < 7 → i < j →
    g i j = true ∨ g i 7 = true ∨ g i 8 = true ∨ g j 7 = true ∨ g j 8 = true

private def fixedPairs (shared : Bool) : List (Fin 9 × Fin 9) :=
  [(0,1), (0,7), (1,7)] ++
    (if shared then [(0,2), (0,8), (2,8)] else [(2,3), (2,8), (3,8)])

private def AnchoredApexClaim : Prop :=
  ∀ (shared : Bool) (g : Graph9), Tri g → Common g →
    (∀ q ∈ fixedPairs shared, g q.1 q.2 = false) → Good g 7 ∨ Good g 8

private inductive GraphFact where
  | triangle (i j k : Fin 9)
  | common (i j : Fin 9)
  | fixed (i j : Fin 9)
  | cover (a : Bool) (label : Nat)
  deriving Inhabited

private def factBits (shared : Bool) : GraphFact → Bits
  | .triangle i j k => if k.val < 7 ∧ i < j ∧ j < k then
      (mask [edgeCode i j, edgeCode i k, edgeCode j k], 0) else (1, 1)
  | .common i j => if j.val < 7 ∧ i < j then
      (mask [edgeCode i j, edgeCode i 7, edgeCode i 8, edgeCode j 7, edgeCode j 8], 0)
      else (1, 1)
  | .fixed i j => if (i,j) ∈ fixedPairs shared then (0, 2 ^ edgeCode i j) else (1,1)
  | .cover a n =>
    let b : Fin 9 := if a then 8 else 7
    (0, mask (pairCodes fun i j => decide
      (onSide b i ∧ onSide b j ∧ coloring n i = coloring n j)))

private theorem pos_fact (g : Graph9) {is : List Nat} {i j : Fin 9}
    (hm : edgeCode i j ∈ is) (hg : g i j = true) :
    Satisfied (graphAssignment g) (mask is, 0) :=
  Or.inl ⟨edgeCode i j, bit_of_mem_mask hm, (graphAssignment_edge g i j).trans hg⟩

private theorem fact_sound (shared : Bool) (g : Graph9) (htri : Tri g) (hcom : Common g)
    (hfix : ∀ q ∈ fixedPairs shared, g q.1 q.2 = false)
    (hcol₇ : ¬ Good g 7) (hcol₈ : ¬ Good g 8) (f : GraphFact) :
    Satisfied (graphAssignment g) (factBits shared f) := by
  classical
  have trivialClause : Satisfied (graphAssignment g) (1, 1) := by
    cases e : graphAssignment g 0
    · exact Or.inr ⟨0, rfl, e⟩
    · exact Or.inl ⟨0, rfl, e⟩
  cases f with
  | triangle i j k =>
    simp only [factBits]
    split
    · rename_i h
      rcases htri i j k h.1 h.2.1 h.2.2 with e | e | e
      · exact pos_fact g (by simp) e
      · exact pos_fact g (by simp) e
      · exact pos_fact g (by simp) e
    · exact trivialClause
  | common i j =>
    simp only [factBits]
    split
    · rename_i h
      rcases hcom i j h.1 h.2 with e | e | e | e | e
      · exact pos_fact g (by simp) e
      · exact pos_fact g (by simp) e
      · exact pos_fact g (by simp) e
      · exact pos_fact g (by simp) e
      · exact pos_fact g (by simp) e
    · exact trivialClause
  | fixed i j =>
    simp only [factBits]
    split
    · rename_i h
      exact Or.inr ⟨edgeCode i j, Nat.testBit_two_pow_self,
        (graphAssignment_edge g i j).trans (hfix (i,j) h)⟩
    · exact trivialClause
  | cover a n =>
    let b : Fin 9 := if a then 8 else 7
    have hno : ¬ Good g b := by
      cases a
      · exact hcol₇
      · exact hcol₈
    have hex : ∃ i j, i < j ∧ onSide b i ∧ onSide b j ∧
        coloring n i = coloring n j ∧ g i j = false := by
      by_contra! hn
      exact hno ⟨coloring n, fun i j hij hi hj h => Bool.eq_true_of_not_eq_false (hn i j hij hi hj h)⟩
    obtain ⟨i, j, hij, hi, hj, hc, hg⟩ := hex
    exact Or.inr ⟨edgeCode i j, bit_of_mem_mask (code_mem hij (by simpa only [decide_eq_true_eq] using And.intro hi (And.intro hj hc))),
      (graphAssignment_edge g i j).trans hg⟩

private inductive TraceStep where
  | input (f : GraphFact)
  | derived (units : List UnitHint) (conflict : Nat)
  deriving Inhabited

private abbrev TraceRow := Bits × TraceStep

private def rowOk (shared : Bool) (rows : Nat → TraceRow) (i : Nat) : Bool :=
  let (clause, step) := rows i
  match step with
  | .input f => subset (factBits shared f) clause
  | .derived units conflict => rup (fun j => (rows j).1) i clause conflict units

private theorem trace_sound {shared : Bool} {g : Nat → Bool} {rows : Nat → TraceRow} {n : Nat}
    (hf : ∀ f, Satisfied g (factBits shared f))
    (h : ∀ i ≤ n, rowOk shared rows i = true) : Satisfied g (rows n).1 := by
  suffices hs : ∀ i ≤ n, Satisfied g (rows i).1 from hs n le_rfl
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have hok := h i hi
    unfold rowOk at hok
    generalize hrow : rows i = row at hok ⊢
    rcases row with ⟨clause, step⟩
    cases step with
    | input f => exact sat_of_subset hok (hf f)
    | derived units conflict =>
      exact rup_sound (fun j hj => ih j hj (hj.le.trans hi)) hok

private def unitHints (fuel arg : Nat) : List UnitHint :=
  match fuel with
  | 0 => []
  | k + 1 =>
    if arg = 0 then [] else
      let v := arg % 1048576
      (v / 256, v / 2 % 128, v % 2 == 1) :: unitHints k (arg / 1048576)

private def derived (p n endRef units : Nat) : TraceRow :=
  ((p, n), .derived (unitHints 64 units) endRef)


private def apexSharedBlock0 : Array TraceRow := #[((0x806, 0x0), .input (.triangle 0 1 2)),
  ((0x100a, 0x0), .input (.triangle 0 1 3)),
  ((0x2012, 0x0), .input (.triangle 0 1 4)),
  ((0x4022, 0x0), .input (.triangle 0 1 5)),
  ((0x8042, 0x0), .input (.triangle 0 1 6)),
  ((0x20000c, 0x0), .input (.triangle 0 2 3)),
  ((0x400014, 0x0), .input (.triangle 0 2 4)),
  ((0x800024, 0x0), .input (.triangle 0 2 5)),
  ((0x1000044, 0x0), .input (.triangle 0 2 6)),
  ((0x80000018, 0x0), .input (.triangle 0 3 4)),
  ((0x100000028, 0x0), .input (.triangle 0 3 5)),
  ((0x200000048, 0x0), .input (.triangle 0 3 6)),
  ((0x20000000030, 0x0), .input (.triangle 0 4 5)),
  ((0x40000000050, 0x0), .input (.triangle 0 4 6)),
  ((0x8000000000060, 0x0), .input (.triangle 0 5 6)),
  ((0x80003000, 0x0), .input (.triangle 1 3 4)),
  ((0x100005000, 0x0), .input (.triangle 1 3 5)),
  ((0x200009000, 0x0), .input (.triangle 1 3 6)),
  ((0x20000006000, 0x0), .input (.triangle 1 4 5)),
  ((0x4000000a000, 0x0), .input (.triangle 1 4 6)),
  ((0x800000000c000, 0x0), .input (.triangle 1 5 6)),
  ((0x80600000, 0x0), .input (.triangle 2 3 4)),
  ((0x100a00000, 0x0), .input (.triangle 2 3 5)),
  ((0x201200000, 0x0), .input (.triangle 2 3 6)),
  ((0x20000c00000, 0x0), .input (.triangle 2 4 5)),
  ((0x40001400000, 0x0), .input (.triangle 2 4 6)),
  ((0x8000001800000, 0x0), .input (.triangle 2 5 6)),
  ((0x20180000000, 0x0), .input (.triangle 3 4 5)),
  ((0x40280000000, 0x0), .input (.triangle 3 4 6)),
  ((0x8000300000000, 0x0), .input (.triangle 3 5 6)),
  ((0x8060000000000, 0x0), .input (.triangle 4 5 6)),
  ((0x30182, 0x0), .input (.common 0 1))]

private def apexSharedBlock1 : Array TraceRow := #[((0x6000184, 0x0), .input (.common 0 2)),
  ((0xc00000188, 0x0), .input (.common 0 3)),
  ((0x180000000190, 0x0), .input (.common 0 4)),
  ((0x300000000001a0, 0x0), .input (.common 0 5)),
  ((0x60000000000001c0, 0x0), .input (.common 0 6)),
  ((0x180c80000000, 0x0), .input (.common 3 4)),
  ((0x30000d00000000, 0x0), .input (.common 3 5)),
  ((0x6000000e00000000, 0x0), .input (.common 3 6)),
  ((0x301a0000000000, 0x0), .input (.common 4 5)),
  ((0x60001c0000000000, 0x0), .input (.common 4 6)),
  ((0x6038000000000000, 0x0), .input (.common 5 6)),
  ((0x0, 0x2), .input (.fixed 0 1)),
  ((0x0, 0x80), .input (.fixed 0 7)),
  ((0x0, 0x10000), .input (.fixed 1 7)),
  ((0x0, 0x4), .input (.fixed 0 2)),
  ((0x0, 0x100), .input (.fixed 0 8)),
  ((0x0, 0x4000000), .input (.fixed 2 8)),
  ((0x0, 0x8060380000878), .input (.cover true 13134)),
  ((0x0, 0x2000020180000838), .input (.cover false 5844)),
  ((0x0, 0x40280804858), .input (.cover true 13377)),
  ((0x0, 0x2000000080804818), .input (.cover false 6087)),
  ((0x0, 0x10000081008818), .input (.cover false 5601)),
  ((0x0, 0x2000000100402828), .input (.cover false 5925)),
  ((0x0, 0x2000020000c06808), .input (.cover false 6168)),
  ((0x0, 0x10000200402848), .input (.cover false 4953)),
  ((0x0, 0x1004000140a808), .input (.cover false 5682)),
  ((0x0, 0x2018000000402808), .input (.cover false 6411)),
  ((0x0, 0x80101008828), .input (.cover false 5277)),
  ((0x0, 0x80200804848), .input (.cover false 4791)),
  ((0x0, 0x808000180c808), .input (.cover false 5520)),
  ((0x0, 0x2000020000201830), .input (.cover false 5871)),
  ((0x0, 0x40100a05850), .input (.cover true 13404))]

private def apexSharedBlock2 : Array TraceRow := #[((0x0, 0x2000000100a05810), .input (.cover false 6114)),
  ((0x0, 0x10040000201850), .input (.cover false 4899)),
  ((0x0, 0x10000201209810), .input (.cover false 5628)),
  ((0x0, 0x2000000080603820), .input (.cover false 5952)),
  ((0x0, 0x10000080603840), .input (.cover false 4980)),
  ((0x0, 0x8080000201860), .input (.cover false 4575)),
  ((0x0, 0x80201209820), .input (.cover false 5304)),
  ((0x0, 0x80100a05840), .input (.cover false 4818)),
  ((0x0, 0x8060400000870), .input (.cover false 4440)),
  ((0x0, 0x20401008830), .input (.cover false 5169)),
  ((0x0, 0x40400804850), .input (.cover false 4683)),
  ((0x0, 0x800040180c810), .input (.cover false 5412)),
  ((0x0, 0x2000000600804810), .input (.cover false 6141)),
  ((0x0, 0x8000400402860), .input (.cover false 4521)),
  ((0x0, 0x4040140a820), .input (.cover false 5250)),
  ((0x0, 0x20400c06840), .input (.cover false 4764)),
  ((0x0, 0x8060401c0e800), .input (.cover false 5493)),
  ((0x0, 0x8080480000860), .input (.cover false 4602)),
  ((0x0, 0x20182008038), .input (.cover false 5124)),
  ((0x0, 0x40282004058), .input (.cover false 4638)),
  ((0x0, 0x800008200c018), .input (.cover false 5367)),
  ((0x0, 0x2000000083004018), .input (.cover false 6096)),
  ((0x0, 0x10000082808018), .input (.cover false 5610)),
  ((0x0, 0x8000302002068), .input (.cover false 4476)),
  ((0x0, 0x4010200a028), .input (.cover false 5205)),
  ((0x0, 0x2000000103002028), .input (.cover false 5934)),
  ((0x0, 0x20202006048), .input (.cover false 4719)),
  ((0x0, 0x806000200e008), .input (.cover false 5448)),
  ((0x0, 0x2000020003006008), .input (.cover false 6177)),
  ((0x0, 0x10000202802048), .input (.cover false 4962)),
  ((0x0, 0x1004000280a008), .input (.cover false 5691)),
  ((0x0, 0x80102408028), .input (.cover false 5286))]

private def apexSharedBlock3 : Array TraceRow := #[((0x0, 0x80202404048), .input (.cover false 4800)),
  ((0x0, 0x808000240c008), .input (.cover false 5529)),
  ((0x0, 0x8060002001070), .input (.cover false 4422)),
  ((0x0, 0x20202009030), .input (.cover false 5151)),
  ((0x0, 0x2000020003001030), .input (.cover false 5880)),
  ((0x0, 0x40102005050), .input (.cover false 4665)),
  ((0x0, 0x800030200d010), .input (.cover false 5394)),
  ((0x0, 0x2000000103005010), .input (.cover false 6123)),
  ((0x0, 0x10040002801050), .input (.cover false 4908)),
  ((0x0, 0x10000202809010), .input (.cover false 5637)),
  ((0x0, 0x8000082003060), .input (.cover false 4503)),
  ((0x0, 0x4028200b020), .input (.cover false 5232)),
  ((0x0, 0x2000000083003020), .input (.cover false 5961)),
  ((0x0, 0x20182007040), .input (.cover false 4746)),
  ((0x0, 0x10000082803040), .input (.cover false 4989)),
  ((0x0, 0x8080002401060), .input (.cover false 4584)),
  ((0x0, 0x80202409020), .input (.cover false 5313)),
  ((0x0, 0x80102405040), .input (.cover false 4827)),
  ((0x0, 0x20402208030), .input (.cover false 5178)),
  ((0x0, 0x40402204050), .input (.cover false 4692)),
  ((0x0, 0x800040220c010), .input (.cover false 5421)),
  ((0x0, 0x8000402202060), .input (.cover false 4530)),
  ((0x0, 0x4040220a020), .input (.cover false 5259)),
  ((0x0, 0x20402206040), .input (.cover false 4773)),
  ((0x0, 0x4000020180000838), .input (.cover true 14592)),
  ((0x0, 0x4000000080804818), .input (.cover true 14835)),
  ((0x0, 0x20000081008818), .input (.cover true 14349)),
  ((0x0, 0x4000000100402828), .input (.cover true 14673)),
  ((0x0, 0x4000020000c06808), .input (.cover true 14916)),
  ((0x0, 0x20000200402848), .input (.cover true 13701)),
  ((0x0, 0x2004000140a808), .input (.cover true 14430)),
  ((0x0, 0x100101008828), .input (.cover true 14025))]

private def apexSharedBlock4 : Array TraceRow := #[((0x0, 0x100200804848), .input (.cover true 13539)),
  ((0x0, 0x810000180c808), .input (.cover true 14268)),
  ((0x0, 0x4000140000804808), .input (.cover true 14997)),
  ((0x0, 0x20120001008808), .input (.cover true 14511)),
  ((0x0, 0x4000020000201830), .input (.cover true 14619)),
  ((0x0, 0x4000000100a05810), .input (.cover true 14862)),
  ((0x0, 0x20040000201850), .input (.cover true 13647)),
  ((0x0, 0x20000201209810), .input (.cover true 14376)),
  ((0x0, 0x4028000000201810), .input (.cover true 15105)),
  ((0x0, 0x4000000080603820), .input (.cover true 14700)),
  ((0x0, 0x4000020180e07800), .input (.cover true 14943)),
  ((0x0, 0x20000080603840), .input (.cover true 13728)),
  ((0x0, 0x4028000080603800), .input (.cover true 15186)),
  ((0x0, 0x8100000201860), .input (.cover true 13323)),
  ((0x0, 0x100201209820), .input (.cover true 14052)),
  ((0x0, 0x4000140000201820), .input (.cover true 14781)),
  ((0x0, 0x100100a05840), .input (.cover true 13566)),
  ((0x0, 0x8060800000870), .input (.cover true 13188)),
  ((0x0, 0x20801008830), .input (.cover true 13917)),
  ((0x0, 0x40800804850), .input (.cover true 13431)),
  ((0x0, 0x800080180c810), .input (.cover true 14160)),
  ((0x0, 0x4000000a00804810), .input (.cover true 14889)),
  ((0x0, 0x8000800402860), .input (.cover true 13269)),
  ((0x0, 0x4080140a820), .input (.cover true 13998)),
  ((0x0, 0x4000000a00402820), .input (.cover true 14727)),
  ((0x0, 0x20800c06840), .input (.cover true 13512)),
  ((0x0, 0x8060801c0e800), .input (.cover true 14241)),
  ((0x0, 0x20181020038), .input (.cover true 8040)),
  ((0x0, 0x20000081024018), .input (.cover true 8283)),
  ((0x0, 0x40280820058), .input (.cover true 7068)),
  ((0x0, 0x4000000080828018), .input (.cover true 7797)),
  ((0x0, 0x8000081820018), .input (.cover true 8526))]

private def apexSharedBlock5 : Array TraceRow := #[((0x0, 0x100101022028), .input (.cover true 8121)),
  ((0x0, 0x100200822048), .input (.cover true 7149)),
  ((0x0, 0x8100001822008), .input (.cover true 8607)),
  ((0x0, 0x8000300420068), .input (.cover true 6744)),
  ((0x0, 0x4000000100428028), .input (.cover true 7473)),
  ((0x0, 0x40101420028), .input (.cover true 8202)),
  ((0x0, 0x20000200424048), .input (.cover true 6987)),
  ((0x0, 0x20040001424008), .input (.cover true 8445)),
  ((0x0, 0x20200c20048), .input (.cover true 7230)),
  ((0x0, 0x4000020000c28008), .input (.cover true 7959)),
  ((0x0, 0x8060001c20008), .input (.cover true 8688)),
  ((0x0, 0x20801021030), .input (.cover true 8067)),
  ((0x0, 0x40800821050), .input (.cover true 7095)),
  ((0x0, 0x8000801821010), .input (.cover true 8553)),
  ((0x0, 0x8000800421060), .input (.cover true 6771)),
  ((0x0, 0x40801421020), .input (.cover true 8229)),
  ((0x0, 0x20800c21040), .input (.cover true 7257)),
  ((0x0, 0x8060000220070), .input (.cover true 6636)),
  ((0x0, 0x4000020000228030), .input (.cover true 7365)),
  ((0x0, 0x20201220030), .input (.cover true 8094)),
  ((0x0, 0x20040000224050), .input (.cover true 6879)),
  ((0x0, 0x20000201224010), .input (.cover true 8337)),
  ((0x0, 0x40100a20050), .input (.cover true 7122)),
  ((0x0, 0x4000000100a28010), .input (.cover true 7851)),
  ((0x0, 0x8000301a20010), .input (.cover true 8580)),
  ((0x0, 0x8100000222060), .input (.cover true 6717)),
  ((0x0, 0x100201222020), .input (.cover true 8175)),
  ((0x0, 0x100100a22040), .input (.cover true 7203)),
  ((0x0, 0x8000080620060), .input (.cover true 6798)),
  ((0x0, 0x4000000080628020), .input (.cover true 7527)),
  ((0x0, 0x40281620020), .input (.cover true 8256)),
  ((0x0, 0x20000080624040), .input (.cover true 7041))]

private def apexSharedBlock6 : Array TraceRow := #[((0x0, 0x20180e20040), .input (.cover true 7284)),
  derived 0x800 0x0 0 0x2b0202e04,
  derived 0x20000 0x0 31 0x2d2002c0e02b0202f10,
  derived 0x2000000 0x0 32 0x2f1002e0402c0e03034,
  derived 0x0 0x8060380000078 49 0xc117,
  derived 0x0 0x2000020180000038 50 0xc117,
  derived 0x0 0x40280804058 51 0xc117,
  derived 0x0 0x2000000080804018 52 0xc117,
  derived 0x0 0x10000081008018 53 0xc117,
  derived 0x0 0x2000000100402028 54 0xc117,
  derived 0x0 0x2000020000c06008 55 0xc117,
  derived 0x0 0x10000200402048 56 0xc117,
  derived 0x0 0x1004000140a008 57 0xc117,
  derived 0x0 0x2018000000402008 58 0xc117,
  derived 0x0 0x80101008028 59 0xc117,
  derived 0x0 0x80200804048 60 0xc117,
  derived 0x0 0x808000180c008 61 0xc117,
  derived 0x0 0x2000020000201030 62 0xc117,
  derived 0x0 0x40100a05050 63 0xc117,
  derived 0x0 0x2000000100a05010 64 0xc117,
  derived 0x0 0x10040000201050 65 0xc117,
  derived 0x0 0x10000201209010 66 0xc117,
  derived 0x0 0x2000000080603020 67 0xc117,
  derived 0x0 0x10000080603040 68 0xc117,
  derived 0x0 0x8080000201060 69 0xc117,
  derived 0x0 0x80201209020 70 0xc117,
  derived 0x0 0x80100a05040 71 0xc117,
  derived 0x0 0x8060400000070 72 0xc117,
  derived 0x0 0x20401008030 73 0xc117,
  derived 0x0 0x40400804050 74 0xc117,
  derived 0x0 0x800040180c010 75 0xc117,
  derived 0x0 0x2000000600804010 76 0xc117]

private def apexSharedBlock7 : Array TraceRow := #[derived 0x0 0x8000400402060 77 0xc117,
  derived 0x0 0x4040140a020 78 0xc117,
  derived 0x0 0x20400c06040 79 0xc117,
  derived 0x0 0x8060401c0e000 80 0xc117,
  derived 0x0 0x8080480000060 81 0xc117,
  derived 0x0 0x20180008038 82 0xc333,
  derived 0x0 0x40280004058 83 0xc333,
  derived 0x0 0x800008000c018 84 0xc333,
  derived 0x0 0x2000000081004018 85 0xc333,
  derived 0x0 0x10000080808018 86 0xc333,
  derived 0x0 0x8000300002068 87 0xc333,
  derived 0x0 0x4010000a028 88 0xc333,
  derived 0x0 0x2000000101002028 89 0xc333,
  derived 0x0 0x20200006048 90 0xc333,
  derived 0x0 0x806000000e008 91 0xc333,
  derived 0x0 0x2000020001006008 92 0xc333,
  derived 0x0 0x10000200802048 93 0xc333,
  derived 0x0 0x1004000080a008 94 0xc333,
  derived 0x0 0x80100408028 95 0xc333,
  derived 0x0 0x80200404048 96 0xc333,
  derived 0x0 0x808000040c008 97 0xc333,
  derived 0x0 0x8060000001070 98 0xc333,
  derived 0x0 0x20200009030 99 0xc333,
  derived 0x0 0x2000020001001030 100 0xc333,
  derived 0x0 0x40100005050 101 0xc333,
  derived 0x0 0x800030000d010 102 0xc333,
  derived 0x0 0x2000000101005010 103 0xc333,
  derived 0x0 0x10040000801050 104 0xc333,
  derived 0x0 0x10000200809010 105 0xc333,
  derived 0x0 0x8000080003060 106 0xc333,
  derived 0x0 0x4028000b020 107 0xc333,
  derived 0x0 0x2000000081003020 108 0xc333]

private def apexSharedBlock8 : Array TraceRow := #[derived 0x0 0x20180007040 109 0xc333,
  derived 0x0 0x10000080803040 110 0xc333,
  derived 0x0 0x8080000401060 111 0xc333,
  derived 0x0 0x80200409020 112 0xc333,
  derived 0x0 0x80100405040 113 0xc333,
  derived 0x0 0x20400208030 114 0xc333,
  derived 0x0 0x40400204050 115 0xc333,
  derived 0x0 0x800040020c010 116 0xc333,
  derived 0x0 0x8000400202060 117 0xc333,
  derived 0x0 0x4040020a020 118 0xc333,
  derived 0x0 0x20400206040 119 0xc333,
  derived 0x0 0x4000020180000038 120 0xc117,
  derived 0x0 0x4000000080804018 121 0xc117,
  derived 0x0 0x20000081008018 122 0xc117,
  derived 0x0 0x4000000100402028 123 0xc117,
  derived 0x0 0x4000020000c06008 124 0xc117,
  derived 0x0 0x20000200402048 125 0xc117,
  derived 0x0 0x2004000140a008 126 0xc117,
  derived 0x0 0x100101008028 127 0xc117,
  derived 0x0 0x100200804048 128 0xc117,
  derived 0x0 0x810000180c008 129 0xc117,
  derived 0x0 0x4000140000804008 130 0xc117,
  derived 0x0 0x20120001008008 131 0xc117,
  derived 0x0 0x4000020000201030 132 0xc117,
  derived 0x0 0x4000000100a05010 133 0xc117,
  derived 0x0 0x20040000201050 134 0xc117,
  derived 0x0 0x20000201209010 135 0xc117,
  derived 0x0 0x4028000000201010 136 0xc117,
  derived 0x0 0x4000000080603020 137 0xc117,
  derived 0x0 0x4000020180e07000 138 0xc117,
  derived 0x0 0x20000080603040 139 0xc117,
  derived 0x0 0x4028000080603000 140 0xc117]

private def apexSharedBlock9 : Array TraceRow := #[derived 0x0 0x8100000201060 141 0xc117,
  derived 0x0 0x100201209020 142 0xc117,
  derived 0x0 0x4000140000201020 143 0xc117,
  derived 0x0 0x100100a05040 144 0xc117,
  derived 0x0 0x8060800000070 145 0xc117,
  derived 0x0 0x20801008030 146 0xc117,
  derived 0x0 0x40800804050 147 0xc117,
  derived 0x0 0x800080180c010 148 0xc117,
  derived 0x0 0x4000000a00804010 149 0xc117,
  derived 0x0 0x8000800402060 150 0xc117,
  derived 0x0 0x4080140a020 151 0xc117,
  derived 0x0 0x4000000a00402020 152 0xc117,
  derived 0x0 0x20800c06040 153 0xc117,
  derived 0x0 0x8060801c0e000 154 0xc117,
  derived 0x0 0x20181000038 155 0xc223,
  derived 0x0 0x20000081004018 156 0xc223,
  derived 0x0 0x40280800058 157 0xc223,
  derived 0x0 0x4000000080808018 158 0xc223,
  derived 0x0 0x8000081800018 159 0xc223,
  derived 0x0 0x100101002028 160 0xc223,
  derived 0x0 0x100200802048 161 0xc223,
  derived 0x0 0x8100001802008 162 0xc223,
  derived 0x0 0x8000300400068 163 0xc223,
  derived 0x0 0x4000000100408028 164 0xc223,
  derived 0x0 0x40101400028 165 0xc223,
  derived 0x0 0x20000200404048 166 0xc223,
  derived 0x0 0x20040001404008 167 0xc223,
  derived 0x0 0x20200c00048 168 0xc223,
  derived 0x0 0x4000020000c08008 169 0xc223,
  derived 0x0 0x8060001c00008 170 0xc223,
  derived 0x0 0x20801001030 171 0xc223,
  derived 0x0 0x40800801050 172 0xc223]

private def apexSharedBlock10 : Array TraceRow := #[derived 0x0 0x8000801801010 173 0xc223,
  derived 0x0 0x8000800401060 174 0xc223,
  derived 0x0 0x40801401020 175 0xc223,
  derived 0x0 0x20800c01040 176 0xc223,
  derived 0x0 0x8060000200070 177 0xc223,
  derived 0x0 0x4000020000208030 178 0xc223,
  derived 0x0 0x20201200030 179 0xc223,
  derived 0x0 0x20040000204050 180 0xc223,
  derived 0x0 0x20000201204010 181 0xc223,
  derived 0x0 0x40100a00050 182 0xc223,
  derived 0x0 0x4000000100a08010 183 0xc223,
  derived 0x0 0x8000301a00010 184 0xc223,
  derived 0x0 0x8100000202060 185 0xc223,
  derived 0x0 0x100201202020 186 0xc223,
  derived 0x0 0x100100a02040 187 0xc223,
  derived 0x0 0x8000080600060 188 0xc223,
  derived 0x0 0x4000000080608020 189 0xc223,
  derived 0x0 0x40281600020 190 0xc223,
  derived 0x0 0x20000080604040 191 0xc223,
  derived 0x0 0x20180e00040 192 0xc223,
  derived 0x8 0x4028000000001000 287 0x93f0062d0021b11b080052b02e0402b02,
  derived 0x10 0x2018000000000008 205 0x62d0021b02e0402b02,
  derived 0x8040080400000 0x20000000000010 3 0x1481c1460a0193101c4301e530152b02b02,
  derived 0x8000000000020 0x20040000200010 327 0xe0d0031d02b02,
  derived 0x80400000 0x4000000000008030 330 0x182f01b41145520152b,
  derived 0x8000080400000 0x4020000000000010 327 0x40d0141d1581e1570b156550152b02b02,
  derived 0x40 0x10000080000018 200 0x8310041f02e0402b02,
  derived 0x48 0x10000000000010 213 0xb43008310041f001190052b02e0402b02,
  derived 0x28 0x4000000000000010 280 0xa410072f0031d001190052b02e0402b02,
  derived 0x8 0x4020000000000010 282 0xb43008310041f1190c01e551175215c0b154660052b0011902e0402b02,
  derived 0x0 0x4020000000201030 312 0x1b411592d10d3e008310041f1190c01e551175215d0711b6602e0402b02,
  derived 0x0 0x4020000000201010 315 0x1c431562d01e5310c3e1575400e0d0072f0031d15e0a11b6615d0702e0402b02]

private def apexSharedBlock11 : Array TraceRow := #[derived 0x8000000008000 0x40100001010 248 0x141d0040d02b02,
  derived 0x8000000000000 0x4000040100401018 248 0xe0d0031d1370a1601f02b02,
  derived 0x30 0x4000000000000008 271 0xc530072f0031d0021b0062d02e0402b02,
  derived 0x18 0x4000000080000000 285 0xc5300a410072f0031d11c0a0052b001190021b0062d02e0402b02,
  derived 0x100000010 0x4000020080800000 253 0x1019014670040d10f1c13c1e0021b0062d1620b1630702b0202e04,
  derived 0x100000010 0x4000020080000000 237 0x40d011430101d1501e11c180162b1642e0021b0062d1620b1630702b0202e04,
  derived 0x100009000 0x20000002008 237 0x11430101d0040d02b02,
  derived 0x100000000 0x4000000080408038 22 0x1502a1312e,
  derived 0x20 0x4000000080000018 268 0x72f0031d02e0402b02,
  derived 0x0 0x4000000080408018 359 0x137401680b,
  derived 0x20080002000 0x4000000000400078 19 0xf8541371e0121d01b4100f19,
  derived 0x80008000 0x10000000a02058 212 0x111901c550f042,
  derived 0x0 0x2000000081002038 16 0xe81c0ec400ff18,
  derived 0x48 0x4000000000000020 40 0x15b681175215d6a02209121580d95600b43008310041f001190052b02c0e02f1002e0402b02,
  derived 0x20020000000008 0x201008030 40 0xd568121580d956001190052b02e0402b02,
  derived 0x38020000000008 0x201000070 24 0x13f2e1512c0264701b3f106441604001e550141d001190052b16e1e02e0402b02,
  derived 0x30020000000008 0x201000070 40 0xd8561205816f67001190052b02e0402b02,
  derived 0x20020000000008 0x201000070 24 0x1412c14b2e0214701b41108440fd3e01e670131b0d4541706916e1e001190052b02c0e02f1002e0402b02,
  derived 0x60200000008 0x1000070 33 0xde44140460131f0121d0182f0fd1a14f2c01e6701c3f001190052b02c0e02f1002e0402b02,
  derived 0x8 0x4000000001000030 33 0x12a460e1440182d0121b1601f1492e0f81c01d410d866028570d46812258172551714216d0d15d6a117520052b0011902c0e02f1002b0202e04,
  derived 0x8020201000000 0x200050 329 0x1a2f01d4101e55,
  derived 0x20020201000008 0x70 335 0x1c3f0192d0d454028690d8561205817467001190052b02e0402b02,
  derived 0x20020001000008 0x8000000000070 263 0x131f0121d0e01a02145141460192d0d454028690d85612058001190052b02c0e02f1002e0402b02,
  derived 0x8 0x4000000000000030 254 0x141f0121b0dd1c0214501b3f13f461494001a2f01e551766617543173301175215d6a001190052b16d0d02c0e02f1002e0402b02,
  derived 0x18 0x4000000000000000 355 0x93f,
  derived 0x8 0x4000000000000010 375 0x15c0b,
  derived 0x8 0x4000000000000000 377 0x17809,
  derived 0x8020001000000 0x80200018 304 0x1744301a2f01e550080d02e04,
  derived 0x20000000000 0x4008040000201070 212 0x28690d8561205815f6a,
  derived 0x20001000000 0x4000000080200030 16 0x1494010c1c17c18019550182f14f2c17b6717a070080d02e04,
  derived 0x20000200000 0x8040280000078 234 0x16410121b1302e0e61c,
  derived 0x20001000000 0x4008000080000030 16 0xfd1810c1c0131b0162f1691e136400192d17e5417a070080d0174317d2a02e04]

private def apexSharedBlock12 : Array TraceRow := #[derived 0x20001000000 0x4000000080000030 304 0x1a2f01e5517f660174317d2a0080d17a0702e04,
  derived 0x8000000000000 0x4000000080800010 20 0x10c1c1311e17a07,
  derived 0x20000a00000 0x4000000080000030 19 0x1385410e1a1691e016410182d17a0718031,
  derived 0x0 0x4000000081800010 385 0x1326617a07,
  derived 0x20000000000 0x4000000080000030 29 0x151421384001e5514f660040d1501e1822b0182d1832e1803117a0702b02,
  derived 0x8000000000000 0x4000000080000030 326 0x162b01a3101d431812e10b4017a0718453,
  derived 0x0 0x4000000080200030 19 0xe6541661a0040d011430101d1451e1171810b4017a071845302b02,
  derived 0x0 0x4000020080000038 19 0xf5540fd1a010190040d10c1c1311e0162f1862a1856710b4002b02,
  derived 0x0 0x4000000080000030 391 0x1845317a07,
  derived 0x80200000 0x4000020000800010 29 0x1614013d6601c55011190173113b420040d13c1e0152d17a0702b02,
  derived 0x0 0x4000020000800030 20 0xea660ed1c166410040d0114300f1b1451e117181892b17a071883e02b02,
  derived 0x0 0x4000000000a00030 234 0x131b01e6701c43149540040d14a1e17a0701b411883e18a5202b02,
  derived 0x0 0x4000000000800030 4 0x16a0c1371e10e1a0152d18b2a01b4118a5217a071883e02b02,
  derived 0x20000000000 0x4000000000000030 4 0x16a0c1371e10e1a0182d01b4117a071883e18c2e02b02,
  derived 0x8000a000 0x20100000030 245 0x160670135500f190040d02b02,
  derived 0x8000 0x4000000100000030 26 0xea661463001143117180152b10e2c18e1b0040d17a071883e18c2e18d5302b02,
  derived 0x0 0x4000000100000030 344 0x1372c18f1f17a071883e,
  derived 0x0 0x4000000000000030 358 0xf1b1451e117180162b1904018d5318c2e1883e17a07,
  derived 0x8000100008000 0x20000002008 237 0x141d01d430040d02b02,
  derived 0x80880000000 0x8000000202060 37 0x14c5810844,
  derived 0x180008010 0x28 23 0x13442135300162f022591932a102561294619267166190040d0021b0062d01b5302c0e02f1002b0202e04,
  derived 0x100000010 0x8000000208068 16 0xf41c0d8180225714c580021b0062d02c0e02f1002e0402b02,
  derived 0x100800010 0x20000008068 259 0x22570101914d580ed1c01a3101d43195660021b0062d0162b02c0e02f1002e0402b02,
  derived 0x80000000 0x4000000000000020 38 0x1094412a461116a0cc6800d55008311960c0162b13c2e1941f01b5310e400021b17a070062d1910802e0402b02,
  derived 0x100000050 0x8028 38 0xe14412a461116a0cc6800d55008310021b0062d02e0402b02,
  derived 0xd00000000 0x4000140a008 38 0x1116a0cc68,
  derived 0x100000010 0x8000081808028 208 0x22570101d135580fd180021b1980d02c0e02f1002b02,
  derived 0x20100000010 0x81808028 298 0x199470e14401e5519a660021b0062d02e0402b02,
  derived 0x0 0x4000000000008020 16 0x103180f31c02257134580174319b301980d0162f1502a1655210e400021b17a070062d191081973f02c0e02f1002e0402b02,
  derived 0x0 0x4000000200800020 20 0xe4660f31c02645022571106a0cb6812b461345810e400021b17a070062d191081973f0040d19c1e02c0e02f1002b0202e04,
  derived 0x201000000 0x4000000000000020 284 0x11190172b0021b0062d191081973f19c1e02e0402b02,
  derived 0x1000000 0x4000000000000020 224 0x1a670264519d2e1106a0cb6812b4619e4310e400021b17a070062d191080040d19c1e02b0202e04]

private def apexSharedBlock13 : Array TraceRow := #[derived 0x0 0x4000000000200020 337 0x1e550114314f6611c181655210e400021b17a070062d191081973f0040d19c1e19f3102b0202e04,
  derived 0x0 0x4000000000402028 253 0x1d670111919d420162f1a02a0040d19c1e1973f10e4002b02,
  derived 0x0 0x4000000000000020 417 0x62d0021b1910817a0702e0402b02,
  derived 0x200000000 0x4000000000402040 35 0x13a6a0cc680111f017310f8181492a01b4110f520072f0031d01c551683e1620917a071a20a02c0e02f1002b0202e04,
  derived 0x200000000 0x4000000000402000 37 0xf4560de441274600e67008310041f1a30c1155801c550031d0072f1683e1620917a071a20a02e0402b02,
  derived 0x800000040 0x4000000000400000 37 0xf456114580de4400e67008310041f0031d0072f1683e1620917a071a20a02e0402b02,
  derived 0x0 0x4000000000402000 35 0x1106a0cb681a50d128461a4430031d0072f1620917a071a20a02c0e02f1002e0402b02,
  derived 0x0 0x4000000200002040 25 0x14754148300236b0f0680031d0072f0152b1683e1620917a071a20a1a62c02c0e02f1002e0402b02,
  derived 0x0 0x4000000200002000 37 0xd056114580de4400e67008310041f1a70c128460031d0072f1683e1620917a071a20a02e0402b02,
  derived 0x40 0x4000000000002000 27 0xee5214a4000e670041f0031d0072f0152b1a62c01c551683e1620917a071a20a1a84202b0202e04,
  derived 0x0 0x4000000000002000 363 0xee1e0266901d6701b531476a149400dd44126461a90d01c551a8420152b1a62c0031d0072f1683e1620917a071a20a02e0402b02,
  derived 0x0 0x4000040000000040 393 0x15f2a01b530236b0f8400fb680031d0072f00f191683e1620917a071a20a1aa1a02c0e02f1002e0402b02,
  derived 0x0 0x4000000000000040 21 0x1392c15f2a0236b0fc680131f01c431ab540031d0072f00f191683e1620917a071a20a1aa1a02c0e02f1002e0402b02,
  derived 0x0 0x4000000000000000 37 0xde440d056114581274600e67008310041f1ac0c1683e162090072f0031d1a20a17a0702e0402b02,
  derived 0x80002040 0x804010 37 0xde440d056140461145800e6700a070f70a01b530fa4000f190041f008310247b02c0e02f101ad7c02e0402b02,
  derived 0x48 0x4010 366 0xf75200a0b11a6a0fa4000b430052b001190041f008310247b02e0402b0202c0e02f101ad7c,
  derived 0x40 0x804010 37 0x127460de440d0561355800e670ec0a01b410ef521ae1b0e83e1af070041f008310247b02c0e02f101ad7c02e0402b02,
  derived 0x80006040 0x10 247 0xf1901253008310247b0030b02b0202c0e02f101ad7c02e04,
  derived 0x180004040 0x10 247 0x101901b53008310247b0030b02b0202c0e02f101ad7c02e04,
  derived 0x48 0x30 366 0x11a6a0f75200b430052b001190041f008310247b02e0402b0202c0e02f101ad7c,
  derived 0x4040 0x100000010 197 0x1b13f012530ec1a008310247b1b3070030b02b0202c0e02f101ad7c02e04,
  derived 0x40 0x800010 18 0xff1a0f7521b23f010191b4400030b1b01c008310247b02b0202c0e02f101ad7c02e04,
  derived 0x50 0x20 408 0xec400210712a460e1440041f008310247b0021b0062d00d5502c0e02f1002e0402b021ad7c,
  derived 0x40 0x800000 33 0xef0612d460e34400c5300e670031d1b60a00d550062d0021b1b5080247b008310041f02c0e02f1002b0202e041ad7c,
  derived 0x0 0x20000c06040 39 0xed420ca7a0210712c460e24402f1002c0e1ad7c,
  derived 0x10 0x20000804000 440 0x1b70d0021b0062d02e0402b02,
  derived 0x10 0x200804008 34 0x113580cf561b70d02c0e02f10,
  derived 0x8000000000010 0x804008 34 0xda5614e58011190172b0eb1e1383001d4101e551b70d0021b0062d00c0b1b9521ba4202c0e02f1002e0402b02,
  derived 0x2000000000000010 0x804008 39 0xe044129461bb671ba421b70d0021b0062d00c0b1b9521ad7c02e0402b02,
  derived 0x2000000000000010 0x804000 42 0x14f661526a101680093f0052b001191bc061b70d0021b0062d00c0b1b9521ad7c02e0402b02,
  derived 0x18 0x2000000000000020 214 0x93f0052b001190021b0062d02e0402b02,
  derived 0x10 0x804000 410 0x111f017310fd1814f2a01b3f1bb671ba420c9401be071bd7b00c0b1b9521b70d0021b0062d02e0402b02]

private def apexSharedBlock14 : Array TraceRow := #[derived 0x8000100000010 0x800008 34 0x10356134580141f01d431b70d0021b0062d0030b010191bf1c02c0e02f1002b0202e04,
  derived 0x10 0x2000000000800008 403 0x172b1163011042022591941f01b530266b102560fd3e155680e044129461c067010190c9401b70d0021b0062d0030b1bf1c02c0e02f1002b0202e04,
  derived 0x10 0x8000000801008 308 0x225902743102560e044129461b70d0021b0062d0030b1bf1c1c17a02c0e02f101ad7c02b0202e04,
  derived 0x8000000000010 0x800008 23 0x14e2a1344211230022590f2561c0410141f1b70d0021b0062d0030b1bf1c02c0e02f1002b0202e04,
  derived 0x10 0x800008 234 0x1041027431c2180e044129461c3671c17a1b70d0021b0062d0030b1bf1c1ad7c02b0202e04,
  derived 0x10 0x800000 42 0x11e6a14f660d7681be7a0093f0052b001191c4060030b1bf1c0062d0021b1b70d1ad7c02e0402b02,
  derived 0x2008000000000008 0x80c02000 42 0x1016811e6a1b70d001190052b1ad7c02e0402b02,
  derived 0x80000000 0x10000000809000 28 0xfc420fb541b70d1c509,
  derived 0x2008000000000008 0xc0a020 246 0x1c4301e531195402a6b1c7681c63e1b70d1c509001190052b1ad7c02e0402b02,
  derived 0x8000000000008 0x2000000000c02020 329 0x1e5501b410d63e0d1521b70d1c509001190052b02e0402b02,
  derived 0x8000000000008 0xc02020 210 0x1e5501b411b8520141d1c81e1c63e1c97a1b70d1c509001190052b02e0402b02,
  derived 0x8 0xc02020 403 0x102560fd3e129461ca671b70d001190052b02e0402b02,
  derived 0x8 0x8000000802020 25 0x1403013f5402147108441b70d1c509001190052b1cb2c02c0e02f1002e0402b02,
  derived 0x8000000400000 0x800801020 318 0x193101e5313f541b70d1c509,
  derived 0x8000000000000 0x20400a02020 20 0x10a1c1051e1b70d1c509,
  derived 0x8 0x802020 20 0x1091e0dd1c01e551ce52021451cd461cc661cb2c1b70d1c509001190052b02c0e02f1002e0402b02,
  derived 0x8000000000008 0x40400800020 246 0x1d43012530141f149400dd1c1b70d1c509001190052b1cf1a02e0402b02,
  derived 0x8000000000008 0x400800020 261 0x1e530131f1d0541c5090052b1cf1a02e04,
  derived 0x8000000000008 0x800020 323 0x1e531cd2d13f54021471d1441b70d1c5090011902c0e02f1002b02,
  derived 0x0 0x8000800801020 25 0x140301412c13f541b70d1c509,
  derived 0x2000 0x8000400208030 18 0x1071c10552,
  derived 0x8 0x800020 18 0xdb520dd1c013551d41e021451d3461d2671cf1a1b70d1c509001190052b02c0e02f1002e0402b02,
  derived 0x8 0x800000 41 0x123580da560d2540d37a00a410031d1d50a0052b001191b70d1c5091ad7c02b0202e04,
  derived 0x40000000000 0x100a05000 41 0xd37a123580da561b70d1c5091ad7c,
  derived 0x40200000020 0xa01000 35 0x1016811e6a0192d0131b132300e71e01c3f01d671b70d1c5091d6071d7400031d02c0e02f1002b02,
  derived 0xc0000000020 0xa01000 35 0xd56811a6a0131f019310ed1a1432c0254701b530df440c73e0297b1c5091d740113581b70d0031d1d6071d84302c0e02f101ad7c02b02,
  derived 0x40000000020 0xa01000 207 0x1d9571d8431b70d1d6070031d02b02,
  derived 0x40000000020 0x200a00000 25 0x148301102c0236b0f06800f1b0c73e0297b113580cf561b70d1c5091d6070031d1da1802c0e02f101ad7c02b02,
  derived 0x40000000020 0xa00000 25 0x1522c10d300236b0e9680111f01c3f1db421da181b70d1c5091d6070031d02c0e02f1002b02,
  derived 0x40200001020 0x800000 35 0xe96810d6a0111f01c3f017311c5091d6071dc2a02c0e02f10,
  derived 0x40000001020 0x800000 35 0x1396a0f0680152d00f1b0c73e0297b113580cf561dd431b70d1c5091d6070031d1dc2a02c0e02f101ad7c02b02,
  derived 0x40000000020 0x200800000 19 0xf01a0f91e0236901b4101e671396a143520152d025470df440c73e0297b113580cf561b70d1c5091d6070031d1dc2a1de1902c0e02f101ad7c02b02]

private def apexSharedBlock15 : Array TraceRow := #[derived 0x40000000020 0x800000 19 0xc81e1001a0236901d4101e5312f6a1326601c3f017311df421de191dc2a1b70d1c5091d6070031d02c0e02f1002b02,
  derived 0x200020 0x20000001800000 21 0x12f3e13a2c1c5091d6070031d1e05502b02,
  derived 0x20 0x200800000 37 0x113580cf560c63e1d607126460dd440031d1b70d1c5091e05502b02,
  derived 0x20 0x10000000800000 241 0xf1b0111f0fb180c73e1d6070277b0dd44126461b70d0031d1c5091e0551e24202b021ad7c,
  derived 0x20 0x800000 23 0x1e1301472a0236b1e3681e2421e0550031d1b70d1c50902c0e02f1002b02,
  derived 0x20100004000 0x8000000800000 253 0x121b010191b70d1e40b01b3f,
  derived 0x200000000 0x40000a00000 39 0xc77a0dd44126461e51d01b3f1445201d67149401b70d1c5091d6071e40b1ad7c,
  derived 0x280000000 0x40000800000 317 0x1b5301d67138400152d1d6071e40b017311e62a,
  derived 0x200000000 0x40000804000 39 0xc77a0dd44126461b70d1c5091d6071e73f1ad7c,
  derived 0x200000000 0x40000800000 235 0x141f0121b1e81c12e5201d41132661e73f017311e62a1c5091d6071e40b,
  derived 0x20000004000 0x40000800000 20 0xeb1e0ea660121b01b411e40b1303e1b70d1d6071c5091e943,
  derived 0x4000 0x40000800000 246 0x141f0101914466149400152b13b2c1ea531e40b1303e1b70d1d6071c5091e943,
  derived 0x0 0x40200800058 37 0x113580cf560dd44126461eb1d1303e,
  derived 0x0 0x40000800000 492 0x1e9431b70d1c5091d607,
  derived 0x80000000 0x20200800000 326 0x19310152b13b2c1b70d1c5091d6071e40b1ed54,
  derived 0x0 0x200804000 15 0xea1a1d31801b4101e671ee52025470df440c73e0297b113580cf561b70d1c5091d6071e40b1ed541ad7c,
  derived 0x80000000 0x200800000 234 0x121b01b4101e671ee521b70d1d6071e40b1ed541ef1c,
  derived 0x20000000000 0x300800000 234 0x121b01e671b70d1d6071e40b1ed541ef1c,
  derived 0x0 0x300800000 25 0x12e3013b2c1f1531b70d1c5091d6071e40b1ed541f03f,
  derived 0x0 0x20200800000 306 0x1467019310f61e13b2c1b70d1c5091d6071e40b1ed541f03f010191ef1c1f240,
  derived 0x0 0x200800000 485 0x1e671f3521f2401ef1c1ed54,
  derived 0x0 0x8000000800000 335 0x172b0192d132301b70d1c5091d6071e40b01c3f1ed541f442,
  derived 0x0 0x800000 339 0x172b0192d12e3001d4101e531f56601c3f1f4421ed541e40b1d6071c5091b70d,
  derived 0x20 0x0 7 0x2e041f62e,
  derived 0x8040200000000 0x20000000008 260 0x141d011190f21e022571335800d0d0062d0021b12e0801c3f01a3101d411f70b02c0e02f1002e0402b021f62e,
  derived 0x8000000000018 0x80000040 42 0x11e6a0d7681be7a0062d0021b001190052b1ad7c1f70b02e0402b02,
  derived 0x8040200000000 0x20000000000 256 0x141d0131b1051e0214513e461f90900b0d0052b001191f80601d4101a3101c3f1f70b02c0e02f1002e0402b021f62e,
  derived 0x40200000008 0x20000000000 247 0x19310297b0020914f2c120580d8560fd1a00b0d0052b0011901c3f1fa671f70b1ad7c02b0202e04,
  derived 0x40000000000 0x8020080001058 41 0x120580d8560d17a0162b0e5400131f0fd1a1ad7c1f70b1f62e,
  derived 0x40200000000 0x20000000050 16 0xe5400e71c0111f1fc1801c3f1fa671fb071f70b,
  derived 0x40200000000 0x20000000040 201 0x277b016411294614f2a0e0440062d0021b1fd0801c3f1fa671fb071f70b1ad7c1f62e02e0402b02,
  derived 0x40200000000 0x20000000000 38 0x10d6a0dc44125460e54015a681b609008310041f1fe0c1fb0701c3f1f70b02e0402b02]

private def apexSharedBlock16 : Array TraceRow := #[derived 0x20000000040 0x8000080000008 18 0x16c1a0e71c1b6090247b008310041f1f70b02c0e02f101ad7c02e0402b02,
  derived 0x20000000000 0x181008018 40 0xc86810d6a0ce56112581f70b,
  derived 0x40200008000 0x40 253 0x131b0111901c3f01e671ff521f70b,
  derived 0x40200000000 0x8 34 0x201080ce56112582021f017310164114f2a2000d01c3f0182d01e671ff5202c0e02f101f70b1f62e,
  derived 0x40200000000 0x0 335 0xb0d0052b2030601e670182d1ff5201c3f1f62e02e041f70b,
  derived 0x40200000000 0x0 516 0x0,
  derived 0x48 0x0 438 0x1b3081f70b,
  derived 0x48 0x0 518 0x0,
  derived 0x60000000008 0x0 19 0x1d41e1931a0214500909102561414614f3e2070d0052b001190182d01e671f70b02c0e02f1002e0402b021f62e,
  derived 0x20080000000 0x8000200000008 250 0xf191b41d0c91a1b6090247b008311360c01b410182d1f70b02c0e02f101ad7c02e041f62e,
  derived 0x60000000000 0x0 22 0x1364014f2a2000d2093f2080701e670182d205431f62e1f70b,
  derived 0x0 0x8000280400048 22 0x1364014f2a1f62e1f70b,
  derived 0x40000400000 0x80000008 22 0x12e401462a01931006092054320a531f62e1f70b02e04,
  derived 0x8040100000000 0x48 402 0x1961e0021b146080162b2054320a5301a311f62e1f70b02b02,
  derived 0x40000000000 0x80000048 42 0xec7a1106a0cb680021b12e0820d4101a3120b662054320a5320c2d1ad7c1f70b02b021f62e,
  derived 0x40000000000 0x80000008 38 0xdc441254610d6a0e54015a681b609008310041f20e0c20a531f70b02e0402b02,
  derived 0x40000000040 0x8 236 0x164100f1b1462a0f7181b6090247b008312054320a5320f3e1f70b1f62e02c0e02f101ad7c02e04,
  derived 0x2008000000000000 0x200402048 42 0x1106a0cb681ad7c,
  derived 0x40080002000 0x10 246 0xf190131f2054320a531f70b,
  derived 0x40000000000 0x100002008 41 0xec7a0ce561125801a310141f0ea660ed1c2054320a532100d1ad7c1f70b1f62e,
  derived 0x40080002000 0x0 530 0x20902b02,
  derived 0x40000000000 0x8 209 0x297b02209120580d8560101920d670162b213400ed1c2141b2100d20f3e2054320a531f70b1ad7c02c0e02f101f62e,
  derived 0x40080000000 0x0 33 0x129460e04401a670192d146302141b009092054320a530052b2060d2150602c0e02f101f70b1f62e02e04,
  derived 0x40001000000 0x0 335 0x1a670192d0052b2060d215062163f1f70b1f62e02e04,
  derived 0x40000000000 0x0 253 0x1f9670021b14608217312163f2060d0052b001192150620a53205431f70b02b0202e04,
  derived 0x10 0x8000280000000 1 0xfd1820b060021b0062d1b60d02b021f70b02e04,
  derived 0x10 0x280000000 22 0x138401512a1f90701a31219660062d1b60d1f62e1f70b2185502e04,
  derived 0x1008 0x0 1 0x2b02,
  derived 0x2010 0x0 2 0x2b02,
  derived 0x8040 0x0 4 0x2b02,
  derived 0x200008 0x0 5 0x2e04,
  derived 0x400010 0x0 6 0x2e04]

private def apexSharedBlock17 : Array TraceRow := #[derived 0x1000040 0x0 8 0x2e04,
  derived 0x100200000 0x0 22 0x1f62e,
  derived 0x20000400000 0x0 24 0x1f62e,
  derived 0x8000001000000 0x0 26 0x1f62e,
  derived 0xc00000008 0x0 33 0x2f1002c0e,
  derived 0x2000000000000040 0x0 36 0x1ad7c02f1002c0e,
  derived 0x2000000e00000000 0x0 39 0x1ad7c,
  derived 0x2038000000000000 0x0 42 0x1ad7c,
  derived 0x0 0x8020380000058 196 0x218551f70b,
  derived 0x0 0x2000000100402008 201 0x1f70b,
  derived 0x0 0x2000020000201010 209 0x1f70b,
  derived 0x0 0x10000000201050 212 0x21855,
  derived 0x0 0x8020400000050 219 0x218551f70b,
  derived 0x0 0x8000400402040 224 0x1f70b,
  derived 0x0 0x20180008018 229 0x1f70b,
  derived 0x0 0x8000300002048 234 0x1f70b,
  derived 0x0 0x10000a008 235 0x218551f70b,
  derived 0x0 0x8020000001050 245 0x218551f70b,
  derived 0x0 0x2000020001001010 247 0x1f70b,
  derived 0x0 0x100005050 248 0x21855,
  derived 0x0 0x8080000401040 258 0x1f70b,
  derived 0x0 0x40020a000 265 0x218551f70b,
  derived 0x0 0x20000000201050 281 0x21855,
  derived 0x0 0x8100000201040 288 0x1f70b,
  derived 0x0 0x8020800000050 292 0x218551f70b,
  derived 0x0 0x20181000018 302 0x1f70b,
  derived 0x0 0x8000300400048 310 0x1f70b,
  derived 0x0 0x101400008 312 0x218551f70b,
  derived 0x0 0x8000800401040 321 0x1f70b,
  derived 0x0 0x801401000 322 0x218551f70b,
  derived 0x0 0x8020000200050 324 0x1f70b21855,
  derived 0x0 0x20201200010 326 0x1f70b]

private def apexSharedBlock18 : Array TraceRow := #[derived 0x0 0x8000080600040 335 0x1f70b,
  derived 0x0 0x281600000 337 0x218551f70b,
  derived 0x8000000008000 0x100001010 352 0x21855,
  derived 0x0 0x2000000081002018 364 0x1f70b,
  derived 0x80880000000 0x8000000202040 403 0x1f70b,
  derived 0x180008010 0x8 404 0x1f70b,
  derived 0x100000010 0x20000008048 406 0x1f70b1f62e,
  derived 0x50 0x0 438 0x1f70b,
  derived 0x8000000000010 0x80000000 571 0x1f90701d412233121f2d2470d21a42,
  derived 0x10 0x80000000 571 0x17312214121e072402a2486721a422470d21f2d,
  derived 0x200000000 0x8000080400040 571 0x17312214121e072402a,
  derived 0x200000000 0x8000080000040 558 0x221410111f21b0723e2a231182225324a2c24909,
  derived 0x200000000 0x20080000040 551 0x22a7a22b682366a21e2b21b1923906249092233101d4124b66,
  derived 0x200000000 0x80000040 565 0x121b224452331c2421f23d4621e2b21b1923b062222d24c5201d412233124b6624909,
  derived 0x0 0x281400000 571 0x2214121e072412a,
  derived 0x0 0x281400000 590 0x0,
  derived 0x0 0x281000000 569 0x2214121e0723f2a2225324f2c24909,
  derived 0x0 0x20080000040 552 0x2214121b0723e2a2311824909223672503024d43,
  derived 0x0 0x80000040 542 0x20b062402a2222d25152223672503024d43,
  derived 0x0 0x80000040 594 0x0,
  derived 0x0 0x80000000 562 0x1019012531b4402431a0e81c206072257b220312530c24909,
  derived 0x100000040 0x0 15 0x232180ef1a01b531b21d220312257b20607247092543e,
  derived 0x40 0x0 15 0xfa182301a1b41d2554124709206072257b2203121d1f2543e,
  derived 0x401000 0x8 560 0xf1b0111f01d4123f422233123e662225321f090152b2543e2560d,
  derived 0x400000 0x1000 551 0x22a7a22b682366a23e662225321f090152b2560d2543e,
  derived 0x400000 0x0 599 0x21b0725818,
  derived 0x2008000000000000 0x2008 29 0x23b4021142223312592d2560d,
  derived 0x2000000000000000 0x20000002018 570 0x221412264323e2a22c442384625a672592d2560d,
  derived 0x1000 0x20000000018 547 0xef3023e660101d2212b2294025b7b00f1b2560d2592d2543e,
  derived 0x100001000 0x20000000008 358 0x2461e00f1b25c082560d2543e,
  derived 0x1000 0x100000008 559 0x1143223672301e23b3000f1b2560d2592d2543e,
  derived 0x1000 0x8 605 0x1b5325e402543e]

private def apexSharedBlock19 : Array TraceRow := #[derived 0x1000 0x8 607 0x0,
  derived 0x100000010 0x20000000008 581 0x2461e2560d2543e,
  derived 0x100000010 0x8 609 0x1b532543e,
  derived 0x100000000 0x8 551 0x22a7a23e6622b682366a2620901b532212b260192560d2543e,
  derived 0x0 0x8 40 0x23e5222b682366a21c09237582441a0172b2345623c4623a422236723b3026341260192560d2543e2592d,
  derived 0x1000 0x0 539 0x26406,
  derived 0x200000 0x0 542 0x26406,
  derived 0x10 0x0 9 0x2543e26406,
  derived 0x0 0x20000000000000 566 0x2560d265192662b26709,
  derived 0x0 0x10000000000000 555 0x265192560d2662b26709,
  derived 0x0 0x8000000002000 548 0x22d4423c46264062592d2560d26519,
  derived 0x0 0x100002000 548 0x2354423d462421f2233126a66264062662b2592d2651926709,
  derived 0x0 0x20000000000 551 0x22a7a23166269682686a26709265192662b2560d,
  derived 0x100000000 0x0 27 0x2543e26c52,
  derived 0x0 0x4000 563 0x26709265192560d26d41,
  derived 0x0 0x2000 619 0x26d41,
  derived 0x0 0x0 18 0x26c5226e1c26f1a]

private def apexSharedBlocks : Array (Array TraceRow) := #[apexSharedBlock0, apexSharedBlock1, apexSharedBlock2, apexSharedBlock3, apexSharedBlock4, apexSharedBlock5, apexSharedBlock6, apexSharedBlock7, apexSharedBlock8, apexSharedBlock9, apexSharedBlock10, apexSharedBlock11, apexSharedBlock12, apexSharedBlock13, apexSharedBlock14, apexSharedBlock15, apexSharedBlock16, apexSharedBlock17, apexSharedBlock18, apexSharedBlock19]

private def apexSharedRow (i : Nat) : TraceRow := (apexSharedBlocks[i / 32]!)[i % 32]!

set_option maxHeartbeats 0 in
private theorem apexSharedChecked0 :
  ∀ j : Fin 32, rowOk true apexSharedRow (0 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexSharedChecked1 :
  ∀ j : Fin 32, rowOk true apexSharedRow (32 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexSharedChecked2 :
  ∀ j : Fin 32, rowOk true apexSharedRow (64 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexSharedChecked3 :
  ∀ j : Fin 32, rowOk true apexSharedRow (96 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexSharedChecked4 :
  ∀ j : Fin 32, rowOk true apexSharedRow (128 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexSharedChecked5 :
  ∀ j : Fin 32, rowOk true apexSharedRow (160 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexSharedChecked6 :
  ∀ j : Fin 32, rowOk true apexSharedRow (192 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexSharedChecked7 :
  ∀ j : Fin 32, rowOk true apexSharedRow (224 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexSharedChecked8 :
  ∀ j : Fin 32, rowOk true apexSharedRow (256 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexSharedChecked9 :
  ∀ j : Fin 32, rowOk true apexSharedRow (288 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexSharedChecked10 :
  ∀ j : Fin 32, rowOk true apexSharedRow (320 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexSharedChecked11 :
  ∀ j : Fin 32, rowOk true apexSharedRow (352 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexSharedChecked12 :
  ∀ j : Fin 32, rowOk true apexSharedRow (384 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexSharedChecked13 :
  ∀ j : Fin 32, rowOk true apexSharedRow (416 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexSharedChecked14 :
  ∀ j : Fin 32, rowOk true apexSharedRow (448 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexSharedChecked15 :
  ∀ j : Fin 32, rowOk true apexSharedRow (480 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexSharedChecked16 :
  ∀ j : Fin 32, rowOk true apexSharedRow (512 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexSharedChecked17 :
  ∀ j : Fin 32, rowOk true apexSharedRow (544 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexSharedChecked18 :
  ∀ j : Fin 32, rowOk true apexSharedRow (576 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexSharedChecked19 :
  ∀ j : Fin 17, rowOk true apexSharedRow (608 + j.val) = true := by decide +kernel

private theorem apexSharedChecked (i : Nat) (hi : i ≤ 624) :
    rowOk true apexSharedRow i = true := by
  have aux (k j : Nat) (hk : k < 20) (hj : j < 32) (hi : 32*k+j ≤ 624) :
      rowOk true apexSharedRow (32*k+j) = true := by
    interval_cases k
    · exact apexSharedChecked0 ⟨j, hj⟩
    · exact apexSharedChecked1 ⟨j, hj⟩
    · exact apexSharedChecked2 ⟨j, hj⟩
    · exact apexSharedChecked3 ⟨j, hj⟩
    · exact apexSharedChecked4 ⟨j, hj⟩
    · exact apexSharedChecked5 ⟨j, hj⟩
    · exact apexSharedChecked6 ⟨j, hj⟩
    · exact apexSharedChecked7 ⟨j, hj⟩
    · exact apexSharedChecked8 ⟨j, hj⟩
    · exact apexSharedChecked9 ⟨j, hj⟩
    · exact apexSharedChecked10 ⟨j, hj⟩
    · exact apexSharedChecked11 ⟨j, hj⟩
    · exact apexSharedChecked12 ⟨j, hj⟩
    · exact apexSharedChecked13 ⟨j, hj⟩
    · exact apexSharedChecked14 ⟨j, hj⟩
    · exact apexSharedChecked15 ⟨j, hj⟩
    · exact apexSharedChecked16 ⟨j, hj⟩
    · exact apexSharedChecked17 ⟨j, hj⟩
    · exact apexSharedChecked18 ⟨j, hj⟩
    · exact apexSharedChecked19 ⟨j, by omega⟩
  have h := aux (i / 32) (i % 32) (by omega) (by omega) (by omega)
  rwa [show 32 * (i / 32) + i % 32 = i by omega] at h

private theorem apexSharedCert (g : Graph9) (ht : Tri g) (hc : Common g)
    (hf : ∀ q ∈ fixedPairs true, g q.1 q.2 = false) : Good g 7 ∨ Good g 8 := by
  by_contra! hno
  have h := trace_sound (rows := apexSharedRow)
    (fact_sound true g ht hc hf hno.1 hno.2) (n := 624) apexSharedChecked
  change Satisfied (graphAssignment g) (0, 0) at h
  simpa [Satisfied] using h


private def apexDisjointBlock0 : Array TraceRow := #[((0x806, 0x0), .input (.triangle 0 1 2)),
  ((0x100a, 0x0), .input (.triangle 0 1 3)),
  ((0x2012, 0x0), .input (.triangle 0 1 4)),
  ((0x4022, 0x0), .input (.triangle 0 1 5)),
  ((0x8042, 0x0), .input (.triangle 0 1 6)),
  ((0x20000c, 0x0), .input (.triangle 0 2 3)),
  ((0x400014, 0x0), .input (.triangle 0 2 4)),
  ((0x800024, 0x0), .input (.triangle 0 2 5)),
  ((0x1000044, 0x0), .input (.triangle 0 2 6)),
  ((0x80000018, 0x0), .input (.triangle 0 3 4)),
  ((0x100000028, 0x0), .input (.triangle 0 3 5)),
  ((0x200000048, 0x0), .input (.triangle 0 3 6)),
  ((0x20000000030, 0x0), .input (.triangle 0 4 5)),
  ((0x40000000050, 0x0), .input (.triangle 0 4 6)),
  ((0x8000000000060, 0x0), .input (.triangle 0 5 6)),
  ((0x201800, 0x0), .input (.triangle 1 2 3)),
  ((0x402800, 0x0), .input (.triangle 1 2 4)),
  ((0x804800, 0x0), .input (.triangle 1 2 5)),
  ((0x1008800, 0x0), .input (.triangle 1 2 6)),
  ((0x80003000, 0x0), .input (.triangle 1 3 4)),
  ((0x100005000, 0x0), .input (.triangle 1 3 5)),
  ((0x200009000, 0x0), .input (.triangle 1 3 6)),
  ((0x20000006000, 0x0), .input (.triangle 1 4 5)),
  ((0x4000000a000, 0x0), .input (.triangle 1 4 6)),
  ((0x800000000c000, 0x0), .input (.triangle 1 5 6)),
  ((0x80600000, 0x0), .input (.triangle 2 3 4)),
  ((0x100a00000, 0x0), .input (.triangle 2 3 5)),
  ((0x201200000, 0x0), .input (.triangle 2 3 6)),
  ((0x20000c00000, 0x0), .input (.triangle 2 4 5)),
  ((0x40001400000, 0x0), .input (.triangle 2 4 6)),
  ((0x8000001800000, 0x0), .input (.triangle 2 5 6)),
  ((0x20180000000, 0x0), .input (.triangle 3 4 5))]

private def apexDisjointBlock1 : Array TraceRow := #[((0x40280000000, 0x0), .input (.triangle 3 4 6)),
  ((0x8000300000000, 0x0), .input (.triangle 3 5 6)),
  ((0x8060000000000, 0x0), .input (.triangle 4 5 6)),
  ((0x30182, 0x0), .input (.common 0 1)),
  ((0x6000184, 0x0), .input (.common 0 2)),
  ((0xc00000188, 0x0), .input (.common 0 3)),
  ((0x180000000190, 0x0), .input (.common 0 4)),
  ((0x300000000001a0, 0x0), .input (.common 0 5)),
  ((0x60000000000001c0, 0x0), .input (.common 0 6)),
  ((0x6030800, 0x0), .input (.common 1 2)),
  ((0xc00031000, 0x0), .input (.common 1 3)),
  ((0x180000032000, 0x0), .input (.common 1 4)),
  ((0x30000000034000, 0x0), .input (.common 1 5)),
  ((0x6000000000038000, 0x0), .input (.common 1 6)),
  ((0xc06200000, 0x0), .input (.common 2 3)),
  ((0x180006400000, 0x0), .input (.common 2 4)),
  ((0x30000006800000, 0x0), .input (.common 2 5)),
  ((0x6000000007000000, 0x0), .input (.common 2 6)),
  ((0x180c80000000, 0x0), .input (.common 3 4)),
  ((0x30000d00000000, 0x0), .input (.common 3 5)),
  ((0x6000000e00000000, 0x0), .input (.common 3 6)),
  ((0x301a0000000000, 0x0), .input (.common 4 5)),
  ((0x60001c0000000000, 0x0), .input (.common 4 6)),
  ((0x6038000000000000, 0x0), .input (.common 5 6)),
  ((0x0, 0x2), .input (.fixed 0 1)),
  ((0x0, 0x80), .input (.fixed 0 7)),
  ((0x0, 0x10000), .input (.fixed 1 7)),
  ((0x0, 0x200000), .input (.fixed 2 3)),
  ((0x0, 0x4000000), .input (.fixed 2 8)),
  ((0x0, 0x800000000), .input (.fixed 3 8)),
  ((0x0, 0x8060001c01074), .input (.cover true 13152)),
  ((0x0, 0x20200c09034), .input (.cover true 13881))]

private def apexDisjointBlock2 : Array TraceRow := #[((0x0, 0x2000020000c01034), .input (.cover false 5862)),
  ((0x0, 0x40101405054), .input (.cover true 13395)),
  ((0x0, 0x800030040d014), .input (.cover true 14124)),
  ((0x0, 0x2000000100405014), .input (.cover false 6105)),
  ((0x0, 0x10040001401054), .input (.cover false 4890)),
  ((0x0, 0x10000200409014), .input (.cover false 5619)),
  ((0x0, 0x2018000000401014), .input (.cover false 6348)),
  ((0x0, 0x4028080b024), .input (.cover true 13962)),
  ((0x0, 0x2000000080803024), .input (.cover false 5943)),
  ((0x0, 0x20181007044), .input (.cover true 13476)),
  ((0x0, 0x2000020180007004), .input (.cover false 6186)),
  ((0x0, 0x10000081003044), .input (.cover false 4971)),
  ((0x0, 0x1004028000b004), .input (.cover false 5700)),
  ((0x0, 0x8080001801064), .input (.cover false 4566)),
  ((0x0, 0x80200809024), .input (.cover false 5295)),
  ((0x0, 0x20000c0000801024), .input (.cover false 6024)),
  ((0x0, 0x80101005044), .input (.cover false 4809)),
  ((0x0, 0x808030000d004), .input (.cover false 5538)),
  ((0x0, 0x20000c0100005004), .input (.cover false 6267)),
  ((0x0, 0x100a0001001044), .input (.cover false 5052)),
  ((0x0, 0x100a0200009004), .input (.cover false 5781)),
  ((0x0, 0x20400c08034), .input (.cover false 5160)),
  ((0x0, 0x40401404054), .input (.cover false 4674)),
  ((0x0, 0x800040040c014), .input (.cover false 5403)),
  ((0x0, 0x2000000600404014), .input (.cover false 6132)),
  ((0x0, 0x10000500408014), .input (.cover false 5646)),
  ((0x0, 0x8000401802064), .input (.cover false 4512)),
  ((0x0, 0x4040080a024), .input (.cover false 5241)),
  ((0x0, 0x2000000600802024), .input (.cover false 5970)),
  ((0x0, 0x20401006044), .input (.cover false 4755)),
  ((0x0, 0x806040000e004), .input (.cover false 5484)),
  ((0x0, 0x2000020600006004), .input (.cover false 6213))]

private def apexDisjointBlock3 : Array TraceRow := #[((0x0, 0x10000501002044), .input (.cover false 4998)),
  ((0x0, 0x1004050000a004), .input (.cover false 5727)),
  ((0x0, 0x2018000700002004), .input (.cover false 6456)),
  ((0x0, 0x80480808024), .input (.cover false 5322)),
  ((0x0, 0x80481004044), .input (.cover false 4836)),
  ((0x0, 0x808048000c004), .input (.cover false 5565)),
  ((0x0, 0x8060380000878), .input (.cover true 13134)),
  ((0x0, 0x2000020180000838), .input (.cover false 5844)),
  ((0x0, 0x40280804858), .input (.cover true 13377)),
  ((0x0, 0x800008180c818), .input (.cover true 14106)),
  ((0x0, 0x2000000080804818), .input (.cover false 6087)),
  ((0x0, 0x10040280000858), .input (.cover false 4872)),
  ((0x0, 0x10000081008818), .input (.cover false 5601)),
  ((0x0, 0x2018000080000818), .input (.cover false 6330)),
  ((0x0, 0x8000300402868), .input (.cover true 13215)),
  ((0x0, 0x4010140a828), .input (.cover true 13944)),
  ((0x0, 0x2000000100402828), .input (.cover false 5925)),
  ((0x0, 0x20200c06848), .input (.cover true 13458)),
  ((0x0, 0x2000020000c06808), .input (.cover false 6168)),
  ((0x0, 0x10000200402848), .input (.cover false 4953)),
  ((0x0, 0x1004000140a808), .input (.cover false 5682)),
  ((0x0, 0x2018000000402808), .input (.cover false 6411)),
  ((0x0, 0x8080300000868), .input (.cover false 4548)),
  ((0x0, 0x80101008828), .input (.cover false 5277)),
  ((0x0, 0x20000c0100000828), .input (.cover false 6006)),
  ((0x0, 0x80200804848), .input (.cover false 4791)),
  ((0x0, 0x808000180c808), .input (.cover false 5520)),
  ((0x0, 0x20000c0000804808), .input (.cover false 6249)),
  ((0x0, 0x100a0200000848), .input (.cover false 5034)),
  ((0x0, 0x100a0001008808), .input (.cover false 5763)),
  ((0x0, 0x8060400000870), .input (.cover false 4440)),
  ((0x0, 0x20401008830), .input (.cover false 5169))]

private def apexDisjointBlock4 : Array TraceRow := #[((0x0, 0x2000020600000830), .input (.cover false 5898)),
  ((0x0, 0x40400804850), .input (.cover false 4683)),
  ((0x0, 0x800040180c810), .input (.cover false 5412)),
  ((0x0, 0x2000000600804810), .input (.cover false 6141)),
  ((0x0, 0x10040500000850), .input (.cover false 4926)),
  ((0x0, 0x10000501008810), .input (.cover false 5655)),
  ((0x0, 0x8000400402860), .input (.cover false 4521)),
  ((0x0, 0x4040140a820), .input (.cover false 5250)),
  ((0x0, 0x2000000600402820), .input (.cover false 5979)),
  ((0x0, 0x20400c06840), .input (.cover false 4764)),
  ((0x0, 0x10000500402840), .input (.cover false 5007)),
  ((0x0, 0x8080480000860), .input (.cover false 4602)),
  ((0x0, 0x80481008820), .input (.cover false 5331)),
  ((0x0, 0x80480804840), .input (.cover false 4845)),
  ((0x0, 0x20182008038), .input (.cover false 5124)),
  ((0x0, 0x40282004058), .input (.cover false 4638)),
  ((0x0, 0x800008200c018), .input (.cover false 5367)),
  ((0x0, 0x2000000083004018), .input (.cover false 6096)),
  ((0x0, 0x10000082808018), .input (.cover false 5610)),
  ((0x0, 0x8000302002068), .input (.cover false 4476)),
  ((0x0, 0x4010200a028), .input (.cover false 5205)),
  ((0x0, 0x2000000103002028), .input (.cover false 5934)),
  ((0x0, 0x20202006048), .input (.cover false 4719)),
  ((0x0, 0x806000200e008), .input (.cover false 5448)),
  ((0x0, 0x2000020003006008), .input (.cover false 6177)),
  ((0x0, 0x10000202802048), .input (.cover false 4962)),
  ((0x0, 0x2018000003802008), .input (.cover false 6420)),
  ((0x0, 0x80102408028), .input (.cover false 5286)),
  ((0x0, 0x80202404048), .input (.cover false 4800)),
  ((0x0, 0x808000240c008), .input (.cover false 5529)),
  ((0x0, 0x8060002001070), .input (.cover false 4422)),
  ((0x0, 0x20202009030), .input (.cover false 5151))]

private def apexDisjointBlock5 : Array TraceRow := #[((0x0, 0x2000020003001030), .input (.cover false 5880)),
  ((0x0, 0x40102005050), .input (.cover false 4665)),
  ((0x0, 0x800030200d010), .input (.cover false 5394)),
  ((0x0, 0x2000000103005010), .input (.cover false 6123)),
  ((0x0, 0x10040002801050), .input (.cover false 4908)),
  ((0x0, 0x10000202809010), .input (.cover false 5637)),
  ((0x0, 0x8000082003060), .input (.cover false 4503)),
  ((0x0, 0x4028200b020), .input (.cover false 5232)),
  ((0x0, 0x2000000083003020), .input (.cover false 5961)),
  ((0x0, 0x20182007040), .input (.cover false 4746)),
  ((0x0, 0x10000082803040), .input (.cover false 4989)),
  ((0x0, 0x80202409020), .input (.cover false 5313)),
  ((0x0, 0x80102405040), .input (.cover false 4827)),
  ((0x0, 0x4000020000c01034), .input (.cover true 14610)),
  ((0x0, 0x4000000100405014), .input (.cover true 14853)),
  ((0x0, 0x20040001401054), .input (.cover true 13638)),
  ((0x0, 0x20000200409014), .input (.cover true 14367)),
  ((0x0, 0x4028000000401014), .input (.cover true 15096)),
  ((0x0, 0x4000000080803024), .input (.cover true 14691)),
  ((0x0, 0x4000020180007004), .input (.cover true 14934)),
  ((0x0, 0x20000081003044), .input (.cover true 13719)),
  ((0x0, 0x2004028000b004), .input (.cover true 14448)),
  ((0x0, 0x4028000080003004), .input (.cover true 15177)),
  ((0x0, 0x8100001801064), .input (.cover true 13314)),
  ((0x0, 0x100200809024), .input (.cover true 14043)),
  ((0x0, 0x100101005044), .input (.cover true 13557)),
  ((0x0, 0x810030000d004), .input (.cover true 14286)),
  ((0x0, 0x20200c20034), .input (.cover true 8076)),
  ((0x0, 0x20000200424014), .input (.cover true 8319)),
  ((0x0, 0x40101420054), .input (.cover true 7104)),
  ((0x0, 0x4000000100428014), .input (.cover true 7833)),
  ((0x0, 0x8000300420014), .input (.cover true 8562))]

private def apexDisjointBlock6 : Array TraceRow := #[((0x0, 0x100200822024), .input (.cover true 8157)),
  ((0x0, 0x20120200026004), .input (.cover true 8400)),
  ((0x0, 0x100101022044), .input (.cover true 7185)),
  ((0x0, 0x8100300022004), .input (.cover true 8643)),
  ((0x0, 0x8000081820064), .input (.cover true 6780)),
  ((0x0, 0x4000000080828024), .input (.cover true 7509)),
  ((0x0, 0x40280820024), .input (.cover true 8238)),
  ((0x0, 0x20000081024044), .input (.cover true 7023)),
  ((0x0, 0x20040280024004), .input (.cover true 8481)),
  ((0x0, 0x20181020044), .input (.cover true 7266)),
  ((0x0, 0x4000020180028004), .input (.cover true 7995)),
  ((0x0, 0x8060380020004), .input (.cover true 8724)),
  ((0x0, 0x4000020180000838), .input (.cover true 14592)),
  ((0x0, 0x4000000080804818), .input (.cover true 14835)),
  ((0x0, 0x20040280000858), .input (.cover true 13620)),
  ((0x0, 0x20000081008818), .input (.cover true 14349)),
  ((0x0, 0x4028000080000818), .input (.cover true 15078)),
  ((0x0, 0x4000000100402828), .input (.cover true 14673)),
  ((0x0, 0x4000020000c06808), .input (.cover true 14916)),
  ((0x0, 0x20000200402848), .input (.cover true 13701)),
  ((0x0, 0x2004000140a808), .input (.cover true 14430)),
  ((0x0, 0x4028000000402808), .input (.cover true 15159)),
  ((0x0, 0x8100300000868), .input (.cover true 13296)),
  ((0x0, 0x100101008828), .input (.cover true 14025)),
  ((0x0, 0x4000140100000828), .input (.cover true 14754)),
  ((0x0, 0x100200804848), .input (.cover true 13539)),
  ((0x0, 0x810000180c808), .input (.cover true 14268)),
  ((0x0, 0x100200804910), .input (.cover true 1767)),
  ((0x0, 0x100101008910), .input (.cover true 1281)),
  ((0x0, 0x8100300000910), .input (.cover true 2010)),
  ((0x0, 0x20000200402920), .input (.cover true 1605)),
  ((0x0, 0x8060001c0e900), .input (.cover true 1119))]

private def apexDisjointBlock7 : Array TraceRow := #[((0x0, 0x20200c06900), .input (.cover true 1848)),
  ((0x0, 0x4000000100402940), .input (.cover true 633)),
  ((0x0, 0x4010140a900), .input (.cover true 1362)),
  ((0x0, 0x8000300402900), .input (.cover true 2091)),
  ((0x0, 0x20000081008920), .input (.cover true 957)),
  ((0x0, 0x20040280000920), .input (.cover true 1686)),
  ((0x0, 0x4000000080804940), .input (.cover true 471)),
  ((0x0, 0x800008180c900), .input (.cover true 1200)),
  ((0x0, 0x40280804900), .input (.cover true 1929)),
  ((0x0, 0x4000020180000940), .input (.cover true 714)),
  ((0x0, 0x20181008900), .input (.cover true 1443)),
  ((0x0, 0x8060380000900), .input (.cover true 2172)),
  ((0x0, 0x20181020038), .input (.cover true 8040)),
  ((0x0, 0x20000081024018), .input (.cover true 8283)),
  ((0x0, 0x40280820058), .input (.cover true 7068)),
  ((0x0, 0x4000000080828018), .input (.cover true 7797)),
  ((0x0, 0x8000081820018), .input (.cover true 8526)),
  ((0x0, 0x100101022028), .input (.cover true 8121)),
  ((0x0, 0x100200822048), .input (.cover true 7149)),
  ((0x0, 0x8100001822008), .input (.cover true 8607)),
  ((0x0, 0x8000300420068), .input (.cover true 6744)),
  ((0x0, 0x4000000100428028), .input (.cover true 7473)),
  ((0x0, 0x40101420028), .input (.cover true 8202)),
  ((0x0, 0x20000200424048), .input (.cover true 6987)),
  ((0x0, 0x402800000042c008), .input (.cover true 7716)),
  ((0x0, 0x20040001424008), .input (.cover true 8445)),
  ((0x0, 0x20200c20048), .input (.cover true 7230)),
  ((0x0, 0x4000020000c28008), .input (.cover true 7959)),
  ((0x0, 0x8060001c20008), .input (.cover true 8688)),
  ((0x0, 0x100101005110), .input (.cover true 1749)),
  ((0x0, 0x100200809110), .input (.cover true 1263)),
  ((0x0, 0x8100001801110), .input (.cover true 1992))]

private def apexDisjointBlock8 : Array TraceRow := #[((0x0, 0x20000081003120), .input (.cover true 1587)),
  ((0x0, 0x806038000f100), .input (.cover true 1101)),
  ((0x0, 0x20181007100), .input (.cover true 1830)),
  ((0x0, 0x4000000080803140), .input (.cover true 615)),
  ((0x0, 0x4028080b100), .input (.cover true 1344)),
  ((0x0, 0x8000081803100), .input (.cover true 2073)),
  ((0x0, 0x20000200409120), .input (.cover true 939)),
  ((0x0, 0x20040001401120), .input (.cover true 1668)),
  ((0x0, 0x4000000100405140), .input (.cover true 453)),
  ((0x0, 0x800030040d100), .input (.cover true 1182)),
  ((0x0, 0x40101405100), .input (.cover true 1911)),
  ((0x0, 0x4000020000c01140), .input (.cover true 696)),
  ((0x0, 0x20200c09100), .input (.cover true 1425)),
  ((0x0, 0x8060001c01100), .input (.cover true 2154)),
  derived 0x8 0x4028000080002000 182 0x5050011903b2a03802,
  derived 0x8 0x20000c0000804000 10 0x524004f0a001190050503b2a03802,
  derived 0x4 0x20040000424000 247 0x80d01b430f9300050703b2a,
  derived 0x5000 0x4000000000402800 209 0x1441001070030b03802,
  derived 0x8000000000000 0x4020000000402868 33 0xd3420d140,
  derived 0x8 0x1004008000a000 75 0xb0d01b3104c42005050011903b2a03802,
  derived 0x8000000000000 0x4020040080008838 35 0xef220e51001e2f01b430cf30038020390e03a2003b2a,
  derived 0x0 0x4000000080006940 28 0xe12c0e95201a410e62e03b2a,
  derived 0x40001000000 0x20000000002848 211 0x1d2d01b4303b2a,
  derived 0x8000000000000 0x4020000080003124 30 0x100300b22e,
  derived 0x8000000000000 0x4020000080003104 30 0x1032e0b43000e0d1170a,
  derived 0x8000000000000 0x4020000080003104 280 0x0,
  derived 0x80000000 0x4000000100028024 9 0xf5060be080192d03b2a,
  derived 0x80000000 0x20000000009120 263 0x1b3102055106420192d03b2a,
  derived 0x180000000 0x4000000000001140 267 0x1a2f01f530192d03b2a,
  derived 0x180000000 0x2000000000006808 114 0x1a2f01f530192d03b2a,
  derived 0x180000008 0x200020000 187 0xa0b00909005050192d01f5301a2f03b2a,
  derived 0x0 0x4000020200c20008 4 0xfb1e0fa0c03802]

private def apexDisjointBlock9 : Array TraceRow := #[derived 0x100 0x2000000101405010 36 0xa332043040390e03c34,
  derived 0x8000000004000 0x4000000100420008 245 0x30b0181f03802,
  derived 0x8000000004000 0x4000000100420010 5 0xbe04121060181f03b2a,
  derived 0xa000 0x10000100005800 46 0x84440a1320040d017550020903b2a03c3403d4603802,
  derived 0x6000 0x2000000180000808 103 0x30b016530020903802,
  derived 0x100001000 0x4000000080000010 205 0x141d0010700f1701a2f0380203b2a,
  derived 0x0 0x2000020200009830 46 0x9f320804403b2a03c3403d46,
  derived 0xe000 0x1800 46 0x7e4409e320040d01867017550030b002090165303b2a03c3403d4603802,
  derived 0x100000000 0x4000000000003034 173 0x1f530192d0b23e01a2f03b2a,
  derived 0x8000100004000 0x2000020000001810 294 0x181f021430030b03802,
  derived 0x0 0x4028000000002818 25 0xd52c0d03e03b2a,
  derived 0x4 0x4028000000002010 298 0x5070001703b2a03802,
  derived 0x0 0x4028000000003010 25 0xb12c0b63e12b0503b2a,
  derived 0x4 0x2000000080804010 106 0x5070001703b2a03802,
  derived 0x8000100002000 0x2000000080005800 159 0x171f022530e8540251102e3300a0b0834406a0601a2f00209021430390e03d4603b2a03c3403802,
  derived 0x180001000 0x2000000000000000 285 0x131b00f17001070141d0380203b2a,
  derived 0x0 0x4020040181004818 264 0x151901c2d0ce420e9520040d023110cf1e0ed220cd2e038020390e03a20,
  derived 0x2800 0x2000000100004000 67 0x102d0020900f19000050380203b2a,
  derived 0x7000 0x2000000180000000 292 0x10700f170380203b2a,
  derived 0x6800 0x4000000000001000 173 0x102d0112f000050030b002090165303802,
  derived 0x0 0x2000020000009830 46 0x7f440a03201b311264203d4603c3403b2a,
  derived 0x6000 0x2000000000001820 308 0x1271f016530020903802,
  derived 0x80000024 0x4000000100009100 32 0x10a54109420083100e671080c0192d0031d0380203b2a,
  derived 0x80004000 0x4020000100003030 35 0x11b10122220181f12c660192d038020390e03a2003b2a,
  derived 0x8800 0x2000020000006008 46 0x5d44098320040d012310000503b2a03c3403d4603802,
  derived 0x80000020 0x4020000100002808 249 0x232301b31020550e1100d34200e0d0d5660192d0031d038020390e03a2003b2a,
  derived 0x4008 0x4000000000402870 134 0x1226702545023230e1101284100119005050390e03d460380203a2003b2a,
  derived 0xa004 0x4000000100405000 36 0x108100a1320040d01755002090390e03c3403802,
  derived 0x20000080000020 0x2008000100003808 266 0x1b31020550e34202711075680192d0031d03b2a0390e03802,
  derived 0x10 0x400800010040d100 266 0x1b3100d55109421080c03b2a,
  derived 0x0 0x806000000e00c 46 0x973205e4403b2a03c3403d46,
  derived 0x80000010 0x400802010000f004 38 0x51560ba580204313e5413d100192d009070390e03b2a]

private def apexDisjointBlock10 : Array TraceRow := #[derived 0x180000000 0x4000000200001008 4 0x10c1e11c0c0231111f220192d01a2f01f53038020390e03a2003b2a,
  derived 0x280000800 0x2000000100002028 41 0xf6220953201b31020550192d03a2003c3403b2a,
  derived 0x800 0x2000020600002020 17 0x5c2e05f1c0000503802,
  derived 0x810 0x2008000302000028 148 0xd550121f0930c095300021b03802,
  derived 0x20000000000810 0x2008000300000028 48 0x626805c2e02e4514332000050021b03c3403b2a03d4603802,
  derived 0x8000002000800 0x2000000300402028 246 0x225501e311425205c2e0292302e450000503a2003c3403b2a03d4603802,
  derived 0x20000080000810 0x2000000100000028 50 0xb85804e5605c440121f01e2f095301453314466141430021b0192d00f190000503d460380203b2a,
  derived 0x20000080004000 0x4000000300009034 44 0x456811a220192d03a2003b2a,
  derived 0x4800 0x4000000080000000 178 0x112f1331b0030b00f19000050380203b2a,
  derived 0x20 0x4000000081803100 14 0x105661030c,
  derived 0x2400000 0x101005044 47 0xb9580505603c34,
  derived 0x1802004 0x300400000 43 0xd6580f422076560080d01e6700017005070070b03a2003b2a03802,
  derived 0x0 0x4000000180028034 28 0xc52e0be2c0ca52,
  derived 0x10 0x201000010100002c 97 0xd550041f0600c02e45095320021b0380203b2a03c3403d46,
  derived 0x14 0x4000000100000820 209 0x62d005070021b03b2a03802,
  derived 0x30000000000010 0x2000000080001024 167 0xd550041f0a60c01e6701b430a830030330482e0021b0380203b2a03c34,
  derived 0x804 0x0 0 0x3802,
  derived 0x1008 0x0 1 0x3802,
  derived 0x2010 0x0 2 0x3802,
  derived 0x4020 0x0 3 0x3802,
  derived 0x8040 0x0 4 0x3802,
  derived 0xc 0x0 5 0x3b2a,
  derived 0x1800 0x0 15 0x3b2a,
  derived 0x80400000 0x0 25 0x3b2a,
  derived 0x100800000 0x0 26 0x3b2a,
  derived 0x201000000 0x0 27 0x3b2a,
  derived 0x20100 0x0 35 0x3a200390e03802,
  derived 0x2000104 0x0 36 0x3c340390e,
  derived 0x400000108 0x0 37 0x3d460390e,
  derived 0x180000000110 0x0 38 0x390e,
  derived 0x30000000000120 0x0 39 0x390e,
  derived 0x6000000000000140 0x0 40 0x390e]

private def apexDisjointBlock11 : Array TraceRow := #[derived 0x2020800 0x0 41 0x3c3403a20,
  derived 0x400021000 0x0 42 0x3d4603a20,
  derived 0x180000022000 0x0 43 0x3a20,
  derived 0x30000000024000 0x0 44 0x3a20,
  derived 0x6000000000028000 0x0 45 0x3a20,
  derived 0x402000000 0x0 46 0x3d4603c3403b2a,
  derived 0x180002400000 0x0 47 0x3c34,
  derived 0x30000002800000 0x0 48 0x3c34,
  derived 0x6000000003000000 0x0 49 0x3c34,
  derived 0x180480000000 0x0 50 0x3d46,
  derived 0x30000500000000 0x0 51 0x3d46,
  derived 0x6000000600000000 0x0 52 0x3d46,
  derived 0x110 0x200804848 349 0xd95807956,
  derived 0x100000014 0x2010000000000000 116 0x83100d551541f0730c02143075661521b15017155070062d,
  derived 0x20000100000010 0x2000000080001020 347 0x105100a83202167159310884216a4516d680062d15017048041582f1521b,
  derived 0x2000010000a000 0x1405014 362 0x446805644017551540d,
  derived 0x100000000 0x200000040040c014 33 0x576605842,
  derived 0x20000100000000 0x200000000040d014 33 0x45420466616a6917044,
  derived 0x20000100002800 0x2000000000005014 367 0x12311711e0102d,
  derived 0x1000020 0x4000000080803018 14 0x90661030c1603315a110ef220121f0cd161531d,
  derived 0x0 0x4000040280803100 340 0x1041e1030c,
  derived 0x20000001000020 0x4000000080803014 132 0x12171540d04c1e15c4515e691741001d550ae2c00a41173061531d15943,
  derived 0x800000 0x4000000080007014 28 0xb3520ae2c15841,
  derived 0x1000020 0x4000000080003014 200 0x15a2302255119100b35210e6600a411756b173061762f1531d15943,
  derived 0x1000020 0x4000000080003010 205 0x72f1550715017177041531d,
  derived 0x81000024 0x4000000000003000 350 0x73680e1100d36a140410080d1550715017159431572d,
  derived 0x1000020 0x4000000000003010 320 0xa070ae40179051572d1783e1531d15943,
  derived 0x180001000 0x4000000000006000 210 0x1f531582f15617151071572d,
  derived 0x81000120 0x4000000000002014 340 0x730c0be1e15e6915a23159431572d1396a151071561717b411531d17a18,
  derived 0x20 0x4000000300402900 14 0xe3660e10c,
  derived 0x81000020 0x4000000000002010 8 0x730c17c0415e6917d101396a17b411572d1531d15943156171510717a18,
  derived 0x1000020 0x4000000000402010 346 0xbf2217d1015943125410070501e670cd2e1531d156171510717a1817e3f]

private def apexDisjointBlock12 : Array TraceRow := #[derived 0x1000020 0x4000000000002010 346 0xeb100cb2201d5501c5317f2c01e67007050cd2e1254117e3f151071561717a18159431531d,
  derived 0x0 0x4000020181020004 340 0xca1e0c90c,
  derived 0x0 0x10000501002814 340 0x600c0851e,
  derived 0x400120 0x4000000100002814 14 0x12c660b40c15e6b1826815c45151190cd0601c2f1815215a231531d180311573f,
  derived 0x400020 0x4000000101002900 28 0xe72e0ea5200e671541f1150c1531d1573f,
  derived 0x400020 0x4000000100002810 205 0x72f1550718304184101531d180311573f,
  derived 0x20 0x400000008000301c 75 0x1540d15e690ef1e0ed6a15a2314910180311762f1531d,
  derived 0x120 0x81003044 350 0x4b680c76a1531d15a23,
  derived 0x400020 0x4000000100002010 358 0x51560a2320ba5800e6700b431541f1870c18606149101762f1500515619185161573f1531d18031,
  derived 0x120 0x4000000100002014 350 0x73680d36a015431540d0be1e15a2315617151070ae181531d1882d,
  derived 0x20 0x4000000100002014 353 0x57440be2200e671541f0e10c18911156170ae181531d1882d,
  derived 0x80000020 0x4000000101402900 226 0x20551541f17d420e10c,
  derived 0x80000060 0x10000101800818 361 0x854407a560da5800e671541f1531d,
  derived 0x20 0x4000000100002010 21 0x741e0a118020550734218c0d15e6915b3318b101396a0cd3e0072f155071501718a041882d1531d18031,
  derived 0x100000000 0x4000000000006818 210 0x1f531572d0cd3e1582f,
  derived 0x20 0x4000000000002010 346 0xfc2210d1002055021671404201f531572d1863e150051561918e1600a071582f18d40180311531d,
  derived 0x180000000 0x4000000000401008 346 0xfc2210d100205502167159311404201f531582f,
  derived 0x100000000 0x4000020080420018 240 0x21671593111f421582f,
  derived 0x100000820 0x4000020000000010 144 0xe671541f10b0c1603315a11191221531d1582f1903f156190102d18f1a00a07,
  derived 0x2000010000a800 0x4014 367 0x1231156190102d,
  derived 0x820 0x4008000000000014 352 0x90320ef221931f0b16a1582f1903f00a070ae401531d156190102d18f1a,
  derived 0x820 0x4000000000000014 352 0x8f320ee220225500e0d0214319466192521903f00a071582f0ae400102d156191531d18f1a,
  derived 0x100000020 0x4000000000000810 400 0x13191572d0cd3e00a071582f1531d18f1a,
  derived 0x80000020 0x4000000000000014 174 0x13191572d1531d18f1a1964119517,
  derived 0x8040000002000 0x4000000181400814 346 0xea100be22022530171f,
  derived 0x8000000800020 0x4000000000400014 353 0x56440bd221985501e3100e0d18f1a1973f0ae181531d1964119517,
  derived 0x20000000803000 0x800058040481c 359 0x8f320846801755015431540d0571e,
  derived 0x20000000803000 0x800018040481c 21 0xbf420901e161231653319a44,
  derived 0x20 0x400000000040001c 411 0xd06a199670ae1818f1a196410cd2e1531d195171973f,
  derived 0x2000 0x4008020180020004 203 0x1594301755181300ca1e,
  derived 0x402000 0x4008020180000804 235 0x1d55159430ea301541f0e90c15a1119d22,
  derived 0x20 0x400000000000001c 346 0x181220e91001e3100e0d19e6601c5319c2c0cd2e1531d18f1a19641195171973f]

private def apexDisjointBlock13 : Array TraceRow := #[derived 0xc02020 0x4000000180000804 346 0x181220e91001e3100e0d19e6601c53,
  derived 0x8000000000020 0x4000000000000014 202 0x22530171f0815415c4515a230e61000e0d1a02f18f1a1973f0ae2c1531d19641195171511919f06,
  derived 0x20 0x4000000000000054 130 0x1d310171f0815415c450e6101a02f18f1a1973f0ae2c1531d19641195171511919f061a167,
  derived 0x20 0x4000000000000014 358 0x51560ba580a23200b431541f1a20c1a1670ae2c1511919f0619641195171531d,
  derived 0x20 0x4008000000000010 164 0x18c0d020551593115e690a2420f86a15a2315b331361013b1f196410131918f1a1572d0cd3e1531d15017155070072f1a304,
  derived 0x20 0x4000000000000010 161 0x225500e0d1a4660fb5215b3315a231361013b1f013191572d0cd3e196410072f15507150171a30418f1a1531d,
  derived 0x8000000000000 0x400000010040c858 53 0xd758077560cf6a06c6801e310cc520cd2e0133f1081815a110f5220d11a1a50b,
  derived 0x8000100000000 0x4000000000004818 19 0x140180cd3e0214318e1a1582f,
  derived 0x400000 0x4000000100004818 28 0xcc520cd2e1573f1a50b,
  derived 0x8000000000000 0x4000000080004858 359 0x8f3206b68015431081815a111306a0f62201e310cd2e017550d11a1a50b1a61e1a82d1a741,
  derived 0x8000000000000 0x4000000000004858 315 0xae04013191a93e0d11a1a61e1a82d1a7411a50b,
  derived 0x8000000008000 0x4000000000404850 348 0xe8100814401f3f017550ad521281a021431582f0ae401a50b15119155051aa06,
  derived 0x100008008 0x4000000080004850 129 0x15c45017550e6101281a1582f1a50b1511915505,
  derived 0x8000000400000 0x40100005854 30 0x812e14a30165450a132,
  derived 0x8000000008000 0x4000000000004850 73 0x1d31022530171b1ad541ac411573f1ab2c15119155051aa06,
  derived 0x8000000400000 0x4000000100004850 233 0x15a110225314c221ad541a50b15119155051aa061ae1f1573f,
  derived 0x8000000400000 0x4000000000004850 346 0xc5220e6101582f1af401573f1a50b155051aa061ae1f,
  derived 0x0 0x200c09034 53 0x456804e560b8580b06a03f52,
  derived 0x8000000000000 0x4000000000004850 433 0x21431582f0ae401b02d1ae1f15505151191aa061a50b,
  derived 0x8000100004000 0x4000000000400050 22 0x10b521031a15a110ef221903f155071b10401419021431582f1a50b0181f,
  derived 0x8000000000000 0x4000000000400850 341 0x530407d06169570dc580854401e311636910b2e11b6a013190e93e016530e11a15a11122221b3411a50b0181f1b21c,
  derived 0x8000000000000 0x4000000100000858 132 0x16369165451146a094320ef220225501c2f0161b0cc521a50b0181f1b21c1573f1b42c,
  derived 0x8000000000000 0x4000000100000850 178 0x1c2f0161b0e95215a1114c2215505151191b5061a50b0181f1b21c1573f1b42c,
  derived 0x100000000 0x4000000280009014 354 0x4e560b8580c5221281a1a50b1582f,
  derived 0x8000000000000 0x4000000000000850 29 0xce5407f301636b1654507c6809f3216257016530fe581031a15a110ef22155071b70401419021431582f1b6401573f1b42c0181f1b21c1a50b,
  derived 0x8000100004000 0x4000000080000810 355 0xcf6a06c680ef2200831155071b70401419021431582f1541f1b80c,
  derived 0x44 0x4000000180000810 53 0xd758077560cf6a06c680cc5200831155071a50b1541f,
  derived 0x8020000424000 0x4000000000008024 353 0x5b440b2180225501c2f0161b1573f,
  derived 0x8000000404000 0x4000000000000810 354 0x471a04e560b8581511901d5501e2f159430cc060ea301bb5315a1114c221ba051b9411573f1a50b1541f1b80c,
  derived 0x24048 0x400034 355 0x45681066a00b43151191541f15a11,
  derived 0x8000000004000 0x4000000100000814 361 0xd758077560854401e31163690ad2e11b6a013190cc3e016530d11a1bd071a50b1541f1b80c15a11122221bc2d,
  derived 0x8000000004000 0x4000000100000810 354 0xd758077560d11a00831155071be04122221a50b1541f1b80c1bc2d]

private def apexDisjointBlock14 : Array TraceRow := #[derived 0x8000000004000 0x4000000000000810 341 0x190061b1041b93e01419021431582f1bf401bc2d1a50b1541f1b80c,
  derived 0x8000100000000 0x4000000000400810 433 0x15505151191a706021431582f1a50b1541f1b80c1c01d,
  derived 0x8000000000000 0x4000000000400814 53 0xd758077560cf6a01e310cc520cd2e0133f059680d11a16145151070be220ae181a50b1541f1b80c1c01d1c141,
  derived 0x8000000000000 0x4000000000400810 354 0xd758077560f5220d11a00831155071c2041c1411a50b1541f1b80c,
  derived 0x422000 0x301009834 78 0x1625701c2f0dc580ea521573f15a11,
  derived 0x8000001400000 0x200004900 232 0x1d5501e2f1573f,
  derived 0x8000000000000 0x4000000100000810 71 0x225501c2f1c41b0ea521c53115a1114c2200b43151191ba051a8061a50b1541f1b80c1c01d1573f1c32c,
  derived 0x8000000000000 0x4000000000000810 439 0x15505125191a706021431c6401573f1c32c1c01d1541f1b80c,
  derived 0x8000000000000 0x4000000000000810 455 0x0,
  derived 0x100000000 0x4000000080008814 11 0x6c0604d0c16369162570e46a0e71c0ff581593115a111b7420c5221281a1a50b1c8671582f12519,
  derived 0x100400000 0x4000000000008810 107 0x80d01d551594306c30163690ef220d06a0cd1c155071c9041582f1c8671573f,
  derived 0x400004 0x4000000000008810 132 0x1d551614506c30103181636915a110ef2201c2f0161b0d06a0cc521a81c1ba0d155071a50b1c8671573f1ca41,
  derived 0x400000 0x4000000000008818 97 0x1d551614506c300b2181636901c2f0161b0d06a0cc521a81c1c86714c221573f1ca411a50b1cb05,
  derived 0x1424008 0x8000100008820 275 0x163690161b0e56a0eb5201d55159431573f15a11,
  derived 0x424008 0x8000100008820 261 0x1c2f0161b0ea521cd311573f15a1115119,
  derived 0x400000 0x800010100c900 28 0xea520e72e1573f,
  derived 0x400000 0x4000000000008810 358 0x51560ba580a232159431cf301ce1d151191cc0615a1114c221cb051ca411573f1a50b1c867,
  derived 0x8 0x4000000100008810 32 0x9e540e93e165330165304542059440e11a163691bd0d15a110b16a0be220ae1c15505151191a50b1c8671d02d,
  derived 0x22000 0x101008828 354 0x77560d758,
  derived 0x81006000 0x4000000100408110 331 0x10c2e14704016531594311b6a1a50b01319,
  derived 0x81002000 0x4008000100408110 265 0x1d31d0131915943,
  derived 0x0 0x4000000100008810 87 0x16545008050161d09b320760c0cc52162571d43f0dd58159431d23015a110f5220d11a1d1071a50b1c8671d02d,
  derived 0x2000 0x4000000280008918 22 0x10c520cd1c125191d02d1582f1d540,
  derived 0x2000 0x4000000200008918 19 0x190181d63e1d02d1d540,
  derived 0x20000 0x4000000200008818 8 0x730c06c300b2041403f163690de6a1111918e1c1d71b1a50b1d02d1582f1d54015a11,
  derived 0x20000 0x400000000000a818 400 0x1053e1111918e1c1c8671d02d1582f1d54015a11159311d842,
  derived 0x180002000 0x4000000000400008 19 0x19018,
  derived 0x20000 0x4000000000008818 355 0x6c680cd1c0d06a1da3f1d91a159311d8421c8671d02d1582f1d540,
  derived 0x0 0x4000000000008818 31 0xfb520ef3e1db231d02d1582f1d540,
  derived 0x0 0x4000000000008810 31 0xad521c93e15505151191dc061582f1d5401d02d1a50b,
  derived 0x100000008 0x4000000000400810 428 0x1f3f1271d0ad521281a15505151191a50b1540d1dd1e1582f,
  derived 0x100000000 0x4000000080400810 357 0x86440a6321271b0cd1c125191a50b1c8671540d1dd1e1582f1de07]

private def apexDisjointBlock15 : Array TraceRow := #[derived 0x180000000 0x4000000000400008 379 0x141d1da1b19018,
  derived 0x100000000 0x4000000000400810 480 0x1df3e1de07,
  derived 0x100000000 0x4000000000400810 481 0x0,
  derived 0x2000 0x4000000000401810 315 0xae041271d1dd1e1e241,
  derived 0x0 0x4000000000400818 354 0x76560f422015431e3180d858017550d11a1a50b1c8671540d1dd1e1e241,
  derived 0x0 0x4000000000400810 314 0xae1c1e31b15505151191e4061e2411a50b1540d1dd1e,
  derived 0x8 0x4000000000002810 29 0x4b3007e541676901c53165450b22e0a63210e6a1a50b1c8671540d1dd1e1573f1e52c1511915505,
  derived 0x8 0x4000000100000810 129 0x1654501c2f0a13219e521271d017551e61a15505151191c8671540d1dd1e1573f1e52c,
  derived 0x0 0x4008000080803060 347 0x103100b2040a632,
  derived 0x0 0x4000000100000810 358 0x9332076560d658015431e81801c2f0161b0cc521a81c1e7071a50b1c8671540d1dd1e1573f1e52c,
  derived 0x0 0x4000000000000810 428 0xcd061271d1e81a125191582f1e9401573f1e52c1540d1dd1e1c8671a50b,
  derived 0x400000 0x4000000000000010 374 0xb22e1481d0101b1573f1a50b15619150051ea16,
  derived 0x80000000 0x8000001803064 361 0x5a4404d560b758,
  derived 0x1000800 0xc00030 433 0x121f159431561915005,
  derived 0x0 0x4000000000002050 68 0x1636902255122221ec661376a1483e0ad521ed310112f0ae1c1eb2d128411a50b15619150051ea16,
  derived 0x0 0x4000000000002010 148 0x20551bd07160331b1420be221541f1ee0c0112f1483e0ae1c128411a50b15619150051ea161eb2d,
  derived 0x40 0x4000000000000010 144 0x1603300b07021670c5221b1421541f01f3f0ad521a50b1582f0ae401eb2d150051331d156191ea161ef1a,
  derived 0x22000 0x8000001801064 354 0x4d560b758,
  derived 0x20100022000 0x1405074 362 0x1076a0564404468022551f16615a111582f,
  derived 0x0 0x4000000000000010 403 0xc76a0c51e1f2231f00d01f3f1ed310ad521582f0ae401331d1ef1a1eb2d15005156191ea161a50b,
  derived 0x0 0x4000000000000010 499 0x0,
  derived 0x0 0x4000000000821064 287 0x2253020430f6541ec66012310f51e0d1161e0411572d009070b23e1521b1f408,
  derived 0x8020000004000 0x102002028 148 0x22550181f,
  derived 0x0 0x4000000000801064 345 0x93421ec301f66710b521081c1603315a111f5220d1161e0411572d009070b23e1521b1f408,
  derived 0x0 0x4000000000801024 352 0x943211a2200d551541f1f70c0d1161e041009071572d0b23e1521b1f408,
  derived 0x100000054 0x20 362 0xd46a07468087440083100d551541f1521b15017155070062d,
  derived 0x0 0x4000000000801020 171 0x181f035570f25816c1c11f520736815b3315a23021431126a103101e8661f90d1e03f14e400062d15507150171f8041521b1f408,
  derived 0x4 0x4000020000804000 210 0x62d15507150171521b1f408,
  derived 0x8 0x4000000000801000 179 0xa410093f1521b1fb051531d00c531f4081fa0a,
  derived 0x0 0x4000000100c01040 349 0xb95805056012310fb1e15a2310b101fb050d2161531d1521b00c531f4081fa0a1fc07,
  derived 0x0 0x4000000100c01000 319 0xe671541f1fd0c0b33e1521b1fb051531d00c531f4081fa0a,
  derived 0x70 0xc 318 0xe6700d551541f1521b1531d00c53]

private def apexDisjointBlock16 : Array TraceRow := #[derived 0x0 0x4000000000c01000 345 0x11f421873015a23103101e03f1fe401521b1ff0d1fb051531d00c531f4081fa0a1fc07,
  derived 0x0 0x4000000000801000 76 0x15e690121f0c86a16c1601d55159431873015a23103101573f2002c1ff0d1fc071fb0500c531531d1fa0a1521b1f408,
  derived 0x1000020 0x4000020000001044 115 0x121715e6913f1e0f76a01e67159430090715a23108101572d0b33e158412012e1521b1f4081531d,
  derived 0x20 0x4000020000001044 349 0xb9580505620231108101572d0b33e1531d1521b1f408158412012e,
  derived 0x0 0x400000000040106c 349 0xb95805056012310f51e15a23108100111d0d1161521b1f408158412012e,
  derived 0x0 0x4000020000401044 24 0x86660ca1e15c4515a230e110148170b31c0093f204061521b1f408158412012e2030b,
  derived 0x0 0x4000020000001044 203 0x1d551594301867181300ca1e15a230e910148170b31c1573f2052c1521b1f408158412012e,
  derived 0x0 0x4000020080001004 235 0x1e67159430ea3015a11148170ca220b31c1521b158412012e1541f00d551f4082060c,
  derived 0x0 0x4000020000001004 352 0x94320f5220d1161ff0b009071572d2073e00d551541f2060c1521b1f408158412012e,
  derived 0x80000000 0x4000000000001004 352 0x943211a2200d551541f2040c0d116009071521b1584100c0b1f40801c2d2012e20852,
  derived 0x0 0x400000000040d100 266 0x1e3100d5513d661080c1f408158412012e,
  derived 0x0 0x4000000000009104 30 0xe2300e36600d5500b430e10c0d1061481720a1c1521b1584100c0b1f40801c2d2012e208522093f,
  derived 0x0 0x4000000000001104 328 0xe1161081c1540d20b1e1521b1f4081584101c2d2012e208522093f,
  derived 0x20000808800 0x80003004 53 0xb9580505604b680b46a012310111d158411540d,
  derived 0x8000 0x4000000000001004 53 0xb958050560b46a0181d01e310866608a6820d1715c45204061540d1521b1584100c0b1f40801c2d2012e208522093f20c10,
  derived 0x8020000800000 0x40000a820 135 0x225501e3101c2d,
  derived 0x0 0x4000000000001804 359 0xa7321136800b4300d550860c0b66a20f671521b2093f15c450f50601c2d15a2320c1000c0b1f40820852158412012e20e1f,
  derived 0x800058 0x8002d024 359 0xa7320c86a1136800b4300d551521b,
  derived 0x800000 0x8048000d044 30 0x65660503015841,
  derived 0x0 0x4000000000001004 195 0x1e67159430c23015d59212562110d0111d2101615c450f50620e1f15a2320c102093f01c2d00c0b208521521b1f408158412012e,
  derived 0x0 0x4000000000001000 334 0x70b1501721304158412012e1f408,
  derived 0x800004 0x4000000000000000 209 0x70b158411521b1561715107214180062d1f408,
  derived 0x4 0x4000000000000000 349 0xf35807a560151f021671593115a2316c42115101f90d1e03f14e4000c0b0d2522152f1111d0062d1521b1f408156171510721418,
  derived 0x100000000 0x4000000000808020 13 0x5b540e60c1614515a110c522156172160517b3f1521b1f4080141d21418,
  derived 0x100000000 0x4000000000800020 364 0x11510015431540d2171e17b3f0141d1521b1f408156171510721418,
  derived 0x8100 0x4000000000800020 196 0x1d31018670c65416c1c15a23216051573f0d12c156171521b1f40815107218411540d0154321418,
  derived 0x8000 0x4000000000800020 358 0x93320d65807656018670e61c21911015431540d1573f0d12c156171521b1f408151072141821841,
  derived 0x0 0x4000000000800020 443 0x5a660e9520e61c01d3100d0d05b541614515a110c52221a1f1573f0d12c218411521b1f40815617151072141821605,
  derived 0x0 0x4000000000800000 349 0x7a560da5802167181400151f1593116c4215a230e6101573f0d22c1ff0d00c531531d21b0a1521b1f40815617151072141821605,
  derived 0x20 0x4000000080008000 346 0xca22115101521b156171584121c2e1531d00c531ff0d1f408151072141821605,
  derived 0x20 0x4000000000008000 116 0x2055159310734215e690e1101396a1572d21d3e1521b156171584121c2e1ff0d1f408151072141821605,
  derived 0x80000020 0x4000000000000000 350 0x73680e1101396a1572d1521b156171584121c2e1ff0d1f4081510721605015432141821e1e]

private def apexDisjointBlock17 : Array TraceRow := #[derived 0x20 0x4000000000000000 350 0x7c681166a15d570cb540c35815a231151021f3f01e6705d3016545096320154321e1e1ff0d00c531531d1521b1f408156171510721418216051584121c2e,
  derived 0x0 0x4000000000020000 203 0x1d5501e6701543181300ca1e216051573f01c530d12c156171584121c2e1521b1f40815107214182200b,
  derived 0x0 0x4000000000000000 229 0x1676b1594306168094320ea3000d551541f0e90c1614515a112212201c531573f0d12c2200b1584121c2e216051510715617214181521b1f408,
  derived 0x1800000 0x60380008100 16 0x1011a1092c0111d156190eb1601e67,
  derived 0x800 0x60280808100 16 0x10c2c1041a15619,
  derived 0x20000 0x40280809124 354 0xb85804e561041a,
  derived 0x1020000 0x60380008104 360 0x8e321327a1520905b1a1614515107225181530b0e81c224172232f2227c,
  derived 0x20000021000 0x40280808104 91 0x161b1530b0e81c1614515617,
  derived 0x20000020000 0x40380808104 14 0x51660ac0c0102d16033162570e8160fe580161d152092250a1041a22719,
  derived 0x20000804000 0x8000300000100 227 0x161b0111701c2d,
  derived 0x1020000 0x40380008104 338 0x57080e31a1614515617109182291d01c2d01e672282e22652,
  derived 0x1020000 0x40380008104 554 0x0,
  derived 0x20001800000 0x300028104 227 0x156171521b109180bf082291d01c2d01e67,
  derived 0x20001000000 0x40380008104 55 0x45680bf661317a0102d1041a156190c86a0e81600c091531d0c60a22c2f22b232227c,
  derived 0x1000000 0x40380008104 232 0x1531d224170c60a2232f22d5322b23,
  derived 0x1000000 0x40380008104 558 0x0,
  derived 0x4 0x60280820040 6 0xee080fa2c15507,
  derived 0x4 0x10040280000040 115 0x62d1521b06b081501715507,
  derived 0x10000001020000 0x40380402948 232 0x1631d01e2f0d36a0e366,
  derived 0x1020004 0x40380400100 355 0xce6a0681c14b2f152092321a1501715507231680080d,
  derived 0x1020000 0x40380008100 28 0x223520e82e1631d0ce6a006092332c1501715507231680080d22f04,
  derived 0x1400000 0x40380008100 28 0x223520ee2e00609155070080d22f0423423,
  derived 0x1800004 0x300400000 110 0x14b1b01e670070b15017155070080d,
  derived 0x1000000 0x40380008100 55 0x707a0f4660e56a0161b1530b230520e81c2362f2352d23423231680080d155071501722f042227c,
  derived 0x1000000 0x40380008100 567 0x0,
  derived 0x60000000000 0x380c00948 54 0x795606a7a0dd580161d152090e31a022672227c,
  derived 0x1007000 0x20180008008 360 0x8e321327a1530b152092227c,
  derived 0x1023000 0x20380808848 354 0x79560d95823a1d,
  derived 0x1000004 0x380008100 355 0xe01c0d36a08a6823b1b161450fa2210c18239532362f0080d155071501701d2d23854,
  derived 0x1000000 0x380808948 355 0xe01c0d36a08a6823b1b161450fa2210c182395301d2d23854,
  derived 0x1000000 0x380808148 352 0x93320f4220161b1530b1091c0226710c521561923d1601d2d23854,
  derived 0x800800 0x8000300408100 265 0x111d15619]

private def apexDisjointBlock18 : Array TraceRow := #[derived 0x1000000 0x380008148 353 0x6544042181531d0760a162570dd580bf22152090e31a23f1701e6723e2e01d2d2385423c05,
  derived 0x1800000 0x300409104 355 0x45680bf221066a152091530b0e31a1091c23f1701e67,
  derived 0x1000000 0x380009100 54 0x487a0b85804e560161b1530b1091c0226710c522412f01d2d2385423c052227c,
  derived 0x1007000 0x180008000 570 0x165315107,
  derived 0x1004000 0x380008100 142 0x16833022530707a0e3662431b1530b01d2d1561700d09238542400c15107242182227c,
  derived 0x1000000 0x380808100 14 0x906609b0a168330365706a7a0db5801d2d1561700d09238542400c15107242182441d2227c,
  derived 0x1000000 0x380008100 353 0x57440bf2201e672452e2441d00d092400c151072421823c0501d2d23854,
  derived 0x1000000 0x380008100 582 0x0,
  derived 0x0 0x800038040c108 359 0x903206c680cf6a152090e31a0e72e156171091824731,
  derived 0x8000000800000 0x8100c818 145 0x377b1673306c680cf6a2227c,
  derived 0x8000000000800 0x30040c010 55 0x45680b06a0437a15005156192227c,
  derived 0x0 0x38040c118 232 0x22552492f0ea5224a172473124866,
  derived 0x8000000000000 0x18140a900 34 0xe2540ea52,
  derived 0x0 0x38140c108 34 0x1025210a541561924c161521b24b0824866,
  derived 0x8000000000000 0x181407100 34 0x1025210a54,
  derived 0x8000000000010 0x381404108 359 0x96320712e00c530700a0377b0d36a073681561724e181521b1540d24d1e2227c,
  derived 0x8000000000000 0x20181406900 359 0x96320712e0d36a07368015431510724e181540d0ea1e,
  derived 0x8000000000000 0x20181404910 359 0x8f320e82e0ce6a06b68015431510710a18017552501a1540d0ea1e,
  derived 0x0 0x40380404918 359 0xce6a06b6808f321540d0e82e24b1e,
  derived 0x8000000000000 0x181404910 106 0x377b2492f0cf6a06c680151f252421510710a1802255251522227c,
  derived 0x8000000000000 0x181404910 595 0x0,
  derived 0x8000000000000 0x181404110 352 0xec2209b3200b0700e0b24a420500c0171f036570225324e1a0fd580437a10a541500515619254162227c,
  derived 0x8000000000000 0x181404110 597 0x0,
  derived 0x8000000000000 0x181404100 21 0x24f4224c1e151071561724e181521b25608,
  derived 0x8000000000000 0x181404100 599 0x0,
  derived 0x20000000010 0x101408908 54 0x707a0d758077560e25400c0b1521b2227c,
  derived 0x200001000 0x8000180404900 359 0xcf6a06c6809032259090e72e0ea520151f1593115107,
  derived 0x1000 0x8000180404900 594 0x1755152090e31a2481e25a4315107,
  derived 0x8000 0x380404918 113 0x1e2f02253258300e3660171b252541540d,
  derived 0xc000 0x300401808 110 0x18671271b1530b1540d,
  derived 0x8000 0x380401908 12 0x71520700a01e2f0377b258300d36a073680e3661521b25c0825d1d1540d2227c,
  derived 0x0 0x380401908 588 0xe3660161b24d1c0ea522473125e1f]

private def apexDisjointBlock19 : Array TraceRow := #[derived 0x0 0x380401908 607 0x0,
  derived 0x0 0x38040a900 588 0xe36624731,
  derived 0x0 0x380409900 600 0x109660161d2611a0ea5224731,
  derived 0x8000000008000 0x380404900 224 0x22530171b0e85401e2f25830,
  derived 0x8 0x380404900 360 0xa13210a300437a01755152090e31a26367155051540d2621e151192227c,
  derived 0x8 0x380400900 227 0x18671271b2641c2621e15119,
  derived 0xc000 0x300400908 354 0xe31a0d6580f42207656018671530b1540d,
  derived 0x8000 0x380400900 603 0x263672661d2601826507,
  derived 0x0 0x380400900 22 0x24d1c2611a0ea52247312671f26507,
  derived 0x0 0x380400900 616 0x0,
  derived 0x0 0x180408928 53 0x6c680d75807756259090ea520e46a1593126942,
  derived 0x4000 0x180408900 357 0x86440a63200b0d1511926a0624c670161b1530b0ea521593126942,
  derived 0x60200000008 0x180405000 335 0x4b680b46a00c0b1521b043080367b0b9580505600b0d15505159312227c,
  derived 0x0 0x180408900 359 0x90320cf6a06c682590926c0710a540e72e25b192586726b1d0ea521593126942,
  derived 0x30120000800000 0x100405040 172 0x355716733,
  derived 0x200000000 0x18000100402848 363 0x8a440757a2227c,
  derived 0x800000 0x20000081003140 7 0x1000a0b404,
  derived 0x0 0x180404900 12 0xa60a0fd081673326e592706a26f6826c071052e102520171b10a5425867159311540d015192694226d1e,
  derived 0x0 0x180400900 357 0x86440a6321271b018671530b2711c015191540d26d1e26942,
  derived 0x0 0x180400900 626 0x0,
  derived 0xc800 0x80000100 196 0x1f1231051a018670112f1530b15619150051540d01231,
  derived 0x8000 0x180400100 525 0x1052e102520171b10a54258672741d01231156191500527316,
  derived 0x20000800000 0x181407044 622 0x4b680b46a0b958,
  derived 0x0 0x8000180406100 357 0x57440903200d092760c26c071052e102521500510a54159311094215619273162751f,
  derived 0x0 0x8000180404100 363 0x57441317a152092771a109421561915005273162751f2227c,
  derived 0x1000000 0x180008100 583 0x15943,
  derived 0x0 0x180404100 600 0x27866279312751f,
  derived 0x8000000000000 0x280c09124 76 0x22551521b035690b85804e5610c521b1081066a,
  derived 0x8000000000000 0x180402100 13 0x590804b0c05b540376916b450487a1006a2793127b4215619150052751f1530b0112f2731627a1c2227c,
  derived 0x8000000000000 0x180400100 363 0x55440407a016531520927c1a27b4215619150052751f1530b0112f2731627a1c2227c,
  derived 0x0 0x180400100 363 0x55440407a1b14201653152091051a27d670112f1530b27a1c279312751f1500515619273162227c,
  derived 0x0 0x180400100 638 0x0]

private def apexDisjointBlock20 : Array TraceRow := #[derived 0x2000 0x8000181008100 22 0xea521cf1c0101727f2c,
  derived 0x0 0x8000181009100 17 0x1021c0ea1601c531052e27f2c2801b,
  derived 0x0 0x8000181008100 54 0x9a7a094541663303569077560d7580e46a01c2f1530b0ea521cf1c1510715617281182801b27f2c2227c,
  derived 0x200000000 0x8000180002100 356 0x677a0f12200609155071665904b0408b5616769165450a632011171530b1021c2706a01c531052e27f2c1540d015192821e159312227c,
  derived 0x200000000 0x8000180000100 7 0x8b0a0812e14a0416545166570a1320fd581271d0175501017152092831a015191540d2821e1593127f2c,
  derived 0xa000 0x8000180000100 232 0x161d01c2f0eb52017550101727f2c28443,
  derived 0x8000 0x8000180804900 12 0x91080930a096520367b166330d95807956151071051801d310e85427f2c284431540d2851b2227c,
  derived 0x8000 0x8000180004900 358 0xd658076560070b05d041654509632151071021801d310eb5401c532862e27f2c284431540d2851b,
  derived 0x8000 0x8000180004100 53 0x4952050560b46a04b680b958012311500515619287161540d2851b,
  derived 0x400000 0x8000300002868 358 0xd6580933207656,
  derived 0x2000000 0x8000080803124 360 0x487a105302227c,
  derived 0x8000 0x8000180000100 335 0x4b681006a1647b01d310c3220dd080eb541665901c5308b5628a2e165450a632155051511928906274171530b2881c2851b1540d27f2c284432227c,
  derived 0x0 0x8000180000100 642 0x2793128b1f,
  derived 0x0 0x8000180000100 652 0x0,
  derived 0x28000002000000 0x81003064 72 0x1672f0377b04b682227c,
  derived 0x2000000 0x18000b160 53 0x6c680d75808c560ea5200609155071501728e041654527f2c28d661006a27931,
  derived 0x0 0x18000b160 234 0x1c53150170aa2e04b04037690a87a28f3327f2c28d661006a279312227c,
  derived 0x8020000004000 0x1000018200a000 275 0x1f606022551530b,
  derived 0x48 0x1000008280b000 13 0xa5081135400b43,
  derived 0x4000 0x18200b100 13 0x945408e08292070112f0ea1629153037690a87a28d661006a279312900c1530b2227c,
  derived 0x40002000000 0x18000a128 13 0xec082900c16023156190ea160225328d6627931,
  derived 0x400000 0x1004050100a000 133 0x6091501706104,
  derived 0x20000002404000 0x4010100a008 119 0x150171665705b040f1581672f163231530b2956816545,
  derived 0x0 0x2000008100a120 342 0xe41610018,
  derived 0x2000000 0x18000a128 301 0x60905b041672f0377b2961d295682945527f2c28d662976a27931165452227c,
  derived 0x20000002000008 0x4028000a100 359 0x1042e1136815119,
  derived 0x2000000 0x18000a120 358 0xb858063560112f1021c0ea16022532995400b432900c1550515119298061654527f2c28d662976a27931,
  derived 0x8 0x18000a120 34 0xa7541025200b432931d2900c1511928d662793129a33,
  derived 0x0 0x18000a120 656 0xd0d1561908e080ea16022530945429b0729a3328d6627931,
  derived 0x0 0x2018000a100 342 0x102180ea16279311531d29c0a,
  derived 0x1000 0x40080804150 363 0x6a7a0e8421510708144156172227c,
  derived 0x0 0x18000a100 336 0x811614a04165450a13229e1900c090225501c2f29d5200e0d1531d29c0a27f2c28d6627931]

private def apexDisjointBlock21 : Array TraceRow := #[derived 0x8020000000020 0x40100805800 357 0xa1320814400c0900e0d,
  derived 0x2400000 0x40101805840 6 0x14a040810816545,
  derived 0x202400000 0x40100805820 358 0x77560d75800b071541f2a10c15931,
  derived 0x20200000040 0x182000920 146 0x356915209077560d7580e46a29f1a00b071541f01c2f27f2c15931,
  derived 0x20000000000 0x40180005900 55 0xaa680a87a1006a1521b0a1082a30d2a2332a00b159310e84228d6601c2f27f2c2227c,
  derived 0x20000004000 0x180000100 671 0x161b0181f28d66,
  derived 0x20000000000 0x40180001100 53 0xb958050560b46a04b68012311540d29f1e0101b150052a4162a51d27f2c,
  derived 0x800 0x20180001100 73 0x12310181d1540d29f1e0101b1500527f2c28d66,
  derived 0x8000001400000 0x4900 453 0x15943,
  derived 0x0 0x40180005100 356 0x677a0ec220070b155072a12e1ad040a1321540d152090ea1e1021a2a83127f2c28d662a7172a6532227c,
  derived 0x0 0x40180001100 234 0x279310181f2a91c2a7172a65328d66,
  derived 0x0 0x20180008900 234 0x27931,
  derived 0x800000 0x40280004858 359 0x6b6808f320ce6a,
  derived 0x0 0x60180000100 357 0x5d4409632006051521b2ac080e82e1c5310181d015431540d2ab1e27f2c28d6615617151072aa18,
  derived 0x0 0x40180000100 55 0xcf6a06a7a06c681520929f1a0151f2a8310e8422a51d01c2f2ad5215107156172aa1827f2c28d662227c,
  derived 0x2400000 0x200804848 358 0xd95807956,
  derived 0x1000 0x180000100 356 0xec220807a0070b2af2e0060905d0416545096320171b0181d015431540d0ea1e151071561701d3127f2c0225328d662ae542227c,
  derived 0x0 0x180000100 258 0x171b0181d0ea1e2a7172b0190225301d312ae5428d6627f2c,
  derived 0x0 0x180000100 689 0x0,
  derived 0x400000 0x20200806848 150 0x2af33,
  derived 0x8000000008000 0x80005900 55 0x487a04b680b46a00a0b155052b3062a8310e02c0171b1540d022530e8541582f021432b2402227c,
  derived 0x40100000008 0x28000b000 54 0x487a0b85804e5600a0b155051582f2227c,
  derived 0x8000000000000 0x80007900 55 0x6c681347a1006a00d0900e0b2b30c2b5072a83110c2c022530e8541582f021432b2402b41f2227c,
  derived 0x2008000000000000 0x81008818 55 0xcf6a06c682227c,
  derived 0x8000000000000 0x80005900 78 0xa0b155052b706036570db5812e7a152092b61a2a83110c2c2b41f022530e854021431582f2b2402227c,
  derived 0x100000008 0x200409010 433 0xa0b155051582f,
  derived 0x101000000 0x800008040d810 360 0x6a7a090322b9071582f159432227c,
  derived 0x0 0x8000d900 357 0xa6320864400d0d00c0b1521b2ba0810c5201d2d0e854159430e7301582f2b2402b867,
  derived 0x0 0x8000080403860 357 0x86440a632,
  derived 0x0 0x80007900 53 0xd36a07368079560db5800a0700c092bc0a0e05201d2d0e85415943105301582f2b2402b8671540d2bb1e,
  derived 0x0 0x80005900 196 0x1622300a0b12d0510f56091060ff5816b7b1653315931081440e84201755152092bd1a1540d2bb1e2b8671582f2b2402227c,
  derived 0x2000 0x81001900 165 0x16a6916b43165330e46a07f441582f2b240152091271f016531357a1530b2be1c2227c]

private def apexDisjointBlock22 : Array TraceRow := #[derived 0x2000 0x80001900 159 0x16833159432bf301357a016531271f152091530b2be1c2227c,
  derived 0x1000000 0x80009910 700 0x80d022671b10410c5201d2d104541582f2b2401530b2be1c2c01b15943,
  derived 0x1000000 0x80001910 355 0xe56a0ee22231681550701d5528a042bc2c0a632018671540d2c11e1582f2b2401530b2be1c2c01b15943,
  derived 0x8010 0x80001900 6 0x28a042bc2c0a632018671540d1582f2b2401530b2be1c2c01b,
  derived 0x1000000 0x80001900 366 0x377b2bc660d36a0736800d0d01d2d2b507104542c31f2c208159431582f2b2401530b2be1c2c01b2227c,
  derived 0x28040100400010 0x81003020 75 0x37690060500d0d16e7a2227c,
  derived 0x0 0x80001900 297 0x2b77b2c50910c2c022532b507104540181f021431006a105662c4312c01b1530b2be1c1582f2b240,
  derived 0x0 0x81003130 358 0xa53227b2c04e560b8581541f04b0c037691006a0487a150052c61602143105661582f2b2402227c,
  derived 0x0 0x81003110 238 0x16023022550913205d520377b16a450b46a04b6800a0700e0d1531d2c70a150052c61602143105661582f2b2402227c,
  derived 0x8000100000030 0x81003004 362 0x5d440b46a04b6800c5300e0d1531d,
  derived 0x0 0x81003100 260 0xd551541f04b0c037691006a0487a2c90b2c80802143105661582f2b240150052c6162227c,
  derived 0x10 0x80003100 650 0xa63200c0b00d0d150050226710c5201d2d10454159431582f2b2400121f2c6162ca30,
  derived 0x0 0x80003100 87 0x16a451531d0b06a045681ed0a2cb090226710c5201d2d104540121f159432ca301582f2b240150052c616,
  derived 0x0 0x800008040c01c 357 0x903205744,
  derived 0x10000a800 0x5000 175 0x1936b01755012311540d15005152090102d,
  derived 0x100002820 0x80001000 55 0x1727a045680b06a021432cd662ce1f00a071531d15005152090102d2227c,
  derived 0x8000000000000 0x80001100 718 0x181d27b1e021431582f150050102d2cf0b2b2402c6162cc1a,
  derived 0x8000 0x80001100 718 0x2741d2b2402c6162cc1a,
  derived 0x2000 0x8000081801064 196 0x1f123,
  derived 0x0 0x80001100 363 0xa07a063440165316257160332cd1c0f02200b072d20c1b1422d11f0ff582d0671ed312cf0b0102d152092cc1a150052c6161582f2b2402227c,
  derived 0xa000 0x80000100 104 0x1755015431540d1582f15617151070141d2b2402d31815209,
  derived 0x2000 0x8000080000100 360 0x90320693006a7a151071582f0141d2b240156172d318152092d41f2227c,
  derived 0x2000 0x80000100 85 0xe0b161450bc22008050376b09c0c0926803657022531c52d168330db580e8542b730021432d5662d41f06a7a152091582f15617151070141d2b2402d3182227c,
  derived 0x8000000000000 0x80000100 695 0x6a7a00d091541f2b30c2a8310e02c022530e854021431582f15617151070141d2b2402d3182d61b,
  derived 0x0 0x80008110 360 0x9032069302d76706a7a151071582f0141d2b240156172d3182227c,
  derived 0x0 0x80000110 54 0x7956068540d958015431540d2d81e06a7a1582f15617151070141d2b2402d3182227c,
  derived 0x40001000000 0x200806948 53 0x73680e0521166a01d2d0d95807956,
  derived 0x0 0x200c06948 53 0x73680d36a0e0520d95807956,
  derived 0x8000 0x80000100 353 0x5a440c42200c0b006052b3522db2c2da310e854015431540d1582f15617151070141d2b2402d3182d61b2d7672d908,
  derived 0x0 0x80000100 730 0xd0d0e854159430e7302dc1f2d9082d7672d61b0141d15107156172d3181582f2b240,
  derived 0x0 0x80000100 733 0x0,
  derived 0x0 0x280804848 54 0xee5406a7a16c09079560d95815a232de102227c]

private def apexDisjointBlock23 : Array TraceRow := #[derived 0x50 0x28080000c 511 0xc60a15a232de1000d55,
  derived 0x0 0x28080c808 505 0x704000e0b0da660062d008312e00415d5907b5600d551521b06a0815f7b2df0c2de102227c,
  derived 0x40 0x8080c808 215 0xe0b021410da6615d5907b5600d5506a0815f7b2de10159312e1422227c,
  derived 0x200000110 0x200004000080c848 114 0x62d00c530c2040d70a021410da6615d5907b5615a23159311521b,
  derived 0x10 0x4008080c808 137 0x62d00c530c2040d70a021410da6615d5908d5616b452e37a1521b15a232de10159312e1422e20d2227c,
  derived 0x0 0x4008080c808 363 0x814406a7a2e4092e1422e20d2227c,
  derived 0x0 0x8080c818 695 0xf06606a7a15a232de10159312e142,
  derived 0x0 0x48080c808 6 0x892c0c20402253021410da6615d5908d5615a232de10159312e1422e20d2e5541521b2e608,
  derived 0x0 0x8080c808 349 0x7a560da58022670985216b7b165332e7441521b2e6082e554159312e1422de102227c,
  derived 0x4000 0x200008008100a808 168 0x165330141908c44077401530b,
  derived 0x10 0x2000000081808808 505 0xc0040f20c021430d7400f36615d592e95615a232de101530b2e81c1521b,
  derived 0x1000000 0x100000822028 8 0xc0040f20c15943,
  derived 0x1000050 0x80800008 8 0x2e00415943,
  derived 0x0 0x2000000200402868 362 0x884407040073680d36a,
  derived 0x10 0x2000000080808808 198 0x60501d552ed2c2ec0d159432ea3015a232de101530b2e81c1521b,
  derived 0x1004000 0x8008280800c 155 0x1d2d014410c65404e1815a232de101530b15943,
  derived 0x2000000001004010 0x80808008 20 0xab1809b400062d2ef0415d57168332eb581594315a232de101530b1521b2227c,
  derived 0x10 0x280808808 6 0x4e040ab2c165330141908c440774015d570f25815a231530b1521b15f0d2de102f0312e81c2ee7a2227c,
  derived 0x10 0x80808808 33 0xd7400f36615d5908c5616b452f1422f0312ee7a1521b15a232de101530b2e81c2227c,
  derived 0x0 0x181008838 53 0x77560d7580ec5215a232de1006c680cf6a,
  derived 0x0 0x81808808 347 0xa83205c041351b16a4501419021432f3402b77b0cf6a06c680f06615a232de101530b2e81c2f209,
  derived 0x3004000 0x80801800 309 0x481a1687b15b052de101530b2227c,
  derived 0x1004000 0x80809810 8 0x2bc0c1b1040226701d2d0a7540161b09f522f5331530b15943,
  derived 0x1004004 0x18000a018 502 0x936608e5215b330080d2de101530b15943,
  derived 0x0 0x80808808 34 0xbb520bf6601d2d0c6542f7052431b014412f618159432f4302f2091530b2e81c15a232de10,
  derived 0x1000000 0x80800818 362 0x73680f440086441166a01d2d0171b018671530b0ee542df1c1594315a232de101540d2f81e,
  derived 0x0 0x80800818 347 0xaa3204b041231b0376902141015190ed6a06a7a2df420181d0f0662f93115a232de101540d2f81e2227c,
  derived 0x0 0x10000081803040 347 0xaa3204b042de10,
  derived 0x14 0x181005048 241 0x15d5900c0b0ac560a95215b330062d15a232de101521b,
  derived 0x10 0x181005048 349 0x50560c2582fc0515a232de101521b,
  derived 0x200000000 0x81804808 12 0x98520a60a16b7b1653308d4415d570f358021672fd4015a232de101540d1521b2fa08015192f81e2227c,
  derived 0x200000000 0x81800808 6 0x2bc2c0c404018671530b2fe1c0151915a232de101540d2f81e1521b2fa08]

private def apexDisjointBlock24 : Array TraceRow := #[derived 0x0 0x81800808 700 0x14190062d076400c40415d57018671530b0f2582df1c2ff4315a232de101540d2f81e1521b2fa08,
  derived 0x0 0x80800808 166 0x165330141908b440764015d57018671530b0f2582df1c15943300301521b2fa081540d2f81e15a232de10,
  derived 0x1004010 0x80800840 171 0x181f15d5701d2d0a6660c0580c6542f5331530b15a232de101511915505301061521b15943,
  derived 0x1000010 0x80800840 360 0xa93205f7a00a4100c530c00a15d5908d563021d15a23151191550515c452de10301061521b159432227c,
  derived 0x1000010 0x80800800 350 0xb56a113680480a00d5515f7b1541f3030c159432de101511915505301061521b2227c,
  derived 0x58 0x280800000 350 0xb56a113680480a00d5515f7b1541f2de1015119155051521b2227c,
  derived 0x0 0x81803044 55 0x487a0c4661870b2fb680b46a15a232de102227c,
  derived 0x10 0x80800800 773 0xb433060c304311521b151191550530106,
  derived 0x0 0x2000000280802800 339 0x831c0480a151191550515c452de103010630709,
  derived 0x10000001000120 0x600800854 29 0xbc2c0815415e6b1531d15a23,
  derived 0x0 0x280802800 187 0x225301d2d0a6660c6543090b0aa68168333063015f0d3087a15a23151191550515c452de1030106307092227c,
  derived 0x0 0x280800820 131 0x1351d0367b0b85804e560171f0c65415a23151191550515c452de10301063070930a1a2227c,
  derived 0x0 0x280800840 165 0x30969168330b9300171f036590815408d56151191550530a1a00a410837a3070915c452de10301061531d30b0a2227c,
  derived 0x0 0x280800800 351 0x30c0c0837a1531d30b0a15c452de1030106307092227c,
  derived 0x20 0x80800800 130 0x22670171f0c9520815400a411531d15a2315c452de10307093061a15119155051593100b0d3010630d42,
  derived 0x0 0x80800800 129 0x22550161d0c952021410c46630e0b3061a00b0d1593130d423070915c4515505151193010615a232de10,
  derived 0x800000 0x40081000054 28 0xbd2c0c95215a232de1015841,
  derived 0x800000 0x40080000054 28 0xbf2c0cb5201e67159433103015a232de1015841,
  derived 0x40001800000 0x20014 191 0x1d2d01e671594315841,
  derived 0x802000 0x480004054 87 0x226701c2d0c952312310171f3115415a232de1015841,
  derived 0x4 0x8000c830 30 0x90662f3301584130f2e1550715b332de10,
  derived 0x2000 0x480004870 21 0xa11808f42017553141e15b3315507313042de101584130f2e,
  derived 0x8000 0x40182004058 21 0xa11808f42,
  derived 0x40200008000 0x182002078 34 0xa6660ec52015191593115a232de10,
  derived 0x4 0x80006870 34 0x96520936631743316543141e15b33155072de101584130f2e,
  derived 0x0 0x480004870 53 0x182680c258064560c76a0c9523123131154318053151b15a232de101584130f2e,
  derived 0x40000800000 0x40002c834 87 0x226701c2d07f5231231,
  derived 0x800000 0x200004040042c034 246 0x1510701e31043180576615841,
  derived 0x0 0x480004830 345 0x7f300804201c5331b2c31a553140515f7b1541f3190c15a232de1030f2e2227c,
  derived 0x0 0x2000020400008830 345 0x7f3008042,
  derived 0x804140 0x400000830 11 0x7006088420161b01c2d31d5215f7b1541f158412227c,
  derived 0x20000804000 0x400000860 24 0x20f1e086660161b01c2d]

private def apexDisjointBlock25 : Array TraceRow := #[derived 0x0 0x20181000070 341 0xec060c90415a232de10,
  derived 0x0 0x480000830 566 0x3120401d2d07e5401e67159433203031f5331e0d31c1c15a232de101584130f2e,
  derived 0x0 0x20080000870 29 0xf42c0665401e67159433203015a231584130f2e15c072de1032144,
  derived 0x1800000 0x420068 244 0x1e671594315841,
  derived 0x0 0x80000870 791 0xf4420171b022672f31e0f6543233101c2d3225215a231584130f2e1653315c072de1032144,
  derived 0x0 0x80000830 191 0x1c2d0080501e671594308e522f3301541f3240c15c07165333214415a232de101584130f2e,
  derived 0x0 0x200800018040c014 337 0x2cd0604318,
  derived 0x400048 0x8000100004014 358 0xa232051560ba5800b43151191541f,
  derived 0x40 0x80000810 203 0x31255159430cf301676b06d68090323270701c533262c00e6715f7b1541f15a232de10158411531d0070530f2e3250a2227c,
  derived 0x0 0x80000818 23 0x26f1a2cd1e15e690c76a1531d0bf420226701c2d0c952158413123115a232de10311540070530f2e3250a3280d,
  derived 0x0 0x80000810 620 0x15119329060bf420226701c2d0c95231231311543280d007051531d3250a15a232de101584130f2e,
  derived 0x8 0x8000080400840 360 0xa93204a7a00c531531d187302bc0a15505151192de101584130f2e1521b32a082227c,
  derived 0x20 0x8040484c 350 0xf76a07368159430c93000c5315a232de101584130f2e1521b32a08,
  derived 0x0 0x8000100402868 363 0x6e42086440707a2227c,
  derived 0x0 0x8000080400840 7 0x32c041531d32d0a32b071584130f2e1521b32a08,
  derived 0x4 0x80400848 21 0x96422fd180181d0771e15d57022530f1580f6540070b15b3315a232de10158411521b32a0801e3130f2e32e66,
  derived 0x0 0x80400848 246 0x225500c0b0c95232f0515a232de101584132a0801e3130f2e32e66,
  derived 0x0 0x80400840 622 0x31f1d0c2580c9520b46a04b681870b15c4515505151193300601e3132e6615a232de101584130f2e1521b32a08,
  derived 0x0 0x80000840 203 0x1d5501e67159430c93001c53006053312c15a232de101584130f2e32a08,
  derived 0x200000150 0x100000804 349 0xf158078561ff0b00b071593115a231521b15f7b00d552227c,
  derived 0x110 0x2000040101000828 349 0xf1580785615a231521b,
  derived 0x400000 0x80000800 181 0x14f6b11368151193340601e3100e0b0cb663334301c530060515a231584130f2e1521b1541f15f7b2de1000d5532a083320c2227c,
  derived 0x8000000800140 0x40000402800 348 0x87440700601e3100e0b158411541f15f7b2227c,
  derived 0x8 0x81000800 350 0x870a0b56a1136800b4315c4515505151192de101521b1541f00d5532a083320c3352d,
  derived 0x0 0x81000800 350 0xd46a0700a0756833707158411541f15f7b336672de1030f2e1521b00d5532a083320c3352d2227c,
  derived 0x0 0x80000800 348 0x88440700600c0b0cb52008051594333830336673352d00d5515f7b3320c1521b32a081584130f2e15a232de102227c,
  derived 0x1800000 0x40080000000 69 0x1c2d15d09035690cb520ba580c86a0515601e670111d1584115a232de101561915005159430121f33916,
  derived 0x1002800 0x10000000000000 69 0x102d152091561915005159430121f,
  derived 0x1000000 0x40080000000 76 0x33b1b15e690c86a1531d0c60a33a2f15a232de101561915005159430121f33916,
  derived 0x1000000 0x10020080804000 95 0x1687b15c450aa320fa0615a232de1033b1b00d0d04508159431561901d2d33c54150050121f339162227c,
  derived 0x1000020 0x10000080000000 195 0x1e671584133d2e15d590545600c530450833b1b15a232de101561915005159430121f3391601d2d33c541531d,
  derived 0x1000020 0x80000000 360 0x5f7a0ac3200a4115c4515d570f7060c15800d0d00c531521b0bc0815e6b33e681531d15a232de101561915005339161594301d2d33c542227c]

private def apexDisjointBlock26 : Array TraceRow := #[derived 0x1000000 0x20180006040 360 0xa93204a7a1561915005339162227c,
  derived 0x1000000 0x20080006040 250 0x2b5071582f3404015a232de1015619159430121f3391601d2d33c54,
  derived 0x1000010 0x80006000 195 0x1584115d590482e065561687b165450a632022673415200d0d15a232de101561915005159430121f3391633c5433f0b2227c,
  derived 0x1000000 0x80000010 493 0x3122f15a232de10150053391601d2d33c5433f0b,
  derived 0x1000000 0x80800000 349 0x4e560b8582de101561915005159430121f3391633f0b34308,
  derived 0x1000000 0x80000000 17 0x3421c1521b3442e3430833916,
  derived 0x4000 0x80002000 351 0x487a3060c2de101561915005345311530b0112f339162227c,
  derived 0x4000 0x80000000 33 0xc9402d26615f0d0bb420407a016530102d152093461a0112f1530b15a232de10156191500533916345312227c,
  derived 0x2000000000002000 0x80800070 363 0x1b14205544022530171f04454037690102d0c76a3471d15a232de102d266156191500533916345312227c,
  derived 0x2000 0x80800070 370 0x43403487b0c76a15a232de101561915005345313471d0102d33916,
  derived 0x2000 0x80800030 240 0x216700b07043401b14215f7b1541f3490c15a232de101561915005345313471d0102d339162227c,
  derived 0x2000 0x80800010 54 0xb958050560bd5415f0d0437a2cf4134a0a0102d15a232de10156191500533916345313471d2227c,
  derived 0x0 0x80800010 807 0x572c00a4115c450f00600e670480a15f7b1541f3060c34b1b15a232de10156191500533916345313471d2227c,
  derived 0x0 0x2000000080002010 28 0x4a520432c1561915005339163471d1584134c2e,
  derived 0x0 0x80002010 53 0xc258050560495204b680b46a15f0d34d7a15a232de10156191500533916345313471d1584134c2e2227c,
  derived 0x0 0x80000010 54 0xb958050563115415f0d1317a34e1a1584134c2e2de10156191500533916345313471d2227c,
  derived 0x0 0x80000040 166 0x37671673314f7a3062e04b680b46a1870b2de10156191500533916345311521b34f082227c,
  derived 0x800000 0x80000000 246 0x2110700c0b01c2d04a521584115a23156191500533916345313471d1521b1541f15f7b2de1000d5534f083500c2227c,
  derived 0x0 0x80000000 348 0x5e441ff0600c5300e670480a3512f00d5515f7b1541f3500c1521b34f083471d1500515619339162de102227c,
  derived 0x400000 0x0 343 0x3523e,
  derived 0x50 0x2000000001801004 346 0xfc2210d100216701f53095400b842165331695905b4404f561521b1541f00d551ff0b009073532d3523e,
  derived 0x0 0x4010100a028 352 0xf6220943206f163532d,
  derived 0x50 0x2000000001001004 853 0x158413542e1521b1541f00d551ff0b009073523e,
  derived 0x800050 0x2000000000001004 349 0x52560c3580111d15a23070162411001e67158411521b1541f00d551ff0b0090715943356303532d3523e,
  derived 0x50 0x2000000000001004 361 0xb85805b4404f563572f15943356301521b1541f00d551ff0b009073523e,
  derived 0x2000000001000010 0x40000009120 268 0x1f531582f0944016833159431521b009073532d3523e2227c,
  derived 0x50 0x1004 363 0x10c4205b4401f531582f355403593115f113587a1ff0b00d551541f1521b009072227c3532d3523e,
  derived 0x8000000000010 0x40001809060 346 0x10c100fa220214301f53355401521b009073532d3523e,
  derived 0x2008000000000010 0x40001801060 250 0x214301f530f6401642335b1e009073532d3523e2227c,
  derived 0x2000000000000010 0x1801024 268 0x1641f15a110fa22022530204335c541ec661521b0090735a0d3532d2227c3523e,
  derived 0x2000000000000030 0x1000044 150 0x16b431653305d4400c531531d1521b009072227c3523e,
  derived 0x2000000000800010 0x20202000060 55 0x73680d36a011170961c093661521b00907158412227c3532d3523e]

private def apexDisjointBlock27 : Array TraceRow := #[derived 0x2000000000800010 0x20201000044 211 0x11171676b05d1c060681654535f321521b0090735e0b158413532d3523e,
  derived 0x10000002800010 0x200000040 247 0x160230111d0d3161676b1521b009073532d3523e,
  derived 0x2010000000000010 0x201001004 349 0x107100b958050560376b022551f61d09366361331521b00907158413605235d2e35e0b35a0d3532d2227c3523e,
  derived 0x2000000000000010 0x201001004 361 0xb958050560111d0604407316362691521b009071584135d2e35e0b35a0d3523e3532d,
  derived 0x2000000000000010 0x1001004 356 0xf6223551e02055363421584135d2e35e0b1521b0090735a0d2227c3532d3523e,
  derived 0x30 0x202000040 150 0xc531531d1521b009073523e,
  derived 0x2008000000000010 0x1004 349 0x11b1004e560b8580121f0d3160376b0996801e2f1521b009073650b35a0d1594316833364303523e3532d2227c,
  derived 0x2000000000000010 0x1004 283 0x1636b1641f15a110961c0fa220996801f531582f09340366673650b1683315943364301521b0090735a0d3523e2227c3532d,
  derived 0x101000010 0x2000000000001040 355 0x736811d1c0d36a0121710c1e15a110fa2201f531582f1521b00907159433532d3523e,
  derived 0x1008010 0x100801040 731 0x16c1125d1d012171521b00907159433532d3523e,
  derived 0x1000010 0x2000000000801140 283 0x1466b2ed1600c0b10c521521b00907159433691f368413523e3532d,
  derived 0x1000010 0x801004 78 0xc0b15d570fa520f25815a2336a103691f1521b00907159433684135a0d3677b3532d3523e,
  derived 0x1000010 0x9004 81 0x15d571531d0c3583230a15a23241101521b00907159433684135a0d3677b01e6736b2e3532d3523e,
  derived 0x1000010 0x1004 316 0xd36a0700a0121736c1e01e6736b2e36841159431521b0090735a0d3677b3523e3532d,
  derived 0x30 0x200001004 357 0x5d443653200c531531d1521b35a0d36d31,
  derived 0x10 0x300001004 357 0x5c443612f0953214d681521b0090735a0d3677b36d3136e0b3523e,
  derived 0x10 0x200001004 24 0x10c1e0981c15a11165330fa2205c441ec6601f531582f36f4036e0b1521b0090735a0d3677b36d313532d3523e,
  derived 0x300000000 0x1003064 492 0x21671582f3523e,
  derived 0x200000000 0x2000000100002028 112 0x141173523e3532d,
  derived 0x10 0x1024 882 0x371411521b0090735a0d3677b36d31370423523e,
  derived 0x10 0x1004 357 0x983205d4400c531531d3730a36d313677b35a0d1521b009073523e,
  derived 0x30 0x1000044 357 0x983205d4435e7b00c531531d1521b009073523e,
  derived 0x1010 0x2000000000000020 112 0x12f411521b00907156173532d3523e,
  derived 0x1010 0x20000001000040 212 0x151f020550d3421521b00907156173532d3523e,
  derived 0x10 0x101000044 363 0x6044073420376932d661521b00907156173767a3750b3776a374182227c3532d3523e,
  derived 0x10 0x1000044 363 0x8944071420141d01f531582f378403767a3750b1521b0090715617374182227c3532d3523e,
  derived 0x2000000001000010 0x840 362 0x8644093403650b03767168330d36a073681521b00907159433532d2227c3523e,
  derived 0x10 0x44 357 0x5f443653200c531531d2ed0a37a7b15943379301521b0090715617374183532d3523e,
  derived 0x1000010 0x4 224 0x141d01f531582f0944016833159431521b156171541f00d5515f113767a374181ff0b0090737b0c3532d3523e2227c,
  derived 0x10 0x4 362 0x87440e240074680d46a37c3115f113767a1ff0b00d551541f37b0c15617374181521b009073532d2227c3523e,
  derived 0x2000000000000010 0x20000804040 363 0x8944071421521b009071501737d042227c3532d3523e,
  derived 0x2000000500000010 0x40 362 0xd36a0996816b43165331521b009071501737d041582f3532d2227c3523e]

private def apexDisjointBlock28 : Array TraceRow := #[derived 0x2000000100000010 0x20 355 0xfa22073680d36a021430866637f4537e1c1f90d01f531582f1521b009071501737d043532d3523e,
  derived 0x2000000000000010 0x20000001000060 356 0xf6220d41e020550d3421521b009071501737d04380412227c3532d3523e,
  derived 0x2000000000000010 0x1000060 363 0x8a4407342037693816a32d661521b009071501737d04380412227c3532d3523e,
  derived 0x2000000000000010 0x1000020 853 0xd551541f3820c380411521b009073523e,
  derived 0x2000000000000010 0x1000000 223 0xe6715f1100d551541f37e0c00c530072f1531d3830a1521b1501737d043532d2227c,
  derived 0x30 0x2000000000000000 114 0xc530072f1531d1521b009071501737d043532d3523e,
  derived 0x10 0x1000000 346 0xfc2210d1002167020552ed421f90d01f531582f07040376193850b3847b1521b009071501737d043532d3523e,
  derived 0x10 0x0 901 0x2ed0a37a7b0080d15943386301501737d04009071521b3532d3523e,
  derived 0x1000024 0x2000000000002800 53 0xd958073680d36a07956072520080d0072f155071531d159433532d,
  derived 0x20 0x2000000300802804 350 0x2db100736800e0d0bf660bc6a161231510704318058441531d3532d38709,
  derived 0x100000020 0x2000000000002800 285 0xa071531d3523e,
  derived 0x1000020 0x2000000000002800 191 0x1e67161233892e0431838a4105844388051531d15943387093532d,
  derived 0x1000020 0x2000000000002000 369 0xb06a043400121f150051561938b16159431531d387093532d,
  derived 0x820 0x2000000000002000 357 0x17044098321381f00a0701f530434015005156191531d38c31387093532d3523e,
  derived 0x8020000000020 0x101020004 189 0x225500e0d387093532d,
  derived 0x400000020 0x200000000000a004 350 0xe2100d46a02055075680bf4238e6709852161231653338c3115107043181531d38a4138d173532d3523e38709,
  derived 0x20 0x200000000000a004 86 0x205500e0d058420576638f451531d38c31387093532d3523e,
  derived 0x20 0x2000000000002004 910 0x98520e366161231653315e1105844073680d36a015431540d3901e15107043181531d38c3138a4138d173532d38709,
  derived 0x20 0x200802848 350 0x2db10073680d36a1531d3532d,
  derived 0x400000060 0x1800808 361 0xda5809d5600e671541f1531d165333523e3532d,
  derived 0x400000020 0x2000000000002000 350 0xe2101106a074680151f02055392423930d161230a318165331531d38c3138a4138d17155070072f391043532d3523e38709,
  derived 0x20 0x2000000000002000 130 0xe671541f0810c0205508342394450072f3910438d1738c311531d387093523e,
  derived 0x0 0x2000000000002828 160 0x15931165332ed42086441540d129671341e11d1c01f5312f19070403523e3532d38709,
  derived 0x4 0x2000000000002000 918 0x15507150173950b,
  derived 0x200004000 0x2000000000003040 355 0xbd22044680af6a371413950b397051593102055387093532d3523e,
  derived 0x1000 0x2000000000002000 918 0x15107156173950b,
  derived 0x200004000 0x2000000000002000 64 0x1f530112f372403961600b073980c3950b3970539919387093532d3523e,
  derived 0x4000 0x200000000000a000 226 0x15c110225501e310884413452396060bf66163230111715841045680b06a1b12e3950b397053991939a433532d38709,
  derived 0x4008 0x2000000000002800 362 0xde6a0e34015c11088443950b39a430466839919397050186739b1e3532d38709,
  derived 0x4800 0x2000000000002000 492 0x112f012313950b39705399191540d0186739b1e3523e,
  derived 0x4000 0x2000000000002000 924 0x3960639d173950b,
  derived 0x0 0x2000000000002000 64 0x1f531582f0434039e1d39919397053950b3523e3532d38709]

private def apexDisjointBlock29 : Array TraceRow := #[derived 0x0 0x2000000000002000 927 0x0,
  derived 0x400000008 0x20000806800 224 0x15c1116b433a07a3532d2227c,
  derived 0x8 0x20000806824 137 0x1540d0551e3a1453532d38709,
  derived 0x2000000000000000 0x20200801024 356 0xbb221b11e2227c387093532d,
  derived 0x100000008 0x807024 11 0x3710c1ed313a2163a3423a07a01f533532d387093523e,
  derived 0x100000000 0x807024 340 0x13e1e3710c159313a40702167020553a34201f533a07a3523e,
  derived 0x2000000000000000 0x20100805024 340 0x551e0410c16b4502055159313a342387093532d2227c3523e,
  derived 0x2000000000000040 0x100805024 266 0x2055159311b14215f111541f3532d3523e387092227c,
  derived 0x200000000 0x100005044 65 0x205515931387093532d3523e,
  derived 0x2000000000000000 0x100805024 360 0x41300a132022550bf66164231b11e3a8433a70d3a6523532d387092227c,
  derived 0x0 0x807024 937 0x3a5413a07a,
  derived 0x2000000001800000 0x200005004 356 0xbf220a21e01e6716833158412227c387093532d,
  derived 0x2000000000800000 0x5044 54 0xb95805056041543ab313a843158412227c387093532d,
  derived 0x2020000000000000 0x30000d004 55 0x4568042662227c3532d38709,
  derived 0x0 0x7024 266 0x2055159313ad4211b6a15f111541f3ac0c158413aa2e3a07a3532d3523e2227c,
  derived 0x40 0x100007020 54 0x77560fd583555415f11008311541f3a07a15017155073ae042227c38709,
  derived 0x4 0x10100a020 54 0xd75807756355543a07a15017155072227c,
  derived 0x800000 0x7020 55 0x73680d36a020430f654164233b01e01e3132d663af0d158413a07a15017155073ae042227c3532d3523e,
  derived 0x8040000000000 0x806848 113 0x2253020433532d3523e,
  derived 0x0 0x100007020 357 0x81440a1323b25532d663af0d15017155073ae043b12f387093532d,
  derived 0x0 0x20200806808 351 0xe0100710c3a07a2227c3532d,
  derived 0x0 0x7020 340 0x890c07f1e16b45159313b44201f533b3403b12f15507150173ae043a07a3532d387092227c3523e,
  derived 0x0 0x20000806020 127 0x151f16b45159313b4423a07a15617151073b518387092227c,
  derived 0x200001000 0x100002020 853 0x151f0205515931151073523e,
  derived 0x1000 0x10100a020 54 0xd75807756355543a07a15617151072227c,
  derived 0x0 0x1806020 946 0xf65432d66164231540d3b81e3a07a15617151073b51801f413b6523532d2227c3523e,
  derived 0x1000 0x100002060 55 0x73680d36a32d663a07a15617151073b7432227c3532d,
  derived 0x0 0x806020 54 0xdb5809b560945415f111541f3ba0c168333b9303b74301f413b6523a07a15617151073b5182227c387093532d3523e,
  derived 0x0 0x6020 30 0xe3663b83015f111541f3ba0c3b743158413bb2e156173b5183a07a3532d2227c,
  derived 0x1000 0x100002020 353 0xbb22055441f65301e2f00805168330e3663b83015f111541f3ba0c3b74315107156173a07a3bc1c387093532d2227c,
  derived 0x3000 0x0 19 0x3523e,
  derived 0x20100000000 0x0 31 0x3523e]

private def apexDisjointBlock30 : Array TraceRow := #[derived 0x40200000000 0x0 32 0x3523e,
  derived 0x2000000000000140 0x0 351 0x2227c,
  derived 0x2000000000028000 0x0 356 0x2227c,
  derived 0x2000000003000000 0x0 360 0x2227c,
  derived 0x180400000000 0x0 361 0x3523e,
  derived 0x2000000600000000 0x0 363 0x2227c,
  derived 0x20001c0000000000 0x0 54 0x2227c,
  derived 0x2038000000000000 0x0 55 0x2227c,
  derived 0x0 0x8060001801064 62 0x387093532d,
  derived 0x0 0x200809024 433 0x387093532d,
  derived 0x0 0x2000020000801024 64 0x3532d38709,
  derived 0x0 0x40101005044 65 0x3532d38709,
  derived 0x0 0x2000000100005004 67 0x387093532d,
  derived 0x0 0x10040001001044 68 0x387093532d,
  derived 0x0 0x10000200009004 69 0x387093532d,
  derived 0x0 0x20400808024 85 0x3532d38709,
  derived 0x0 0x40401004044 86 0x3532d38709,
  derived 0x0 0x800040000c004 87 0x387093532d,
  derived 0x0 0x10000200002848 115 0x3532d,
  derived 0x0 0x20401008820 127 0x38709,
  derived 0x0 0x40400804840 129 0x38709,
  derived 0x0 0x800040180c800 130 0x38709,
  derived 0x0 0x2000000600804800 131 0x38709,
  derived 0x0 0x4040100a820 135 0x3532d,
  derived 0x0 0x10000500002840 138 0x3532d,
  derived 0x0 0x20202009020 159 0x38709,
  derived 0x0 0x40102005040 161 0x38709,
  derived 0x0 0x20040001001044 175 0x387093532d,
  derived 0x0 0x20000200009004 176 0x3532d38709,
  derived 0x0 0x20000200024004 188 0x387093532d,
  derived 0x0 0x40101020044 189 0x3532d38709,
  derived 0x0 0x8000300020004 191 0x3532d38709]

private def apexDisjointBlock31 : Array TraceRow := #[derived 0x0 0x20000200002848 211 0x3532d,
  derived 0x0 0x20200806900 224 0x3532d,
  derived 0x0 0x4010100a900 226 0x3532d,
  derived 0x0 0x8000300002900 227 0x3532d,
  derived 0x0 0x8000300020068 244 0x3532d,
  derived 0x0 0x40101020028 246 0x3532d,
  derived 0x0 0x20200820048 250 0x3532d,
  derived 0x0 0x8060001820008 252 0x3532d,
  derived 0x0 0x800030000d100 265 0x3532d,
  derived 0x0 0x40101005100 266 0x3532d,
  derived 0x0 0x20200809100 268 0x3532d,
  derived 0x0 0x8060001801100 269 0x3532d,
  derived 0x0 0x20000000009120 283 0x3523e,
  derived 0x100000008 0x200020000 286 0x3523e,
  derived 0x100 0x2000000101005000 288 0x387093532d,
  derived 0x0 0x2000020000009820 308 0x38709,
  derived 0x1802004 0x300000000 331 0x3532d,
  derived 0x2000010000a000 0x1005004 367 0x387093532d,
  derived 0x20000100000000 0x200000000000d004 369 0x3532d38709,
  derived 0x800800 0x8000300008100 575 0x3532d,
  derived 0x8000000000800 0x30000c000 586 0x387093532d,
  derived 0xc000 0x300001808 605 0x3532d,
  derived 0x100000008 0x200009000 697 0x3532d38709,
  derived 0x0 0x8000100002868 813 0x3532d,
  derived 0x44 0x10000a020 8 0x3b030,
  derived 0x20000000000000 0x30000b904 967 0x3ce683e3663a07a,
  derived 0x40 0x10000a820 853 0xb073c055159313f9423f8053ec6a3c1113a07a3bd19,
  derived 0x200000000 0xa820 983 0x3c5453c055159313a07a,
  derived 0x2000000000004000 0x300009004 991 0x163233c7673ce683dc6a,
  derived 0x0 0x10000a820 967 0x3d2683e06a3f766155073fc043fb433fa0d3a07a3bc1c3bd19,
  derived 0x0 0x10000a020 91 0x3c5453c0553fc420112f150053fd163a07a3bc1c3bd19,
  derived 0x200000000 0x100020060 341 0x3de043e5063c05515931]

private def apexDisjointBlock32 : Array TraceRow := #[derived 0x0 0x8000300020060 341 0x3df043e406,
  derived 0x0 0x100002020 1024 0x3ff43018673c2231540d3fe1e3a07a3bc1c,
  derived 0x100000000 0x200020040 1005 0x3e6061582f3bf53,
  derived 0x8000 0x2020 341 0x3e706371043c0551593140242018673c2231540d3a07a1582f3bf53014193bc1c40140,
  derived 0x200000000 0x2020 336 0x5b043fb163c5453c0553a07a1582f401404031f,
  derived 0x0 0x2020 347 0x3d9323ea103c904404434031f014193bf531582f401403bc1c,
  derived 0x0 0x2020 1029 0x0,
  derived 0x4 0x200802000 995 0x3bf4100e673c1113b4523920c15507150173a07a1531d4060a,
  derived 0x20000000000 0x300802900 337 0x2a018392060225500e0d3e3661531d4060a,
  derived 0x20000000000 0x30080a100 1000 0x3f46715619408161531d4060a,
  derived 0x100 0x30080a000 337 0x392063ad183f4173dd6a3df663c10d15a233a07a1531d4060a40705,
  derived 0x0 0x30080a000 342 0x3ea183e1164095340a111531d4060a,
  derived 0x0 0x20080a000 350 0x3ce683dc6a3ea10156193b41600a073bf5340b40407051531d4060a,
  derived 0x100 0x20000a000 978 0x1510715e693f4173ac183dd6a3df663c10d15a233a07a1531d15841007054060a40c2e,
  derived 0x8000000800000 0x20200002000 150 0x165331510705d443ac1801e3100e0d3a07a1531d007054060a,
  derived 0x0 0x800020000a000 1011 0x3e3161584140c2e40d11,
  derived 0x0 0x20000a000 34 0x3e25440e5201e313f41740f6640d111584140c2e1531d4060a,
  derived 0x20 0x40401008004 14 0x3d00c3d1661531d,
  derived 0x0 0xa000 14 0x3d5663d40c0072f15017411043c5453c05515931410423a07a1531d4060a,
  derived 0x200000000 0x2000 980 0x72f150173d0043c5453c055159313a07a1531d4060a1540d4121e,
  derived 0x0 0x1802000 83 0x151193c6573e6060c25838e533de543c7693df66402411540d3dd6a1531d4060a3c2233a07a4121e4070541343,
  derived 0x0 0x802000 1032 0x15c113a1523d84409906012173c333414303c7693df663dd6a407051531d4060a402411540d3c2233a07a4121e41343,
  derived 0x0 0x2000 978 0x3c76915107156173df663dd6a3ac18007054152e40241413433c2231540d4121e1531d4060a3a07a,
  derived 0x1000 0x0 958 0x4161a,
  derived 0x2000000000800000 0x200000044 295 0x3fc1e011173ac1c158414161a41719,
  derived 0x800000 0x2000000000000004 17 0x135161530b3cc1c158414161a41719,
  derived 0x800000 0x200000004 967 0x3e8663fc1d3dc6a3ce683c1111541f4180c4197a1584141719,
  derived 0x800000 0x201008000 1000 0x3ee11022671351d3ef523c67b3e554077560d7581d2231584115017155070070b41a04417194161a,
  derived 0x800000 0x201000000 347 0x3e9103da321271d017551540d41b1e158411501741a04417194161a,
  derived 0x800000 0x200000000 1008 0x41c3041a04158414161a,
  derived 0x0 0x200804848 966 0x3d4543d67a3c445079560d958,
  derived 0x0 0x200004848 1054 0x41d2f]

private def apexDisjointBlock33 : Array TraceRow := #[derived 0x1000004 0x300000000 985 0x3c3333f51f016531357a1530b41f1c0080d1550715017417194161a,
  derived 0x4000 0x200000004 931 0x3ca7a016531530b41d2f417194161a,
  derived 0x0 0x300008004 941 0x3dc6a3cc7a4211d41719,
  derived 0x1000000 0x300000000 986 0x17551540d4221e3c3333cc7a4211d420054161a41719,
  derived 0x1000000 0x300000000 1059 0x0,
  derived 0x0 0x300000004 971 0x17551540d4221e4211d42431417194161a,
  derived 0x140 0x101004000 1006 0x3c17b41719,
  derived 0x0 0x300004000 34 0x3e8663e9543ea52426111541f41e0c41d2f4243115017155074250441719,
  derived 0x0 0x300000000 966 0x3e5540d7581d223077561271f1357a1530b4271c15507150174250442431417194161a,
  derived 0x0 0x300000000 1064 0x0,
  derived 0x4000 0x200000000 347 0x3d9323ea101271f15017421041530b41d2f3bf5342940417194161a,
  derived 0x0 0x201008800 915 0x3d6443ef0a3c17b41e0c3ea103f60741d2f3bf534294042a1d41719,
  derived 0x0 0x201000800 987 0x3f16b1550541f06017551540d42b1e4294042a1d417194161a,
  derived 0x800 0x200000000 350 0x3ea103c90a3dc6a3ce682ce1f1500541d2f3bf534294042a1d417194161a,
  derived 0x0 0x200008000 1010 0x3dc6a3c17b0080541e0c3ea103f60741d2f3bf534294042a1d42c3042d1741719,
  derived 0x0 0x200000000 970 0x3c27b00a0b155054022241f061540d42e1e42d1742a1d3bf534294041d2f41719,
  derived 0x1000000 0x0 345 0x42f42,
  derived 0x40000000000 0x0 960 0x42f42,
  derived 0x100000000 0x4840 999 0x15c0715a233eb103d444021673bf531582f43155430314171942f42,
  derived 0x0 0x100004040 347 0x3e9103da323a80442f42431554303141719,
  derived 0x0 0x4840 1075 0x43241,
  derived 0x0 0x4840 1076 0x0,
  derived 0x40 0x100004000 1062 0x3e910430314171943155,
  derived 0x40 0x4000 346 0x3e7223eb10021673bf531582f4364000b0743155430314171942f42,
  derived 0x0 0x4040 350 0x3c80a3db6a3cd683eb1015005021673bf531582f435164334042f42417194315543031,
  derived 0x0 0x4000 1080 0x4370d,
  derived 0x20 0x0 339 0x4391c,
  derived 0x20000000000 0x0 22 0x4161a4391c,
  derived 0x0 0x400800004 968 0x18671540d3cf1e4391c417194315543b5343a0b43031,
  derived 0x0 0x800004 1084 0x3c5453ca7a4171943a0b43b5342f42,
  derived 0x800 0x0 1085 0x112f150054391c,
  derived 0x0 0x2000000000000000 309 0x43a0b417194391c4161a43e17]

private def apexDisjointBlock34 : Array TraceRow := #[derived 0x8000 0x0 295 0x417194161a4391c43e17,
  derived 0x400000000 0x0 965 0x42f4243f7a,
  derived 0x0 0x0 979 0x43e174303143b5343a0b4401f44145]

private def apexDisjointBlocks : Array (Array TraceRow) := #[apexDisjointBlock0, apexDisjointBlock1, apexDisjointBlock2, apexDisjointBlock3, apexDisjointBlock4, apexDisjointBlock5, apexDisjointBlock6, apexDisjointBlock7, apexDisjointBlock8, apexDisjointBlock9, apexDisjointBlock10, apexDisjointBlock11, apexDisjointBlock12, apexDisjointBlock13, apexDisjointBlock14, apexDisjointBlock15, apexDisjointBlock16, apexDisjointBlock17, apexDisjointBlock18, apexDisjointBlock19, apexDisjointBlock20, apexDisjointBlock21, apexDisjointBlock22, apexDisjointBlock23, apexDisjointBlock24, apexDisjointBlock25, apexDisjointBlock26, apexDisjointBlock27, apexDisjointBlock28, apexDisjointBlock29, apexDisjointBlock30, apexDisjointBlock31, apexDisjointBlock32, apexDisjointBlock33, apexDisjointBlock34]

private def apexDisjointRow (i : Nat) : TraceRow := (apexDisjointBlocks[i / 32]!)[i % 32]!

set_option maxHeartbeats 0 in
private theorem apexDisjointChecked0 :
  ∀ j : Fin 32, rowOk false apexDisjointRow (0 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexDisjointChecked1 :
  ∀ j : Fin 32, rowOk false apexDisjointRow (32 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexDisjointChecked2 :
  ∀ j : Fin 32, rowOk false apexDisjointRow (64 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexDisjointChecked3 :
  ∀ j : Fin 32, rowOk false apexDisjointRow (96 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexDisjointChecked4 :
  ∀ j : Fin 32, rowOk false apexDisjointRow (128 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexDisjointChecked5 :
  ∀ j : Fin 32, rowOk false apexDisjointRow (160 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexDisjointChecked6 :
  ∀ j : Fin 32, rowOk false apexDisjointRow (192 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexDisjointChecked7 :
  ∀ j : Fin 32, rowOk false apexDisjointRow (224 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexDisjointChecked8 :
  ∀ j : Fin 32, rowOk false apexDisjointRow (256 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexDisjointChecked9 :
  ∀ j : Fin 32, rowOk false apexDisjointRow (288 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexDisjointChecked10 :
  ∀ j : Fin 32, rowOk false apexDisjointRow (320 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexDisjointChecked11 :
  ∀ j : Fin 32, rowOk false apexDisjointRow (352 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexDisjointChecked12 :
  ∀ j : Fin 32, rowOk false apexDisjointRow (384 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexDisjointChecked13 :
  ∀ j : Fin 32, rowOk false apexDisjointRow (416 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexDisjointChecked14 :
  ∀ j : Fin 32, rowOk false apexDisjointRow (448 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexDisjointChecked15 :
  ∀ j : Fin 32, rowOk false apexDisjointRow (480 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexDisjointChecked16 :
  ∀ j : Fin 32, rowOk false apexDisjointRow (512 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexDisjointChecked17 :
  ∀ j : Fin 32, rowOk false apexDisjointRow (544 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexDisjointChecked18 :
  ∀ j : Fin 32, rowOk false apexDisjointRow (576 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexDisjointChecked19 :
  ∀ j : Fin 32, rowOk false apexDisjointRow (608 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexDisjointChecked20 :
  ∀ j : Fin 32, rowOk false apexDisjointRow (640 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexDisjointChecked21 :
  ∀ j : Fin 32, rowOk false apexDisjointRow (672 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexDisjointChecked22 :
  ∀ j : Fin 32, rowOk false apexDisjointRow (704 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexDisjointChecked23 :
  ∀ j : Fin 32, rowOk false apexDisjointRow (736 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexDisjointChecked24 :
  ∀ j : Fin 32, rowOk false apexDisjointRow (768 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexDisjointChecked25 :
  ∀ j : Fin 32, rowOk false apexDisjointRow (800 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexDisjointChecked26 :
  ∀ j : Fin 32, rowOk false apexDisjointRow (832 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexDisjointChecked27 :
  ∀ j : Fin 32, rowOk false apexDisjointRow (864 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexDisjointChecked28 :
  ∀ j : Fin 32, rowOk false apexDisjointRow (896 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexDisjointChecked29 :
  ∀ j : Fin 32, rowOk false apexDisjointRow (928 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexDisjointChecked30 :
  ∀ j : Fin 32, rowOk false apexDisjointRow (960 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexDisjointChecked31 :
  ∀ j : Fin 32, rowOk false apexDisjointRow (992 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexDisjointChecked32 :
  ∀ j : Fin 32, rowOk false apexDisjointRow (1024 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexDisjointChecked33 :
  ∀ j : Fin 32, rowOk false apexDisjointRow (1056 + j.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem apexDisjointChecked34 :
  ∀ j : Fin 3, rowOk false apexDisjointRow (1088 + j.val) = true := by decide +kernel

private theorem apexDisjointChecked (i : Nat) (hi : i ≤ 1090) :
    rowOk false apexDisjointRow i = true := by
  have aux (k j : Nat) (hk : k < 35) (hj : j < 32) (hi : 32*k+j ≤ 1090) :
      rowOk false apexDisjointRow (32*k+j) = true := by
    interval_cases k
    · exact apexDisjointChecked0 ⟨j, hj⟩
    · exact apexDisjointChecked1 ⟨j, hj⟩
    · exact apexDisjointChecked2 ⟨j, hj⟩
    · exact apexDisjointChecked3 ⟨j, hj⟩
    · exact apexDisjointChecked4 ⟨j, hj⟩
    · exact apexDisjointChecked5 ⟨j, hj⟩
    · exact apexDisjointChecked6 ⟨j, hj⟩
    · exact apexDisjointChecked7 ⟨j, hj⟩
    · exact apexDisjointChecked8 ⟨j, hj⟩
    · exact apexDisjointChecked9 ⟨j, hj⟩
    · exact apexDisjointChecked10 ⟨j, hj⟩
    · exact apexDisjointChecked11 ⟨j, hj⟩
    · exact apexDisjointChecked12 ⟨j, hj⟩
    · exact apexDisjointChecked13 ⟨j, hj⟩
    · exact apexDisjointChecked14 ⟨j, hj⟩
    · exact apexDisjointChecked15 ⟨j, hj⟩
    · exact apexDisjointChecked16 ⟨j, hj⟩
    · exact apexDisjointChecked17 ⟨j, hj⟩
    · exact apexDisjointChecked18 ⟨j, hj⟩
    · exact apexDisjointChecked19 ⟨j, hj⟩
    · exact apexDisjointChecked20 ⟨j, hj⟩
    · exact apexDisjointChecked21 ⟨j, hj⟩
    · exact apexDisjointChecked22 ⟨j, hj⟩
    · exact apexDisjointChecked23 ⟨j, hj⟩
    · exact apexDisjointChecked24 ⟨j, hj⟩
    · exact apexDisjointChecked25 ⟨j, hj⟩
    · exact apexDisjointChecked26 ⟨j, hj⟩
    · exact apexDisjointChecked27 ⟨j, hj⟩
    · exact apexDisjointChecked28 ⟨j, hj⟩
    · exact apexDisjointChecked29 ⟨j, hj⟩
    · exact apexDisjointChecked30 ⟨j, hj⟩
    · exact apexDisjointChecked31 ⟨j, hj⟩
    · exact apexDisjointChecked32 ⟨j, hj⟩
    · exact apexDisjointChecked33 ⟨j, hj⟩
    · exact apexDisjointChecked34 ⟨j, by omega⟩
  have h := aux (i / 32) (i % 32) (by omega) (by omega) (by omega)
  rwa [show 32 * (i / 32) + i % 32 = i by omega] at h

private theorem apexDisjointCert (g : Graph9) (ht : Tri g) (hc : Common g)
    (hf : ∀ q ∈ fixedPairs false, g q.1 q.2 = false) : Good g 7 ∨ Good g 8 := by
  by_contra! hno
  have h := trace_sound (rows := apexDisjointRow)
    (fact_sound false g ht hc hf hno.1 hno.2) (n := 1090) apexDisjointChecked
  change Satisfied (graphAssignment g) (0, 0) at h
  simpa [Satisfied] using h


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

private def UnitClique (K : Finset (Space 7)) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, a ≠ b → dist a b = 1

private lemma unitClique_union {A B : Finset (Space 7)}
    (hA : UnitClique A) (hB : UnitClique B)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, dist a b = 1) : UnitClique (A ∪ B) := by
  intro x hx y hy hxy
  rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
  · exact hA x hx y hy hxy
  · exact hAB x hx y hy
  · rw [_root_.dist_comm]
    exact hAB y hy x hx
  · exact hB x hx y hy hxy

private def UnitGraph (F : Finset (Space 7)) : SimpleGraph F where
  Adj x y := dist x.val y.val = 1
  symm := ⟨fun _ _ h => by rwa [_root_.dist_comm]⟩
  loopless := ⟨fun _ h => by simpa using h⟩

private lemma unitGraph_degree (F : Finset (Space 7)) (x : F) :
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

private lemma neighbor_split {F : Finset (Space 7)} {x : Space 7} (hx : x ∈ F)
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
    let T : Finset (Space 7) := {a.val, b.val}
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

private lemma triangle_free_four {F : Finset (Space 7)} (hF : F.card ≤ 4)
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

private lemma triangle_free_nine {F : Finset (Space 7)} (hF : F.card ≤ 9)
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


private lemma ne_of_unit {x y : Space 7} (h : dist x y = 1) : x ≠ y := by
  rintro rfl
  simp at h

set_option maxHeartbeats 1500000 in
private lemma block_triangle_free {B P Y : Finset (Space 7)} (hb : B.card = 4)
    (hBY : B ⊆ Y) (hPY : P ⊆ Y) (hB : UnitClique B)
    (hBP : ∀ b ∈ B, ∀ p ∈ P, dist b p = 1)
    (hcl : ∀ K ⊆ Y, UnitClique K → K.card < 7) :
    ∀ K ⊆ P, UnitClique K → K.card ≤ 2 := by
  intro K hK hunit
  have hBK (b : Space 7) (hb : b ∈ B) (k : Space 7) (hk : k ∈ K) :=
    hBP b hb k (hK hk)
  have hdis : Disjoint B K := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact ne_of_unit (hBK x hx x hx') rfl
  have h := hcl (B ∪ K) (Finset.union_subset hBY (hK.trans hPY))
    (unitClique_union hB hunit hBK)
  rw [Finset.card_union_of_disjoint hdis, hb] at h
  omega

set_option maxHeartbeats 1500000 in
private lemma common_pair_excluded {B Y : Finset (Space 7)} {u v b a z : Space 7}
    (hcard : B.card = 4) (hBY : B ⊆ Y) (hb : b ∈ B) (hB : UnitClique B)
    (hu : u ∈ Y) (hv : v ∈ Y) (ha : a ∈ Y) (hz : z ∈ Y)
    (hcl : ∀ K ⊆ Y, UnitClique K → K.card < 7)
    (huB : ∀ x ∈ B.erase b, dist x u = 1) (hvB : ∀ x ∈ B.erase b, dist x v = 1)
    (haB : ∀ x ∈ B, dist x a = 1) (hzB : ∀ x ∈ B, dist x z = 1)
    (huv : dist u v = 1) (haz : dist a z = 1)
    (hau : dist a u = 1) (hav : dist a v = 1)
    (hzu : dist z u = 1) (hzv : dist z v = 1) : False := by
  let K : Finset (Space 7) := {u, v, a, z}
  have hup := ne_of_unit huv
  have haz' := ne_of_unit haz
  have huk := (ne_of_unit hau).symm
  have hvk := (ne_of_unit hav).symm
  have huz := (ne_of_unit hzu).symm
  have hvz := (ne_of_unit hzv).symm
  have hKc : K.card = 4 := by
    simp [K, Finset.card_insert_of_notMem, hup, haz', huk, hvk, huz, hvz]
  have hK : UnitClique K := by
    intro x hx y hy hxy
    simp only [K, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    all_goals first | exact (hxy rfl).elim | assumption | rwa [_root_.dist_comm]
  have hBK (x : Space 7) (hx : x ∈ B.erase b) (y : Space 7) (hy : y ∈ K) : dist x y = 1 := by
    simp only [K, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact huB _ hx
    · exact hvB _ hx
    · exact haB _ (Finset.mem_of_mem_erase hx)
    · exact hzB _ (Finset.mem_of_mem_erase hx)
  have hdis : Disjoint (B.erase b) K := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact ne_of_unit (hBK x hx x hx') rfl
  have hh := hcl ((B.erase b) ∪ K)
    (Finset.union_subset ((Finset.erase_subset b B).trans hBY) (by
      simp [K, Finset.insert_subset_iff, hu, hv, ha, hz]))
    (unitClique_union (fun x hx y hy => hB x (Finset.mem_of_mem_erase hx)
      y (Finset.mem_of_mem_erase hy)) hK hBK)
  rw [Finset.card_union_of_disjoint hdis, Finset.card_erase_of_mem hb, hcard, hKc] at hh
  omega

private noncomputable def apexLabel {A : Finset (Space 7)} (e : Fin 7 ≃ A)
    (u v : Space 7) (i : Fin 9) : Space 7 :=
  if h : i.val < 7 then (e ⟨i.val, h⟩).val else if i = 7 then u else v

set_option maxHeartbeats 1500000 in
private lemma aperture_labeled (hapex : AnchoredApexClaim) (shared : Bool)
    {A : Finset (Space 7)} {u v : Space 7} (e : Fin 7 ≃ A)
    (hfix : ∀ q ∈ fixedPairs shared, dist (apexLabel e u v q.1) (apexLabel e u v q.2) = 1)
    (hdiam : ∀ x ∈ insert u (insert v A), ∀ y ∈ insert u (insert v A), dist x y ≤ 1)
    (htri : ∀ K ⊆ A, UnitClique K → K.card ≤ 2)
    (hcommon : ∀ a ∈ A, ∀ b ∈ A, dist a b = 1 →
      dist a u = 1 → dist a v = 1 → dist b u = 1 → dist b v = 1 → False) :
    SubColorable (insert u A) 3 ∨ SubColorable (insert v A) 3 := by
  classical
  let f := apexLabel e u v
  have fA (i : Fin 9) (hi : i.val < 7) : f i ∈ A := by
    simpa only [f, apexLabel, dif_pos hi] using (e ⟨i.val, hi⟩).prop
  have fu : f 7 = u := by simp [f, apexLabel]
  have fv : f 8 = v := by simp [f, apexLabel]
  have fmem (i : Fin 9) : f i ∈ insert u (insert v A) := by
    by_cases hi : i.val < 7
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (fA _ hi))
    · by_cases he : i = 7 <;> simp [f, apexLabel, hi, he]
  let g (i j : Fin 9) : Bool := decide (dist (f i) (f j) < 1)
  have unit (i j : Fin 9) (h : g i j ≠ true) : dist (f i) (f j) = 1 := by
    apply le_antisymm (hdiam _ (fmem i) _ (fmem j))
    exact le_of_not_gt (by simpa [g] using h)
  have tri : Tri g := by
    intro i j k hk hij hjk
    change i.val < j.val at hij
    change j.val < k.val at hjk
    by_contra! h
    obtain ⟨eij, eik, ejk⟩ := h
    have eu := unit _ _ eij
    have ev := unit _ _ eik
    have ew := unit _ _ ejk
    let K : Finset (Space 7) := {f i, f j, f k}
    have hKA : K ⊆ A := by
      simp [K, Finset.insert_subset_iff, fA i (by omega), fA j (by omega), fA k hk]
    have hK : UnitClique K := by
      intro x hx y hy hn
      simp only [K, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      all_goals first | exact (hn rfl).elim | assumption | rwa [_root_.dist_comm]
    have card : K.card = 3 := Finset.card_eq_three.mpr
      ⟨_, _, _, ne_of_unit eu, ne_of_unit ev, ne_of_unit ew, rfl⟩
    exact (by omega : ¬ K.card ≤ 2) (htri K hKA hK)
  have com : Common g := by
    intro i j hj hij
    change i.val < j.val at hij
    by_contra! h
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
    exact hcommon _ (fA i (by omega)) _ (fA j hj) (unit _ _ h₁)
      (fu ▸ unit _ _ h₂) (fv ▸ unit _ _ h₃) (fu ▸ unit _ _ h₄) (fv ▸ unit _ _ h₅)
  have color (a : Fin 9) (hh : Good g a) :
      SubColorable (insert (f a) A) 3 := by
    obtain ⟨c, hc⟩ := hh
    have covers (x : ↥(insert (f a) A)) : ∃ i, onSide a i ∧ f i = x.val := by
      obtain he | hx := Finset.mem_insert.mp x.prop
      · exact ⟨a, Or.inr rfl, he.symm⟩
      · let j := e.symm ⟨x.val, hx⟩
        let i : Fin 9 := Fin.castLE (by decide +kernel : 7 ≤ 9) j
        have hi : i.val < 7 := j.isLt
        refine ⟨i, Or.inl hi, ?_⟩
        have hj : (⟨i.val, hi⟩ : Fin 7) = j := rfl
        rw [show f i = (e ⟨i.val, hi⟩).val by simp [f, apexLabel, hi], hj]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨x.val, hx⟩)
    let p (x : ↥(insert (f a) A)) := (covers x).choose
    have hp (x : ↥(insert (f a) A)) : f (p x) = x.val := (covers x).choose_spec.2
    refine ⟨fun x => c (p x), ?_⟩
    intro x y hxy hcol
    have hs (x : ↥(insert (f a) A)) : onSide a (p x) := (covers x).choose_spec.1
    rcases lt_trichotomy (p x) (p y) with hlt | he | hlt
    · have := hc _ _ hlt (hs x) (hs y) hcol
      simpa [g, hp x, hp y, hxy] using this
    · have he' := (hp x).symm.trans ((congrArg f he).trans (hp y))
      exact ne_of_unit hxy he'
    · have := hc _ _ hlt (hs y) (hs x) hcol.symm
      simpa [g, hp x, hp y, _root_.dist_comm y.val x.val, hxy] using this
  have hf (q) (hq : q ∈ fixedPairs shared) : g q.1 q.2 = false := by
    have hd : dist (f q.1) (f q.2) = 1 := hfix q hq
    simp [g, hd]
  exact (hapex shared g tri com hf).elim (fun h => Or.inl (fu ▸ color 7 h))
    (fun h => Or.inr (fv ▸ color 8 h))

private lemma decorated_clique {B D : Finset (Space 7)}
    (hBc : B.card = 4) (p : D → B)
    (hs : ∀ x : D, dist x.val (p x).val < 1)
    (ht : ∀ x y : D, p x = p y → dist x.val y.val < 1) :
    SubColorable (B ∪ D) 4 := by
  classical
  let e : B ≃ Fin 4 := Fintype.equivFinOfCardEq (by simpa using hBc)
  let c (x : ↥(B ∪ D)) : B := if hx : x.val ∈ B then ⟨x.val, hx⟩
    else p ⟨x.val, (Finset.mem_union.mp x.prop).resolve_left hx⟩
  refine ⟨fun x => e (c x), ?_⟩
  intro x y hd he
  have h := e.injective he
  change c x = c y at h
  by_cases hx : x.val ∈ B <;> by_cases hy : y.val ∈ B
  · simp only [c, dif_pos hx, dif_pos hy] at h
    exact ne_of_unit hd (congrArg (fun a : B => a.val) h)
  · let y' : D := ⟨y.val, (Finset.mem_union.mp y.prop).resolve_left hy⟩
    have hh : x.val = (p y').val := congrArg Subtype.val
      (show (⟨x.val, hx⟩ : B) = p y' by simpa only [c, dif_pos hx, dif_neg hy] using h)
    exact (hs y').ne (by rw [← hh, _root_.dist_comm]; exact hd)
  · let x' : D := ⟨x.val, (Finset.mem_union.mp x.prop).resolve_left hx⟩
    have hh : (p x').val = y.val := congrArg Subtype.val
      (show p x' = (⟨y.val, hy⟩ : B) by simpa only [c, dif_neg hx, dif_pos hy] using h)
    exact (hs x').ne (by rw [hh]; exact hd)
  · let x' : D := ⟨x.val, (Finset.mem_union.mp x.prop).resolve_left hx⟩
    let y' : D := ⟨y.val, (Finset.mem_union.mp y.prop).resolve_left hy⟩
    exact (ht x' y' (by simpa only [c, dif_neg hx, dif_neg hy] using h)).ne hd


set_option maxHeartbeats 1500000 in
private lemma label_prefix {A : Finset (Space 7)} (hA : A.card = 7)
    {m : Nat} (hm : m ≤ 7) (p : Fin m → Space 7) (hp : Function.Injective p)
    (hmem : ∀ i, p i ∈ A) :
    ∃ e : Fin 7 ≃ A, ∀ i, (e (Fin.castLE hm i)).val = p i := by
  classical
  let s := (univ : Finset (Fin 7)).filter (fun i => i.val < m)
  let f (i : Fin 7) : Space 7 := if h : i.val < m then p ⟨i.val, h⟩ else 0
  have hi (i : Fin 7) (h : i ∈ s) : i.val < m := (Finset.mem_filter.mp h).2
  obtain ⟨e, he⟩ := Finset.exists_equiv_extend_of_card_eq (by simpa using hA.symm)
    (s := s) (f := f) (by
      intro x hx
      obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp hx
      simpa [f, hi i hi'] using hmem ⟨i.val, hi i hi'⟩)
    (by
      intro i hi' j hj' h
      have hh : p ⟨i.val, hi i hi'⟩ = p ⟨j.val, hi j hj'⟩ := by
        simpa only [f, dif_pos (hi i hi'), dif_pos (hi j hj')] using h
      exact Fin.ext (congrArg (fun k : Fin m => k.val) (hp hh)))
  refine ⟨e, fun i => ?_⟩
  have hi' : Fin.castLE hm i ∈ s := by simpa [s] using i.isLt
  rw [he _ hi']
  simp [f, i.isLt]

set_option maxHeartbeats 1500000 in
private lemma apex_triangle {A : Finset (Space 7)} {u : Space 7}
    (hAc : A.card = 7) (htri : ∀ K ⊆ A, UnitClique K → K.card ≤ 2)
    (hn : ¬ SubColorable (insert u A) 3) :
    ∃ a ∈ A, ∃ b ∈ A, dist a b = 1 ∧ dist a u = 1 ∧ dist b u = 1 := by
  classical
  by_contra! hno
  apply hn
  apply triangle_free_nine (by have := Finset.card_insert_le u A; omega)
  intro K hK hcl
  by_cases hu : u ∈ K
  · by_contra! hbig
    have hcard : 2 ≤ (K.erase u).card := by
      rw [Finset.card_erase_of_mem hu]
      omega
    obtain ⟨T, hT, hc⟩ := Finset.exists_subset_card_eq hcard
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
    have ha : a ∈ K.erase u := hT (by simp)
    have hb : b ∈ K.erase u := hT (by simp)
    have haA := (Finset.mem_insert.mp (hK (Finset.mem_of_mem_erase ha))).resolve_left
      (Finset.mem_erase.mp ha).1
    have hbA := (Finset.mem_insert.mp (hK (Finset.mem_of_mem_erase hb))).resolve_left
      (Finset.mem_erase.mp hb).1
    exact hno a haA b hbA (hcl _ (Finset.mem_of_mem_erase ha) _ (Finset.mem_of_mem_erase hb) hab)
      (hcl _ (Finset.mem_of_mem_erase ha) _ hu (Finset.mem_erase.mp ha).1)
      (hcl _ (Finset.mem_of_mem_erase hb) _ hu (Finset.mem_erase.mp hb).1)
  · exact htri K (fun a ha => (Finset.mem_insert.mp (hK ha)).resolve_left
      (fun h => hu (h ▸ ha))) hcl

set_option maxHeartbeats 1500000 in
private lemma aperture_coloring (hapex : AnchoredApexClaim)
    {A : Finset (Space 7)} {u v : Space 7} (hAc : A.card = 7)
    (hdiam : ∀ x ∈ insert u (insert v A), ∀ y ∈ insert u (insert v A), dist x y ≤ 1)
    (htri : ∀ K ⊆ A, UnitClique K → K.card ≤ 2)
    (hcommon : ∀ a ∈ A, ∀ b ∈ A, dist a b = 1 →
      dist a u = 1 → dist a v = 1 → dist b u = 1 → dist b v = 1 → False) :
    SubColorable (insert u A) 3 ∨ SubColorable (insert v A) 3 := by
  classical
  by_contra! hn
  obtain ⟨a, ha, b, hb, hab, hau, hbu⟩ := apex_triangle hAc htri hn.1
  obtain ⟨c, hc, d, hd, hcd, hcv, hdv⟩ := apex_triangle hAc htri hn.2
  have shared {x y z : Space 7} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
      (hxy : dist x y = 1) (hxz : dist x z = 1) (hxu : dist x u = 1) (hyu : dist y u = 1)
      (hxv : dist x v = 1) (hzv : dist z v = 1) : False := by
    have hyz : y ≠ z := fun h => hcommon x hx y hy hxy hxu hxv hyu (h ▸ hzv)
    have hne₁ := ne_of_unit hxy
    have hne₂ := ne_of_unit hxz
    let p : Fin 3 → Space 7 := ![x,y,z]
    obtain ⟨e, he⟩ := label_prefix hAc (by decide +kernel : 3 ≤ 7) p
      (by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [p, ne_comm])
      (by intro i; fin_cases i <;> simp_all [p])
    have h0 : (e 0).val = x := he 0
    have h1 : (e 1).val = y := he 1
    have h2 : (e 2).val = z := he 2
    have fix : ∀ q ∈ fixedPairs true, dist (apexLabel e u v q.1) (apexLabel e u v q.2) = 1 := by
      rintro ⟨i,j⟩ h
      simp [fixedPairs] at h
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · change dist (e 0).val (e 1).val = 1
        rwa [h0, h1]
      · change dist (e 0).val u = 1
        rwa [h0]
      · change dist (e 1).val u = 1
        rwa [h1]
      · change dist (e 0).val (e 2).val = 1
        rwa [h0, h2]
      · change dist (e 0).val v = 1
        rwa [h0]
      · change dist (e 2).val v = 1
        rwa [h2]
    exact (aperture_labeled hapex true e fix hdiam htri hcommon).elim hn.1 hn.2
  by_cases hac : a = c
  · subst c
    exact shared ha hb hd hab hcd hau hbu hcv hdv
  by_cases had : a = d
  · subst d
    exact shared ha hb hc hab (by rwa [_root_.dist_comm]) hau hbu hdv hcv
  by_cases hbc : b = c
  · subst c
    exact shared hb ha hd (by rwa [_root_.dist_comm]) hcd hbu hau hcv hdv
  by_cases hbd : b = d
  · subst d
    exact shared hb ha hc (by rwa [_root_.dist_comm]) (by rwa [_root_.dist_comm]) hbu hau hdv hcv
  let p : Fin 4 → Space 7 := ![a,b,c,d]
  have hab' := ne_of_unit hab
  have hcd' := ne_of_unit hcd
  obtain ⟨e, he⟩ := label_prefix hAc (by decide +kernel : 4 ≤ 7) p
    (by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [p, ne_comm])
    (by intro i; fin_cases i <;> simp_all [p])
  have h0 : (e 0).val = a := he 0
  have h1 : (e 1).val = b := he 1
  have h2 : (e 2).val = c := he 2
  have h3 : (e 3).val = d := he 3
  have fix : ∀ q ∈ fixedPairs false, dist (apexLabel e u v q.1) (apexLabel e u v q.2) = 1 := by
    rintro ⟨i,j⟩ h
    simp [fixedPairs] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · change dist (e 0).val (e 1).val = 1
      rwa [h0, h1]
    · change dist (e 0).val u = 1
      rwa [h0]
    · change dist (e 1).val u = 1
      rwa [h1]
    · change dist (e 2).val (e 3).val = 1
      rwa [h2, h3]
    · change dist (e 2).val v = 1
      rwa [h2]
    · change dist (e 3).val v = 1
      rwa [h3]
  exact (aperture_labeled hapex false e fix hdiam htri hcommon).elim hn.1 hn.2


private lemma pack_pair {B : Finset (Space 7)} {x w : Space 7}
    (hBc : B.card = 4) (b b' : B) (hbb : b ≠ b')
    (hx : dist x b.val < 1) (hw : dist w b'.val < 1) :
    SubColorable (B ∪ {x, w}) 4 := by
  classical
  let p (y : ↥({x, w} : Finset (Space 7))) : B := if y.val = w then b' else b
  apply decorated_clique hBc p
  · intro y
    by_cases h : y.val = w
    · simpa [p, h] using hw
    · have hy : y.val = x := (Finset.mem_insert.mp y.prop).resolve_right
        (fun he => h (Finset.mem_singleton.mp he))
      simpa [p, h, hy, show x ≠ w from hy ▸ h] using hx
  · intro y z he
    have classify (a : ↥({x, w} : Finset (Space 7))) :
        a.val = w ∨ a.val = x := by simpa only [Finset.mem_insert, Finset.mem_singleton, or_comm] using a.prop
    have hh : y.val = w ↔ z.val = w := by
      by_cases h1 : y.val = w <;> by_cases h2 : z.val = w <;>
        simp_all [p, Ne.symm hbb]
    have hz : y.val = z.val := by
      rcases classify y with h | h
      · rw [h, hh.mp h]
      · by_cases hy : y.val = w
        · rw [hy, hh.mp hy]
        · exact h.trans ((classify z).resolve_left (fun hz => hy (hh.mpr hz))).symm
    simp [hz]

private lemma pack_triple {B : Finset (Space 7)} {u v w : Space 7}
    (hBc : B.card = 4) (b b' : B) (hbb : b ≠ b')
    (hu : dist u b.val < 1) (hv : dist v b.val < 1) (hw : dist w b'.val < 1)
    (huv : dist u v < 1) :
    SubColorable (B ∪ {u, v, w}) 4 := by
  classical
  let p (y : ↥({u, v, w} : Finset (Space 7))) : B := if y.val = w then b' else b
  have classify (a : ↥({u, v, w} : Finset (Space 7))) :
      a.val = w ∨ a.val = u ∨ a.val = v := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, or_assoc, or_left_comm, or_comm] using a.prop
  apply decorated_clique hBc p
  · intro y
    by_cases h : y.val = w
    · simpa [p, h] using hw
    · rcases (classify y).resolve_left h with ha | ha
      · simpa [p, h, ha, show u ≠ w from ha ▸ h] using hu
      · simpa [p, h, ha, show v ≠ w from ha ▸ h] using hv
  · intro y z he
    have hh : y.val = w ↔ z.val = w := by
      by_cases h1 : y.val = w <;> by_cases h2 : z.val = w <;>
        simp_all [p, Ne.symm hbb]
    by_cases hy : y.val = w
    · rw [hy, hh.mp hy, _root_.dist_self]
      norm_num
    have hz : z.val ≠ w := fun h => hy (hh.mpr h)
    rcases (classify y).resolve_left hy with h1 | h1 <;>
      rcases (classify z).resolve_left hz with h2 | h2 <;> rw [h1, h2]
    · simp
    · exact huv
    · rwa [_root_.dist_comm]
    · simp

set_option maxHeartbeats 1500000 in
private theorem color_of_blocks (hapex : AnchoredApexClaim) {A B U Y : Finset (Space 7)}
    (hAc : A.card = 7) (hBc : B.card = 4) (hUc : U.card = 3)
    (hAY : A ⊆ Y) (hBY : B ⊆ Y) (hUY : U ⊆ Y)
    (hcover : (B ∪ A) ∪ U = Y)
    (hdiam : ∀ a ∈ Y, ∀ b ∈ Y, dist a b ≤ 1)
    (hcl : ∀ K ⊆ Y, UnitClique K → K.card < 7)
    (hB : UnitClique B) (hBA : ∀ b ∈ B, ∀ a ∈ A, dist b a = 1)
    (hnear : ∀ b ∈ B, ∃ u ∈ U, dist u b < 1) :
    SubColorable Y 7 := by
  classical
  let E := U.filter (fun u => ∀ b ∈ B, dist b u = 1)
  let D := U \ E
  let N (u : D) : Finset B := univ.filter (fun b => dist u.val b.val < 1)
  have hDY : D ⊆ Y := Finset.sdiff_subset.trans hUY
  have hEU : E ⊆ U := Finset.filter_subset _ _
  have hN (u : D) : (N u).Nonempty := by
    have he : u.val ∉ E := (Finset.mem_sdiff.mp u.prop).2
    have huY := hDY u.prop
    have h : ¬ ∀ b ∈ B, dist b u.val = 1 := fun h =>
      he (Finset.mem_filter.mpr ⟨Finset.sdiff_subset u.prop, h⟩)
    push Not at h
    obtain ⟨b, hb, hbd⟩ := h
    have hlt := lt_of_le_of_ne (hdiam _ (hBY hb) _ huY) hbd
    exact ⟨⟨b, hb⟩, by simp [N, _root_.dist_comm u.val b, hlt]⟩
  have hDN (b : B) : ∃ u : D, b ∈ N u := by
    obtain ⟨u, hu, hd⟩ := hnear b.val b.prop
    have h : u ∉ E := fun he => hd.ne (by rw [_root_.dist_comm]; exact (Finset.mem_filter.mp he).2 _ b.prop)
    exact ⟨⟨u, Finset.mem_sdiff.mpr ⟨hu, h⟩⟩, by simp [N, hd]⟩
  have combine {P Q : Finset (Space 7)} (hPQ : P ∪ Q = U)
      (hcB : SubColorable (B ∪ P) 4) (hcA : SubColorable (A ∪ Q) 3) :
      SubColorable Y 7 :=
    subColorable_join (by
      calc
        (B ∪ P) ∪ (A ∪ Q) = (B ∪ A) ∪ (P ∪ Q) := by ac_rfl
        _ = Y := by rw [hPQ, hcover]) hcB hcA
  have htri := block_triangle_free hBc hBY hAY hB hBA hcl
  by_cases hHall : ∀ K : Finset D, K.card ≤ (K.biUnion N).card
  · obtain ⟨p, hp, hNp⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective N).mp hHall
    have hPack := decorated_clique hBc p
      (fun u => (Finset.mem_filter.mp (hNp u)).2)
      (fun u v h => by rw [hp h, _root_.dist_self]; norm_num)
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    obtain ⟨u, _⟩ := hDN ⟨b, hb⟩
    have he : E.card ≤ 2 := by
      have hp := Finset.card_pos.mpr ⟨u.val, u.prop⟩
      change 0 < (U \ E).card at hp
      rw [Finset.card_sdiff_of_subset hEU, hUc] at hp
      omega
    apply combine (Finset.sdiff_union_of_subset hEU) hPack
    apply triangle_free_nine (by have := Finset.card_union_le A E; omega)
    exact block_triangle_free hBc hBY (Finset.union_subset hAY (hEU.trans hUY)) hB
      (by
        intro b hb a ha
        exact (Finset.mem_union.mp ha).elim (fun ha => hBA b hb a ha)
          (fun ha => (Finset.mem_filter.mp ha).2 b hb)) hcl
  push Not at hHall
  obtain ⟨K, hK⟩ := hHall
  have hDc : Fintype.card D ≤ 3 := by
    rw [Fintype.card_coe, ← hUc]
    exact Finset.card_le_card Finset.sdiff_subset
  have hKle : K.card ≤ 3 := (Finset.card_le_univ K).trans (by simpa using hDc)
  have hKn : K.Nonempty := Finset.card_pos.mp (by omega)
  have hNn : (K.biUnion N).Nonempty := by
    obtain ⟨u, hu⟩ := hKn
    obtain ⟨b, hb⟩ := hN u
    exact ⟨b, Finset.mem_biUnion.mpr ⟨u, hu, hb⟩⟩
  have hUpos := Finset.card_pos.mpr hNn
  have hKne : K.card ≠ 3 := by
    intro hc
    have hKU : K = univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ K) (by simpa [hc] using hDc)
    have hNN : K.biUnion N = univ := by
      ext b
      obtain ⟨u, hu⟩ := hDN b
      rw [hKU]
      exact ⟨fun _ => Finset.mem_univ _, fun _ =>
        Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, hu⟩⟩
    rw [hNN, Finset.card_univ, Fintype.card_coe, hBc, hc] at hK
    omega
  have hK2 : K.card = 2 := by omega
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hK2
  have hNu : (({u,v} : Finset D).biUnion N).card = 1 := by omega
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hNu
  have single (x : D) (hx : x ∈ ({u,v} : Finset D)) : N x = {b} := by
    have hsub : N x ⊆ {b} := fun a ha => hb ▸ Finset.mem_biUnion.mpr ⟨x, hx, ha⟩
    apply Finset.eq_of_subset_of_card_le hsub
    simpa using Finset.card_pos.mpr (hN x)
  have huS := single u (by simp)
  have hvS := single v (by simp)
  have hub : dist u.val b.val < 1 := (Finset.mem_filter.mp (show b ∈ N u by simp [huS])).2
  have hvb : dist v.val b.val < 1 := (Finset.mem_filter.mp (show b ∈ N v by simp [hvS])).2
  have hBcard : Fintype.card B = 4 := by simpa using hBc
  haveI : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨b', hbb'⟩ := exists_ne b
  obtain ⟨w, hw⟩ := hDN b'
  have hwb' := (Finset.mem_filter.mp hw).2
  have hwu : w ≠ u := by
    rintro rfl
    exact hbb' (by simpa [huS] using hw)
  have hwv : w ≠ v := by
    rintro rfl
    exact hbb' (by simpa [hvS] using hw)
  have uU := Finset.sdiff_subset u.prop
  have vU := Finset.sdiff_subset v.prop
  have wU := Finset.sdiff_subset w.prop
  have hUU : ({u.val,v.val,w.val} : Finset (Space 7)) = U := by
    apply Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, uU, vU, wU])
    rw [hUc]
    exact (Finset.card_eq_three.mpr ⟨_, _, _, fun h => huv (Subtype.ext h),
      fun h => hwu (Subtype.ext h.symm), fun h => hwv (Subtype.ext h.symm), rfl⟩).ge
  by_cases huvS : dist u.val v.val < 1
  · apply combine (Q := ∅) (by simp [hUU]) (pack_triple hBc b b' hbb'.symm hub hvb hwb' huvS)
    rw [Finset.union_empty]
    exact triangle_free_nine (by omega) htri
  have huvD := le_antisymm (hdiam _ (hDY u.prop) _ (hDY v.prop)) (le_of_not_gt huvS)
  have unit_other (s : D) (hNs : N s = {b}) (x : Space 7) (hx : x ∈ B.erase b.val) :
      dist x s.val = 1 := by
    have hx' : x ∈ B := Finset.mem_of_mem_erase hx
    apply le_antisymm (hdiam x (hBY hx') _ (hDY s.prop))
    apply le_of_not_gt
    intro h
    have hh : (⟨x, hx'⟩ : B) ∈ N s := by simp [N, _root_.dist_comm s.val x, h]
    rw [hNs, Finset.mem_singleton] at hh
    exact (Finset.mem_erase.mp hx).1 (congrArg Subtype.val hh)
  have hA' : insert u.val (insert v.val A) ⊆ Y := by
    simp [Finset.insert_subset_iff, hDY u.prop, hDY v.prop, hAY]
  have hAp := aperture_coloring hapex hAc
    (fun a ha c hc => hdiam a (hA' ha) c (hA' hc)) htri
    (fun a ha c hc hac hau hav hcu hcv =>
      common_pair_excluded hBc hBY b.prop hB (hDY u.prop) (hDY v.prop) (hAY ha) (hAY hc)
        hcl (unit_other u huS) (unit_other v hvS) (fun z hz => hBA z hz a ha)
        (fun z hz => hBA z hz c hc) huvD hac hau hav hcu hcv)
  rcases hAp with hAcolor | hAcolor
  · exact combine (P := {v.val,w.val}) (Q := {u.val}) (by
      rw [← hUU]
      ext z
      simp [or_comm, or_left_comm, or_assoc]) (pack_pair hBc b b' hbb'.symm hvb hwb')
      (by rwa [Finset.union_comm, Finset.singleton_union])
  · exact combine (P := {u.val,w.val}) (Q := {v.val}) (by
      rw [← hUU]
      ext z
      simp [or_comm, or_left_comm, or_assoc]) (pack_pair hBc b b' hbb'.symm hub hwb')
      (by rwa [Finset.union_comm, Finset.singleton_union])

private theorem finish
    (color : AnchoredApexClaim) {X I : Finset (Space 7)}
    (hcard : X.card = 17)
    (hdiam : ∀ a ∈ X, ∀ b ∈ X, dist a b ≤ 1)
    (hdeg : ∀ a ∈ X, (X.filter (fun b => dist a b = 1)).card ≤ 14)
    (hndom : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → ¬ (∀ z ∈ X, dist a z = 1 → dist b z = 1))
    (hcl : ∀ K ⊆ X, (∀ a ∈ K, ∀ b ∈ K, a ≠ b → dist a b = 1) → K.card < 7)
    (hIX : I ⊆ X) (hIc : I.card = 3) (hIs : ∀ a ∈ I, ∀ b ∈ I, dist a b < 1)
    (hard : ¬ ∃ c : Space 7 → Fin 7, ∀ a ∈ X \ I, ∀ b ∈ X \ I,
      dist a b = 1 → c a ≠ c b)
    {S : Set ↥(X \ I)} (hS : S.ncard = 3)
    (C : (Remainder S).ConnectedComponent)
    (hCcard : C.supp.ncard = 7)
    (hrest : ∀ D, D ≠ C → D.supp.ncard = 1) : False := by
  have hY : (X \ I).card = 14 := by
    rw [Finset.card_sdiff_of_subset hIX, hcard, hIc]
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
  have hBcard : B.card = 4 := by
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
    fun x hx y hy => hdiam x (Finset.sdiff_subset hx) y (Finset.sdiff_subset hy)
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
    obtain ⟨u, hu, hdu⟩ := singleton_near_separator hcard hdiam hdeg hndom hIX hIs _ (hsingle b')
    exact ⟨u.val, Finset.mem_image.mpr ⟨u, by simpa only [Set.Finite.mem_toFinset] using hu, rfl⟩,
      by rwa [_root_.dist_comm]⟩
  have hcover : (B ∪ A) ∪ U = Y := by
    rw [Finset.union_assoc, Finset.union_comm B (A ∪ U),
      Finset.union_sdiff_of_subset (Finset.union_subset hAY hUY)]
  have hc := color_of_blocks color (hAcard.trans hCcard) hBcard (hUcard.trans hS)
    hAY Finset.sdiff_subset hUY hcover hdY (fun K hK => hcl K (hK.trans Finset.sdiff_subset))
    hBB hBA hnear
  exact hard ((subColorable_iff_ext (by decide +kernel : 1 ≤ 7)).mp hc)

set_option maxHeartbeats 1500000 in
theorem checked_solution (color : AnchoredApexClaim) : OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1.H4 := by
  classical
  intro r2 X I hX hIX hIc hIs S _ hS hcomponents
  obtain ⟨C, hC, hrest⟩ := hcomponents
  obtain ⟨_, _, hcard, _, hdiam, hdeg, hndom, hcl, _, _, _, _, _, _, _, hhard⟩ := hX
  exact finish color hcard hdiam (fun a ha => (hdeg a ha).2) hndom hcl
    hIX hIc hIs (hhard I ⟨hIX, hIc, hIs⟩) hS C hC hrest
end OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4

theorem OMA.solution : OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1.H4 := by
  apply OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4.checked_solution
  intro shared
  cases shared
  · exact OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4.apexDisjointCert
  · exact OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4.apexSharedCert
