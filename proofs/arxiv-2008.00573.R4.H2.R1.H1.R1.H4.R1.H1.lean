import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1

/-!
# Simultaneous twos and a mark of degree three

Assume each list reaches seven. Small spherical pieces produce all
contacts. For the four opposite the marked three, the absence of
each piece forces an excess above the prescribed total.
-/
namespace TwoHigh
open Finset OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1.ExtendedGlue

section
variable (wt : ∀ {V : Type} [DecidableEq V], (Bool → V) → V → ℕ)
  (hw : ∀ {V : Type} [DecidableEq V] (a : Bool → V) i, wt a i = (if a false = i then 1 else 0) + (if a true = i then 1 else 0))
variable (W : ∀ {V F : Type} [DecidableEq V] [DecidableEq F], List ((Bool → V) × (Bool → F)) → (V → F → Prop) → Prop)
  (hW : ∀ {V F : Type} [DecidableEq V] [DecidableEq F] (L : List ((Bool → V) × (Bool → F))) C,
    W L C ↔ (∀ i j, Even (L.map fun r => wt r.1 i * wt r.2 j).sum) ∧
    (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j = z i k) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j = z k j) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j = z k l))
variable (O : ∀ {V F : Type}, List ((Bool → V) × (Bool → F)) → Prop)
  (hO : ∀ {V F : Type} (L : List ((Bool → V) × (Bool → F))), O L ↔
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
      ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a)
variable (P : ℕ → ℕ → Multiset ℕ → Multiset ℕ → Prop)
  (hP : ∀ x y I J, P x y I J ↔ ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    univ.val.map d = x ::ₘ I ∧ univ.val.map t = y ::ₘ J ∧ d i = x ∧ t j = y ∧ C i j ∧
    W L C ∧ O L)
variable (T : ℕ → ℕ → ℕ → ℕ → Multiset ℕ → Multiset ℕ → Prop)
  (hT : ∀ a b x y A B, T a b x y A B ↔ ∃ (n m : ℕ) (L : List ((Bool → Option (Fin n)) × (Bool → Option (Fin m))))
      (C : Option (Fin n) → Option (Fin m) → Prop) (i : Option (Fin n)) (j : Option (Fin m)),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    d none = a ∧ t none = b ∧
    univ.val.map (d ∘ some) = (if x = 0 then A else x ::ₘ A) ∧
    univ.val.map (t ∘ some) = (if y = 0 then B else y ::ₘ B) ∧
    (if i.isSome then d i = x ∧ x ≠ 0 else x = 0) ∧
    (if j.isSome then t j = y ∧ y ≠ 0 else y = 0) ∧
    C none none ∧ C i j ∧ W L C)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem digThree : T 1 4 3 2 (2 ::ₘ 0) (0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 1
    [2011, 1001, 1010] [21, 11, 10, 1, 0]
    [21, 11, 10, 1, 0] [21, 11, 1, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem doubleThree : T 3 3 3 3 (2 ::ₘ 0) (2 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 2
    [1020, 1202, 221, 210] [22, 21, 20, 12, 10, 2, 1, 0]
    [22, 21, 20, 12, 10, 2, 1, 0] [22, 12, 2, 21, 1, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem triple : T 3 2 3 0 (0) (2 ::ₘ 2 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 1 2
    [1002, 1021, 1010] [12, 11, 10, 2, 1, 0]
    [12, 11, 10, 2, 1, 0] [12, 2, 11, 1, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem withTri : T 5 1 3 4 (2 ::ₘ 0) (2 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 3
    [1002, 1220, 201, 212, 2203] [23, 22, 21, 20, 12, 10, 2, 1, 0]
    [23, 22, 21, 20, 12, 10, 2, 1, 0] [23, 22, 12, 2, 21, 1, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem withTwo : T 3 4 3 4 (2 ::ₘ 2 ::ₘ 0) (2 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 2
    [1220, 1302, 2020, 3001, 3012] [32, 31, 30, 22, 12, 10, 20, 2, 1, 0]
    [32, 31, 30, 22, 20, 12, 10, 2, 1, 0] [32, 12, 22, 2, 31, 1, 30, 10, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem withThree : T 2 4 3 4 (2 ::ₘ 3 ::ₘ 0) (2 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 2
    [3102, 3020, 1202, 221, 210] [32, 30, 22, 21, 12, 10, 20, 2, 1, 0]
    [32, 30, 22, 21, 20, 12, 10, 2, 1, 0] [32, 12, 22, 2, 21, 1, 30, 10, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem withFive : T 3 1 3 5 (2 ::ₘ 0) (2 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 2
    [1010, 1001, 200, 2202] [22, 20, 11, 10, 1, 0]
    [22, 20, 11, 10, 1, 0] [22, 11, 1, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem withSix : T 1 4 3 0 (2 ::ₘ 0) (2 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 1
    [2011, 1001, 1010] [21, 11, 10, 1, 0]
    [21, 11, 10, 1, 0] [21, 11, 1, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

theorem low {I A : Multiset ℕ} {a x : ℕ} (m : ∃ i ∈ I, 7 ≤ i)
    (h : A ≤ I) (hA : ∀ j ∈ A, j ≤ 4) (ha : a ≤ 5) (hx : x ≠ 0) :
    A ≤ I ∧ (if x=0 then a+2 ≤ x else x=x ∧ ∃ z ∈ I-A, a+2 ≤ z) := by
  obtain ⟨i,hi,d⟩ := m
  rw [if_neg hx]
  refine ⟨h,rfl,i,Multiset.count_pos.mp ?_,by omega⟩
  rw [Multiset.count_sub,Multiset.count_eq_zero_of_notMem
    (s:=A) (a:=i) (by intro e; have := hA i e; omega)]
  simpa using Multiset.count_pos.mpr hi

theorem smallSide {I : Multiset ℕ} {a x : ℕ} (m : ∃ i ∈ I, 7 ≤ i)
    (h : 2 ∈ I) (ha : a ≤ 5) (hx : x ≠ 0) :
    (2 ::ₘ 0 : Multiset ℕ) ≤ I ∧
      (if x=0 then a+2 ≤ x else x=x ∧ ∃ z ∈ I-(2 ::ₘ 0), a+2 ≤ z) :=
  low m (by simpa using h) (by simp) ha hx

theorem bothSide {I : Multiset ℕ} {a x z : ℕ} (m : ∃ i ∈ I, 7 ≤ i)
    (h : z ∈ I.erase 2) (b : 2 ∈ I)
    (hz : z ≤ 4) (ha : a ≤ 5) (hx : x ≠ 0) :
    (2 ::ₘ z ::ₘ 0 : Multiset ℕ) ≤ I ∧
      (if x=0 then a+2 ≤ x else x=x ∧ ∃ i ∈ I-(2 ::ₘ z ::ₘ 0), a+2 ≤ i) := by
  apply low m _ _ ha hx
  · obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem b
    simpa using h
  · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false]
    rintro j (rfl|rfl) <;> omega

theorem sumBound {K : Multiset ℕ} (h : ∀ i ∈ K, 4 ≤ i) :
    4*K.card ≤ K.sum := by
  induction K using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have := h a (Multiset.mem_cons_self _ _)
    have := ih (fun i e => h i (Multiset.mem_cons_of_mem e))
    rw [Multiset.sum_cons, Multiset.card_cons]
    omega

theorem excess {I : Multiset ℕ} (hi : ∀ i ∈ I, 2 ≤ i)
    (m : ∃ i ∈ I, 7 ≤ i) (b : 2 ∈ I)
    (d : 2 ∉ I.erase 2) (e : 3 ∉ I.erase 2) : 4*I.card + 1 ≤ I.sum := by
  obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem b
  rw [Multiset.erase_cons_head] at d e
  obtain ⟨i,h,h7⟩ := m
  obtain ⟨L,rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.mp h).resolve_left (by omega))
  have g : ∀ j ∈ L, 4 ≤ j := by
    intro j hj
    have hj' : j ∈ i ::ₘ L := Multiset.mem_cons_of_mem hj
    have := hi j (Multiset.mem_cons_of_mem hj')
    have hj2 : j ≠ 2 := by rintro rfl; contradiction
    have hj3 : j ≠ 3 := by rintro rfl; contradiction
    omega
  have := sumBound g
  simp only [Multiset.sum_cons, Multiset.card_cons]
  omega

include hw hW hO hP hT in
set_option maxHeartbeats 1500000 in
theorem all {y : ℕ} {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hy : 2 ≤ y) (hi : ∀ i ∈ I, 2 ≤ i) (hj : ∀ j ∈ J, 2 ≤ j)
    (sx : 3 + I.sum = 2*(I.card + J.card + 2)) (sy : y + J.sum = 3 + I.sum)
    (cx : 2 ∈ I) (cy : 2 ∈ y ::ₘ J) (mx : ∃ i ∈ I, 7 ≤ i)
    (my : ∃ i ∈ y ::ₘ J, 7 ≤ i) : P 3 y I J := by
  have i1 : ∀ i ∈ I, 1 ≤ i := fun i h => Nat.le_trans (by decide) (hi i h)
  have j1 : ∀ j ∈ J, 1 ≤ j := fun j h => Nat.le_trans (by decide) (hj j h)
  by_cases y6 : 6 ≤ y
  · have c := (Multiset.mem_cons.mp cy).resolve_left (by omega)
    exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
      (withSix @wt @hw @W @hW T hT)) (smallSide mx cx (by decide) (by decide))
      (by simpa using And.intro c y6) (by decide)
  obtain ⟨j,hj',j7⟩ := my
  have m : ∃ j ∈ J, 7 ≤ j := ⟨j,(Multiset.mem_cons.mp hj').resolve_left (by omega),j7⟩
  by_cases y2 : y = 2
  · subst y
    exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
      (digThree @wt @hw @W @hW T hT)) (smallSide mx cx (by decide) (by decide))
      (low m (by simp) (by simp) (by decide) (by decide)) (by decide)
  have c := (Multiset.mem_cons.mp cy).resolve_left (by omega)
  rcases show y=3 ∨ y=5 ∨ y=4 by omega with rfl|rfl|rfl
  · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
      (doubleThree @wt @hw @W @hW T hT)) (smallSide mx cx (by decide) (by decide))
      (smallSide m c (by decide) (by decide)) (by decide)
  · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
      (withFive @wt @hw @W @hW T hT)) (smallSide mx cx (by decide) (by decide))
      (smallSide m c (by decide) (by decide)) (by decide)
  by_cases h : 2 ∈ J.erase 2
  · have hh : (2 ::ₘ 2 ::ₘ 0 : Multiset ℕ) ≤ J := by
      obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem c
      simpa using h
    exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
      (triple @wt @hw @W @hW T hT)) (low mx (by simp) (by simp) (by decide) (by decide))
      ⟨hh,by rw [if_pos rfl]⟩ (by decide)
  by_cases g : 3 ∈ J.erase 2
  · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
      (withTri @wt @hw @W @hW T hT)) (smallSide mx cx (by decide) (by decide))
      (bothSide m g c (by decide) (by decide) (by decide)) (by decide)
  by_cases a : 2 ∈ I.erase 2
  · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
      (withTwo @wt @hw @W @hW T hT)) (bothSide mx a cx (by decide) (by decide) (by decide))
      (smallSide m c (by decide) (by decide)) (by decide)
  by_cases b : 3 ∈ I.erase 2
  · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
      (withThree @wt @hw @W @hW T hT)) (bothSide mx b cx (by decide) (by decide) (by decide))
      (smallSide m c (by decide) (by decide)) (by decide)
  have := excess hi mx cx a b
  have := excess hj m c h g
  omega

end
end TwoHigh

open Finset
theorem OMA.solution : OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1.H1 := by
  intro y I J ih hy hi hj sx sy cx cy mx my
  let wt : ∀ {V : Type} [DecidableEq V], (Bool → V) → V → ℕ := fun {V} [_] => fun (a : Bool → V) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
  let W : ∀ {V F : Type} [DecidableEq V] [DecidableEq F], List ((Bool → V) × (Bool → F)) → (V → F → Prop) → Prop := fun {V F} [_] [_] L C =>
    (∀ i j, Even (L.map fun r => wt r.1 i * wt r.2 j).sum) ∧
    (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j = z i k) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j = z k j) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j = z k l)
  let O : ∀ {V F : Type}, List ((Bool → V) × (Bool → F)) → Prop := fun {_ _} L =>
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
      ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a
  let P : ℕ → ℕ → Multiset ℕ → Multiset ℕ → Prop := fun x y I J =>
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    univ.val.map d = x ::ₘ I ∧ univ.val.map t = y ::ₘ J ∧ d i = x ∧ t j = y ∧ C i j ∧
    W L C ∧ O L
  let T : ℕ → ℕ → ℕ → ℕ → Multiset ℕ → Multiset ℕ → Prop := fun a b x y A B =>
    ∃ (n m : ℕ) (L : List ((Bool → Option (Fin n)) × (Bool → Option (Fin m))))
      (C : Option (Fin n) → Option (Fin m) → Prop) (i : Option (Fin n)) (j : Option (Fin m)),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    d none = a ∧ t none = b ∧
    univ.val.map (d ∘ some) = (if x = 0 then A else x ::ₘ A) ∧
    univ.val.map (t ∘ some) = (if y = 0 then B else y ::ₘ B) ∧
    (if i.isSome then d i = x ∧ x ≠ 0 else x = 0) ∧
    (if j.isSome then t j = y ∧ y ≠ 0 else y = 0) ∧
    C none none ∧ C i j ∧ W L C
  exact TwoHigh.all @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
    P (by intros; rfl) T (by intros; rfl) ih hy hi hj sx sy cx cy mx my
