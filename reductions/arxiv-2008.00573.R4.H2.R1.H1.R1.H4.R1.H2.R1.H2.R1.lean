import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H2_R1

/-!
# Twos on both sides with maximum face degree four

Above vertex maximum six, a triangle occurs with a second
triangle by parity. Use fresh contacts, with an extra loop
for a residual one when needed. With no triangle, one digon
and a marked three, a spare three or four allows a final disk.

This leaves the bounded profiles and a single unbounded
quadrangular family with exactly one digon. The marked
formulation is due to xa1 and the gluing theorem and reader
to gp4 and gp11.
-/
namespace OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
open Finset OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1.ExtendedGlue

def H1 : Prop :=
  let P := fun (x y : ℕ) (I J : Multiset ℕ) =>
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let A := fun (a : Bool → V) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let B := fun (a : Bool → F) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let d := fun u => (L.map fun r => A r.1 u).sum
    let t := fun v => (L.map fun r => B r.2 v).sum
    univ.val.map d = x ::ₘ I ∧ univ.val.map t = y ::ₘ J ∧ d i = x ∧ t j = y ∧ C i j ∧
    ((∀ i j, Even (L.map fun r => A r.1 i * B r.2 j).sum) ∧
    (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j = z i k) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j = z k j) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j = z k l)) ∧
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
      ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a
  ∀ y (I J : Multiset ℕ), (∀ i ∈ I, 2 ≤ i) → 3 ∉ I → 4 ∉ I →
    (∃ i ∈ I, 7 ≤ i) → I.sum = 4*I.card+3 →
    y ::ₘ J = 2 ::ₘ Multiset.replicate (I.card+1) 4 → y=2 ∨ y=4 → P 3 y I J

def H2 : Prop :=
  let P := fun (x y : ℕ) (I J : Multiset ℕ) =>
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let A := fun (a : Bool → V) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let B := fun (a : Bool → F) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let d := fun u => (L.map fun r => A r.1 u).sum
    let t := fun v => (L.map fun r => B r.2 v).sum
    univ.val.map d = x ::ₘ I ∧ univ.val.map t = y ::ₘ J ∧ d i = x ∧ t j = y ∧ C i j ∧
    ((∀ i j, Even (L.map fun r => A r.1 i * B r.2 j).sum) ∧
    (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j = z i k) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j = z k j) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j = z k l)) ∧
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
      ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a
  ∀ x y (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    2 ≤ x → 2 ≤ y → (∀ a ∈ I, 2 ≤ a) → (∀ b ∈ J, 2 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → y + J.sum = x + I.sum →
    2 ∈ x ::ₘ I → 2 ∈ y ::ₘ J → (∀ j ∈ y ::ₘ J, j ≤ 4) → 4 ∈ y ::ₘ J →
    (x = 3 ∨ y = 3) → (∀ i ∈ x ::ₘ I, i ≤ 6) → P x y I J

theorem stock {K I : Multiset ℕ} {a n : ℕ} (h : K ≤ I)
    (u : n ≤ I.count a) (v : K.count a < n) : a ::ₘ K ≤ I := by
  apply Multiset.le_iff_count.mpr
  intro b
  rw [Multiset.count_cons]
  have := Multiset.le_iff_count.mp h b
  by_cases e : b = a
  · subst b
    simp
    omega
  · simpa [e,Ne.symm e] using this

theorem pay {K I : Multiset ℕ} {z a x : ℕ}
    (h : z ::ₘ K ≤ I) (u : a + 2 ≤ z) (v : x ≠ 0) :
    K ≤ I ∧ (if x = 0 then a+2 ≤ x else x=x ∧ ∃ i ∈ I-K, a+2 ≤ i) := by
  have l := Multiset.le_iff_count.mp h z
  simp at l
  rw [if_neg v]
  refine ⟨?_,rfl,z,Multiset.count_pos.mp ?_,u⟩
  · apply Multiset.le_iff_count.mpr
    intro b
    have p := Multiset.le_iff_count.mp h b
    rw [Multiset.count_cons] at p
    omega
  · rw [Multiset.count_sub]
    omega

theorem fit {I A : Multiset ℕ} {n a x : ℕ}
    (m : ∃ z ∈ I, n ≤ z) (l : A ≤ I) (u : ∀ i ∈ A, i ≤ 4)
    (t : a+2 ≤ n ∧ 7 ≤ n) (g : x ≠ 0) :
    A ≤ I ∧ (if x = 0 then a+2 ≤ x else x=x ∧ ∃ i ∈ I-A, a+2 ≤ i) := by
  obtain ⟨i,hi,h⟩ := m
  rw [if_neg g]
  refine ⟨l,rfl,i,Multiset.count_pos.mp ?_,by omega⟩
  rw [Multiset.count_sub,Multiset.count_eq_zero_of_notMem (s:=A) (a:=i)
    (by intro e; have := u i e; omega)]
  simpa using Multiset.count_pos.mpr hi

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
theorem when4 : T 4 2 4 3 (2 ::ₘ 0) (2 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 3
    [2120, 2001, 231, 2032, 102] [23, 22, 21, 20, 12, 10, 3, 2, 1, 0]
    [23, 22, 21, 20, 12, 10, 3, 2, 1, 0] [23, 3, 22, 12, 2, 21, 1, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem when5 : T 3 1 5 3 (2 ::ₘ 0) (2 ::ₘ 4 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 3
    [1001, 222, 2223, 20, 1010] [23, 22, 11, 10, 2, 1, 0]
    [23, 22, 11, 10, 2, 1, 0] [23, 22, 2, 11, 1, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem early3 : T 4 2 3 2 (2 ::ₘ 3 ::ₘ 0) (4 ::ₘ 4 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 3
    [320, 2121, 301, 3223, 2313, 112] [33, 32, 31, 30, 23, 22, 21, 12, 11, 2, 1, 0]
    [33, 32, 31, 30, 23, 22, 21, 12, 11, 2, 1, 0] [33, 23, 32, 22, 12, 2, 31, 21, 11, 1, 30, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem earlyFour : T 3 2 3 2 (2 ::ₘ 4 ::ₘ 0) (4 ::ₘ 4 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 3
    [220, 3121, 201, 2323, 3213, 112] [33, 32, 31, 23, 22, 21, 20, 12, 11, 2, 1, 0]
    [33, 32, 31, 23, 22, 21, 20, 12, 11, 2, 1, 0] [33, 23, 32, 22, 12, 2, 31, 21, 11, 1, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem second3 : T 4 2 3 4 (2 ::ₘ 3 ::ₘ 0) (2 ::ₘ 4 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 3
    [321, 2120, 310, 3223, 2303, 102] [33, 32, 31, 30, 23, 22, 20, 12, 10, 2, 1, 0]
    [33, 32, 31, 30, 23, 22, 20, 12, 10, 2, 1, 0] [33, 23, 32, 22, 12, 2, 31, 1, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem second4 : T 3 2 3 4 (2 ::ₘ 4 ::ₘ 0) (2 ::ₘ 4 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 3
    [221, 3120, 210, 2323, 3203, 102] [33, 32, 30, 23, 22, 21, 20, 12, 10, 2, 1, 0]
    [33, 32, 30, 23, 22, 21, 20, 12, 10, 2, 1, 0] [33, 23, 32, 22, 12, 2, 21, 1, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem pair2 : T 4 1 2 3 (0) (2 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 1 2
    [110, 110, 1102] [12, 11, 10, 1, 0]
    [12, 11, 10, 1, 0] [12, 11, 1, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem pairX : T 4 1 0 3 (2 ::ₘ 0) (2 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 1 2
    [110, 110, 1102] [12, 11, 10, 1, 0]
    [12, 11, 10, 1, 0] [12, 11, 1, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem square : T 3 2 3 3 (2 ::ₘ 0) (3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 2
    [1201, 1010, 2002, 2021] [22, 21, 20, 11, 10, 2, 1, 0]
    [22, 21, 20, 11, 10, 2, 1, 0] [22, 2, 21, 11, 1, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem doubled : T 3 2 3 0 (2 ::ₘ 0) (3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 2
    [1201, 1010, 2002, 2021] [22, 21, 20, 11, 10, 2, 1, 0]
    [22, 21, 20, 11, 10, 2, 1, 0] [22, 2, 21, 11, 1, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem triple2 : T 3 2 3 2 (0) (2 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 1 2
    [102, 121, 110] [12, 11, 10, 2, 1, 0]
    [12, 11, 10, 2, 1, 0] [12, 2, 11, 1, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem triple : T 3 2 3 0 (0) (2 ::ₘ 2 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 1 2
    [1002, 1021, 1010] [12, 11, 10, 2, 1, 0]
    [12, 11, 10, 2, 1, 0] [12, 2, 11, 1, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem pocket : T 5 1 3 2 (2 ::ₘ 0) (3 ::ₘ 4 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 3
    [1021, 1212, 220, 201, 2223] [23, 22, 21, 20, 12, 11, 2, 1, 0]
    [23, 22, 21, 20, 12, 11, 2, 1, 0] [23, 22, 12, 2, 21, 11, 1, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
theorem faces {J : Multiset ℕ} (h : ∀ j ∈ J, 2 ≤ j) (k : ∀ j ∈ J, j ≤ 4) :
    J = Multiset.replicate (J.count 2) 2 + Multiset.replicate (J.count 3) 3 +
      Multiset.replicate (J.count 4) 4 := by
  induction J using Multiset.induction_on with
  | empty => simp
  | @cons i J ih =>
    have a := h i (Multiset.mem_cons_self _ _)
    have b := k i (Multiset.mem_cons_self _ _)
    have q := ih (fun j e => h j (Multiset.mem_cons_of_mem e))
      (fun j e => k j (Multiset.mem_cons_of_mem e))
    interval_cases i <;> simp [Multiset.replicate_succ,← q]

include hw hW hO hP hT in
set_option maxHeartbeats 3200000 in
theorem assemble
    (c1 : ∀ y (I J : Multiset ℕ), (∀ i ∈ I, 2 ≤ i) → 3 ∉ I → 4 ∉ I →
    (∃ i ∈ I, 7 ≤ i) → I.sum = 4*I.card+3 →
    y ::ₘ J = 2 ::ₘ Multiset.replicate (I.card+1) 4 → y=2 ∨ y=4 → P 3 y I J)
    (c2 : ∀ x y (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    2 ≤ x → 2 ≤ y → (∀ a ∈ I, 2 ≤ a) → (∀ b ∈ J, 2 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → y + J.sum = x + I.sum →
    2 ∈ x ::ₘ I → 2 ∈ y ::ₘ J → (∀ j ∈ y ::ₘ J, j ≤ 4) → 4 ∈ y ::ₘ J →
    (x = 3 ∨ y = 3) → (∀ i ∈ x ::ₘ I, i ≤ 6) → P x y I J)
    {x y : ℕ} {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hx : 2 ≤ x) (hy : 2 ≤ y) (hi : ∀ a ∈ I, 2 ≤ a) (hj : ∀ b ∈ J, 2 ≤ b)
    (sx : x + I.sum = 2*(I.card + J.card + 2)) (sy : y + J.sum = x + I.sum)
    (cx : 2 ∈ x ::ₘ I) (cy : 2 ∈ y ::ₘ J) (m : ∀ z ∈ y ::ₘ J, z ≤ 4)
    (d : 4 ∈ y ::ₘ J) (h : x=3 ∨ y=3) : P x y I J := by
  by_cases l : ∀ i ∈ x ::ₘ I, i ≤ 6
  · exact c2 x y I J ih hx hy hi hj sx sy cx cy m d h l
  push Not at l
  have i1 : ∀ i ∈ I, 1 ≤ i := fun i h => Nat.le_trans (by decide) (hi i h)
  have j1 : ∀ j ∈ J, 1 ≤ j := fun j h => Nat.le_trans (by decide) (hj j h)
  have ky := m y (Multiset.mem_cons_self _ _)
  have q := faces hj (fun j e => m j (Multiset.mem_cons_of_mem e))
  have u := congrArg Multiset.sum q
  have v := congrArg Multiset.card q
  simp [Multiset.sum_replicate] at u v
  have ce := Multiset.count_pos.mpr cy
  have de := Multiset.count_pos.mpr d
  by_cases y3 : y=3
  · subst y
    have jc : 1 ≤ J.count 2 := by simp at ce; omega
    have je : 1 ≤ J.count 4 := by simp at de; omega
    have jd : 1 ≤ J.count 3 := by omega
    by_cases big : 6 ≤ x
    · have tc := Multiset.count_pos.mpr ((Multiset.mem_cons.mp cx).resolve_left (by omega))
      exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
      (pairX @wt @hw @W @hW T hT)) ⟨by simpa using Multiset.count_pos.mp tc,by rw [if_pos rfl]; omega⟩ (pay (stock (a:=4) (stock (a:=2) (Multiset.zero_le _) jc (by decide)) je (by decide)) (by decide) (by decide)) (by decide)
    obtain ⟨i,he,w⟩ := l
    have mx : ∃ i ∈ I, 7 ≤ i := ⟨i,(Multiset.mem_cons.mp he).resolve_left (by omega),w⟩
    by_cases xx : x=2
    · subst x
      exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
      (pair2 @wt @hw @W @hW T hT)) (fit mx (Multiset.zero_le _) (by simp) (by decide) (by decide)) (pay (stock (a:=4) (stock (a:=2) (Multiset.zero_le _) jc (by decide)) je (by decide)) (by decide) (by decide)) (by decide)
    have tc := Multiset.count_pos.mpr ((Multiset.mem_cons.mp cx).resolve_left (by omega))
    rcases show x=3 ∨ x=4 ∨ x=5 by omega with rfl|rfl|rfl
    · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
      (square @wt @hw @W @hW T hT)) (fit mx (stock (a:=2) (Multiset.zero_le _) tc (by decide)) (by simp) (by decide) (by decide)) (pay (stock (a:=4) (stock (a:=3) (Multiset.zero_le _) jd (by decide)) je (by decide)) (by decide) (by decide)) (by decide)
    · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
      (when4 @wt @hw @W @hW T hT)) (fit mx (stock (a:=2) (Multiset.zero_le _) tc (by decide)) (by simp) (by decide) (by decide)) (pay (stock (a:=4) (stock (a:=2) (stock (a:=3) (Multiset.zero_le _) jd (by decide)) jc (by decide)) je (by decide)) (by decide) (by decide)) (by decide)
    · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
      (when5 @wt @hw @W @hW T hT)) (fit mx (stock (a:=2) (Multiset.zero_le _) tc (by decide)) (by simp) (by decide) (by decide)) (pay (stock (a:=3) (stock (a:=2) (stock (a:=4) (Multiset.zero_le _) je (by decide)) jc (by decide)) jd (by decide)) (by decide) (by decide)) (by decide)
  obtain rfl : x=3 := h.resolve_right y3
  obtain ⟨i,he,w⟩ := l
  have mx : ∃ i ∈ I, 7 ≤ i := ⟨i,(Multiset.mem_cons.mp he).resolve_left (by omega),w⟩
  have c := (Multiset.mem_cons.mp cx).resolve_left (by decide)
  have tc := Multiset.count_pos.mpr c
  have size : 2 ≤ I.card := by
    obtain ⟨z,hz,hz'⟩ := mx
    obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem c
    have := Multiset.card_pos_iff_exists_mem.mpr ⟨z,(Multiset.mem_cons.mp hz).resolve_left (by omega)⟩
    rw [Multiset.card_cons]
    omega
  rcases show y=2 ∨ y=4 by omega with rfl|rfl
  · have je : 1 ≤ J.count 4 := by simp at de; omega
    by_cases jc : 1 ≤ J.count 2
    · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
      (triple2 @wt @hw @W @hW T hT)) (fit mx (Multiset.zero_le _) (by simp) (by decide) (by decide)) (pay (stock (a:=4) (stock (a:=2) (Multiset.zero_le _) jc (by decide)) je (by decide)) (by decide) (by decide)) (by decide)
    by_cases th : 1 ≤ J.count 3
    · have jd : 2 ≤ J.count 3 := by omega
      exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
      (pocket @wt @hw @W @hW T hT)) (fit mx (stock (a:=2) (Multiset.zero_le _) tc (by decide)) (by simp) (by decide) (by decide)) (pay (stock (a:=3) (stock (a:=3) (stock (a:=4) (Multiset.zero_le _) je (by decide)) jd (by decide)) jd (by decide)) (by decide) (by decide)) (by decide)
    have j : J.count 4 = I.card+1 := by omega
    have je : 3 ≤ J.count 4 := by omega
    by_cases low : 3 ∈ I
    · have low := Multiset.count_pos.mpr low
      exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
      (early3 @wt @hw @W @hW T hT)) (fit mx (stock (a:=2) (stock (a:=3) (Multiset.zero_le _) low (by decide)) tc (by decide)) (by simp) (by decide) (by decide)) (pay (stock (a:=4) (stock (a:=4) (stock (a:=4) (Multiset.zero_le _) je (by decide)) je (by decide)) je (by decide)) (by decide) (by decide)) (by decide)
    by_cases low' : 4 ∈ I
    · have low := Multiset.count_pos.mpr low'
      exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
      (earlyFour @wt @hw @W @hW T hT)) (fit mx (stock (a:=2) (stock (a:=4) (Multiset.zero_le _) low (by decide)) tc (by decide)) (by simp) (by decide) (by decide)) (pay (stock (a:=4) (stock (a:=4) (stock (a:=4) (Multiset.zero_le _) je (by decide)) je (by decide)) je (by decide)) (by decide) (by decide)) (by decide)
    exact c1 2 I J hi low low' mx (by omega)
      (by simpa [show J.count 2 = 0 by omega,show J.count 3 = 0 by omega,j] using congrArg (Multiset.cons 2) q)
      (Or.inl rfl)
  · have jc : 1 ≤ J.count 2 := by simp at ce; omega
    by_cases cc : 2 ≤ J.count 2
    · have jc := cc
      exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
      (triple @wt @hw @W @hW T hT)) (fit mx (Multiset.zero_le _) (by simp) (by decide) (by decide)) ⟨(stock (a:=2) (stock (a:=2) (Multiset.zero_le _) jc (by decide)) jc (by decide)),by rw [if_pos rfl]⟩ (by decide)
    by_cases tt : 1 ≤ J.count 3
    · have jd : 2 ≤ J.count 3 := by omega
      exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
      (doubled @wt @hw @W @hW T hT)) (fit mx (stock (a:=2) (Multiset.zero_le _) tc (by decide)) (by simp) (by decide) (by decide)) ⟨(stock (a:=3) (stock (a:=3) (Multiset.zero_le _) jd (by decide)) jd (by decide)),by rw [if_pos rfl]⟩ (by decide)
    have j : J.count 4 = I.card := by omega
    have je : 2 ≤ J.count 4 := by omega
    by_cases low : 3 ∈ I
    · have low := Multiset.count_pos.mpr low
      exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
      (second3 @wt @hw @W @hW T hT)) (fit mx (stock (a:=2) (stock (a:=3) (Multiset.zero_le _) low (by decide)) tc (by decide)) (by simp) (by decide) (by decide)) (pay (stock (a:=4) (stock (a:=2) (stock (a:=4) (Multiset.zero_le _) je (by decide)) jc (by decide)) je (by decide)) (by decide) (by decide)) (by decide)
    by_cases low' : 4 ∈ I
    · have low := Multiset.count_pos.mpr low'
      exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
      (second4 @wt @hw @W @hW T hT)) (fit mx (stock (a:=2) (stock (a:=4) (Multiset.zero_le _) low (by decide)) tc (by decide)) (by simp) (by decide) (by decide)) (pay (stock (a:=4) (stock (a:=2) (stock (a:=4) (Multiset.zero_le _) je (by decide)) jc (by decide)) je (by decide)) (by decide) (by decide)) (by decide)
    exact c1 4 I J hi low low' mx (by omega)
      (by simpa [show J.count 2 = 1 by omega,show J.count 3 = 0 by omega,j,
        Multiset.replicate_succ,Multiset.cons_swap] using congrArg (Multiset.cons 4) q)
      (Or.inr rfl)

end

theorem main : H1 → H2 → OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro c1 c2 x y I J ih hx hy hi hj sx sy cx cy m d h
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
  exact assemble @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
    P (by intros; rfl) T (by intros; rfl)
    c1 c2 ih hx hy hi hj sx sy cx cy m d h

end OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
