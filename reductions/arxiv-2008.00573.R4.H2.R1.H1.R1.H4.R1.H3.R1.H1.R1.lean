import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H3_R1

/-!
# The small faces in the simultaneous leaf case

The opposite degrees average at least six. A spare high vertex
and the monogon give four explicit insertions to make a specified
digon incident to a vertex of degree two through five. This leaves
the cases of a triangle mark and of two bounded mixed families.

Uses the ancestor insertion lemma and reader of gp4 and gp11,
extending xa1's marked formulation.
-/
namespace OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
open Finset OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1.ExtendedGlue OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H3_R1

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
  ∀ x (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    2 ≤ x → (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 1 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → 3 + J.sum = x + I.sum →
    1 ∈ I → 1 ∈ J → (∀ b ∈ J, b ≤ 3) → x ≤ 3 → P x 3 I J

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
  ∀ (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 1 ≤ b) →
    3 + I.sum = 2*(I.card + J.card + 2) → 2 + J.sum = 3 + I.sum →
    1 ∈ I → 1 ∈ J → (∀ b ∈ J, b ≤ 3) → (∀ a ∈ I, a ≤ 8) → P 3 2 I J

def H3 : Prop :=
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
  ∀ (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 1 ≤ b) →
    4 + I.sum = 2*(I.card + J.card + 2) → 2 + J.sum = 4 + I.sum →
    1 ∈ I → 1 ∈ J → (∀ b ∈ J, b ≤ 3) → (∀ a ∈ I, a ≤ 12) → P 4 2 I J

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
theorem pullTwo : T 4 1 2 2 (0) (3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 1 2
    [1112, 1010, 1001] [12, 11, 10, 1, 0]
    [12, 11, 10, 1, 0] [12, 11, 1, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem pullThree : T 7 1 3 2 (0) (1 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 1 4
    [1124, 1023, 1131, 1030, 1002] [14, 11, 13, 12, 10, 3, 2, 0]
    [14, 11, 13, 12, 10, 3, 2, 0] [14, 13, 3, 12, 2, 11, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem pullFour : T 11 1 4 2 (1 ::ₘ 0) (1 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 6
    [2226, 2023, 2231, 2034, 2245, 2155, 2040, 2002] [26, 15, 25, 24, 21, 23, 22, 20, 4, 3, 2, 0]
    [26, 25, 24, 21, 23, 22, 20, 15, 4, 3, 2, 0] [26, 25, 15, 24, 4, 23, 3, 22, 2, 21, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem pullFive : T 5 1 5 2 (0) (1 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 1 4
    [1124, 1023, 1030, 1002, 31] [14, 13, 12, 10, 1, 3, 2, 0]
    [14, 13, 12, 10, 1, 3, 2, 0] [14, 13, 3, 12, 2, 1, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

theorem sumFaces {J : Multiset ℕ} (h : ∀ j ∈ J, j ≤ 3) :
    J.sum ≤ 2*J.card + J.count 3 := by
  induction J using Multiset.induction_on with
  | empty => simp
  | @cons j J ih =>
    have l := h j (Multiset.mem_cons_self _ _)
    have k := ih (fun i e => h i (Multiset.mem_cons_of_mem e))
    rw [Multiset.sum_cons,Multiset.card_cons,Multiset.count_cons]
    split <;> omega

theorem upper {I : Multiset ℕ} {n : ℕ} (h : ∀ i ∈ I, i ≤ n) : I.sum ≤ n*I.card := by
  induction I using Multiset.induction_on with
  | empty => simp
  | @cons a K ih =>
    have := h a (Multiset.mem_cons_self _ _)
    have := ih (fun i g => h i (Multiset.mem_cons_of_mem g))
    rw [Multiset.sum_cons,Multiset.card_cons,Nat.mul_add,Nat.mul_one]
    omega

theorem high {x y : ℕ} {I J : Multiset ℕ} (lx : x ≤ 5) (ly : y ≤ 3)
    (sx : x+I.sum = 2*(I.card+J.card+2)) (sy : y+J.sum = x+I.sum)
    (h : ∀ j ∈ J, j ≤ 3) : ∃ i ∈ I, 7 ≤ i := by
  have s := upper h
  by_contra hn
  have b : ∀ i ∈ I, i ≤ 6 := by
    intro i hi
    by_contra g
    exact hn ⟨i,hi,by omega⟩
  have := upper b
  omega

theorem atLeastTwo {I : Multiset ℕ} (one : 1 ∈ I) (m : ∃ i ∈ I, 7 ≤ i) :
    2 ≤ I.card := by
  obtain ⟨i,hi,h⟩ := m
  obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem one
  have := Multiset.card_pos_iff_exists_mem.mpr ⟨i,(Multiset.mem_cons.mp hi).resolve_left (by omega)⟩
  rw [Multiset.card_cons]
  omega

theorem stock3 {J : Multiset ℕ} {A : Multiset ℕ} (two : 1 ∈ J)
    (c : 5 ≤ J.count 3) (b : ∀ i ∈ A, i = 1 ∨ i = 3)
    (u : A.count 1 ≤ 1) (v : A.count 3 ≤ 4) :
    A ≤ J ∧ (if (2:ℕ) = 0 then 1+2 ≤ 2 else 2=2 ∧ ∃ j ∈ J-A, 1+2 ≤ j) := by
  rw [if_neg (by decide : (2:ℕ) ≠ 0)]
  refine ⟨Multiset.le_iff_count.mpr ?_,rfl,3,Multiset.count_pos.mp ?_,by decide⟩
  · intro i
    by_cases h : i ∈ A
    · have := Multiset.count_pos.mpr two
      rcases b i h with rfl|rfl <;> omega
    · simp [Multiset.count_eq_zero_of_notMem h]
  · rw [Multiset.count_sub]
    omega

include hw hW hO hP hT in
set_option maxHeartbeats 1800000 in
theorem assemble (c1 : ∀ x (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    2 ≤ x → (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 1 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → 3 + J.sum = x + I.sum →
    1 ∈ I → 1 ∈ J → (∀ b ∈ J, b ≤ 3) → x ≤ 3 → P x 3 I J)
    (c2 : ∀ (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 1 ≤ b) →
    3 + I.sum = 2*(I.card + J.card + 2) → 2 + J.sum = 3 + I.sum →
    1 ∈ I → 1 ∈ J → (∀ b ∈ J, b ≤ 3) → (∀ a ∈ I, a ≤ 8) → P 3 2 I J)
    (c3 : ∀ (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 1 ≤ b) →
    4 + I.sum = 2*(I.card + J.card + 2) → 2 + J.sum = 4 + I.sum →
    1 ∈ I → 1 ∈ J → (∀ b ∈ J, b ≤ 3) → (∀ a ∈ I, a ≤ 12) → P 4 2 I J)
    {x y : ℕ} {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hx : 2 ≤ x) (hy : 2 ≤ y) (hi : ∀ a ∈ I, 1 ≤ a) (hj : ∀ b ∈ J, 1 ≤ b)
    (sx : x + I.sum = 2*(I.card + J.card + 2)) (sy : y + J.sum = x + I.sum)
    (one : 1 ∈ I) (two : 1 ∈ J) (my : ∀ j ∈ y ::ₘ J, j ≤ 3)
    (h : (x=2 ∧ y≤5) ∨ (y=2 ∧ x≤5) ∨ (x=3 ∧ y=3)) : P x y I J := by
  have hJ : ∀ j ∈ J, j ≤ 3 := fun j e => my j (Multiset.mem_cons_of_mem e)
  have b := my y (Multiset.mem_cons_self _ _)
  by_cases e : y=3
  · subst y
    exact c1 x I J ih hx hi hj sx sy one two hJ (by omega)
  obtain rfl : y=2 := by omega
  have m := high (x:=x) (y:=2) (by omega) (by decide) sx sy hJ
  have c : 5 ≤ J.count 3 := by
    have := sumFaces hJ
    have := atLeastTwo one m
    omega
  rcases show x=2 ∨ x=3 ∨ x=4 ∨ x=5 by omega with rfl|rfl|rfl|rfl
  · obtain ⟨i,hi',l⟩ := m
    exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (pullTwo @wt @hw @W @hW T hT)) (costs ⟨i,hi',by omega⟩ (by simp) (by simp) (by decide))
      (stock3 two c (by simp) (by decide) (by decide)) (by decide)
  · by_cases q : ∀ i ∈ I, i ≤ 8
    · exact c2 I J ih hi hj sx sy one two hJ q
    push Not at q
    exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (pullThree @wt @hw @W @hW T hT)) (costs q (by simp) (by simp) (by decide))
      (stock3 two c (by simp) (by decide) (by decide)) (by decide)
  · by_cases q : ∀ i ∈ I, i ≤ 12
    · exact c3 I J ih hi hj sx sy one two hJ q
    push Not at q
    exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (pullFour @wt @hw @W @hW T hT)) (costs q (by simpa using one) (by simp) (by decide))
      (stock3 two c (by simp) (by decide) (by decide)) (by decide)
  · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (pullFive @wt @hw @W @hW T hT)) (costs m (by simp) (by simp) (by decide))
      (stock3 two c (by simp) (by decide) (by decide)) (by decide)

end

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro c1 c2 c3 x y I J ih hx hy hi hj sx sy one two my h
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
    c1 c2 c3 ih hx hy hi hj sx sy one two my h

end OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
