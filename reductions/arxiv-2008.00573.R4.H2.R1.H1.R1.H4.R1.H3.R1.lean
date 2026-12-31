import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1

/-!
# The simultaneous leaf step

Split the ordered marks into the cases of maximum at most three
on one side, smaller mixed degrees and one very large maximum.
A digon gives contact for two twos when both maxima reach four.
Four further spheres handle the case when both maxima reach six.

Uses the ancestor gluing theorem and reader of gp4 and gp11,
extending the marked predicate of xa1.
-/
namespace OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H3_R1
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
  ∀ x y (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    2 ≤ x → 2 ≤ y → (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 1 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → y + J.sum = x + I.sum →
    1 ∈ I → 1 ∈ J → (∀ b ∈ y ::ₘ J, b ≤ 3) →
    ((x = 2 ∧ y ≤ 5) ∨ (y = 2 ∧ x ≤ 5) ∨ (x = 3 ∧ y = 3)) → P x y I J

def H2 : Prop :=
  let P := fun (x y : ℕ) (I J : Multiset ℕ) =>
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let A := fun (a : Bool → V) i => (if a false=i then 1 else 0) + (if a true=i then 1 else 0)
    let B := fun (a : Bool → F) i => (if a false=i then 1 else 0) + (if a true=i then 1 else 0)
    let d := fun u => (L.map fun r => A r.1 u).sum
    let t := fun v => (L.map fun r => B r.2 v).sum
    univ.val.map d=x ::ₘ I ∧ univ.val.map t=y ::ₘ J ∧ d i=x ∧ t j=y ∧ C i j ∧
    ((∀ i j, Even (L.map fun r => A r.1 i * B r.2 j).sum) ∧
    (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false)=z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j=z i k) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b)=z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j=z k j) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c)=z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j=z k l)) ∧
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a)=g a) ∧
      ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a
  ∀ x y (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum=2*(K.card + L.card + 2) → v + L.sum=u + K.sum → P u v K L) →
    2 ≤ x → 2 ≤ y → (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 1 ≤ b) →
    x + I.sum=2*(I.card + J.card + 2) → y + J.sum=x + I.sum →
    1 ∈ I → 1 ∈ J → (∃ a ∈ x ::ₘ I, 4 ≤ a) → (∃ b ∈ y ::ₘ J, 4 ≤ b) →
    (∀ a ∈ x ::ₘ I, a ≤ 7) → (∀ b ∈ y ::ₘ J, b ≤ 7) →
    ((∀ a ∈ x ::ₘ I, a ≤ 5) ∨ (∀ b ∈ y ::ₘ J, b ≤ 5)) →
    ((x=2 ∧ 3 ≤ y ∧ y ≤ 5) ∨ (x=3 ∧ y=3)) → P x y I J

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
  ∀ x y (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    2 ≤ x → 2 ≤ y → (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 1 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → y + J.sum = x + I.sum →
    1 ∈ I → 1 ∈ J → (∃ a ∈ I, 8 ≤ a) → (∃ b ∈ y ::ₘ J, 4 ≤ b) →
    ((x = 2 ∧ 3 ≤ y ∧ y ≤ 5) ∨ (y = 2 ∧ 3 ≤ x ∧ x ≤ 5) ∨ (x = 3 ∧ y = 3)) → P x y I J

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
theorem d23 : T 4 2 2 3 (0) (1 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 1 2
    [120, 102, 1101] [12, 11, 10, 2, 0]
    [12, 11, 10, 2, 0] [12, 2, 11, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem d24 : T 3 2 2 4 (1 ::ₘ 0) (0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 1
    [1200, 210, 201] [21, 10, 20, 1, 0]
    [21, 20, 10, 1, 0] [21, 1, 10, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem d25 : T 3 1 2 5 (1 ::ₘ 0) (0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 1
    [1000, 200, 2201] [21, 20, 10, 0]
    [21, 20, 10, 0] [21, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem d33 : T 4 4 3 3 (1 ::ₘ 0) (1 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 2
    [1022, 220, 202, 2201] [22, 21, 20, 12, 2, 0]
    [22, 21, 20, 12, 2, 0] [22, 12, 2, 21, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

theorem costs {x a : ℕ} {A I : Multiset ℕ}
    (m : ∃ i ∈ I, a+2 ≤ i) (h : A ≤ I) (l : ∀ i ∈ A, i ≤ 1) (b : x ≠ 0) :
    A ≤ I ∧ (if x = 0 then a+2 ≤ x else x=x ∧ ∃ i ∈ I-A, a+2 ≤ i) := by
  obtain ⟨i,hi,p⟩ := m
  rw [if_neg b]
  refine ⟨h,rfl,i,Multiset.count_pos.mp ?_,p⟩
  rw [Multiset.count_sub,Multiset.count_eq_zero_of_notMem (s:=A) (a:=i)
    (by intro e; have := l i e;omega)]
  simpa using Multiset.count_pos.mpr hi

theorem rich {x a : ℕ} {I : Multiset ℕ}
    (m : ∃ i ∈ I, 6 ≤ i) (h : 1 ∈ I) (u : a ≤ 4) (b : x ≠ 0) :
    (1 ::ₘ 0 : Multiset ℕ) ≤ I ∧
      (if x = 0 then a+2 ≤ x else x=x ∧ ∃ i ∈ I-(1 ::ₘ 0), a+2 ≤ i) := by
  obtain ⟨i,hi,p⟩ := m
  exact costs ⟨i,hi,by omega⟩ (by simpa using h) (by simp) b

include hw hW hO hP hT in
theorem middle {x y : ℕ} {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hx : 2 ≤ x) (hy : 2 ≤ y) (hi : ∀ a ∈ I, 1 ≤ a) (hj : ∀ b ∈ J, 1 ≤ b)
    (sx : x + I.sum = 2*(I.card + J.card + 2)) (sy : y + J.sum = x + I.sum)
    (one : 1 ∈ I) (two : 1 ∈ J) (mx : ∃ i ∈ I, 6 ≤ i) (my : ∃ j ∈ J, 6 ≤ j)
    (h : (x=2 ∧ 3≤y ∧ y≤5) ∨ (x=3 ∧ y=3)) : P x y I J := by
  rcases h with ⟨rfl,l,r⟩|⟨rfl,rfl⟩
  · rcases show y=3 ∨ y=4 ∨ y=5 by omega with rfl|rfl|rfl
    · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (d23 @wt @hw @W @hW T hT)) (costs mx (by simp) (by simp) (by decide))
        (rich my two (by decide) (by decide)) (by decide)
    · obtain ⟨j,hj',p⟩ := my
      exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (d24 @wt @hw @W @hW T hT)) (rich mx one (by decide) (by decide))
        (costs ⟨j,hj',by omega⟩ (by simp) (by simp) (by decide)) (by decide)
    · obtain ⟨j,hj',p⟩ := my
      exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (d25 @wt @hw @W @hW T hT)) (rich mx one (by decide) (by decide))
        (costs ⟨j,hj',by omega⟩ (by simp) (by simp) (by decide)) (by decide)
  · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (d33 @wt @hw @W @hW T hT)) (rich mx one (by decide) (by decide))
      (rich my two (by decide) (by decide)) (by decide)

include hw hW hO hP hT in
theorem assemble (flip : ∀ x y I J, P x y I J → P y x J I)
    (c1 : ∀ x y (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    2 ≤ x → 2 ≤ y → (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 1 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → y + J.sum = x + I.sum →
    1 ∈ I → 1 ∈ J → (∀ b ∈ y ::ₘ J, b ≤ 3) →
    ((x = 2 ∧ y ≤ 5) ∨ (y = 2 ∧ x ≤ 5) ∨ (x = 3 ∧ y = 3)) → P x y I J)
    (c2 : ∀ x y (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    2 ≤ x → 2 ≤ y → (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 1 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → y + J.sum = x + I.sum →
    1 ∈ I → 1 ∈ J → (∃ a ∈ x ::ₘ I, 4 ≤ a) → (∃ b ∈ y ::ₘ J, 4 ≤ b) →
    (∀ a ∈ x ::ₘ I, a ≤ 7) → (∀ b ∈ y ::ₘ J, b ≤ 7) →
    ((∀ a ∈ x ::ₘ I, a ≤ 5) ∨ (∀ b ∈ y ::ₘ J, b ≤ 5)) →
    ((x = 2 ∧ 3 ≤ y ∧ y ≤ 5) ∨ (x = 3 ∧ y = 3)) → P x y I J)
    (c3 : ∀ x y (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    2 ≤ x → 2 ≤ y → (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 1 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → y + J.sum = x + I.sum →
    1 ∈ I → 1 ∈ J → (∃ a ∈ I, 8 ≤ a) → (∃ b ∈ y ::ₘ J, 4 ≤ b) →
    ((x = 2 ∧ 3 ≤ y ∧ y ≤ 5) ∨ (y = 2 ∧ 3 ≤ x ∧ x ≤ 5) ∨ (x = 3 ∧ y = 3)) → P x y I J)
    {x y : ℕ} {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hx : 2 ≤ x) (hy : 2 ≤ y) (hi : ∀ a ∈ I, 1 ≤ a) (hj : ∀ b ∈ J, 1 ≤ b)
    (sx : x + I.sum = 2*(I.card + J.card + 2)) (sy : y + J.sum = x + I.sum)
    (one : 1 ∈ I) (two : 1 ∈ J) (le : x ≤ y)
    (h : (x=2 ∧ y≤5) ∨ (x=3 ∧ y=3)) : P x y I J := by

  by_cases u : ∀ a ∈ x ::ₘ I, a ≤ 3
  · exact flip _ _ _ _ (c1 y x J I (by rwa [add_comm]) hy hx hj hi (by omega) sy.symm
      two one u (by omega))
  by_cases v : ∀ b ∈ y ::ₘ J, b ≤ 3
  · exact c1 x y I J ih hx hy hi hj sx sy one two v (by omega)
  push Not at u v
  by_cases z : y=2
  · obtain rfl : x=2 := by omega
    subst y
    exact OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1.parallel @wt @hw @W @hW @O @hO P hP T hT ih hx hy hi hj sx sy
      (by simp) (by simp) (by decide) (by decide) u v
  have h' : (x=2 ∧ 3≤y ∧ y≤5) ∨ (x=3 ∧ y=3) := by omega
  by_cases m : ∀ a ∈ x ::ₘ I, a ≤ 7
  case neg =>
    push Not at m
    obtain ⟨i,hi',p⟩ := m
    exact c3 x y I J ih hx hy hi hj sx sy one two
      ⟨i,(Multiset.mem_cons.mp hi').resolve_left (by omega),p⟩ v (by omega)
  by_cases n : ∀ b ∈ y ::ₘ J, b ≤ 7
  case neg =>
    push Not at n
    obtain ⟨j,hj',p⟩ := n
    exact flip _ _ _ _ (c3 y x J I (by rwa [add_comm]) hy hx hj hi (by omega) sy.symm two one
      ⟨j,(Multiset.mem_cons.mp hj').resolve_left (by omega),p⟩ u (by omega))
  by_cases f : (∀ a ∈ x ::ₘ I, a ≤ 5) ∨ (∀ b ∈ y ::ₘ J, b ≤ 5)
  · exact c2 x y I J ih hx hy hi hj sx sy one two u v m n f h'
  push Not at f
  obtain ⟨⟨i,hi',p⟩,j,hj',q⟩ := f
  exact middle @wt @hw @W @hW @O @hO P hP T hT ih hx hy hi hj sx sy one two
    ⟨i,(Multiset.mem_cons.mp hi').resolve_left (by omega),p⟩
    ⟨j,(Multiset.mem_cons.mp hj').resolve_left (by omega),q⟩ h'

end

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1.H3 := by
  intro c1 c2 c3 x y I J ih hx hy hi hj sx sy one two le h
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
    (OMA.R_arxiv_2008_00573_R4_H2_R1.flipP @wt @W (by intros; rfl) @O (by intros; rfl) P (by intros; rfl))
    c1 c2 c3 ih hx hy hi hj sx sy one two le h

end OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H3_R1
