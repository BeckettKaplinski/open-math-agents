import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H4_R1

/-!
# A marked digon, a leaf and otherwise small faces

With a marked three the presence of a leaf bounds every
vertex degree by nine after sphere insertions. Spare digons,
fours and pairs of fives give further spheres. A marked four
can be paired with a spare three, or with a spare two if the
maximum reaches eight. At a marked five eliminate monogons and
sevens, then distinguish small and large maximum vertex degree.

Uses xa1's marked formulation and the ancestor sphere reader and
gluing results by gp4 and gp11.
-/
namespace OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1
open Finset OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1.ExtendedGlue OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H4_R1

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
  ∀ (I J : Multiset ℕ),
    (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 1 ≤ b) →
    3 + I.sum = 2*(I.card + J.card + 2) → 2 + J.sum = 3 + I.sum →
    (1 ∈ I ∨ 1 ∈ J) → (∀ j ∈ J, j=1 ∨ j=3) → (∀ i ∈ I, i ≤ 9) →
    4 ∉ I → ((∃ i ∈ I, 8 ≤ i) → 3 ∉ I) →
    I.count 5 ≤ 1 → (9 ∈ I → 1 ∉ J) → P 3 2 I J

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
    4 + I.sum = 2*(I.card + J.card + 2) → 2 + J.sum = 4 + I.sum →
    (1 ∈ I ∨ 1 ∈ J) → (∀ j ∈ J, j ≤ 3) → 3 ∉ I →
    ((∃ i ∈ I, 8 ≤ i) → 2 ∉ I) → P 4 2 I J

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
    5 + I.sum = 2*(I.card + J.card + 2) → 2 + J.sum = 5 + I.sum →
    1 ∈ I → 1 ∉ J → (∀ j ∈ J, j ≤ 3) → 7 ∉ I → (∀ i ∈ I, i ≤ 9) → P 5 2 I J

def H4 : Prop :=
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
    5 + I.sum = 2*(I.card + J.card + 2) → 2 + J.sum = 5 + I.sum →
    1 ∈ I → 1 ∉ J → (∀ j ∈ J, j ≤ 3) → 7 ∉ I → (∃ i ∈ I, 10 ≤ i) → P 5 2 I J

theorem fit {I A : Multiset ℕ} {n a x : ℕ}
    (m : ∃ z ∈ I, n ≤ z) (l : A ≤ I) (u : ∀ i ∈ A, i ≤ 6)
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
theorem twinD : T 5 1 3 2 (0) (2 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 1 3
    [1123, 1020, 1001, 1012] [13, 12, 11, 10, 2, 1, 0]
    [13, 12, 11, 10, 2, 1, 0] [13, 12, 2, 11, 1, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem spareD : T 6 1 3 2 (3 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 4
    [2214, 2112, 2020, 2003, 2131, 1032] [24, 23, 22, 21, 20, 13, 11, 12, 3, 2, 0]
    [24, 23, 21, 22, 20, 13, 12, 11, 3, 2, 0] [24, 23, 13, 3, 22, 12, 2, 21, 11, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem spareE : T 5 1 3 2 (4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 4
    [2214, 2112, 2023, 2131, 1030, 1002] [24, 23, 22, 21, 13, 11, 12, 10, 3, 2, 0]
    [24, 23, 22, 21, 13, 11, 12, 10, 3, 2, 0] [24, 23, 13, 3, 22, 12, 2, 21, 11, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem twinsF : T 5 1 3 2 (5 ::ₘ 5 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 6
    [3316, 3112, 3223, 3131, 1234, 1045, 1252, 2050, 2004] [36, 33, 32, 31, 25, 24, 23, 22, 20, 15, 12, 11, 13, 14, 5, 4, 0]
    [36, 33, 32, 31, 25, 22, 23, 24, 20, 15, 14, 13, 12, 11, 5, 4, 0] [36, 25, 15, 5, 24, 14, 4, 33, 23, 13, 32, 22, 12, 31, 11, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem tip : T 7 1 3 2 (0) (1 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 1 4
    [1124, 1023, 1131, 1030, 1002] [14, 11, 13, 12, 10, 3, 2, 0]
    [14, 11, 13, 12, 10, 3, 2, 0] [14, 13, 3, 12, 2, 11, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem twig : T 8 1 3 2 (1 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 4
    [2214, 2012, 2223, 2133, 2020, 2001] [24, 13, 23, 22, 21, 20, 2, 1, 0]
    [24, 23, 22, 21, 20, 13, 2, 1, 0] [24, 23, 13, 22, 2, 21, 1, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem four : T 6 1 4 2 (2 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 4
    [2214, 2010, 2002, 2123, 2031, 132] [24, 23, 22, 21, 20, 13, 12, 3, 2, 1, 0]
    [24, 23, 22, 21, 20, 13, 12, 3, 2, 1, 0] [24, 23, 13, 3, 22, 12, 2, 21, 1, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem doubleD : T 5 1 4 2 (3 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 4
    [2214, 2012, 2123, 2031, 130, 102] [24, 23, 22, 21, 13, 12, 10, 3, 1, 2, 0]
    [24, 23, 22, 21, 13, 12, 10, 3, 1, 2, 0] [24, 23, 13, 3, 22, 12, 2, 21, 1, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem five : T 5 1 5 2 (0) (1 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 1 4
    [1023, 120, 13, 103, 1142] [14, 13, 12, 10, 1, 3, 2, 0]
    [14, 13, 12, 10, 1, 3, 2, 0] [14, 13, 3, 12, 2, 1, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem sevenX : T 5 1 5 2 (1 ::ₘ 7 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 6
    [3316, 3012, 3223, 3031, 234, 240, 202, 2245, 2155] [36, 33, 32, 31, 15, 25, 24, 23, 22, 20, 4, 3, 1, 2, 0]
    [36, 33, 32, 31, 25, 24, 23, 22, 20, 15, 4, 3, 1, 2, 0] [36, 25, 15, 24, 4, 33, 23, 3, 32, 22, 2, 31, 1, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hO hP hT in
set_option maxHeartbeats 3000000 in
theorem build
    (c1 : ∀ (I J : Multiset ℕ),
    (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 1 ≤ b) →
    3 + I.sum = 2*(I.card + J.card + 2) → 2 + J.sum = 3 + I.sum →
    (1 ∈ I ∨ 1 ∈ J) → (∀ j ∈ J, j=1 ∨ j=3) → (∀ i ∈ I, i ≤ 9) →
    4 ∉ I → ((∃ i ∈ I, 8 ≤ i) → 3 ∉ I) →
    I.count 5 ≤ 1 → (9 ∈ I → 1 ∉ J) → P 3 2 I J)
    (c2 : ∀ (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 1 ≤ b) →
    4 + I.sum = 2*(I.card + J.card + 2) → 2 + J.sum = 4 + I.sum →
    (1 ∈ I ∨ 1 ∈ J) → (∀ j ∈ J, j ≤ 3) → 3 ∉ I →
    ((∃ i ∈ I, 8 ≤ i) → 2 ∉ I) → P 4 2 I J)
    (c3 : ∀ (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 1 ≤ b) →
    5 + I.sum = 2*(I.card + J.card + 2) → 2 + J.sum = 5 + I.sum →
    1 ∈ I → 1 ∉ J → (∀ j ∈ J, j ≤ 3) → 7 ∉ I → (∀ i ∈ I, i ≤ 9) → P 5 2 I J)
    (c4 : ∀ (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 1 ≤ b) →
    5 + I.sum = 2*(I.card + J.card + 2) → 2 + J.sum = 5 + I.sum →
    1 ∈ I → 1 ∉ J → (∀ j ∈ J, j ≤ 3) → 7 ∉ I → (∃ i ∈ I, 10 ≤ i) → P 5 2 I J)
    {x : ℕ} {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hx : 2 ≤ x) (hi : ∀ a ∈ I, 1 ≤ a) (hj : ∀ b ∈ J, 1 ≤ b)
    (sx : x + I.sum = 2*(I.card + J.card + 2)) (sy : 2 + J.sum = x + I.sum)
    (one : 1 ∈ I ∨ 1 ∈ J) (l : 3 ≤ x) (u : x ≤ 5) (lo : ∀ j ∈ J, j ≤ 3) :
    P x 2 I J := by
  have s := sumFaces lo
  have t := upper lo
  have m : ∃ a ∈ I, 7 ≤ a := by
    by_contra q
    push Not at q
    have := upper (n:=6) (fun i (e : i ∈ I) => Nat.le_of_lt_succ (q i e))
    omega
  have sz := Multiset.card_pos_iff_exists_mem.mpr (show ∃ i, i ∈ I from
    m.imp (fun _ e => e.1))
  have many : 4 ≤ J.count 3 := by omega
  have fresh : ∀ i ∈ I, i ≤ 6 → 2 ≤ I.card := by
    intro i hi g
    obtain ⟨z,hz,f⟩ := m
    obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem hi
    have := Multiset.card_pos_iff_exists_mem.mpr ⟨z,(Multiset.mem_cons.mp hz).resolve_left (by omega)⟩
    rw [Multiset.card_cons]
    omega
  rcases show x=3 ∨ x=4 ∨ x=5 by omega with rfl|rfl|rfl
  · by_cases y : 2 ∈ J
    · have label := Multiset.count_pos.mpr y
      exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (twinD @wt @hw @W @hW T hT)) (fit m (Multiset.zero_le _) (by simp) (by decide) (by decide)) (pay (stock (a:=3) (stock (a:=2) (stock (a:=3) (Multiset.zero_le _) many (by decide)) label (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
    by_cases e : 4 ∈ I
    · have label := Multiset.count_pos.mpr e
      exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (spareE @wt @hw @W @hW T hT)) (fit m (stock (a:=4) (Multiset.zero_le _) label (by decide)) (by simp) (by decide) (by decide)) (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
    by_cases f : 2 ≤ I.count 5
    · have b : 3 ≤ I.card := by
        obtain ⟨z,hz,g⟩ := m
        obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem hz
        rw [Multiset.count_cons,if_neg (show 5 ≠ z by omega)] at f
        have := Multiset.count_le_card 5 K
        rw [Multiset.card_cons]
        omega
      have label := f
      have many : 6 ≤ J.count 3 := by omega
      exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (twinsF @wt @hw @W @hW T hT)) (fit m (stock (a:=5) (stock (a:=5) (Multiset.zero_le _) label (by decide)) label (by decide)) (by simp) (by decide) (by decide)) (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
    have z : ∀ j ∈ J, j=1 ∨ j=3 := by
      intro j h
      have := lo j h
      have := hj j h
      have : j≠2 := by rintro rfl; contradiction
      omega
    by_cases a : ∃ i ∈ I, 9 ≤ i
    · by_cases v : 1 ∈ J
      · have label := Multiset.count_pos.mpr v
        exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (tip @wt @hw @W @hW T hT)) (fit a (Multiset.zero_le _) (by simp) (by decide) (by decide)) (pay (stock (a:=3) (stock (a:=1) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) label (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
      by_cases b : ∀ i ∈ I, i ≤ 9
      · by_cases d : 3 ∈ I
        · have label := Multiset.count_pos.mpr d
          exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (spareD @wt @hw @W @hW T hT)) (fit a (stock (a:=3) (Multiset.zero_le _) label (by decide)) (by simp) (by decide) (by decide)) (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
        exact c1 I J hi hj sx sy one z b e (fun _ => d) (by omega) (fun _ => v)
      push Not at b
      have label := Multiset.count_pos.mpr (one.resolve_right v)
      exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (twig @wt @hw @W @hW T hT)) (fit b (stock (a:=1) (Multiset.zero_le _) label (by decide)) (by simp) (by decide) (by decide)) (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
    push Not at a
    by_cases d : 3 ∈ I ∧ ∃ i ∈ I, 8 ≤ i
    · have label := Multiset.count_pos.mpr d.1
      have b := d.2
      exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (spareD @wt @hw @W @hW T hT)) (fit b (stock (a:=3) (Multiset.zero_le _) label (by decide)) (by simp) (by decide) (by decide)) (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
    exact c1 I J hi hj sx sy one z (fun i h => by have := a i h; omega) e
      (fun p q => d ⟨q,p⟩) (by omega) (fun q => by have := a 9 q; omega)
  · by_cases d : 3 ∈ I
    · have label := Multiset.count_pos.mpr d
      exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (doubleD @wt @hw @W @hW T hT)) (fit m (stock (a:=3) (Multiset.zero_le _) label (by decide)) (by simp) (by decide) (by decide)) (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
    by_cases c : 2 ∈ I ∧ ∃ i ∈ I, 8 ≤ i
    · have label := Multiset.count_pos.mpr c.1
      have b := c.2
      exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (four @wt @hw @W @hW T hT)) (fit b (stock (a:=2) (Multiset.zero_le _) label (by decide)) (by simp) (by decide) (by decide)) (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
    exact c2 I J ih hi hj sx sy one lo d (fun h q => c ⟨q,h⟩)
  by_cases v : 1 ∈ J
  · have label := Multiset.count_pos.mpr v
    exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (five @wt @hw @W @hW T hT)) (fit m (Multiset.zero_le _) (by simp) (by decide) (by decide)) (pay (stock (a:=3) (stock (a:=1) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) label (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
  have r := one.resolve_right v
  by_cases h : 7 ∈ I
  · have label := Multiset.count_pos.mpr h
    have b : ∃ i ∈ I-(1 ::ₘ 7 ::ₘ 0), 7 ≤ i := by
      have sub : (1 ::ₘ 7 ::ₘ 0) ≤ I :=
        stock (stock (Multiset.zero_le _) label (by decide)) (Multiset.count_pos.mpr r) (by decide)
      have ex := Multiset.sub_add_cancel sub
      by_contra w
      push Not at w
      have q := upper (I:=I-(1 ::ₘ 7 ::ₘ 0)) (n:=6)
        (fun i e => Nat.le_of_lt_succ (w i e))
      have a := congrArg Multiset.card ex
      have d := congrArg Multiset.sum ex
      simp only [Multiset.sum_add,Multiset.card_add,Multiset.sum_cons,Multiset.card_cons,
        Multiset.sum_zero,Multiset.card_zero] at a d
      omega
    have many : 6 ≤ J.count 3 := by
      have z := fresh 1 r (by decide)
      omega
    exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (sevenX @wt @hw @W @hW T hT)) ⟨stock (stock (Multiset.zero_le _) label (by decide))
      (Multiset.count_pos.mpr r) (by decide),by rw [if_neg (by decide)]; exact ⟨rfl,b⟩⟩ (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
  by_cases a : ∀ i ∈ I, i ≤ 9
  · exact c3 I J ih hi hj sx sy r v lo h a
  push Not at a
  exact c4 I J ih hi hj sx sy r v lo h a

end

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro c1 c2 c3 c4 x I J ih hx hi hj sx sy one l u lo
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
  exact build @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
    P (by intros; rfl) T (by intros; rfl)
    c1 c2 c3 c4 ih hx hi hj sx sy one l u lo
end OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1
