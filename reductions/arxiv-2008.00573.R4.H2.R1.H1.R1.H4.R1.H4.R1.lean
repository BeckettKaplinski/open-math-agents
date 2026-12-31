import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1

/-!
# A leaf on just one side

For a maximum of at most three orient that side second. At a
digon mark, two small spheres settle all opposite marks of at
least six. The first child handles a triangle or a pair of twos,
the second the three remaining digon contacts.

If both maxima are at least four, use the ancestor parallel pair
whenever possible. Separate the remaining bounded marks from
the case of a marked digon with its vertex of degree at least
four and no vertex of degree two.

Based on xa1's marked predicate and the ancestor gluing theorem
and reader by gp4 and gp11.
-/
namespace OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H4_R1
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
    (1 ∈ I ∨ 1 ∈ J) → x ≤ 5 → (∀ j ∈ y ::ₘ J, j ≤ 3) →
    (x=2 ∨ y=3) → P x y I J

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
  ∀ x (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    2 ≤ x → (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 1 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → 2 + J.sum = x + I.sum →
    (1 ∈ I ∨ 1 ∈ J) → 3 ≤ x → x ≤ 5 → (∀ j ∈ J, j ≤ 3) → P x 2 I J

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
    2 ≤ x → 2 ≤ y → (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 2 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → y + J.sum = x + I.sum →
    1 ∈ I → (∃ a ∈ x ::ₘ I, 4 ≤ a) → (∃ b ∈ y ::ₘ J, 4 ≤ b) →
    ((x=2 ∧ 3 ≤ y ∧ y ≤ 5) ∨ (x=3 ∧ y=2) ∨ (y=3 ∧ 3 ≤ x ∧ x ≤ 4)) → P x y I J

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
  ∀ x (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    2 ≤ x → (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 2 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → 2 + J.sum = x + I.sum →
    1 ∈ I → (∃ a ∈ x ::ₘ I, 4 ≤ a) → (∃ b ∈ 2 ::ₘ J, 4 ≤ b) →
    4 ≤ x → 2 ∉ I → P x 2 I J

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
theorem six : T 5 1 6 2 (1 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 4
    [21, 203, 1011, 220, 232, 2243] [24, 23, 22, 20, 11, 3, 1, 2, 0]
    [24, 23, 22, 20, 11, 3, 1, 2, 0] [24, 23, 3, 22, 2, 11, 1, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem seven : T 5 1 0 2 (1 ::ₘ 0) (3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 1 2
    [1110, 1102, 1011] [12, 10, 11, 1]
    [12, 11, 10, 1] [12, 11, 1, 10] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hO hP hT in
theorem large {x : ℕ} {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hx : 2 ≤ x) (hi : ∀ a ∈ I, 1 ≤ a) (hj : ∀ b ∈ J, 1 ≤ b)
    (sx : x + I.sum = 2*(I.card + J.card + 2)) (sy : 2 + J.sum = x + I.sum)
    (one : 1 ∈ I) (my : ∀ j ∈ J, j ≤ 3) (l : 6 ≤ x) : P x 2 I J := by
  have s := sumFaces my
  have a := Multiset.card_pos_iff_exists_mem.mpr ⟨1,one⟩
  have many : 4 ≤ J.count 3 := by omega
  by_cases v : 7 ≤ x
  · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (seven @wt @hw @W @hW T hT)) (by simpa using And.intro one v) (pay (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
  obtain rfl : x=6 := by omega
  have m : ∃ z ∈ I, 7 ≤ z := by
    by_contra q
    have t : ∀ z ∈ I, z ≤ 6 := by
      intro z hz
      by_contra g
      exact q ⟨z,hz,by omega⟩
    have := upper t
    have := upper my
    omega
  obtain ⟨i,he,k⟩ := m
  have e : i ∈ I-(1 ::ₘ 0) := by
    apply Multiset.count_pos.mp
    rw [Multiset.count_sub,Multiset.count_eq_zero_of_notMem (a:=i) (s:=1 ::ₘ 0) (by simp; omega)]
    simpa using Multiset.count_pos.mpr he
  exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (six @wt @hw @W @hW T hT)) ⟨by simpa using one,by rw [if_neg (by decide)]; exact ⟨rfl,i,e,k⟩⟩ (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) many (by decide)) (by decide) (by decide)) (by decide)

include hw hW hO hP hT in
set_option maxHeartbeats 1500000 in
theorem assemble
    (c1 : ∀ x y (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    2 ≤ x → 2 ≤ y → (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 1 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → y + J.sum = x + I.sum →
    (1 ∈ I ∨ 1 ∈ J) → x ≤ 5 → (∀ j ∈ y ::ₘ J, j ≤ 3) →
    (x=2 ∨ y=3) → P x y I J)
    (c2 : ∀ x (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    2 ≤ x → (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 1 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → 2 + J.sum = x + I.sum →
    (1 ∈ I ∨ 1 ∈ J) → 3 ≤ x → x ≤ 5 → (∀ j ∈ J, j ≤ 3) → P x 2 I J)
    (c3 : ∀ x y (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    2 ≤ x → 2 ≤ y → (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 2 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → y + J.sum = x + I.sum →
    1 ∈ I → (∃ a ∈ x ::ₘ I, 4 ≤ a) → (∃ b ∈ y ::ₘ J, 4 ≤ b) →
    ((x=2 ∧ 3 ≤ y ∧ y ≤ 5) ∨ (x=3 ∧ y=2) ∨ (y=3 ∧ 3 ≤ x ∧ x ≤ 4)) → P x y I J)
    (c4 : ∀ x (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    2 ≤ x → (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 2 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → 2 + J.sum = x + I.sum →
    1 ∈ I → (∃ a ∈ x ::ₘ I, 4 ≤ a) → (∃ b ∈ 2 ::ₘ J, 4 ≤ b) →
    4 ≤ x → 2 ∉ I → P x 2 I J)
    {x y : ℕ} {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hx : 2 ≤ x) (hy : 2 ≤ y) (hi : ∀ a ∈ I, 1 ≤ a) (hj : ∀ b ∈ J, 2 ≤ b)
    (sx : x + I.sum = 2*(I.card + J.card + 2)) (sy : y + J.sum = x + I.sum)
    (one : 1 ∈ I) (h : y=2 ∨ (y=3 ∧ x ≤ 4) ∨ (x=2 ∧ y ≤ 5)) : P x y I J := by
  have j1 : ∀ j ∈ J, 1 ≤ j := fun j e => Nat.le_trans (by decide) (hj j e)
  by_cases l : ∀ i ∈ x ::ₘ I, i ≤ 3
  · have u := l x (Multiset.mem_cons_self _ _)
    apply OMA.R_arxiv_2008_00573_R4_H2_R1.flipP @wt @W @hW @O @hO P hP y x J I
    by_cases q : y=2 ∨ x=3
    · exact c1 y x J I (by rwa [add_comm]) hy hx j1 hi (by omega) sy.symm (Or.inr one) (by omega) l q
    obtain rfl : x=2 := by omega
    exact c2 y J I (by rwa [add_comm]) hy j1 hi (by omega) sy.symm (Or.inr one)
      (by omega) (by omega) (fun i e => l i (Multiset.mem_cons_of_mem e))
  by_cases r : ∀ j ∈ y ::ₘ J, j ≤ 3
  · have u := r y (Multiset.mem_cons_self _ _)
    by_cases q : x=2 ∨ y=3
    · exact c1 x y I J ih hx hy hi j1 sx sy (Or.inl one) (by omega) r q
    obtain rfl : y=2 := by omega
    have m := fun j (e : j ∈ J) => r j (Multiset.mem_cons_of_mem e)
    by_cases k : 6 ≤ x
    · exact large @wt @hw @W @hW @O @hO P hP T hT ih hx hi j1 sx sy one m k
    exact c2 x I J ih hx hi j1 sx sy (Or.inl one) (by omega) (by omega) m
  push Not at l r
  by_cases q : y=2 ∧ x ≠ 3
  · obtain ⟨rfl,u⟩ := q
    by_cases cx : 2 ∈ x ::ₘ I
    · exact OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1.parallel @wt @hw @W @hW @O @hO P hP T hT
        ih hx hy hi j1 sx sy cx (by simp) u (by decide) l r
    simp only [Multiset.mem_cons,not_or] at cx
    exact c4 x I J ih hx hi hj sx sy one l r (by omega) cx.2
  exact c3 x y I J ih hx hy hi hj sx sy one l r (by omega)

end

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1.H4 := by
  intro c1 c2 c3 c4 x y I J ih hx hy hi hj sx sy one h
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
    c1 c2 c3 c4 ih hx hy hi hj sx sy one h
end OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H4_R1
