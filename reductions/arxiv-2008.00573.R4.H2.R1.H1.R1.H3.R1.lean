import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1

/-!
# One-sided twos in the marked tight problem

The first two hypotheses are triangles only, and a mixture containing
a triangle with at least two twos opposite and maxima at least six.
The third covers the remaining mixtures with a triangle.
The fourth has minimum four, with an extra restriction proved here.

In a possible counterexample with three or more twos opposite a four
and a degree of at least eight, if the first side has a degree of at
least four, its opposite mark cannot be four or at least eight.
We prove this by removing a four-cycle or a four-cycle with a pendant
when the first mark is three.

Credit to xa1 (#400782), gp4 and gp11 for the marked formulation,
spherical insertion theorem and reader used from the parent.
-/

namespace OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1
open Finset OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1.ExtendedGlue

def H1 : Prop :=
  let P := fun (x y : ℕ) (I J : Multiset ℕ) =>
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let A := fun (a : Bool → V) i => (if a false = i then 1 else 0)+(if a true = i then 1 else 0)
    let B := fun (a : Bool → F) i => (if a false = i then 1 else 0)+(if a true = i then 1 else 0)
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
    (∀ u v (K L : Multiset ℕ), K.card+L.card < I.card+J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u+K.sum = 2*(K.card+L.card+2) → v+L.sum = u+K.sum → P u v K L) →
    2 ≤ x → (∀ a ∈ I, 2 ≤ a) → (∀ b ∈ J, b = 3) → 2 ∈ x ::ₘ I →
    x+I.sum = 2*(I.card+J.card+2) → 3+J.sum = x+I.sum → P x 3 I J

def H2 : Prop :=
  let P := fun (x y : ℕ) (I J : Multiset ℕ) =>
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let A := fun (a : Bool → V) i => (if a false = i then 1 else 0)+(if a true = i then 1 else 0)
    let B := fun (a : Bool → F) i => (if a false = i then 1 else 0)+(if a true = i then 1 else 0)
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
    (∀ u v (K L : Multiset ℕ), K.card+L.card < I.card+J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u+K.sum = 2*(K.card+L.card+2) → v+L.sum = u+K.sum → P u v K L) →
    2 ≤ x → 3 ≤ y → (∀ a ∈ I, 2 ≤ a) → (∀ b ∈ J, 3 ≤ b) →
    x+I.sum = 2*(I.card+J.card+2) → y+J.sum = x+I.sum →
    2 ≤ (x ::ₘ I).count 2 → 3 ∈ y ::ₘ J →
    (∃ a ∈ x ::ₘ I, 6 ≤ a) → (∃ b ∈ y ::ₘ J, 6 ≤ b) → P x y I J

def H3 : Prop :=
  let P := fun (x y : ℕ) (I J : Multiset ℕ) =>
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let A := fun (a : Bool → V) i => (if a false = i then 1 else 0)+(if a true = i then 1 else 0)
    let B := fun (a : Bool → F) i => (if a false = i then 1 else 0)+(if a true = i then 1 else 0)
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
    (∀ u v (K L : Multiset ℕ), K.card+L.card < I.card+J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u+K.sum = 2*(K.card+L.card+2) → v+L.sum = u+K.sum → P u v K L) →
    2 ≤ x → 3 ≤ y → (∀ a ∈ I, 2 ≤ a) → (∀ b ∈ J, 3 ≤ b) →
    x+I.sum = 2*(I.card+J.card+2) → y+J.sum = x+I.sum →
    2 ∈ x ::ₘ I → 3 ∈ y ::ₘ J → (∃ b ∈ y ::ₘ J, 4 ≤ b) →
    ((x ::ₘ I).count 2 = 1 ∨ (∀ a ∈ x ::ₘ I, a ≤ 5) ∨ ∀ b ∈ y ::ₘ J, b ≤ 5) → P x y I J

def H4 : Prop :=
  let P := fun (x y : ℕ) (I J : Multiset ℕ) =>
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let A := fun (a : Bool → V) i => (if a false = i then 1 else 0)+(if a true = i then 1 else 0)
    let B := fun (a : Bool → F) i => (if a false = i then 1 else 0)+(if a true = i then 1 else 0)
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
    (∀ u v (K L : Multiset ℕ), K.card+L.card < I.card+J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u+K.sum = 2*(K.card+L.card+2) → v+L.sum = u+K.sum → P u v K L) →
    2 ≤ x → 4 ≤ y → (∀ a ∈ I, 2 ≤ a) → (∀ b ∈ J, 4 ≤ b) →
    x+I.sum = 2*(I.card+J.card+2) → y+J.sum = x+I.sum →
    2 ∈ x ::ₘ I → (∃ b ∈ y ::ₘ J, 5 ≤ b) →
    (3 ≤ (x ::ₘ I).count 2 → (∃ a ∈ x ::ₘ I, 4 ≤ a) →
      4 ∈ y ::ₘ J → (∃ b ∈ y ::ₘ J, 8 ≤ b) → 5 ≤ y ∧ y ≤ 7) → P x y I J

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

theorem freshTwo {x a n : ℕ} {I : Multiset ℕ}
    (lx : ∃ v ∈ x ::ₘ I, 4 ≤ v) (hx : x = 2 ∨ x = 3) (ha : a ≤ 2) (hn : n ≤ I.count 2) :
    Multiset.replicate n 2 ≤ I ∧
      (if x = 0 then a+2 ≤ x else x=x ∧ ∃ z ∈ I-Multiset.replicate n 2, a+2 ≤ z) := by
  refine ⟨Multiset.le_count_iff_replicate_le.mp hn,?_⟩
  rw [if_neg (by omega : x ≠ 0)]
  obtain ⟨k,hk,h⟩ := lx
  have e : k ∈ I := (Multiset.mem_cons.mp hk).resolve_left (by omega)
  refine ⟨rfl,k,Multiset.count_pos.mp ?_,by omega⟩
  rw [Multiset.count_sub,Multiset.count_eq_zero_of_notMem (s:=Multiset.replicate n 2) (a:=k)
    (by intro hmem; have := Multiset.eq_of_mem_replicate hmem; omega)]
  simpa using Multiset.count_pos.mpr e

theorem freshFour {b : ℕ} {J : Multiset ℕ}
    (hy : ∃ v ∈ 4 ::ₘ J, 8 ≤ v) (hb : b ≤ 6) :
    (0 : Multiset ℕ) ≤ J ∧
      (if (4:ℕ) = 0 then b+2 ≤ 4 else 4=4 ∧ ∃ z ∈ J-0, b+2 ≤ z) := by
  obtain ⟨v,hv,h⟩ := hy
  have h' := (Multiset.mem_cons.mp hv).resolve_left (by omega)
  exact ⟨by simp, by simp; exact ⟨v,h',by omega⟩⟩

theorem payFour {y b : ℕ} {J : Multiset ℕ}
    (hy : 8 ≤ y) (hc : 4 ∈ y ::ₘ J) (hb : b ≤ 6) :
    (4 ::ₘ 0 : Multiset ℕ) ≤ J ∧
      (if (0:ℕ) = 0 then b+2 ≤ y else y=0 ∧ ∃ z ∈ J-(4 ::ₘ 0), b+2 ≤ z) := by
  have h' := (Multiset.mem_cons.mp hc).resolve_left (by omega)
  simpa using And.intro h' (show b+2 ≤ y by omega)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem ringAA : T 2 4 0 0 (2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (4 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 1
    [3010, 110, 1210, 2310] [31, 30, 21, 20, 11, 10, 1, 0]
    [31, 30, 21, 20, 11, 10, 1, 0] [31, 21, 11, 1, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem ringAB : T 2 4 0 4 (2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 1
    [3010, 110, 1210, 2310] [31, 30, 21, 20, 11, 10, 1, 0]
    [31, 30, 21, 20, 11, 10, 1, 0] [31, 21, 11, 1, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem ringBA : T 2 4 2 0 (2 ::ₘ 2 ::ₘ 0) (4 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 1
    [3010, 110, 1210, 2310] [31, 30, 21, 20, 11, 10, 1, 0]
    [31, 30, 21, 20, 11, 10, 1, 0] [31, 21, 11, 1, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem ringBB : T 2 4 2 4 (2 ::ₘ 2 ::ₘ 0) (0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 1
    [3010, 110, 1210, 2310] [31, 30, 21, 20, 11, 10, 1, 0]
    [31, 30, 21, 20, 11, 10, 1, 0] [31, 21, 11, 1, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem tailEA : T 1 6 3 0 (2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (4 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 1
    [4011, 110, 1210, 2310, 3010] [41, 31, 30, 21, 20, 11, 10, 1, 0]
    [41, 31, 30, 21, 20, 11, 10, 1, 0] [41, 31, 21, 11, 1, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem tailEB : T 1 6 3 4 (2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 1
    [4011, 110, 1210, 2310, 3010] [41, 31, 30, 21, 20, 11, 10, 1, 0]
    [41, 31, 30, 21, 20, 11, 10, 1, 0] [41, 31, 21, 11, 1, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)


include hw hW hO hP hT in
theorem paired {x y : ℕ} {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hx : 2 ≤ x) (hi : ∀ a ∈ I, 2 ≤ a) (hj : ∀ b ∈ J, 2 ≤ b)
    (sx : x + I.sum = 2*(I.card + J.card + 2)) (sy : y + J.sum = x + I.sum)
    (cn : 3 ≤ (x ::ₘ I).count 2) (mx : ∃ z ∈ x ::ₘ I, 4 ≤ z)
    (low : 4 ∈ y ::ₘ J) (my : ∃ z ∈ y ::ₘ J, 8 ≤ z) (dy : y = 4 ∨ 8 ≤ y) :
    P x y I J := by
  have i1 : ∀ a ∈ I, 1 ≤ a := fun a h => Nat.le_trans (by decide) (hi a h)
  have j1 : ∀ b ∈ J, 1 ≤ b := fun b h => Nat.le_trans (by decide) (hj b h)
  rw [Multiset.count_cons] at cn
  rcases show x = 2 ∨ x = 3 ∨ 4 ≤ x from by omega with rfl|rfl|hh
  · have u := freshTwo (a:=2) (n:=2) mx (Or.inl rfl) (by decide) (by simp at cn; omega)
    rcases dy with rfl|hh
    · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
        (ringBB @wt @hw @W @hW T hT) u (freshFour my (by decide)) (by decide)
    · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
        (ringBA @wt @hw @W @hW T hT) u (payFour hh low (by decide)) (by decide)
  · have u := freshTwo (a:=1) (n:=3) mx (Or.inr rfl) (by decide) (by simp at cn; omega)
    rcases dy with rfl|hh
    · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
        (tailEB @wt @hw @W @hW T hT) u (freshFour my (by decide)) (by decide)
    · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
        (tailEA @wt @hw @W @hW T hT) u (payFour hh low (by decide)) (by decide)
  · have u : Multiset.replicate 3 2 ≤ I ∧
        (if (0:ℕ) = 0 then 2+2 ≤ x else x=0 ∧ ∃ z ∈ I-Multiset.replicate 3 2, 2+2 ≤ z) :=
      ⟨Multiset.le_count_iff_replicate_le.mp (by split at cn <;> omega),by simpa using hh⟩
    rcases dy with rfl|hh
    · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
        (ringAB @wt @hw @W @hW T hT) u (freshFour my (by decide)) (by decide)
    · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
        (ringAA @wt @hw @W @hW T hT) u (payFour hh low (by decide)) (by decide)

end

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1.H3 := by
  intro uni both mix high x y I J ih hx hy hi hj sx sy cx lo other
  have y3 := lo y (Multiset.mem_cons_self _ _)
  have j3 : ∀ b ∈ J, 3 ≤ b := fun b hb => lo b (Multiset.mem_cons_of_mem hb)
  by_cases tri : 3 ∈ y ::ₘ J
  · by_cases non : ∃ b ∈ y ::ₘ J, 4 ≤ b
    case neg =>
      have he (b) (hb : b ∈ y ::ₘ J) : b = 3 := by
        have := lo b hb
        by_contra hn
        exact non ⟨b,hb,by omega⟩
      obtain rfl : y = 3 := he _ (Multiset.mem_cons_self _ _)
      exact uni x I J ih hx hi (fun b hb => he _ (Multiset.mem_cons_of_mem hb)) cx sx sy
    by_cases rem : (x ::ₘ I).count 2 = 1 ∨ (∀ a ∈ x ::ₘ I, a ≤ 5) ∨ ∀ b ∈ y ::ₘ J, b ≤ 5
    · exact mix x y I J ih hx y3 hi j3 sx sy cx tri non rem
    push Not at rem
    have := Multiset.count_pos.mpr cx
    exact both x y I J ih hx y3 hi j3 sx sy (by omega) tri rem.2.1 rem.2.2
  have ge (b) (hb : b ∈ y ::ₘ J) : 4 ≤ b := by
    have := lo b hb
    have : b ≠ 3 := by rintro rfl; contradiction
    omega
  have y4 := ge y (Multiset.mem_cons_self _ _)
  have extra : ∃ b ∈ y ::ₘ J, 5 ≤ b := by
    obtain ⟨b,hb,hn⟩ := other
    have := ge b hb
    exact ⟨b,hb,by omega⟩
  by_cases h : 3 ≤ (x ::ₘ I).count 2 → (∃ a ∈ x ::ₘ I, 4 ≤ a) →
      4 ∈ y ::ₘ J → (∃ b ∈ y ::ₘ J, 8 ≤ b) → 5 ≤ y ∧ y ≤ 7
  · exact high x y I J ih hx y4 hi (fun b hb => ge b (Multiset.mem_cons_of_mem hb)) sx sy cx extra h
  push Not at h
  obtain ⟨count,mx,low,my,bad⟩ := h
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
  exact paired @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
    P (by intros; rfl) T (by intros; rfl) ih hx hi hj sx sy count mx low my (by omega)

end OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1
