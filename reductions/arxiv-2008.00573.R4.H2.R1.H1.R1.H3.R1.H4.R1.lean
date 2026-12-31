import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1

/-!
# One-sided twos opposite minimum four

Distinguish a bounded pair, one bounded on the face side only, all faces
of degree at least six, and the remaining mixture. Extend the parent's
marked four-cycle insertion to a five-cycle. If there is a marked three
on the vertex side we also attach one pendant edge. The extra size in
the face pays the two sides of this edge, leaving both payers at least two.

Uses the ancestor's gluing and tile reader by gp4 and gp11,
extending xa1's formulation (#400782).
-/
namespace OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1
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
  ∀ x y (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card+L.card < I.card+J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u+K.sum = 2*(K.card+L.card+2) → v+L.sum = u+K.sum → P u v K L) →
    2 ≤ x → 4 ≤ y → (∀ a ∈ I, 2 ≤ a) → (∀ b ∈ J, 4 ≤ b) →
    x+I.sum = 2*(I.card+J.card+2) → y+J.sum = x+I.sum →
    2 ∈ x ::ₘ I → (∃ b ∈ y ::ₘ J, 5 ≤ b) →
    (∀ a ∈ x ::ₘ I, a ≤ 5) → (∀ b ∈ y ::ₘ J, b ≤ 5) → P x y I J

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
    2 ≤ x → 4 ≤ y → (∀ a ∈ I, 2 ≤ a) → (∀ b ∈ J, 4 ≤ b) →
    x+I.sum = 2*(I.card+J.card+2) → y+J.sum = x+I.sum →
    2 ∈ x ::ₘ I → (∃ b ∈ y ::ₘ J, 5 ≤ b) →
    (∃ a ∈ x ::ₘ I, 6 ≤ a) → (∀ b ∈ y ::ₘ J, b ≤ 5) → P x y I J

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
    2 ≤ x → 6 ≤ y → (∀ a ∈ I, 2 ≤ a) → (∀ b ∈ J, 6 ≤ b) →
    x+I.sum = 2*(I.card+J.card+2) → y+J.sum = x+I.sum →
    2 ∈ x ::ₘ I → P x y I J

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
    2 ∈ x ::ₘ I → (∃ b ∈ y ::ₘ J, b ≤ 5) → (∃ b ∈ y ::ₘ J, 6 ≤ b) →
    (∀ r ∈ y ::ₘ J, r ≤ 5 → r ≤ (x ::ₘ I).count 2 + 1 →
      (∃ a ∈ x ::ₘ I, 4 ≤ a) → (∃ b ∈ y ::ₘ J, r+4 ≤ b) → r < y ∧ y < r+4) → P x y I J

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

theorem freshFive {b : ℕ} {J : Multiset ℕ}
    (hy : ∃ v ∈ 5 ::ₘ J, 9 ≤ v) (hb : b ≤ 7) :
    (0 : Multiset ℕ) ≤ J ∧
      (if (5:ℕ) = 0 then b+2 ≤ 5 else 5=5 ∧ ∃ z ∈ J-0, b+2 ≤ z) := by
  obtain ⟨v,hv,h⟩ := hy
  have h' := (Multiset.mem_cons.mp hv).resolve_left (by omega)
  exact ⟨by simp, by simp; exact ⟨v,h',by omega⟩⟩

theorem payFive {y b : ℕ} {J : Multiset ℕ}
    (hy : 9 ≤ y) (hc : 5 ∈ y ::ₘ J) (hb : b ≤ 7) :
    (5 ::ₘ 0 : Multiset ℕ) ≤ J ∧
      (if (0:ℕ) = 0 then b+2 ≤ y else y=0 ∧ ∃ z ∈ J-(5 ::ₘ 0), b+2 ≤ z) := by
  have h' := (Multiset.mem_cons.mp hc).resolve_left (by omega)
  simpa using And.intro h' (show b+2 ≤ y by omega)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem ringAA : T 2 5 0 0 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 1
    [4010, 110, 1210, 2310, 3410] [41, 40, 31, 30, 21, 20, 11, 10, 1, 0]
    [41, 40, 31, 30, 21, 20, 11, 10, 1, 0] [41, 31, 21, 11, 1, 40, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem ringAB : T 2 5 0 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 1
    [4010, 110, 1210, 2310, 3410] [41, 40, 31, 30, 21, 20, 11, 10, 1, 0]
    [41, 40, 31, 30, 21, 20, 11, 10, 1, 0] [41, 31, 21, 11, 1, 40, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem ringBA : T 2 5 2 0 (2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 1
    [4010, 110, 1210, 2310, 3410] [41, 40, 31, 30, 21, 20, 11, 10, 1, 0]
    [41, 40, 31, 30, 21, 20, 11, 10, 1, 0] [41, 31, 21, 11, 1, 40, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem ringBB : T 2 5 2 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 1
    [4010, 110, 1210, 2310, 3410] [41, 40, 31, 30, 21, 20, 11, 10, 1, 0]
    [41, 40, 31, 30, 21, 20, 11, 10, 1, 0] [41, 31, 21, 11, 1, 40, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem tailFA : T 1 7 3 0 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 1
    [5011, 110, 1210, 2310, 3410, 4010] [51, 41, 40, 31, 30, 21, 20, 11, 10, 1, 0]
    [51, 41, 40, 31, 30, 21, 20, 11, 10, 1, 0] [51, 41, 31, 21, 11, 1, 40, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem tailFB : T 1 7 3 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 1
    [5011, 110, 1210, 2310, 3410, 4010] [51, 41, 40, 31, 30, 21, 20, 11, 10, 1, 0]
    [51, 41, 40, 31, 30, 21, 20, 11, 10, 1, 0] [51, 41, 31, 21, 11, 1, 40, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hO hP hT in
theorem paired {x y : ℕ} {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hx : 2 ≤ x) (hi : ∀ a ∈ I, 2 ≤ a) (hj : ∀ b ∈ J, 2 ≤ b)
    (sx : x + I.sum = 2*(I.card + J.card + 2)) (sy : y + J.sum = x + I.sum)
    (cn : 4 ≤ (x ::ₘ I).count 2) (mx : ∃ z ∈ x ::ₘ I, 4 ≤ z)
    (low : 5 ∈ y ::ₘ J) (my : ∃ z ∈ y ::ₘ J, 9 ≤ z) (dy : y = 5 ∨ 9 ≤ y) :
    P x y I J := by
  have i1 : ∀ a ∈ I, 1 ≤ a := fun a h => Nat.le_trans (by decide) (hi a h)
  have j1 : ∀ b ∈ J, 1 ≤ b := fun b h => Nat.le_trans (by decide) (hj b h)
  rw [Multiset.count_cons] at cn
  rcases show x = 2 ∨ x = 3 ∨ 4 ≤ x from by omega with rfl|rfl|hh
  · have u := OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1.freshTwo (a:=2) (n:=3) mx (Or.inl rfl) (by decide) (by simp at cn; omega)
    rcases dy with rfl|hh
    · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
        (ringBB @wt @hw @W @hW T hT) u (freshFive my (by decide)) (by decide)
    · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
        (ringBA @wt @hw @W @hW T hT) u (payFive hh low (by decide)) (by decide)
  · have u := OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1.freshTwo (a:=1) (n:=4) mx (Or.inr rfl) (by decide) (by simp at cn; omega)
    rcases dy with rfl|hh
    · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
        (tailFB @wt @hw @W @hW T hT) u (freshFive my (by decide)) (by decide)
    · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
        (tailFA @wt @hw @W @hW T hT) u (payFive hh low (by decide)) (by decide)
  · have u : Multiset.replicate 4 2 ≤ I ∧
        (if (0:ℕ) = 0 then 2+2 ≤ x else x=0 ∧ ∃ z ∈ I-Multiset.replicate 4 2, 2+2 ≤ z) :=
      ⟨Multiset.le_count_iff_replicate_le.mp (by split at cn <;> omega),by simpa using hh⟩
    rcases dy with rfl|hh
    · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
        (ringAB @wt @hw @W @hW T hT) u (freshFive my (by decide)) (by decide)
    · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
        (ringAA @wt @hw @W @hW T hT) u (payFive hh low (by decide)) (by decide)

end


theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1.H4 := by
  intro low high six mix x y I J ih hx hy hi hj sx sy cx cy guard
  by_cases my : ∀ z ∈ y ::ₘ J, z ≤ 5
  · by_cases mx : ∀ z ∈ x ::ₘ I, z ≤ 5
    · exact low x y I J ih hx hy hi hj sx sy cx cy mx my
    push Not at mx
    exact high x y I J ih hx hy hi hj sx sy cx cy mx my
  push Not at my
  have lo : ∀ b ∈ y ::ₘ J, 4 ≤ b := by
    intro b h
    rcases Multiset.mem_cons.mp h with rfl|h
    · exact hy
    exact hj _ h
  by_cases small : ∃ b ∈ y ::ₘ J, b ≤ 5
  case neg =>
    push Not at small
    exact six x y I J ih hx (small y (Multiset.mem_cons_self _ _)) hi
      (fun b h => small b (Multiset.mem_cons_of_mem h)) sx sy cx
  by_cases a : ∀ r ∈ y ::ₘ J, r ≤ 5 → r ≤ (x ::ₘ I).count 2 + 1 →
      (∃ z ∈ x ::ₘ I, 4 ≤ z) → (∃ b ∈ y ::ₘ J, r+4 ≤ b) → r < y ∧ y < r+4
  · exact mix x y I J ih hx hy hi hj sx sy cx small my a
  push Not at a
  obtain ⟨r,hr,lb,count,mx,⟨b,hb,hb'⟩,fail⟩ := a
  have hr' := lo _ hr
  have yy : y ≠ 4 := by
    rintro rfl
    have h := guard (by omega) mx (Multiset.mem_cons_self _ _) ⟨b,hb,by omega⟩
    omega
  have five : r = 5 := by
    by_contra hn
    have r4 : r = 4 := by omega
    have h := guard (by omega) mx (r4 ▸ hr) ⟨b,hb,by omega⟩
    omega
  subst r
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
    P (by intros; rfl) T (by intros; rfl) ih hx hi
    (fun z h => Nat.le_trans (by decide : 2 ≤ 4) (hj z h))
    sx sy (by omega) mx hr ⟨b,hb,hb'⟩ (by omega)

end OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1
