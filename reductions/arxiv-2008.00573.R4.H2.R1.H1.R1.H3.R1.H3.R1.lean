import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1

/-!
# Marked mixed triangle step

Split on the two maxima. If both reach six and both sides have at least
two threes, a short list of spherical pieces suffices. A fresh mark
requires its exact degree. A joining mark can use any degree large
enough to pay. The two counts in fit reserve a fresh two or three if
needed, and the maximum supplies an outside label in a pendant step.

Uses the ancestor's gluing and tile lemmas of gp4 and gp11, including
the leaf construction of gp11, extending xa1's formulation (#400782).
-/

namespace OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1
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
    2 ≤ x → 3 ≤ y → (∀ a ∈ I, 2 ≤ a) → (∀ b ∈ J, 3 ≤ b) →
    x+I.sum = 2*(I.card+J.card+2) → y+J.sum = x+I.sum →
    2 ∈ x ::ₘ I → 3 ∈ y ::ₘ J →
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
    2 ≤ x → 3 ≤ y → (∀ a ∈ I, 2 ≤ a) → (∀ b ∈ J, 3 ≤ b) →
    x+I.sum = 2*(I.card+J.card+2) → y+J.sum = x+I.sum →
    2 ∈ x ::ₘ I → 3 ∈ y ::ₘ J → (∃ b ∈ y ::ₘ J, 4 ≤ b) →
    (∀ a ∈ x ::ₘ I, a ≤ 5) → (∃ b ∈ y ::ₘ J, 6 ≤ b) → P x y I J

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
    (∃ a ∈ x ::ₘ I, 6 ≤ a) → (∀ b ∈ y ::ₘ J, b ≤ 5) → P x y I J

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
    2 ≤ x → 3 ≤ y → (∀ a ∈ I, 2 ≤ a) → (∀ b ∈ J, 3 ≤ b) →
    x+I.sum = 2*(I.card+J.card+2) → y+J.sum = x+I.sum →
    (x ::ₘ I).count 2 = 1 → 3 ∈ y ::ₘ J →
    (∃ a ∈ x ::ₘ I, 6 ≤ a) → (∃ b ∈ y ::ₘ J, 6 ≤ b) →
    ((x ::ₘ I).count 3 ≤ 1 ∨ (y ::ₘ J).count 3 ≤ 1) → P x y I J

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
theorem tipX : T 1 2 1 0 (0) (0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 1 0
    [1000] [10, 0]
    [10, 0] [10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem tipY : T 2 1 0 1 (0) (0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 0 1
    [10] [1, 0]
    [1, 0] [1, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

section
variable {k n x y : ℕ} {I J : Multiset ℕ}
include hw hW hO hP hT in
theorem withLeaf
    (ih : ∀ (x y : ℕ) (I J : Multiset ℕ), I.card + J.card < n →
    2 ≤ x → 2 ≤ y → (∀ a ∈ I, k ≤ a) → (∀ b ∈ J, k ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → y + J.sum = x + I.sum → P x y I J) (lt : I.card + J.card < n)
    (hi : ∀ a ∈ I, k ≤ a) (hj : ∀ b ∈ J, k ≤ b)
    (sx : x + I.sum = 2*(I.card + J.card + 2))
    (sy : y + J.sum = x + I.sum)
    (pay : (2 ≤ x ∧ 2 ≤ y) ∨ (x = 1 ∧ 4 ≤ y ∧ ∃ a ∈ I, 3 ≤ a) ∨
           (y = 1 ∧ 4 ≤ x ∧ ∃ b ∈ J, 3 ≤ b)) :
    P x y I J := by
  rcases pay with ⟨hx,hy⟩ | ⟨rfl,hy,a,ha,h⟩ | ⟨rfl,hx,b,hb,h⟩
  · exact ih _ _ _ _ lt hx hy hi hj sx sy
  · obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem ha
    simp only [Multiset.card_cons,Multiset.sum_cons] at lt sx sy
    have base := ih (a-1) (y-2) K J (by omega) (by omega) (by omega)
      (fun i hi' => hi i (Multiset.mem_cons_of_mem hi')) hj (by omega) (by omega)
    have h' := glue @wt @hw @W @hW @O @hO P hP T hT (tipX @wt @hw @W @hW T hT) base
    simpa [Nat.sub_add_cancel (show 1 ≤ a by omega),Nat.sub_add_cancel (show 2 ≤ y by omega)] using h'
  · obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem hb
    simp only [Multiset.card_cons,Multiset.sum_cons] at lt sx sy
    have base := ih (x-2) (b-1) I K (by omega) (by omega) (by omega)
      hi (fun i hj' => hj i (Multiset.mem_cons_of_mem hj')) (by omega) (by omega)
    have h' := glue @wt @hw @W @hW @O @hO P hP T hT (tipY @wt @hw @W @hW T hT) base
    simpa [Nat.sub_add_cancel (show 1 ≤ b by omega),Nat.sub_add_cancel (show 2 ≤ x by omega)] using h'
end
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem ddBB : T 3 2 2 3 (3 ::ₘ 0) (3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 2
    [1202, 2112, 210, 1001] [22, 21, 20, 12, 11, 10, 1, 0]
    [22, 21, 20, 12, 11, 10, 1, 0] [22, 12, 21, 11, 1, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem ddCB : T 3 2 3 3 (2 ::ₘ 0) (3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 2
    [202, 2012, 1210, 101] [22, 21, 20, 11, 10, 2, 1, 0]
    [22, 21, 20, 11, 10, 2, 1, 0] [22, 2, 21, 11, 1, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem ddCA : T 3 2 3 0 (2 ::ₘ 0) (3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 2
    [202, 2012, 1210, 101] [22, 21, 20, 11, 10, 2, 1, 0]
    [22, 21, 20, 11, 10, 2, 1, 0] [22, 2, 21, 11, 1, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem ddAB : T 3 2 0 3 (2 ::ₘ 3 ::ₘ 0) (3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 2
    [1202, 2112, 210, 1001] [22, 21, 20, 12, 11, 10, 1, 0]
    [22, 21, 20, 12, 11, 10, 1, 0] [22, 12, 21, 11, 1, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem ddAA : T 3 2 0 0 (2 ::ₘ 3 ::ₘ 0) (3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 2
    [1202, 2112, 210, 1001] [22, 21, 20, 12, 11, 10, 1, 0]
    [22, 21, 20, 12, 11, 10, 1, 0] [22, 12, 21, 11, 1, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem deBC : T 2 3 2 4 (3 ::ₘ 3 ::ₘ 0) (3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 2
    [1302, 2112, 3220, 2010, 1010] [32, 30, 22, 21, 20, 12, 11, 10, 1, 0]
    [32, 30, 22, 21, 20, 12, 11, 10, 1, 0] [32, 22, 12, 21, 11, 1, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem deAC : T 2 3 0 4 (2 ::ₘ 3 ::ₘ 3 ::ₘ 0) (3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 2
    [1302, 2112, 3220, 2010, 1010] [32, 30, 22, 21, 20, 12, 11, 10, 1, 0]
    [32, 30, 22, 21, 20, 12, 11, 10, 1, 0] [32, 22, 12, 21, 11, 1, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem dfBA : T 2 4 2 0 (3 ::ₘ 3 ::ₘ 0) (3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 2
    [2321, 2101, 2002, 1321, 102] [32, 31, 22, 21, 20, 12, 11, 10, 2, 0]
    [32, 31, 22, 21, 20, 12, 11, 10, 2, 0] [32, 22, 12, 2, 31, 21, 11, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem efDA : T 1 4 4 0 (2 ::ₘ 3 ::ₘ 0) (3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 2
    [1201, 322, 2021, 101, 202] [32, 22, 21, 20, 11, 10, 2, 1, 0]
    [32, 22, 21, 20, 11, 10, 2, 1, 0] [32, 22, 2, 21, 11, 1, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
variable {a b s t x y l r : ℕ} {I J A B : Multiset ℕ}

theorem roomFacts {u : ℕ} {K : Multiset ℕ} (hi : ∀ i ∈ I, 2 ≤ i)
    (hx : (if s = 0 then u+a else s) = x)
    (hi' : (if s = 0 then A + K else A + ((u+a) ::ₘ K)) = I) :
    (∀ i ∈ K, 2 ≤ i) ∧ I.card = A.card + K.card + (if s = 0 then 0 else 1) ∧
      x + I.sum = u + K.sum + a + s + A.sum := by
  subst x I
  by_cases h : s = 0 <;> simp [h] at hi ⊢
  · exact ⟨fun i h => hi i (.inr h),by omega⟩
  · exact ⟨fun i h => hi.2 i (.inr h),by omega⟩

include hw hW hO hP hT in
set_option maxHeartbeats 800000 in
theorem applyPiece (d : (∀ (x y : ℕ) (K L : Multiset ℕ), K.card + L.card < I.card+J.card →
    2 ≤ x → 2 ≤ y → (∀ a ∈ K, 2 ≤ a) → (∀ b ∈ L, 2 ≤ b) →
    x + K.sum = 2*(K.card + L.card + 2) → y + L.sum = x + K.sum → P x y K L) ∧
    (∀ i ∈ I, 2 ≤ i) ∧ (∀ j ∈ J, 3 ≤ j) ∧
    x+I.sum=2*(I.card+J.card+2) ∧ y+J.sum=x+I.sum)
    (tile : T a b s t A B)
    (pay : (l = 2 ∧ r = 2) ∨ (l = 1 ∧ r = 4) ∨ (l = 4 ∧ r = 1))
    (u : ∃ u : ℕ, ∃ K : Multiset ℕ, l ≤ u ∧ (l = 1 → ∃ z ∈ K, 3 ≤ z) ∧
    (if s = 0 then u+a else s) = x ∧
    (if s = 0 then A + K else A + ((u+a) ::ₘ K)) = I) (v : ∃ u : ℕ, ∃ K : Multiset ℕ, r ≤ u ∧ (r = 1 → ∃ z ∈ K, 3 ≤ z) ∧
    (if t = 0 then u+b else t) = y ∧
    (if t = 0 then B + K else B + ((u+b) ::ₘ K)) = J)
    (bal : let n := A.card + B.card + (if s = 0 then 0 else 1) + (if t = 0 then 0 else 1)
           0 < n ∧ a + s + A.sum = 2*n ∧ b + t + B.sum = 2*n) : P x y I J := by
  obtain ⟨c,K,hc,ex,cx,cI⟩ := u
  obtain ⟨f,L,hf,ey,fy,fJ⟩ := v
  obtain ⟨ih,hi,hj,sx,sy⟩ := d
  obtain ⟨hK,ca,cs⟩ := roomFacts hi cx cI
  obtain ⟨hL,fa,fs⟩ := roomFacts (fun z hz => Nat.le_trans (by decide : 2 ≤ 3) (hj z hz)) fy fJ
  dsimp only at bal
  have enough : (2 ≤ c ∧ 2 ≤ f) ∨ (c = 1 ∧ 4 ≤ f ∧ ∃ z ∈ K, 3 ≤ z) ∨
      (f = 1 ∧ 4 ≤ c ∧ ∃ z ∈ L, 3 ≤ z) := by
    rcases pay with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl ⟨hc,hf⟩
    · by_cases h : c = 1
      · exact .inr (.inl ⟨h,hf,ex rfl⟩)
      · exact .inl ⟨by clear ex ey; omega,by clear ex ey; omega⟩
    · by_cases h : f = 1
      · exact .inr (.inr ⟨h,hc,ey rfl⟩)
      · exact .inl ⟨by clear ex ey; omega,by clear ex ey; omega⟩
  clear ex ey pay
  have h := withLeaf @wt @hw @W @hW @O @hO P hP T hT (k:=2) (I:=K) (J:=L) (x:=c) (y:=f) ih (by omega) hK hL
    (by omega) (by omega) enough
  have H := glue @wt @hw @W @hW @O @hO P hP T hT tile h
  rwa [cx,fy,cI,fJ] at H

theorem provide (p : ℕ) (K : Multiset ℕ) (amount : a+l ≤ p)
    (mark : (if s = 0 then p else s) = x)
    (tail : (if s = 0 then A + K else A + (p ::ₘ K)) = I)
    (outside : l = 1 → ∃ z ∈ K, 3 ≤ z) : ∃ u : ℕ, ∃ K : Multiset ℕ, l ≤ u ∧ (l = 1 → ∃ z ∈ K, 3 ≤ z) ∧
    (if s = 0 then u+a else s) = x ∧
    (if s = 0 then A + K else A + ((u+a) ::ₘ K)) = I :=
  ⟨p-a,K,by omega,outside,by rwa [show p-a+a=p by omega],by rwa [show p-a+a=p by omega]⟩
theorem fit {c d n : ℕ} (h : c ≤ (x ::ₘ I).count 2 ∧
      d ≤ (x ::ₘ I).count 3 ∧ ∃ z ∈ x ::ₘ I, n ≤ z) (hn : 4 ≤ n)
    (low : ∀ z ∈ A, z = 2 ∨ z = 3)
    (twos : A.count 2 + (if 2 = x then 1 else 0) ≤ c ∨ A.count 2 = 0)
    (threes : A.count 3 + (if 3 = x then 1 else 0) ≤ d ∨ A.count 3 = 0)
    (pay : if s = 0 then a+l ≤ x ∧ (l = 1 → x < n)
           else x = s ∧ x < n ∧ a+l ≤ n ∧ l ≠ 1) : ∃ u : ℕ, ∃ K : Multiset ℕ, l ≤ u ∧ (l = 1 → ∃ z ∈ K, 3 ≤ z) ∧
    (if s = 0 then u+a else s) = x ∧
    (if s = 0 then A + K else A + ((u+a) ::ₘ K)) = I := by
  obtain ⟨hc,hd,⟨p,hp,hpn⟩⟩ := h
  rw [Multiset.count_cons] at hc hd
  have le : A ≤ I := by
    refine Multiset.le_iff_count.mpr ?_
    intro z
    by_cases k : z ∈ A
    · rcases low z k with rfl | rfl <;> omega
    · rw [Multiset.count_eq_zero_of_notMem k]
      exact Nat.zero_le _
  have eq : A + (I-A) = I := add_tsub_cancel_of_le le
  have spare (hn' : x < n) : p ∈ I-A := by
    have pp := (Multiset.mem_cons.mp hp).resolve_left (by omega)
    have hh : p ∉ A := fun e => by have := low _ e; omega
    apply Multiset.count_pos.mp
    rw [Multiset.count_sub,Multiset.count_eq_zero_of_notMem hh,tsub_zero]
    exact Multiset.count_pos.mpr pp
  split at pay
  · rename_i hs
    exact provide x (I-A) pay.1 (by simp [hs]) (by simpa [hs] using eq)
      (fun e => ⟨p,spare (pay.2 e),by omega⟩)
  · rename_i hs
    obtain ⟨K,hK⟩ := Multiset.exists_cons_of_mem (spare pay.2.1)
    rw [hK] at eq
    exact provide p K (pay.2.2.1.trans hpn) (by simpa [hs] using pay.1.symm)
      (by simpa [hs] using eq) (fun e => False.elim (pay.2.2.2 e))
include hw hW hO hP hT in
set_option maxHeartbeats 2500000 in
theorem dense (d : (∀ (x y : ℕ) (K L : Multiset ℕ), K.card + L.card < I.card+J.card →
    2 ≤ x → 2 ≤ y → (∀ a ∈ K, 2 ≤ a) → (∀ b ∈ L, 2 ≤ b) →
    x + K.sum = 2*(K.card + L.card + 2) → y + L.sum = x + K.sum → P x y K L) ∧
    (∀ i ∈ I, 2 ≤ i) ∧ (∀ j ∈ J, 3 ≤ j) ∧
    x+I.sum=2*(I.card+J.card+2) ∧ y+J.sum=x+I.sum) (hx : 2 ≤ x) (hy : 3 ≤ y)
    (cx : 1 ≤ (x ::ₘ I).count 2 ∧ 2 ≤ (x ::ₘ I).count 3 ∧ ∃ z ∈ x ::ₘ I, 6 ≤ z) (cy : 0 ≤ (y ::ₘ J).count 2 ∧ 2 ≤ (y ::ₘ J).count 3 ∧ ∃ z ∈ y ::ₘ J, 6 ≤ z) : P x y I J := by
  rcases show x=2 ∨ x=3 ∨ x=4 ∨ 5 ≤ x from by omega with rfl|rfl|rfl|h
  · rcases show y=3 ∨ y=4 ∨ y=5 ∨ 6 ≤ y from by omega with rfl|rfl|rfl|h1
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
        (ddBB @wt @hw @W @hW T hT) (by decide)
        (fit cx (by decide) (by simp) (by simp)
          (by simp) (by simp))
        (fit cy (by decide) (by simp) (by simp)
          (by simp) (by simp))
        (by decide +kernel)
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
        (deBC @wt @hw @W @hW T hT) (by decide)
        (fit cx (by decide) (by simp) (by simp)
          (by simp) (by simp))
        (fit cy (by decide) (by simp) (by simp)
          (by simp) (by simp))
        (by decide +kernel)
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=4) (r:=1)
        (dfBA @wt @hw @W @hW T hT) (by decide)
        (fit cx (by decide) (by simp) (by simp)
          (by simp) (by simp))
        (fit cy (by decide) (by simp) (by simp)
          (by simp) (by simp))
        (by decide +kernel)
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
        (dfBA @wt @hw @W @hW T hT) (by decide)
        (fit cx (by decide) (by simp) (by simp)
          (by simp) (by simp))
        (fit cy (by decide) (by simp) (by simp)
          (by simp; omega) (by simp; omega))
        (by decide +kernel)
  · rcases show y=3 ∨ 4 ≤ y from by omega with rfl|h1
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
        (ddCB @wt @hw @W @hW T hT) (by decide)
        (fit cx (by decide) (by simp) (by simp)
          (by simp) (by simp))
        (fit cy (by decide) (by simp) (by simp)
          (by simp) (by simp))
        (by decide +kernel)
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
        (ddCA @wt @hw @W @hW T hT) (by decide)
        (fit cx (by decide) (by simp) (by simp)
          (by simp) (by simp))
        (fit cy (by decide) (by simp) (by simp)
          (by simp; omega) (by simp; omega))
        (by decide +kernel)
  · rcases show y=3 ∨ y=4 ∨ y=5 ∨ 6 ≤ y from by omega with rfl|rfl|rfl|h1
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=1) (r:=4)
        (ddAB @wt @hw @W @hW T hT) (by decide)
        (fit cx (by decide) (by simp) (by simp)
          (by simp) (by simp))
        (fit cy (by decide) (by simp) (by simp)
          (by simp) (by simp))
        (by decide +kernel)
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
        (deAC @wt @hw @W @hW T hT) (by decide)
        (fit cx (by decide) (by simp) (by simp)
          (by simp) (by simp))
        (fit cy (by decide) (by simp) (by simp)
          (by simp) (by simp))
        (by decide +kernel)
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=4) (r:=1)
        (efDA @wt @hw @W @hW T hT) (by decide)
        (fit cx (by decide) (by simp) (by simp)
          (by simp) (by simp))
        (fit cy (by decide) (by simp) (by simp)
          (by simp) (by simp))
        (by decide +kernel)
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=1) (r:=4)
        (ddAA @wt @hw @W @hW T hT) (by decide)
        (fit cx (by decide) (by simp) (by simp)
          (by simp) (by simp))
        (fit cy (by decide) (by simp) (by simp)
          (by simp; omega) (by simp; omega))
        (by decide +kernel)
  · rcases show y=3 ∨ 4 ≤ y from by omega with rfl|h1
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
        (ddAB @wt @hw @W @hW T hT) (by decide)
        (fit cx (by decide) (by simp) (by simp; omega)
          (by simp [show 3 ≠ x by omega]) (by simp; omega))
        (fit cy (by decide) (by simp) (by simp)
          (by simp) (by simp))
        (by decide +kernel)
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
        (ddAA @wt @hw @W @hW T hT) (by decide)
        (fit cx (by decide) (by simp) (by simp; omega)
          (by simp [show 3 ≠ x by omega]) (by simp; omega))
        (fit cy (by decide) (by simp) (by simp)
          (by simp; omega) (by simp; omega))
        (by decide +kernel)

end

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1.H3 := by
  intro low right left sparse x y I J ih hx hy hi hj sx sy cx cy non rem
  by_cases mx : ∀ z ∈ x ::ₘ I, z ≤ 5
  · by_cases my : ∀ z ∈ y ::ₘ J, z ≤ 5
    · exact low x y I J ih hx hy hi hj sx sy cx cy mx my
    push Not at my
    exact right x y I J ih hx hy hi hj sx sy cx cy non mx my
  push Not at mx
  by_cases my : ∀ z ∈ y ::ₘ J, z ≤ 5
  · exact left x y I J ih hx hy hi hj sx sy cx cy non mx my
  push Not at my
  have one : (x ::ₘ I).count 2 = 1 := by
    rcases rem with h|h|h
    · exact h
    · obtain ⟨i,hm,hg⟩ := mx
      have := h i hm
      omega
    · obtain ⟨i,hm,hg⟩ := my
      have := h i hm
      omega
  by_cases few : (x ::ₘ I).count 3 ≤ 1 ∨ (y ::ₘ J).count 3 ≤ 1
  · exact sparse x y I J ih hx hy hi hj sx sy one cy mx my few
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
  refine dense @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
    P (by intros; rfl) T (by intros; rfl) ⟨?_,hi,hj,sx,sy⟩ hx hy
    ⟨one.ge,by omega,mx⟩ ⟨Nat.zero_le _,by omega,my⟩
  intro u v K L lt hu hv hk hl
  exact ih u v K L lt hu hv
    (fun i hi => Nat.le_trans (by decide : 1 ≤ 2) (hk i hi))
    (fun j hj => Nat.le_trans (by decide : 1 ≤ 2) (hl j hj))

end OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1
