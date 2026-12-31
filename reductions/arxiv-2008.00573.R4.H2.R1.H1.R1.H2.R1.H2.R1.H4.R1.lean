import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H2_R1

/-!
# Triangles with at least two small vertex degrees

Four monogon insertions reduce the degrees below five to seven
short lists when a vertex has degree at least ten. The remaining
degrees above six have total excess at most eight in three of
these cases. Uses the ancestor insertion and tile verifier from
gp4 and gp11 and gp10's mark transfer, in xa1's formulation.
-/

namespace OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
  ∀ x (I J : Multiset ℕ),
    (∀ i ∈ x ::ₘ I, 3≤ i) → (∀ j ∈ J, j=3) →
    x+I.sum=2*(I.card+J.card+2) → 3+J.sum=x+I.sum →
    let L := x ::ₘ I
    (∀ i ∈ L, i≤9) → (∃ a ∈ L, ∃ b ∈ L, a<b ∧ b<6) → P x 3 I J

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
    (∀ i ∈ x ::ₘ I, 3≤ i) → (∀ j ∈ J, j=3) →
    x+I.sum=2*(I.card+J.card+2) → 3+J.sum=x+I.sum →
    let L := x ::ₘ I
    (∃ z ∈ L, 10≤z) →
    let d := L.count 3
    let e := L.count 4
    let f := L.count 5
    1≤f → d+e=1 → P x 3 I J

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
  ∀ x (I J : Multiset ℕ),
    (∀ i ∈ x ::ₘ I, 3≤ i) → (∀ j ∈ J, j=3) →
    x+I.sum=2*(I.card+J.card+2) → 3+J.sum=x+I.sum →
    let L := x ::ₘ I
    (∃ z ∈ L, 10≤z) →
    let d := L.count 3
    let e := L.count 4
    let f := L.count 5
    1≤f → d=0 → 2≤e → e≤3 → P x 3 I J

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
    (∀ i ∈ x ::ₘ I, 3≤ i) → (∀ j ∈ J, j=3) →
    x+I.sum=2*(I.card+J.card+2) → 3+J.sum=x+I.sum →
    let L := x ::ₘ I
    (∃ z ∈ L, 10≤z) →
    let d := L.count 3
    let e := L.count 4
    let f := L.count 5
    ((d=2 ∧ e=0 ∧ 1≤f ∧ f≤2) ∨ (d=1 ∧ e=1 ∧ f≤2) ∨ (d=1 ∧ e=2 ∧ f=0)) → P x 3 I J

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
theorem monoDEEE : T 7 1 0 0 (3 ::ₘ 4 ::ₘ 4 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 7
    [4470, 4101, 4212, 4023, 3034, 224, 3245, 2115, 3156, 1406, 4336] [47, 46, 43, 42, 41, 40, 36, 35, 34, 33, 25, 24, 16, 15, 10, 11, 21, 22, 4, 3, 2]
    [47, 46, 43, 42, 41, 40, 36, 35, 34, 33, 25, 24, 22, 21, 16, 15, 11, 10, 4, 3, 2] [47, 46, 36, 16, 35, 25, 15, 34, 24, 4, 43, 33, 3, 42, 22, 2, 41, 21, 11, 40, 10] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem monoDEEF : T 6 1 0 0 (3 ::ₘ 4 ::ₘ 4 ::ₘ 5 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 7
    [4470, 4301, 4112, 2123, 134, 1314, 3405, 4225, 3256, 2036, 346] [47, 45, 42, 41, 40, 36, 35, 34, 30, 31, 26, 25, 23, 22, 14, 11, 12, 13, 6, 4, 3]
    [47, 45, 42, 41, 40, 36, 35, 34, 31, 30, 26, 25, 23, 22, 14, 13, 12, 11, 6, 4, 3] [47, 36, 26, 6, 45, 35, 25, 34, 14, 4, 23, 13, 3, 42, 22, 12, 41, 31, 11, 40, 30] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem monoDDFFF : T 7 1 0 0 (3 ::ₘ 3 ::ₘ 5 ::ₘ 5 ::ₘ 5 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 9
    [5590, 5201, 5312, 5023, 4034, 324, 4345, 1356, 3216, 2507, 5437, 2478, 4158, 1268] [59, 57, 53, 52, 51, 50, 48, 47, 45, 44, 43, 36, 35, 34, 28, 27, 18, 15, 16, 26, 20, 21, 31, 32, 4, 3, 2]
    [59, 57, 53, 52, 51, 50, 48, 47, 45, 44, 43, 36, 35, 34, 32, 31, 28, 27, 26, 21, 20, 18, 16, 15, 4, 3, 2] [59, 48, 28, 18, 57, 47, 27, 36, 26, 16, 45, 35, 15, 44, 34, 4, 53, 43, 3, 52, 32, 2, 51, 31, 21, 50, 20] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem monoDEFFF : T 6 1 0 0 (3 ::ₘ 4 ::ₘ 5 ::ₘ 5 ::ₘ 5 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 9
    [5590, 5201, 5312, 4323, 4034, 1045, 335, 1356, 3216, 2507, 5427, 2478, 4148, 1268] [59, 57, 52, 51, 50, 48, 47, 44, 43, 42, 36, 35, 33, 32, 31, 28, 27, 20, 21, 26, 18, 16, 15, 14, 5, 4, 3]
    [59, 57, 52, 51, 50, 48, 47, 44, 43, 42, 36, 35, 33, 32, 31, 28, 27, 26, 21, 20, 18, 16, 15, 14, 5, 4, 3] [59, 48, 28, 18, 57, 47, 27, 36, 26, 16, 35, 15, 5, 44, 14, 4, 43, 33, 3, 52, 42, 32, 51, 31, 21, 50, 20] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

end
theorem classify (d e f : ℕ)
    (ne : (1≤d ∧ 1≤e) ∨ (1≤d ∧ 1≤f) ∨ (1≤e ∧ 1≤f))
    (r : 2≤d → 1≤e → False)
    (s : 3≤d → 1≤f → False)
    (t : 4≤e → 1≤f → False)
    (a : ¬ (1≤d ∧ 3≤e))
    (b : ¬ (1≤d ∧ 2≤e ∧ 1≤f))
    (c : ¬ (2≤d ∧ 3≤f))
    (g : ¬ (1≤d ∧ 1≤e ∧ 3≤f)) :
    (1≤f ∧ d+e=1) ∨ (1≤f ∧ d=0 ∧ 2≤e ∧ e≤3) ∨
    (d=2 ∧ e=0 ∧ 1≤f ∧ f≤2) ∨ (d=1 ∧ e=1 ∧ f≤2) ∨ (d=1 ∧ e=2 ∧ f=0) := by
  by_cases p : 1≤d
  · have ue : e<3 := Nat.lt_of_not_ge fun h => a ⟨p,h⟩
    clear a t
    by_cases q : 1≤e
    · have ud : d<2 := Nat.lt_of_not_ge fun h => r h q
      have uf : f<3 := Nat.lt_of_not_ge fun h => g ⟨p,q,h⟩
      clear g c r s ne
      by_cases k : 2≤e
      · have : f<1 := Nat.lt_of_not_ge fun h => b ⟨p,k,h⟩
        exact Or.inr (.inr (.inr (.inr ⟨by omega,by omega,by omega⟩)))
      exact Or.inr (.inr (.inr (.inl ⟨by omega,by omega,Nat.le_of_lt_succ uf⟩)))
    clear g b r
    have hf : 1≤f := by clear c s; omega
    have ud : d<3 := Nat.lt_of_not_ge fun h => s h hf
    clear ne s
    by_cases k : 2≤d
    · have uf : f<3 := Nat.lt_of_not_ge fun h => c ⟨k,h⟩
      exact Or.inr (.inr (.inl ⟨by omega,by omega,hf,Nat.le_of_lt_succ uf⟩))
    exact Or.inl ⟨hf,by omega⟩
  clear a b c g r s
  have hf : 1≤f := by clear t; omega
  have ue : e<4 := Nat.lt_of_not_ge fun h => t h hf
  clear t
  by_cases q : 2≤e
  · exact Or.inr (.inl ⟨hf,by omega,q,Nat.le_of_lt_succ ue⟩)
  exact Or.inl ⟨hf,by omega⟩


set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro nine pair many few x I J ih hx hi hj sx sy _ mix guard
  have lo : ∀ a ∈ x ::ₘ I, 3 ≤ a := fun a h =>
    (Multiset.mem_cons.mp h).elim (fun k => k.symm ▸ hx) (hi a)
  by_cases g : ∀ i ∈ x ::ₘ I, i≤9
  · exact nine x I J lo hj sx sy g mix
  push Not at g
  obtain ⟨z,hz,large⟩ := g
  have high : ∃ z ∈ x ::ₘ I, 10≤z := ⟨z,hz,large⟩
  obtain ⟨K,eq⟩ := Multiset.exists_cons_of_mem hz
  let d := (x ::ₘ I).count 3
  let e := (x ::ₘ I).count 4
  let f := (x ::ₘ I).count 5
  have ne : (1≤d ∧ 1≤e) ∨ (1≤d ∧ 1≤f) ∨ (1≤e ∧ 1≤f) := by
    obtain ⟨a,ha,b,hb,u,v⟩ := mix
    have := lo a ha
    have pa := Multiset.count_pos.mpr ha
    have pb := Multiset.count_pos.mpr hb
    rcases show (a=3 ∧ b=4) ∨ (a=3 ∧ b=5) ∨ (a=4 ∧ b=5) by omega with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl ⟨pa,pb⟩
    · exact Or.inr (.inl ⟨pa,pb⟩)
    · exact Or.inr (.inr ⟨pa,pb⟩)
  obtain ⟨a,b,c⟩ := guard z hz
  have r : 2≤d → 1≤e → False := fun h k => (by omega : ¬z<8) (a h (Multiset.count_pos.mp k))
  have s : 3≤d → 1≤f → False := fun h k => (by omega : ¬z<10) (b h (Multiset.count_pos.mp k))
  have t : 4≤e → 1≤f → False := fun h k => (by omega : ¬z<9) (c h (Multiset.count_pos.mp k))
  have cd : d=K.count 3 := by unfold d; rw [eq,Multiset.count_cons,if_neg (show 3≠z by omega),Nat.add_zero]
  have ce : e=K.count 4 := by unfold e; rw [eq,Multiset.count_cons,if_neg (show 4≠z by omega),Nat.add_zero]
  have cf : f=K.count 5 := by unfold f; rw [eq,Multiset.count_cons,if_neg (show 5≠z by omega),Nat.add_zero]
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


  have hi' : ∀ i ∈ I, 2 ≤ i := fun i h => le_trans (by decide) (hi i h)
  have rx : 2 ≤ x := le_trans (by decide) hx
  have z8 : 8 ≤ z := le_trans (by decide) large
  have z9 : 9 ≤ z := le_trans (by decide) large
  by_cases bad0 : 1≤d ∧ 3≤e
  · refine OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H2_R1.useMono @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl) P (by intros; rfl)
      T (by intros; rfl) (m:=7) ih rx hi' hj sx sy
      (monoDEEE @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl)) eq z9 ?_ (by decide)
    refine Multiset.le_iff_count.mpr ?_
    intro j
    by_cases j3 : j=3
    · subst j
      rw [← show d=K.count 3 from cd]
      simpa [Multiset.count_cons] using bad0.1
    by_cases j4 : j=4
    · subst j
      rw [← show e=K.count 4 from ce]
      simpa [Multiset.count_cons] using bad0.2
    simp [j3,j4]
  by_cases bad1 : 1≤d ∧ 2≤e ∧ 1≤f
  · refine OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H2_R1.useMono @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl) P (by intros; rfl)
      T (by intros; rfl) (m:=7) ih rx hi' hj sx sy
      (monoDEEF @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl)) eq z8 ?_ (by decide)
    refine Multiset.le_iff_count.mpr ?_
    intro j
    by_cases j3 : j=3
    · subst j
      rw [← show d=K.count 3 from cd]
      simpa [Multiset.count_cons] using bad1.1
    by_cases j4 : j=4
    · subst j
      rw [← show e=K.count 4 from ce]
      simpa [Multiset.count_cons] using bad1.2.1
    by_cases j5 : j=5
    · subst j
      rw [← show f=K.count 5 from cf]
      simpa [Multiset.count_cons] using bad1.2.2
    simp [j3,j4,j5]
  by_cases bad2 : 2≤d ∧ 3≤f
  · refine OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H2_R1.useMono @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl) P (by intros; rfl)
      T (by intros; rfl) (m:=9) ih rx hi' hj sx sy
      (monoDDFFF @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl)) eq z9 ?_ (by decide)
    refine Multiset.le_iff_count.mpr ?_
    intro j
    by_cases j3 : j=3
    · subst j
      rw [← show d=K.count 3 from cd]
      simpa [Multiset.count_cons] using bad2.1
    by_cases j5 : j=5
    · subst j
      rw [← show f=K.count 5 from cf]
      simpa [Multiset.count_cons] using bad2.2
    simp [j3,j5]
  by_cases bad3 : 1≤d ∧ 1≤e ∧ 3≤f
  · refine OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H2_R1.useMono @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl) P (by intros; rfl)
      T (by intros; rfl) (m:=9) ih rx hi' hj sx sy
      (monoDEFFF @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl)) eq z8 ?_ (by decide)
    refine Multiset.le_iff_count.mpr ?_
    intro j
    by_cases j3 : j=3
    · subst j
      rw [← show d=K.count 3 from cd]
      simpa [Multiset.count_cons] using bad3.1
    by_cases j4 : j=4
    · subst j
      rw [← show e=K.count 4 from ce]
      simpa [Multiset.count_cons] using bad3.2.1
    by_cases j5 : j=5
    · subst j
      rw [← show f=K.count 5 from cf]
      simpa [Multiset.count_cons] using bad3.2.2
    simp [j3,j4,j5]

  rcases classify d e f ne r s t bad0 bad1 bad2 bad3 with h|h|h
  · exact pair x I J lo hj sx sy high h.1 h.2
  · exact many x I J lo hj sx sy high h.1 h.2.1 h.2.2.1 h.2.2.2
  exact few x I J lo hj sx sy high h

end OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
