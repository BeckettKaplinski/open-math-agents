import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1

/-!
# Two or more twos against a triangle

Credit to xa1 (#400782) and gp4 and gp11 for the parent insertion,
reader and leaf lemmas. We also use the parity criterion of r3 (#397520)
and the flag characterization due to Cameron-Lyons.

Select a triangle and two twos, and take a vertex and a face of degree
at least six. Most marks admit a small spherical insertion. Two difficult
pairs have a short arithmetic classification, leaving exactly two explicit
seven-rectangle examples. For each, two transpositions suffice to certify
the obstruction to orientation.
-/

namespace OMA.P_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H2
open Finset Equiv Equiv.Perm

def wt : ∀ {V : Type} [DecidableEq V], (Bool → V) → V → ℕ := fun {_} [_] a i => (if a false=i then 1 else 0)+(if a true=i then 1 else 0)
def W : ∀ {V F : Type} [DecidableEq V] [DecidableEq F], List ((Bool → V) × (Bool → F)) → (V → F → Prop) → Prop := fun {V F} [_] [_] L C =>
    (∀ i j, Even (L.map fun r => wt r.1 i * wt r.2 j).sum) ∧
    (∀ r∈L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r∈L, ∀ b, z (r.1 b) (r.2 false)=z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j=z i k) ∧
    (∀ z : V → F → Bool, (∀ r∈L, ∀ b, z (r.1 false) (r.2 b)=z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j=z k j) ∧
    (∀ z : V → F → Bool, (∀ r∈L, ∀ b c, z (r.1 b) (r.2 c)=z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j=z k l)

abbrev Rect (V F : Type) := (Bool → V) × (Bool → F)
def O {V F : Type} (L : List (Rect V F)) : Prop :=
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
      ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a
def P (x y : ℕ) (I J : Multiset ℕ) : Prop :=
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List (Rect V F)) (C : V → F → Prop) (i : V) (j : F),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    univ.val.map d = x ::ₘ I ∧ univ.val.map t = y ::ₘ J ∧ d i = x ∧ t j = y ∧ C i j ∧ W L C ∧ O L

def T (a b x y : ℕ) (A B : Multiset ℕ) : Prop := ∃ (n m : ℕ) (L : List ((Bool → Option (Fin n)) × (Bool → Option (Fin m))))
      (C : Option (Fin n) → Option (Fin m) → Prop) (i : Option (Fin n)) (j : Option (Fin m)),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    d none = a ∧ t none = b ∧
    univ.val.map (d ∘ some) = (if x = 0 then A else x ::ₘ A) ∧
    univ.val.map (t ∘ some) = (if y = 0 then B else y ::ₘ B) ∧
    (if i.isSome then d i = x ∧ x ≠ 0 else x = 0) ∧
    (if j.isSome then t j = y ∧ y ≠ 0 else y = 0) ∧
    C none none ∧ C i j ∧ W L C

namespace More
open OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1.ExtendedGlue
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

/-- The lower bound k applies to the unmarked entries. Use 2 in the
minimum-two induction and 1 when there are also leaves. -/
def IH (P : ℕ → ℕ → Multiset ℕ → Multiset ℕ → Prop) (k n : ℕ) : Prop :=
  ∀ (x y : ℕ) (I J : Multiset ℕ), I.card + J.card < n →
    2 ≤ x → 2 ≤ y → (∀ a ∈ I, k ≤ a) → (∀ b ∈ J, k ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → y + J.sum = x + I.sum → P x y I J

section
variable {k n x y : ℕ} {I J : Multiset ℕ}
include hw hW hO hP hT in
theorem withLeaf
    (ih : IH P k n) (lt : I.card + J.card < n)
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
theorem theta3CA : T 3 2 3 0 (2 ::ₘ 0) (3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 2
    [202, 2012, 1210, 101] [22, 21, 20, 11, 10, 2, 1, 0]
    [22, 21, 20, 11, 10, 2, 1, 0] [22, 2, 21, 11, 1, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem theta5DC : T 3 4 3 5 (2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 2
    [4012, 210, 2401, 1320, 3020, 4120] [42, 41, 40, 32, 12, 10, 30, 21, 20, 2, 1, 0]
    [42, 41, 40, 32, 30, 21, 20, 12, 10, 2, 1, 0] [42, 12, 32, 2, 41, 21, 1, 40, 10, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem squareAB : T 2 4 0 4 (2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 1
    [3010, 110, 1210, 2310] [31, 30, 21, 20, 11, 10, 1, 0]
    [31, 30, 21, 20, 11, 10, 1, 0] [31, 21, 11, 1, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem cycAA : T 2 3 0 0 (2 ::ₘ 2 ::ₘ 0) (3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 1
    [2010, 110, 1210] [21, 20, 11, 10, 1, 0]
    [21, 20, 11, 10, 1, 0] [21, 11, 1, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem cycAB : T 2 3 0 3 (2 ::ₘ 2 ::ₘ 0) (0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 1
    [2010, 110, 1210] [21, 20, 11, 10, 1, 0]
    [21, 20, 11, 10, 1, 0] [21, 11, 1, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem cycBA : T 2 3 2 0 (2 ::ₘ 0) (3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 1
    [2010, 110, 1210] [21, 20, 11, 10, 1, 0]
    [21, 20, 11, 10, 1, 0] [21, 11, 1, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem cycBB : T 2 3 2 3 (2 ::ₘ 0) (0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 1
    [2010, 110, 1210] [21, 20, 11, 10, 1, 0]
    [21, 20, 11, 10, 1, 0] [21, 11, 1, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem penDB : T 1 5 3 3 (2 ::ₘ 2 ::ₘ 0) (0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 1
    [3011, 110, 201, 1210] [31, 21, 20, 11, 10, 1, 0]
    [31, 21, 20, 11, 10, 1, 0] [31, 21, 11, 1, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem penDA : T 1 5 3 0 (2 ::ₘ 2 ::ₘ 0) (3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 1
    [3011, 110, 201, 1210] [31, 21, 20, 11, 10, 1, 0]
    [31, 21, 20, 11, 10, 1, 0] [31, 21, 11, 1, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem theDA : T 3 3 3 0 (2 ::ₘ 2 ::ₘ 0) (3 ::ₘ 4 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 2
    [3002, 201, 2310, 1021, 3121] [32, 31, 30, 21, 20, 12, 11, 2, 1, 0]
    [32, 31, 30, 21, 20, 12, 11, 2, 1, 0] [32, 12, 2, 31, 21, 11, 1, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem theDC : T 3 3 3 4 (2 ::ₘ 2 ::ₘ 0) (3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 2
    [3012, 210, 2301, 1020, 3120] [32, 31, 30, 21, 20, 12, 10, 2, 1, 0]
    [32, 31, 30, 21, 20, 12, 10, 2, 1, 0] [32, 12, 2, 31, 21, 1, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem xfourDC : T 1 4 3 5 (2 ::ₘ 2 ::ₘ 4 ::ₘ 0) (3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 2
    [4022, 320, 302, 3101, 3210, 1201] [42, 32, 31, 21, 20, 11, 10, 30, 2, 0]
    [42, 32, 31, 30, 21, 20, 11, 10, 2, 0] [42, 32, 2, 31, 21, 11, 20, 10, 30, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem xthreeEB : T 2 4 3 5 (2 ::ₘ 2 ::ₘ 3 ::ₘ 0) (3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 2
    [4320, 1420, 2010, 120, 3201, 312] [42, 40, 32, 31, 30, 21, 20, 12, 10, 2, 1, 0]
    [42, 40, 32, 31, 30, 21, 20, 12, 10, 2, 1, 0] [42, 32, 12, 2, 31, 21, 1, 40, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem xFiveAB : T 4 1 0 4 (2 ::ₘ 2 ::ₘ 0) (3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 2
    [201, 2202, 1001, 1201] [22, 21, 20, 11, 10, 1, 0]
    [22, 21, 20, 11, 10, 1, 0] [22, 21, 11, 1, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem twoTriBB : T 4 2 4 4 (2 ::ₘ 2 ::ₘ 0) (3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 3
    [1010, 3031, 3202, 2002, 323, 1301] [33, 32, 31, 30, 22, 20, 11, 10, 3, 2, 1, 0]
    [33, 32, 31, 30, 22, 20, 11, 10, 3, 2, 1, 0] [33, 3, 32, 22, 2, 31, 11, 1, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem oneTriEC : T 1 5 4 4 (2 ::ₘ 2 ::ₘ 3 ::ₘ 0) (3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 2
    [4022, 120, 201, 1320, 312, 2301] [42, 32, 31, 30, 21, 20, 12, 10, 2, 1, 0]
    [42, 32, 31, 30, 21, 20, 12, 10, 2, 1, 0] [42, 32, 12, 2, 31, 21, 1, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem fiveBA : T 2 2 4 0 (2 ::ₘ 2 ::ₘ 0) (3 ::ₘ 5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 2
    [321, 110, 321, 201, 1210] [32, 31, 21, 20, 11, 10, 2, 1, 0]
    [32, 31, 21, 20, 11, 10, 2, 1, 0] [32, 2, 31, 21, 11, 1, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem fourParBC : T 2 3 4 4 (2 ::ₘ 2 ::ₘ 4 ::ₘ 0) (3 ::ₘ 4 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 3
    [331, 432, 4332, 120, 3120, 201, 3201] [43, 42, 33, 32, 31, 30, 21, 20, 12, 10, 3, 2, 1, 0]
    [43, 42, 33, 32, 31, 30, 21, 20, 12, 10, 3, 2, 1, 0] [43, 33, 3, 42, 32, 12, 2, 31, 21, 1, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
end
end More

theorem tree {X K : Type} [BEq K] [LawfulBEq K] (k : X → K) (adj : X → X → Bool)
    (S : List X) (z : X → Bool) (hz : ∀ p q, adj p q → k p = k q → z p = z q)
    (check : (S.foldr (fun p (v : Bool × List X) =>
      (v.1 && (v.2.all (fun q => k p != k q) || v.2.any (fun q => k p == k q && adj p q)), p :: v.2))
        (true,[])).1 = true) :
    ∀ p ∈ S, ∀ q ∈ S, k p = k q → z p = z q := by
  let step := fun p (v : Bool × List X) =>
    (v.1 && (v.2.all (fun q => k p != k q) || v.2.any (fun q => k p == k q && adj p q)), p :: v.2)
  have tail (A : List X) : (A.foldr step (true,[])).2 = A := by
    induction A with
    | nil => rfl
    | cons a A ih => exact congrArg (a :: ·) ih
  change (S.foldr step (true,[])).1 = true at check
  induction S with
  | nil => simp
  | cons a A ih =>
    rw [List.foldr_cons] at check
    change ((A.foldr step (true,[])).1 && ((A.foldr step (true,[])).2.all (fun q => k a != k q) ||
      (A.foldr step (true,[])).2.any (fun q => k a == k q && adj a q))) = true at check
    simp only [tail,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,List.any_eq_true,
      bne_iff_ne,beq_iff_eq] at check
    specialize ih check.1
    have top (q) (hq : q ∈ A) (e : k a = k q) : z a = z q := by
      obtain ⟨b,hb,eb,ha⟩ := check.2.resolve_left (fun h => h q hq e)
      exact (hz a b ha eb).trans (ih b hb q hq (eb.symm.trans e))
    intro p hp q hq e
    rcases List.mem_cons.mp hp with rfl|hp' <;> rcases List.mem_cons.mp hq with rfl|hq'
    · rfl
    · exact top _ hq' e
    · exact (top _ hp' e.symm).symm
    exact ih _ hp' _ hq' e

theorem oddtwo {V F : Type} {L : List (Rect V F)}
    (a b c e : Fin L.length × Bool × Bool)
    (ha : a ≠ b) (hc : c ≠ e) (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c) (hbe : b ≠ e)
    (same : let g := fun z : Fin L.length × Bool × Bool =>
        ((L.get z.1).1 z.2.1, (L.get z.1).2 z.2.2)
      g a = g b ∧ g c = g e)
    (conflict : ∀ s : Fin L.length × Bool × Bool → Bool, (∀ i j k, s (i,j,!k) = !s (i,j,k)) →
      (∀ i j k, s (i,!j,k) = !s (i,j,k)) → s a = !s b → s c = !s e → False) : O L := by
  classical
  let p := Equiv.swap a b
  let q := Equiv.swap c e
  have p₁ : p a = b := swap_apply_left _ _
  have p₂ : p b = a := swap_apply_right _ _
  have p₃ : p c = c := swap_apply_of_ne_of_ne hac.symm hbc.symm
  have p₄ : p e = e := swap_apply_of_ne_of_ne hae.symm hbe.symm
  have q₁ : q a = a := swap_apply_of_ne_of_ne hac hae
  have q₂ : q b = b := swap_apply_of_ne_of_ne hbc hbe
  have q₃ : q c = e := swap_apply_left _ _
  have q₄ : q e = c := swap_apply_right _ _
  refine ⟨p ∘ q, ?_,?_,?_⟩
  · intro z
    by_cases h : z = c
    · simp [h,q₃,q₄,p₃,p₄]
    by_cases k : z = e
    · simp [k,q₃,q₄,p₃,p₄]
    have r : q z = z := swap_apply_of_ne_of_ne h k
    by_cases g : z = a
    · simp [g,p₁,p₂,q₁,q₂]
    by_cases u : z = b
    · simp [u,p₁,p₂,q₁,q₂]
    have v : p z = z := swap_apply_of_ne_of_ne g u
    simp [r,v]
  · intro z
    by_cases h : z = c
    · simp only [Function.comp_apply,h,q₃,p₄]; exact same.2.symm
    by_cases k : z = e
    · simp only [Function.comp_apply,k,q₄,p₃]; exact same.2
    have r : q z = z := swap_apply_of_ne_of_ne h k
    simp only [Function.comp_apply,r]
    by_cases g : z = a
    · rw [g,p₁]; exact same.1.symm
    by_cases u : z = b
    · rw [u,p₂]; exact same.1
    rw [show p z = z from swap_apply_of_ne_of_ne g u]
  · rintro ⟨s,r,v,h⟩
    have f : (p ∘ q) b = a := by simp [q₂,p₂]
    have g : (p ∘ q) e = c := by simp [q₄,p₃]
    exact conflict s (fun i j k => Bool.eq_not_of_ne (r i j k))
      (fun i j k => Bool.eq_not_of_ne (v i j k))
      (Bool.eq_not_of_ne (by simpa only [f] using h b (by rw [f]; exact ha)))
      (Bool.eq_not_of_ne (by simpa only [g] using h e (by rw [g]; exact hc)))
theorem readFull (x y : ℕ) (A B : Multiset ℕ) (n m : ℕ)
    (edges c s r : List ℕ)
    (check :
    let u := fun a : ℕ => if h : a < n then some (⟨a,h⟩ : Fin n) else none
    let v := fun a : ℕ => if h : a < m then some (⟨a,h⟩ : Fin m) else none
    let cell := fun a : ℕ => (u (a/10), v (a%10))
    let L := edges.map fun a =>
      ((fun k : Bool => u (if k then a/100%10 else a/1000)),
       (fun k : Bool => v (if k then a%10 else a/10%10)))
    let C := c.map cell
    let S := s.map cell
    let R := r.map cell
    let i := u n
    let j := v m
    let d := fun u => (L.map fun r => ((if r.1 false = u then (1 : ℕ) else 0) + (if r.1 true = u then (1 : ℕ) else 0))).sum
    let t := fun v => (L.map fun r => ((if r.2 false = v then (1 : ℕ) else 0) + (if r.2 true = v then (1 : ℕ) else 0))).sum
    let adj := fun p q : (Option (Fin n)) × (Option (Fin m)) => L.any fun r => decide (
      ((p.1 = r.1 false ∨ p.1 = r.1 true) ∧ (p.2 = r.2 false ∨ p.2 = r.2 true)) ∧
      ((q.1 = r.1 false ∨ q.1 = r.1 true) ∧ (q.2 = r.2 false ∨ q.2 = r.2 true)))
    univ.val.map d = x ::ₘ A ∧ univ.val.map t = y ::ₘ B ∧
    d i = x ∧ t j = y ∧ (i,j) ∈ C ∧ O L ∧
    (∀ u v, (L.map fun r => ((if r.1 false = u then (1 : ℕ) else 0) + (if r.1 true = u then (1 : ℕ) else 0)) * ((if r.2 false = v then (1 : ℕ) else 0) + (if r.2 true = v then (1 : ℕ) else 0))).sum % 2 = 0) ∧
    (∀ r ∈ L, ∀ b c, (r.1 b,r.2 c) ∈ C) ∧
    (∀ p ∈ C, p ∈ S ∧ p ∈ R) ∧
    (S.foldr (fun p (v : Bool × List ((Option (Fin n)) × (Option (Fin m)))) =>
      (v.1 && (v.2.all (fun q => Prod.fst p != Prod.fst q) || v.2.any (fun q => Prod.fst p == Prod.fst q && adj p q)), p :: v.2))
        (true,[])).1 = true ∧
    (R.foldr (fun p (v : Bool × List ((Option (Fin n)) × (Option (Fin m)))) =>
      (v.1 && (v.2.all (fun q => Prod.snd p != Prod.snd q) || v.2.any (fun q => Prod.snd p == Prod.snd q && adj p q)), p :: v.2))
        (true,[])).1 = true ∧
    (C.foldr (fun p (v : Bool × List ((Option (Fin n)) × (Option (Fin m)))) =>
      (v.1 && (v.2.all (fun q => (fun _ => ()) p != (fun _ => ()) q) || v.2.any (fun q => (fun _ => ()) p == (fun _ => ()) q && adj p q)), p :: v.2))
        (true,[])).1 = true) : P x y A B := by
    let u := fun a : ℕ => if h : a < n then some (⟨a,h⟩ : Fin n) else none
    let v := fun a : ℕ => if h : a < m then some (⟨a,h⟩ : Fin m) else none
    let cell := fun a : ℕ => (u (a/10), v (a%10))
    let L := edges.map fun a =>
      ((fun k : Bool => u (if k then a/100%10 else a/1000)),
       (fun k : Bool => v (if k then a%10 else a/10%10)))
    let C := c.map cell
    let S := s.map cell
    let R := r.map cell
    dsimp only at check
    obtain ⟨hd,ht,hi,hj,hc,ho,he,hcov,htree,h₁,h₂,h₃⟩ := check
    refine ⟨Option (Fin n),Option (Fin m),inferInstance,inferInstance,inferInstance,inferInstance,
      L,fun u v => (u,v) ∈ C,u n,v m,?_,?_,?_,?_,hc,?_,ho⟩
    · simpa only [wt] using hd
    · simpa only [wt] using ht
    · simpa only [wt] using hi
    · simpa only [wt] using hj
    refine ⟨fun u v => Nat.even_iff.mpr (by simpa only [wt] using he u v),hcov,?_,?_,?_⟩
    · intro z hz i j l hp hq
      refine tree Prod.fst _ S (fun p => z p.1 p.2) ?_ h₁ (i,j) ((htree _ hp).1) (i,l) ((htree _ hq).1) rfl
      rintro ⟨c,d⟩ ⟨e,f⟩ hadj eq
      simp only [List.any_eq_true,decide_eq_true_eq] at hadj
      obtain ⟨r,hr,⟨hc,hd⟩,he,hf⟩ := hadj
      simp only at hc hd he hf eq ⊢
      subst e
      rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;> rcases hf with rfl|rfl <;>
        first | rfl | exact hz r hr false | exact hz r hr true | exact (hz r hr false).symm | exact (hz r hr true).symm
    · intro z hz j i l hp hq
      refine tree Prod.snd _ R (fun p => z p.1 p.2) ?_ h₂ (i,j) ((htree _ hp).2) (l,j) ((htree _ hq).2) rfl
      rintro ⟨c,d⟩ ⟨e,f⟩ hadj eq
      simp only [List.any_eq_true,decide_eq_true_eq] at hadj
      obtain ⟨r,hr,⟨hc,hd⟩,he,hf⟩ := hadj
      simp only at hc hd he hf eq ⊢
      subst f
      rcases hd with rfl|rfl <;> rcases hc with rfl|rfl <;> rcases he with rfl|rfl <;>
        first | rfl | exact hz r hr false | exact hz r hr true | exact (hz r hr false).symm | exact (hz r hr true).symm
    · intro z hz i j k l hp hq
      refine tree (fun _ => ()) _ C (fun p => z p.1 p.2) ?_ h₃ (i,j) hp (k,l) hq rfl
      rintro ⟨c,d⟩ ⟨e,f⟩ hadj eq
      simp only [List.any_eq_true,decide_eq_true_eq] at hadj
      obtain ⟨r,hr,⟨hc,hd⟩,he,hf⟩ := hadj
      simp only at hc hd he hf eq ⊢
      trans z (r.1 false) (r.2 false)
      · rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;>
          first | rfl | exact hz r hr true false | exact hz r hr false true | exact hz r hr true true
      symm
      rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;>
        first | rfl | exact hz r hr true false | exact hz r hr false true | exact hz r hr true true

set_option maxHeartbeats 1600000 in
theorem df : P 3 5 (2 ::ₘ 2 ::ₘ 7 ::ₘ 0) (3 ::ₘ 6 ::ₘ 0) := by
  refine readFull _ _ _ _ 3 2
    [2312, 2321, 3222, 2221, 2010, 110, 1210] [32, 31, 22, 21, 20, 11, 10, 1, 0]
    [32, 31, 22, 21, 20, 11, 10, 1, 0] [32, 22, 31, 21, 11, 1, 20, 10, 0] ?_
  dsimp only
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  let u := fun a : ℕ => if h : a < 3 then some (⟨a,h⟩ : Fin 3) else none
  let v := fun a : ℕ => if h : a < 2 then some (⟨a,h⟩ : Fin 2) else none
  let L := (    [2312, 2321, 3222, 2221, 2010, 110, 1210] : List ℕ).map fun a =>
      ((fun k : Bool => u (if k then a/100%10 else a/1000)),
       (fun k : Bool => v (if k then a%10 else a/10%10)))
  refine oddtwo (L := L) ((0 : Fin 7),false,true) ((2 : Fin 7),true,false) ((0 : Fin 7),true,true) ((2 : Fin 7),false,true) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  iterate 7 decide +revert +kernel
  intro f p q a b
  have h := q (0 : Fin 7) false true
  have u := q (2 : Fin 7) false false
  have v := p (2 : Fin 7) false false
  simp only [Bool.not_false] at h u v
  rw [h,a,u,Bool.not_not,v,Bool.not_not] at b
  exact (Bool.not_eq_self _).mp b
set_option maxHeartbeats 1600000 in
theorem ee : P 4 4 (2 ::ₘ 2 ::ₘ 6 ::ₘ 0) (3 ::ₘ 7 ::ₘ 0) := by
  refine readFull _ _ _ _ 3 2
    [2301, 3012, 3201, 3121, 212, 2121, 2210] [32, 31, 30, 22, 20, 12, 11, 21, 2, 1]
    [32, 31, 30, 22, 21, 20, 12, 11, 2, 1] [32, 12, 22, 2, 31, 11, 21, 1, 30, 20] ?_
  dsimp only
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  let u := fun a : ℕ => if h : a < 3 then some (⟨a,h⟩ : Fin 3) else none
  let v := fun a : ℕ => if h : a < 2 then some (⟨a,h⟩ : Fin 2) else none
  let L := (    [2301, 3012, 3201, 3121, 212, 2121, 2210] : List ℕ).map fun a =>
      ((fun k : Bool => u (if k then a/100%10 else a/1000)),
       (fun k : Bool => v (if k then a%10 else a/10%10)))
  refine oddtwo (L := L) ((0 : Fin 7),false,false) ((6 : Fin 7),false,true) ((0 : Fin 7),false,true) ((6 : Fin 7),true,false) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  iterate 7 decide +revert +kernel
  intro f p q a b
  have h := p (0 : Fin 7) false false
  have u := q (6 : Fin 7) false false
  have v := p (6 : Fin 7) false false
  simp only [Bool.not_false] at h u v
  rw [h,a,v,Bool.not_not,u,Bool.not_not] at b
  exact (Bool.not_eq_self _).mp b

/-- The lower bound k applies to the unmarked entries. Use 2 in the
minimum-two induction and 1 when there are also leaves. -/
def IH (k n : ℕ) : Prop :=
  ∀ (x y : ℕ) (I J : Multiset ℕ), I.card + J.card < n →
    2 ≤ x → 2 ≤ y → (∀ a ∈ I, k ≤ a) → (∀ b ∈ J, k ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → y + J.sum = x + I.sum → P x y I J


structure Ready (x y : ℕ) (I J : Multiset ℕ) : Prop where
  ih : IH 2 (I.card + J.card)
  hi : ∀ i ∈ I, 2 ≤ i
  hj : ∀ j ∈ J, 3 ≤ j
  sx : x + I.sum = 2*(I.card + J.card + 2)
  sy : y + J.sum = x + I.sum

def Room (x : ℕ) (I : Multiset ℕ) (a s : ℕ) (A : Multiset ℕ) (l : ℕ) : Prop :=
  ∃ u : ℕ, ∃ K : Multiset ℕ, l ≤ u ∧ (l = 1 → ∃ z ∈ K, 3 ≤ z) ∧
    (if s = 0 then u+a else s) = x ∧
    (if s = 0 then A + K else A + ((u+a) ::ₘ K)) = I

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

set_option maxHeartbeats 800000 in
theorem Ready.use (d : Ready x y I J)
    (tile : T a b s t A B)
    (pay : (l = 2 ∧ r = 2) ∨ (l = 1 ∧ r = 4) ∨ (l = 4 ∧ r = 1))
    (u : Room x I a s A l) (v : Room y J b t B r)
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
  have h := More.withLeaf @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
    P (by intros; rfl) T (by intros; rfl) (k:=2) (I:=K) (J:=L) (x:=c) (y:=f) ih (by omega) hK hL
    (by omega) (by omega) enough
  have H := OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1.ExtendedGlue.glue @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
    P (by intros; rfl) T (by intros; rfl) tile h
  rwa [cx,fy,cI,fJ] at H

theorem provide (p : ℕ) (K : Multiset ℕ) (amount : a+l ≤ p)
    (mark : (if s = 0 then p else s) = x)
    (tail : (if s = 0 then A + K else A + (p ::ₘ K)) = I)
    (outside : l = 1 → ∃ z ∈ K, 3 ≤ z) : Room x I a s A l :=
  ⟨p-a,K,by omega,outside,by rwa [show p-a+a=p by omega],by rwa [show p-a+a=p by omega]⟩

theorem pair35 {M N : ℕ} (hm : 6 ≤ M) (hn : 6 ≤ N)
    (d : Ready 3 5 (2 ::ₘ 2 ::ₘ M ::ₘ I) (3 ::ₘ N ::ₘ J)) :
    P 3 5 (2 ::ₘ 2 ::ₘ M ::ₘ I) (3 ::ₘ N ::ₘ J) := by
  by_cases hI2 : 2 ∈ I
  · obtain ⟨I,rfl⟩ := Multiset.exists_cons_of_mem hI2
    refine d.use (l:=2) (r:=2)
        (More.theta5DC @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
        (by decide) ?_ ?_ (by decide +kernel)
    · exact provide M (I) (by omega) (by simp)
          (by simp [Multiset.cons_swap]) (by intro h; omega)
    · exact provide N (J) (by omega) (by simp)
          (by simp [Multiset.cons_swap]) (by intro h; omega)
  by_cases hI3 : 3 ∈ I
  · obtain ⟨I,rfl⟩ := Multiset.exists_cons_of_mem hI3
    refine d.use (l:=2) (r:=2)
        (More.xthreeEB @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
        (by decide) ?_ ?_ (by decide +kernel)
    · exact provide M (I) (by omega) (by simp)
          (by simp [Multiset.cons_swap]) (by intro h; omega)
    · exact provide N (J) (by omega) (by simp)
          (by simp [Multiset.cons_swap]) (by intro h; omega)
  by_cases hI4 : 4 ∈ I
  · obtain ⟨I,rfl⟩ := Multiset.exists_cons_of_mem hI4
    refine d.use (l:=2) (r:=2)
        (More.xfourDC @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
        (by decide) ?_ ?_ (by decide +kernel)
    · exact provide M (I) (by omega) (by simp)
          (by simp [Multiset.cons_swap]) (by intro h; omega)
    · exact provide N (J) (by omega) (by simp)
          (by simp [Multiset.cons_swap]) (by intro h; omega)
  by_cases hJ3 : 3 ∈ J
  · obtain ⟨J,rfl⟩ := Multiset.exists_cons_of_mem hJ3
    refine d.use (l:=2) (r:=2)
        (More.theta3CA @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
        (by decide) ?_ ?_ (by decide +kernel)
    · exact provide M (2 ::ₘ I) (by omega) (by simp)
          (by simp [Multiset.cons_swap]) (by intro h; omega)
    · exact provide 5 (N ::ₘ J) (by omega) (by simp)
          (by simp [Multiset.cons_swap]) (by intro h; omega)
  by_cases hJ4 : 4 ∈ J
  · obtain ⟨J,rfl⟩ := Multiset.exists_cons_of_mem hJ4
    refine d.use (l:=2) (r:=2)
        (More.theDA @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
        (by decide) ?_ ?_ (by decide +kernel)
    · exact provide M (I) (by omega) (by simp)
          (by simp [Multiset.cons_swap]) (by intro h; omega)
    · exact provide 5 (N ::ₘ J) (by omega) (by simp)
          (by simp [Multiset.cons_swap]) (by intro h; omega)

  have sx := d.sx
  have sy := d.sy
  have hi := d.hi
  have hj := d.hj
  simp only [Multiset.card_cons,Multiset.sum_cons,Multiset.mem_cons] at sx sy hi hj

  have hi5 : ∀ u ∈ I, 5 ≤ u := by
    intro u hu
    have := hi u (.inr (.inr (.inr hu)))
    by_contra! hn
    interval_cases u <;> contradiction
  have hj5 : ∀ u ∈ J, 5 ≤ u := by
    intro u hu
    have := hj u (.inr (.inr hu))
    by_contra! hn
    interval_cases u <;> contradiction
  have ci := Multiset.card_nsmul_le_sum hi5
  have cj := Multiset.card_nsmul_le_sum hj5
  simp only [smul_eq_mul] at ci cj
  obtain rfl : I = 0 := Multiset.card_eq_zero.mp (by omega)
  obtain rfl : J = 0 := Multiset.card_eq_zero.mp (by simp at ci sx sy; omega)
  simp at sx sy
  obtain rfl : M = 7 := by omega
  obtain rfl : N = 6 := by omega
  exact df

theorem pair44 {M N : ℕ} (hm : 6 ≤ M) (hn : 6 ≤ N)
    (d : Ready 4 4 (2 ::ₘ 2 ::ₘ M ::ₘ I) (3 ::ₘ N ::ₘ J)) :
    P 4 4 (2 ::ₘ 2 ::ₘ M ::ₘ I) (3 ::ₘ N ::ₘ J) := by
  by_cases hI2 : 2 ∈ I
  · obtain ⟨I,rfl⟩ := Multiset.exists_cons_of_mem hI2
    refine d.use (l:=2) (r:=2)
        (More.squareAB @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
        (by decide) ?_ ?_ (by decide +kernel)
    · exact provide 4 (M ::ₘ I) (by omega) (by simp)
          (by simp [Multiset.cons_swap]) (by intro h; omega)
    · exact provide N (3 ::ₘ J) (by omega) (by simp)
          (by simp [Multiset.cons_swap]) (by intro h; omega)
  by_cases hI3 : 3 ∈ I
  · obtain ⟨I,rfl⟩ := Multiset.exists_cons_of_mem hI3
    have rest : J ≠ 0 := by
      have eq := d.sx
      rintro rfl
      simp at eq
      have := Multiset.card_nsmul_le_sum
        (s:=I) (a:=2) (fun i hi => d.hi i (by simp [hi]))
      simp only [smul_eq_mul] at this
      omega
    refine d.use (l:=4) (r:=1)
        (More.oneTriEC @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
        (by decide) ?_ ?_ (by decide +kernel)
    · exact provide M (I) (by omega) (by simp)
          (by simp [Multiset.cons_swap]) (by intro h; omega)
    · exact provide N (J) (by omega) (by simp)
          (by simp [Multiset.cons_swap]) (by
            intro _
            obtain ⟨z,hz⟩ := Multiset.exists_mem_of_ne_zero rest
            exact ⟨z,hz,d.hj z (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hz))⟩)
  by_cases hJ3 : 3 ∈ J
  · obtain ⟨J,rfl⟩ := Multiset.exists_cons_of_mem hJ3
    refine d.use (l:=2) (r:=2)
        (More.twoTriBB @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
        (by decide) ?_ ?_ (by decide +kernel)
    · exact provide M (I) (by omega) (by simp)
          (by simp [Multiset.cons_swap]) (by intro h; omega)
    · exact provide N (J) (by omega) (by simp)
          (by simp [Multiset.cons_swap]) (by intro h; omega)
  by_cases hJ5 : 5 ∈ J
  · obtain ⟨J,rfl⟩ := Multiset.exists_cons_of_mem hJ5
    refine d.use (l:=2) (r:=2)
        (More.fiveBA @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
        (by decide) ?_ ?_ (by decide +kernel)
    · exact provide M (I) (by omega) (by simp)
          (by simp [Multiset.cons_swap]) (by intro h; omega)
    · exact provide 4 (N ::ₘ J) (by omega) (by simp)
          (by simp [Multiset.cons_swap]) (by intro h; omega)

  have sx := d.sx
  have sy := d.sy
  have hi := d.hi
  have hj := d.hj
  simp only [Multiset.card_cons,Multiset.sum_cons,Multiset.mem_cons] at sx sy hi hj

  have hi4 : ∀ u ∈ I, 4 ≤ u := by
    intro u hu
    have := hi u (.inr (.inr (.inr hu)))
    by_contra! hn
    interval_cases u <;> contradiction
  have hj4 : ∀ u ∈ J, 4 ≤ u := by
    intro u hu
    have := hj u (.inr (.inr hu))
    by_contra! hn
    obtain rfl : u = 3 := by omega
    contradiction
  have ci := Multiset.card_nsmul_le_sum hi4
  have cj := Multiset.card_nsmul_le_sum hj4
  simp only [smul_eq_mul] at ci cj
  by_cases ne : I = 0
  · obtain rfl : J = 0 := Multiset.card_eq_zero.mp (by rw [ne] at sx sy ci; simp at sx sy ci; omega)
    subst I
    simp at sx sy
    obtain rfl : M = 6 := by omega
    obtain rfl : N = 7 := by omega
    exact ee
  have nj : J ≠ 0 := by
    have : 0 < I.card := Multiset.card_pos.mpr ne
    rintro rfl
    simp at sx sy
    omega
  obtain ⟨i,hi'⟩ := Multiset.exists_mem_of_ne_zero ne
  obtain ⟨j,hj'⟩ := Multiset.exists_mem_of_ne_zero nj
  have now := hi4 i hi'
  have now' := hj4 j hj'
  have h5 : j ≠ 5 := by rintro rfl; contradiction
  obtain ⟨I,rfl⟩ := Multiset.exists_cons_of_mem hi'
  obtain ⟨J,rfl⟩ := Multiset.exists_cons_of_mem hj'
  have c := Multiset.card_nsmul_le_sum (s:=I) (a:=4)
    (fun a ha => hi4 a (Multiset.mem_cons_of_mem ha))
  have f := Multiset.card_nsmul_le_sum (s:=J) (a:=4)
    (fun a ha => hj4 a (Multiset.mem_cons_of_mem ha))
  simp only [Multiset.card_cons,Multiset.sum_cons,smul_eq_mul] at c f sx sy
  obtain rfl : i = 4 := by omega
  obtain rfl : j = 4 := by omega
  refine d.use (l:=2) (r:=2)
      (More.fourParBC @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
      (by decide) ?_ ?_ (by decide +kernel)
  · exact provide M (I) (by omega) (by simp)
        (by simp [Multiset.cons_swap]) (by intro h; omega)
  · exact provide N (J) (by omega) (by simp)
        (by simp [Multiset.cons_swap]) (by intro h; omega)
variable {M N : ℕ}


theorem pair23 (hm : 6 ≤ M) (hn : 6 ≤ N)
    (d : Ready 2 3 (2 ::ₘ M ::ₘ I) (N ::ₘ J)) :
    P 2 3 (2 ::ₘ M ::ₘ I) (N ::ₘ J) := by
  refine d.use (l:=2) (r:=2)
      (More.cycBB @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
      (by decide) ?_ ?_ (by decide +kernel)
  · exact provide M (I) (by omega) (by simp)
        (by simp [Multiset.cons_swap]) (by intro h; omega)
  · exact provide N (J) (by omega) (by simp)
        (by simp) (by intro h; omega)

theorem pair2y (hm : 6 ≤ M) (hy : 5 ≤ y)
    (d : Ready 2 y (2 ::ₘ M ::ₘ I) (3 ::ₘ J)) :
    P 2 y (2 ::ₘ M ::ₘ I) (3 ::ₘ J) := by
  refine d.use (l:=2) (r:=2)
      (More.cycBA @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
      (by decide) ?_ ?_ (by decide +kernel)
  · exact provide M (I) (by omega) (by simp)
        (by simp [Multiset.cons_swap]) (by intro h; omega)
  · exact provide y (J) (by omega) (by simp)
        (by simp) (by intro h; omega)

theorem pair24 (hm : 6 ≤ M) (hn : 6 ≤ N)
    (d : Ready 2 4 (2 ::ₘ M ::ₘ I) (3 ::ₘ N ::ₘ J)) :
    P 2 4 (2 ::ₘ M ::ₘ I) (3 ::ₘ N ::ₘ J) := by
  refine d.use (l:=4) (r:=1)
      (More.cycBA @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
      (by decide) ?_ ?_ (by decide +kernel)
  · exact provide M (I) (by omega) (by simp)
        (by simp [Multiset.cons_swap]) (by intro h; omega)
  · exact provide 4 (N ::ₘ J) (by omega) (by simp)
        (by simp [Multiset.cons_swap]) (fun _ => ⟨N,by simp,by omega⟩)

theorem pairx3 (hx : 4 ≤ x) (hn : 6 ≤ N)
    (d : Ready x 3 (2 ::ₘ 2 ::ₘ I) (N ::ₘ J)) :
    P x 3 (2 ::ₘ 2 ::ₘ I) (N ::ₘ J) := by
  refine d.use (l:=2) (r:=2)
      (More.cycAB @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
      (by decide) ?_ ?_ (by decide +kernel)
  · exact provide x (I) (by omega) (by simp)
        (by simp) (by intro h; omega)
  · exact provide N (J) (by omega) (by simp)
        (by simp) (by intro h; omega)

theorem pairxy (hx : 4 ≤ x) (hy : 5 ≤ y)
    (d : Ready x y (2 ::ₘ 2 ::ₘ I) (3 ::ₘ J)) :
    P x y (2 ::ₘ 2 ::ₘ I) (3 ::ₘ J) := by
  refine d.use (l:=2) (r:=2)
      (More.cycAA @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
      (by decide) ?_ ?_ (by decide +kernel)
  · exact provide x (I) (by omega) (by simp)
        (by simp) (by intro h; omega)
  · exact provide y (J) (by omega) (by simp)
        (by simp) (by intro h; omega)

theorem pairx4 (hx : 6 ≤ x) (hn : 6 ≤ N)
    (d : Ready x 4 (2 ::ₘ 2 ::ₘ I) (3 ::ₘ N ::ₘ J)) :
    P x 4 (2 ::ₘ 2 ::ₘ I) (3 ::ₘ N ::ₘ J) := by
  refine d.use (l:=4) (r:=1)
      (More.cycAA @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
      (by decide) ?_ ?_ (by decide +kernel)
  · exact provide x (I) (by omega) (by simp)
        (by simp) (by intro h; omega)
  · exact provide 4 (N ::ₘ J) (by omega) (by simp)
        (by simp [Multiset.cons_swap]) (fun _ => ⟨N,by simp,by omega⟩)

theorem pair54 (hm : 6 ≤ M) (hn : 6 ≤ N)
    (d : Ready 5 4 (2 ::ₘ 2 ::ₘ M ::ₘ I) (3 ::ₘ N ::ₘ J)) :
    P 5 4 (2 ::ₘ 2 ::ₘ M ::ₘ I) (3 ::ₘ N ::ₘ J) := by
  refine d.use (l:=1) (r:=4)
      (More.xFiveAB @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
      (by decide) ?_ ?_ (by decide +kernel)
  · exact provide 5 (M ::ₘ I) (by omega) (by simp)
        (by simp [Multiset.cons_swap]) (fun _ => ⟨M,by simp,by omega⟩)
  · exact provide N (J) (by omega) (by simp)
        (by simp [Multiset.cons_swap]) (by intro h; omega)

theorem pair33 (hm : 6 ≤ M) (hn : 6 ≤ N)
    (d : Ready 3 3 (2 ::ₘ 2 ::ₘ M ::ₘ I) (N ::ₘ J)) :
    P 3 3 (2 ::ₘ 2 ::ₘ M ::ₘ I) (N ::ₘ J) := by
  have ey : ∃ z ∈ J, 3 ≤ z := by
    have eq := d.sx
    have hI := Multiset.card_nsmul_le_sum
      (s:=I) (a:=2) (fun i hi => d.hi i (by simp [hi]))
    simp only [smul_eq_mul,Multiset.card_cons,Multiset.sum_cons] at eq hI
    obtain ⟨z,hz⟩ := Multiset.exists_mem_of_ne_zero (show J ≠ 0 from
      Multiset.card_pos.mp (by omega))
    exact ⟨z,hz,d.hj z (by simp [hz])⟩
  refine d.use (l:=4) (r:=1)
      (More.penDB @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
      (by decide) ?_ ?_ (by decide +kernel)
  · exact provide M (I) (by omega) (by simp)
        (by simp [Multiset.cons_swap]) (by intro h; omega)
  · exact provide N (J) (by omega) (by simp)
        (by simp) (fun _ => ey)

theorem pair3y (hm : 6 ≤ M) (hy : 6 ≤ y)
    (d : Ready 3 y (2 ::ₘ 2 ::ₘ M ::ₘ I) (3 ::ₘ J)) :
    P 3 y (2 ::ₘ 2 ::ₘ M ::ₘ I) (3 ::ₘ J) := by
  have ey : ∃ z ∈ J, 3 ≤ z := by
    have eq := d.sx
    have hI := Multiset.card_nsmul_le_sum
      (s:=I) (a:=2) (fun i hi => d.hi i (by simp [hi]))
    simp only [smul_eq_mul,Multiset.card_cons,Multiset.sum_cons] at eq hI
    obtain ⟨z,hz⟩ := Multiset.exists_mem_of_ne_zero (show J ≠ 0 from
      Multiset.card_pos.mp (by omega))
    exact ⟨z,hz,d.hj z (by simp [hz])⟩
  refine d.use (l:=4) (r:=1)
      (More.penDA @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
      (by decide) ?_ ?_ (by decide +kernel)
  · exact provide M (I) (by omega) (by simp)
        (by simp [Multiset.cons_swap]) (by intro h; omega)
  · exact provide y (J) (by omega) (by simp)
        (by simp) (fun _ => ey)

theorem pair34 (hm : 6 ≤ M) (hn : 6 ≤ N)
    (d : Ready 3 4 (2 ::ₘ 2 ::ₘ M ::ₘ I) (3 ::ₘ N ::ₘ J)) :
    P 3 4 (2 ::ₘ 2 ::ₘ M ::ₘ I) (3 ::ₘ N ::ₘ J) := by
  refine d.use (l:=2) (r:=2)
      (More.theDC @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
      (by decide) ?_ ?_ (by decide +kernel)
  · exact provide M (I) (by omega) (by simp)
        (by simp [Multiset.cons_swap]) (by intro h; omega)
  · exact provide N (J) (by omega) (by simp)
        (by simp [Multiset.cons_swap]) (by intro h; omega)

theorem findHigh {p : ℕ} {K : Multiset ℕ} (h : ∃ z ∈ p ::ₘ K, 6 ≤ z) (hp : p < 6) :
    ∃ n : ℕ, ∃ L : Multiset ℕ, K = n ::ₘ L ∧ 6 ≤ n := by
  obtain ⟨z,hz,hn⟩ := h
  rcases Multiset.mem_cons.mp hz with rfl|hk
  · omega
  obtain ⟨L,hl⟩ := Multiset.exists_cons_of_mem hk
  exact ⟨z,L,hl,hn⟩

theorem findOuter {K : Multiset ℕ} (h : ∃ z ∈ 2 ::ₘ 2 ::ₘ K, 6 ≤ z) :
    ∃ n : ℕ, ∃ L : Multiset ℕ, K = n ::ₘ L ∧ 6 ≤ n := by
  apply findHigh (p:=2) _ (by decide)
  obtain ⟨z,hz,hn⟩ := h
  exact ⟨z,(Multiset.mem_cons.mp hz).resolve_left (by omega),hn⟩

theorem pairTwo (d : Ready 2 y (2 ::ₘ I) J)
    (hx : ∃ z ∈ 2 ::ₘ 2 ::ₘ I, 6 ≤ z)
    (hy : ∃ z ∈ y ::ₘ J, 6 ≤ z)
    (y3 : 3 ≤ y) (low : 3 ∈ y ::ₘ J) : P 2 y (2 ::ₘ I) J := by
  obtain ⟨M,I,rfl,hm⟩ := findOuter hx
  by_cases g : y = 3
  · subst y
    obtain ⟨N,J,rfl,hn⟩ := findHigh hy (by decide)
    exact pair23 hm hn d
  obtain ⟨J,rfl⟩ := Multiset.exists_cons_of_mem
    ((Multiset.mem_cons.mp low).resolve_left (Ne.symm g))
  by_cases h : 5 ≤ y
  · exact pair2y hm h d
  obtain rfl : y = 4 := by omega
  obtain ⟨N,J,rfl,hn⟩ := findHigh (p:=4) (K:=J) (by
    obtain ⟨z,hz,hn⟩ := hy
    simp at hz
    exact ⟨z,by simp; rcases hz with h|h|h <;> first | omega | tauto,hn⟩) (by decide)
  exact pair24 hm hn d

theorem pairThree (d : Ready 3 y (2 ::ₘ 2 ::ₘ I) J)
    (hx : ∃ z ∈ 2 ::ₘ 2 ::ₘ I, 6 ≤ z)
    (hy : ∃ z ∈ y ::ₘ J, 6 ≤ z)
    (y3 : 3 ≤ y) (low : 3 ∈ y ::ₘ J) : P 3 y (2 ::ₘ 2 ::ₘ I) J := by
  obtain ⟨M,I,rfl,hm⟩ := findOuter hx
  by_cases g : y = 3
  · subst y
    obtain ⟨N,J,rfl,hn⟩ := findHigh hy (by decide)
    exact pair33 hm hn d
  obtain ⟨J,rfl⟩ := Multiset.exists_cons_of_mem
    ((Multiset.mem_cons.mp low).resolve_left (Ne.symm g))
  by_cases h : 6 ≤ y
  · exact pair3y hm h d
  obtain ⟨N,J,rfl,hn⟩ := findHigh (p:=y) (K:=J) (by
    obtain ⟨z,hz,hn⟩ := hy
    simp at hz
    exact ⟨z,by simp; rcases hz with h|h|h <;> first | omega | tauto,hn⟩) (by omega)
  rcases show y = 4 ∨ y = 5 from by omega with rfl|rfl
  · exact pair34 hm hn d
  · exact pair35 hm hn d

theorem pairLarge (d : Ready x y (2 ::ₘ 2 ::ₘ I) J)
    (hx : ∃ z ∈ x ::ₘ 2 ::ₘ 2 ::ₘ I, 6 ≤ z)
    (hy : ∃ z ∈ y ::ₘ J, 6 ≤ z)
    (x4 : 4 ≤ x) (y3 : 3 ≤ y) (low : 3 ∈ y ::ₘ J) : P x y (2 ::ₘ 2 ::ₘ I) J := by
  by_cases g : y = 3
  · subst y
    obtain ⟨N,J,rfl,hn⟩ := findHigh hy (by decide)
    exact pairx3 x4 hn d
  obtain ⟨J,rfl⟩ := Multiset.exists_cons_of_mem
    ((Multiset.mem_cons.mp low).resolve_left (Ne.symm g))
  by_cases h : 5 ≤ y
  · exact pairxy x4 h d
  obtain rfl : y = 4 := by omega
  obtain ⟨N,J,rfl,hn⟩ := findHigh (p:=4) (K:=J) (by
    obtain ⟨z,hz,hn⟩ := hy
    simp at hz
    exact ⟨z,by simp; rcases hz with h|h|h <;> first | omega | tauto,hn⟩) (by decide)
  by_cases k : 6 ≤ x
  · exact pairx4 k hn d
  obtain ⟨M,I,rfl,hm⟩ := findOuter (K:=I) (by
    obtain ⟨z,hz,hn⟩ := hx
    exact ⟨z,(Multiset.mem_cons.mp hz).resolve_left (by omega),hn⟩)
  rcases show x = 4 ∨ x = 5 from by omega with rfl|rfl
  · exact pair44 hm hn d
  · exact pair54 hm hn d

theorem triangle (ih : IH 2 (I.card+J.card)) (hx : 2 ≤ x) (hy : 3 ≤ y)
    (hi : ∀ a ∈ I, 2 ≤ a) (hj : ∀ b ∈ J, 3 ≤ b)
    (sx : x + I.sum = 2*(I.card+J.card+2)) (sy : y + J.sum = x + I.sum)
    (cx : 2 ≤ (x ::ₘ I).count 2) (cy : 3 ∈ y ::ₘ J)
    (mx : ∃ z ∈ x ::ₘ I, 6 ≤ z) (my : ∃ z ∈ y ::ₘ J, 6 ≤ z) : P x y I J := by
  have d : Ready x y I J := ⟨ih,hi,hj,sx,sy⟩
  by_cases e : x = 2
  · subst x
    simp only [Multiset.count_cons_self] at cx
    obtain ⟨I,rfl⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.mp
      (show 0 < I.count 2 by omega))
    exact pairTwo d mx my hy cy
  rw [Multiset.count_cons_of_ne (Ne.symm e)] at cx
  obtain ⟨I,rfl⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.mp
    (show 0 < I.count 2 by omega))
  simp only [Multiset.count_cons_self] at cx
  obtain ⟨I,rfl⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.mp
    (show 0 < I.count 2 by omega))
  by_cases f : x = 3
  · subst x
    apply pairThree d _ my hy cy
    obtain ⟨z,hz,hn⟩ := mx
    exact ⟨z,(Multiset.mem_cons.mp hz).resolve_left (by omega),hn⟩
  exact pairLarge d mx my (by omega) hy cy


end OMA.P_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H2

open OMA.P_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H2 in
theorem OMA.solution : OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1.H2 := by
  intro x y I J ih hx hy hi hj sx sy cx cy mx my
  refine triangle ?_ hx hy hi hj sx sy cx cy mx my
  intro u v K L lt hu hv hk hl
  exact ih u v K L lt hu hv
    (fun i hi => Nat.le_trans (by decide : 1 ≤ 2) (hk i hi))
    (fun j hj => Nat.le_trans (by decide : 1 ≤ 2) (hl j hj))
