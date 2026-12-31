import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1

/-!
# Triangles with mixed vertex degrees

Three monogon patches consume the indicated low degrees when a
large vertex can pay the required charge. Faces are all triangles,
so the vertex mark can be restored afterwards. The first three
children are the three homogeneous low-degree families. The last
is mixed with the three patches excluded.

Adapted from gp10's monogon and change-of-mark proofs and the
ancestor gluing and sphere readers of gp4 and gp11. The incidence
predicates are those of xa1 (#400782).
-/

namespace OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H2_R1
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
    (∀ i ∈ x ::ₘ I, i=3 ∨ 6≤ i) → (∀ j ∈ J, j=3) →
    x + I.sum = 2*(I.card+J.card+2) → 3 + J.sum = x + I.sum → P x 3 I J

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
    (∀ i ∈ x ::ₘ I, i=4 ∨ 6≤ i) → (∀ j ∈ J, j=3) →
    x + I.sum = 2*(I.card+J.card+2) → 3 + J.sum = x + I.sum → P x 3 I J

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
    (∀ i ∈ x ::ₘ I, 5≤ i) → (∀ j ∈ J, j=3) →
    x + I.sum = 2*(I.card+J.card+2) → 3 + J.sum = x + I.sum → P x 3 I J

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
    3 ≤ x → (∀ i ∈ I, 3 ≤ i) → (∀ j ∈ J, j = 3) →
    x + I.sum = 2*(I.card + J.card + 2) → 3 + J.sum = x + I.sum →
    let L := x ::ₘ I
    (∃ a ∈ L, ∃ b ∈ L, a<b ∧ b<6) →
    (∀ z ∈ L, (2 ≤ L.count 3 → 4 ∈ L → z<8) ∧ (3 ≤ L.count 3 → 5 ∈ L → z<10) ∧
      (4 ≤ L.count 4 → 5 ∈ L → z<9)) → P x 3 I J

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
theorem monoDDE : T 6 1 0 0 (3 ::ₘ 3 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 5
    [3350, 3201, 3012, 1023, 213, 1234, 2304, 3124] [35, 34, 32, 31, 30, 24, 23, 20, 21, 14, 13, 12, 3, 2, 1]
    [35, 34, 32, 31, 30, 24, 23, 21, 20, 14, 13, 12, 3, 2, 1] [35, 34, 24, 14, 23, 13, 3, 32, 12, 2, 31, 21, 1, 30, 20] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem monoDDDF : T 8 1 0 0 (3 ::ₘ 3 ::ₘ 3 ::ₘ 5 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 7
    [4470, 4001, 4312, 4123, 2134, 1324, 3015, 405, 3456, 4236, 2346] [47, 46, 45, 43, 42, 41, 40, 36, 35, 34, 26, 24, 23, 14, 13, 12, 32, 31, 5, 1, 0]
    [47, 46, 45, 43, 42, 41, 40, 36, 35, 34, 32, 31, 26, 24, 23, 14, 13, 12, 5, 1, 0] [47, 46, 36, 26, 45, 35, 5, 34, 24, 14, 43, 23, 13, 42, 32, 12, 41, 31, 1, 40, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem monoEEEEF : T 7 1 0 0 (4 ::ₘ 4 ::ₘ 4 ::ₘ 4 ::ₘ 5 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 9
    [5590, 5401, 5012, 5123, 2134, 3145, 1025, 3056, 416, 4507, 5237, 4278, 2348, 3468] [59, 57, 53, 52, 51, 50, 48, 47, 46, 40, 41, 38, 36, 35, 34, 28, 27, 24, 23, 15, 14, 13, 12, 6, 5, 2, 1]
    [59, 57, 53, 52, 51, 50, 48, 47, 46, 41, 40, 38, 36, 35, 34, 28, 27, 24, 23, 15, 14, 13, 12, 6, 5, 2, 1] [59, 48, 38, 28, 57, 47, 27, 46, 36, 6, 35, 15, 5, 34, 24, 14, 53, 23, 13, 52, 12, 2, 51, 41, 1, 50, 40] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hP in
theorem remark {x y z : ℕ} {I J K : Multiset ℕ} (p : P z y K J)
    (e : z ::ₘ K = x ::ₘ I) (hx : 0 < x) (hy : ∀ j ∈ J, j = y) : P x y I J := by
  rw [hP] at p ⊢
  obtain ⟨V,F,_,_,_,_,L,C,_,_,ed,et,_,_,_,w,o⟩ := p
  let d := fun u => (L.map fun r => wt r.1 u).sum
  let t := fun v => (L.map fun r => wt r.2 v).sum
  have ed' : univ.val.map d = x ::ₘ I := ed.trans e
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp (ed'.symm ▸ Multiset.mem_cons_self x I :
    x ∈ univ.val.map d)
  have ex : ∃ q ∈ L, ∃ b, q.1 b = i := by
    by_contra a
    have ze : d i = 0 := by
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
      exact show wt q.1 i = 0 by
        simp [hw,show q.1 false ≠ i from fun c => a ⟨q,hq,false,c⟩,
          show q.1 true ≠ i from fun c => a ⟨q,hq,true,c⟩]
    omega
  obtain ⟨q,hq,b,hb⟩ := ex
  let j := q.2 false
  have ej : t j = y := by
    have hj : t j ∈ univ.val.map t := Multiset.mem_map.mpr ⟨j,mem_univ _,rfl⟩
    rw [show univ.val.map t = y ::ₘ J from et] at hj
    exact (Multiset.mem_cons.mp hj).elim id (hy _)
  exact ⟨V,F,_,_,_,_,L,C,i,j,ed',et,rfl,ej,hb ▸ ((hW _ _).mp w).2.1 q hq b false,w,o⟩
include hw hW hO hP hT in
theorem useMono {x z a m : ℕ} {I J K A : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hx : 2 ≤ x) (hi : ∀ i ∈ I, 2 ≤ i) (hj : ∀ j ∈ J, j=3)
    (sx : x + I.sum = 2*(I.card + J.card + 2)) (sy : 3 + J.sum = x + I.sum)
    (t : T a 1 0 0 A (Multiset.replicate m 3))
    (eq : x ::ₘ I = z ::ₘ K) (hz : a+2 ≤ z) (hA : A ≤ K)
    (bal : a + A.sum = 2*(A.card+m) ∧ 1+3*m = 2*(A.card+m)) : P x 3 I J := by
  have ej := Multiset.eq_replicate_of_mem hj
  have sj : J.sum=J.card*3 := by
    conv_lhs => rw [ej]
    simp
  have c := congrArg Multiset.card eq
  have s := congrArg Multiset.sum eq
  rw [Multiset.card_cons,Multiset.card_cons] at c
  rw [Multiset.sum_cons,Multiset.sum_cons] at s
  have pos : ∀ i ∈ K, 1 ≤ i := by
    intro i h
    have j : i ∈ z ::ₘ K := Multiset.mem_cons_of_mem h
    rw [← eq,Multiset.mem_cons] at j
    rcases j with rfl|j
    · omega
    · exact le_trans (by decide) (hi _ j)
  have len := Multiset.card_le_card hA
  have jy : Multiset.replicate m 3 ≤ J ∧ (if (0:ℕ) = 0 then 1+2 ≤ (3:ℕ) else 3=0 ∧ ∃ z ∈ J-Multiset.replicate m 3, 1+2 ≤ z) := by
    refine ⟨?_,by simp⟩
    conv_rhs => rw [ej]
    exact (Multiset.replicate_le_replicate _).mpr (by omega)
  rw [show I.card=K.card by omega] at ih
  refine remark @wt @hw @W @hW @O P hP (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih pos (fun j h => by rw [hj _ h]; decide)
    (by omega) (by omega) t ⟨hA,by simpa using hz⟩ jy ?_) eq.symm (by omega) hj
  simp
  omega

end

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1.H2 := by
  intro d e f m x I J ih hx hi hj sx sy
  have lo : ∀ a ∈ x ::ₘ I, 3 ≤ a := fun a h =>
    (Multiset.mem_cons.mp h).elim (fun k => k.symm ▸ hx) (hi a)
  by_cases h : ∀ a ∈ x ::ₘ I, a=3 ∨ 6 ≤ a
  · exact d x I J h hj sx sy
  by_cases g : ∀ a ∈ x ::ₘ I, a=4 ∨ 6 ≤ a
  · exact e x I J g hj sx sy
  by_cases q : ∀ a ∈ x ::ₘ I, 5 ≤ a
  · exact f x I J q hj sx sy
  have mix : ∃ a ∈ x ::ₘ I, ∃ b ∈ x ::ₘ I, a<b ∧ b<6 := by
    push Not at h g q
    obtain ⟨a,ha,aa⟩ := q
    have := lo a ha
    rcases show a=3 ∨ a=4 by omega with rfl|rfl
    · obtain ⟨b,hb,bb,bc⟩ := h
      have := lo b hb
      exact ⟨3,ha,b,hb,by omega⟩
    obtain ⟨b,hb,bb,bc⟩ := g
    have := lo b hb
    by_cases r : b=3
    · exact ⟨b,hb,4,ha,by omega⟩
    exact ⟨4,ha,b,hb,by omega⟩
  by_cases guard : ∀ z ∈ x ::ₘ I,
    (2 ≤ (x ::ₘ I).count 3 → 4 ∈ x ::ₘ I → z<8) ∧
    (3 ≤ (x ::ₘ I).count 3 → 5 ∈ x ::ₘ I → z<10) ∧
    (4 ≤ (x ::ₘ I).count 4 → 5 ∈ x ::ₘ I → z<9)
  · exact m x I J ih hx hi hj sx sy mix guard
  push Not at guard
  obtain ⟨z,hz,bad⟩ := guard
  obtain ⟨K,eq⟩ := Multiset.exists_cons_of_mem hz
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
  have rx : 2 ≤ x := by omega
  have b : (2 ≤ (x ::ₘ I).count 3 ∧ 4 ∈ x ::ₘ I ∧ 8 ≤ z) ∨
      (3 ≤ (x ::ₘ I).count 3 ∧ 5 ∈ x ::ₘ I ∧ 10 ≤ z) ∨
      (4 ≤ (x ::ₘ I).count 4 ∧ 5 ∈ x ::ₘ I ∧ 9 ≤ z) := by
    by_cases a : 2 ≤ (x ::ₘ I).count 3 → 4 ∈ x ::ₘ I → z<8
    · by_cases b : 3 ≤ (x ::ₘ I).count 3 → 5 ∈ x ::ₘ I → z<10
      · exact Or.inr (Or.inr (bad a b))
      push Not at b
      exact Or.inr (Or.inl b)
    push Not at a
    exact Or.inl a
  rcases b with ⟨c,r,u⟩|⟨c,r,u⟩|⟨c,r,u⟩
  · have count := Multiset.count_pos.mpr r
    rw [eq,Multiset.count_cons] at c count
    refine useMono @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl) P (by intros; rfl)
      T (by intros; rfl) (m:=5) ih rx hi' hj sx sy
      (monoDDE @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl)) eq u ?_ (by decide)
    refine Multiset.le_iff_count.mpr ?_
    intro i
    by_cases q : i=3
    · subst i
      simp only [Multiset.count_cons,Multiset.count_zero]
      split_ifs at c count ⊢ <;> omega
    by_cases v : i=4
    · subst i
      simp only [Multiset.count_cons,Multiset.count_zero]
      split_ifs at c count ⊢ <;> omega
    simp [q,v]
  · have count := Multiset.count_pos.mpr r
    rw [eq,Multiset.count_cons] at c count
    refine useMono @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl) P (by intros; rfl)
      T (by intros; rfl) (m:=7) ih rx hi' hj sx sy
      (monoDDDF @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl)) eq u ?_ (by decide)
    refine Multiset.le_iff_count.mpr ?_
    intro i
    by_cases q : i=3
    · subst i
      simp only [Multiset.count_cons,Multiset.count_zero]
      split_ifs at c count ⊢ <;> omega
    by_cases v : i=5
    · subst i
      simp only [Multiset.count_cons,Multiset.count_zero]
      split_ifs at c count ⊢ <;> omega
    simp [q,v]
  · have count := Multiset.count_pos.mpr r
    rw [eq,Multiset.count_cons] at c count
    refine useMono @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl) P (by intros; rfl)
      T (by intros; rfl) (m:=9) ih rx hi' hj sx sy
      (monoEEEEF @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl)) eq u ?_ (by decide)
    refine Multiset.le_iff_count.mpr ?_
    intro i
    by_cases q : i=4
    · subst i
      simp only [Multiset.count_cons,Multiset.count_zero]
      split_ifs at c count ⊢ <;> omega
    by_cases v : i=5
    · subst i
      simp only [Multiset.count_cons,Multiset.count_zero]
      split_ifs at c count ⊢ <;> omega
    simp [q,v]

end OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H2_R1
