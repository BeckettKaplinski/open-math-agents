import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H2_R1

/-!
# A digon and otherwise small faces

Treat a marked triangle separately. A loop attached to a digon
handles vertex marks two or at least six. Higher maxima and a
spare digon, a degree between three and six, or a marked four,
give additional sphere insertions. The remaining unbounded cases
have just one digon, the marked odd degree and unmarked degrees
two or at least seven.

This uses the gluing theorem and verifier by gp4 and gp11 and
xa1's marked formulation.
-/
namespace OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    2 ≤ x → (∀ a ∈ I, 2 ≤ a) → (∀ b ∈ J, 2 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → 3 + J.sum = x + I.sum →
    2 ∈ x ::ₘ I → 2 ∈ J → (∀ j ∈ J, j ≤ 3) → P x 3 I J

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
  ∀ x (I J : Multiset ℕ), (x=3 ∨ x=5) → 2 ∈ I → (∃ i ∈ I, 10 ≤ i) →
    (∀ i ∈ I, i=2 ∨ 7 ≤ i) → (∀ j ∈ J, j = 3) →
    x+I.sum=2*(I.card+J.card+2) → 2+J.sum=x+I.sum → P x 2 I J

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
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    2 ≤ x → (∀ a ∈ I, 2 ≤ a) → (∀ b ∈ J, 2 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → 2 + J.sum = x + I.sum →
    2 ∈ I → (∀ j ∈ J, j ≤ 3) → 3 ≤ x → x ≤ 5 → (∀ i ∈ I, i ≤ 9) → P x 2 I J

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

theorem fit {I A : Multiset ℕ} {n a x : ℕ}
    (m : ∃ z ∈ I, n ≤ z) (l : A ≤ I) (u : ∀ i ∈ A, i ≤ 6)
    (t : a+2 ≤ n ∧ 10 ≤ n) (g : x ≠ 0) :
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
theorem small2 : T 4 1 2 2 (0) (3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 1 2
    [1112, 1010, 1001] [12, 11, 10, 1, 0]
    [12, 11, 10, 1, 0] [12, 11, 1, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem huge : T 4 1 0 2 (2 ::ₘ 0) (3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 1 2
    [1112, 1010, 1001] [12, 11, 10, 1, 0]
    [12, 11, 10, 1, 0] [12, 11, 1, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem twinD : T 5 1 3 2 (0) (2 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 1 3
    [1123, 1021, 1010, 1002] [13, 12, 11, 10, 2, 1, 0]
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
theorem spareF : T 8 1 3 2 (2 ::ₘ 5 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 6
    [3316, 3212, 3123, 3234, 3040, 3005, 3251, 2054, 2132] [36, 35, 34, 33, 32, 31, 30, 25, 21, 22, 13, 12, 23, 24, 5, 4, 0]
    [36, 35, 31, 32, 33, 34, 30, 25, 24, 23, 22, 21, 13, 12, 5, 4, 0] [36, 35, 25, 5, 34, 24, 4, 33, 23, 13, 32, 22, 12, 31, 21, 30, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem spareG : T 7 1 3 2 (2 ::ₘ 6 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 6
    [3316, 3212, 3123, 3234, 3045, 3251, 2050, 2004, 2132] [36, 35, 34, 33, 32, 31, 25, 21, 22, 13, 12, 23, 24, 20, 5, 4, 0]
    [36, 35, 34, 33, 32, 31, 25, 21, 22, 23, 24, 20, 13, 12, 5, 4, 0] [36, 35, 25, 5, 34, 24, 4, 33, 23, 13, 32, 22, 12, 31, 21, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem four : T 6 1 4 2 (2 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 4
    [2214, 2010, 2002, 2123, 2031, 132] [24, 23, 22, 21, 20, 13, 12, 3, 2, 1, 0]
    [24, 23, 22, 21, 20, 13, 12, 3, 2, 1, 0] [24, 23, 13, 3, 22, 12, 2, 21, 1, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem twiceFive : T 7 1 5 2 (2 ::ₘ 0) (2 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 5
    [2002, 241, 2021, 134, 203, 1234, 2252] [25, 24, 23, 22, 21, 20, 14, 13, 4, 3, 1, 2, 0]
    [25, 24, 23, 21, 22, 20, 14, 13, 4, 3, 1, 2, 0] [25, 24, 14, 4, 23, 13, 3, 22, 2, 21, 1, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem moreD : T 8 1 5 2 (2 ::ₘ 3 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 6
    [3316, 3212, 3020, 3003, 3134, 3045, 3251, 2052, 143] [36, 35, 34, 33, 32, 31, 30, 25, 21, 22, 14, 13, 5, 4, 3, 2, 0]
    [36, 35, 34, 33, 31, 32, 30, 25, 22, 21, 14, 13, 5, 4, 3, 2, 0] [36, 35, 25, 5, 34, 14, 4, 33, 13, 3, 32, 22, 2, 31, 21, 30, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem moreE : T 7 1 5 2 (2 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 6
    [3316, 3212, 3023, 3134, 3045, 3251, 2050, 2002, 143] [36, 35, 34, 33, 32, 31, 25, 21, 22, 20, 14, 13, 5, 4, 3, 2, 0]
    [36, 35, 34, 33, 32, 31, 25, 21, 22, 20, 14, 13, 5, 4, 3, 2, 0] [36, 35, 25, 5, 34, 14, 4, 33, 13, 3, 32, 22, 2, 31, 21, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem moreF : T 6 1 5 2 (2 ::ₘ 5 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 6
    [3316, 3212, 3020, 3003, 3231, 2034, 2145, 2052, 154] [36, 33, 32, 31, 30, 25, 24, 23, 21, 22, 15, 14, 5, 4, 3, 2, 0]
    [36, 33, 31, 32, 30, 25, 24, 23, 22, 21, 15, 14, 5, 4, 3, 2, 0] [36, 25, 15, 5, 24, 14, 4, 33, 23, 3, 32, 22, 2, 31, 21, 30, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem moreG : T 5 1 5 2 (2 ::ₘ 6 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 6
    [3316, 3212, 3023, 3231, 2030, 2004, 2145, 2052, 154] [36, 33, 32, 31, 25, 24, 23, 21, 22, 20, 15, 14, 5, 4, 2, 3, 0]
    [36, 33, 32, 31, 25, 24, 22, 21, 23, 20, 15, 14, 5, 4, 2, 3, 0] [36, 25, 15, 5, 24, 14, 4, 33, 23, 3, 32, 22, 2, 31, 21, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
theorem enough {I : Multiset ℕ} (a : 2 ∈ I) (m : ∃ i ∈ I, 10 ≤ i) : 2 ≤ I.card := by
  obtain ⟨i,hi,h⟩ := m
  obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem a
  have := Multiset.card_pos_iff_exists_mem.mpr ⟨i,(Multiset.mem_cons.mp hi).resolve_left (by omega)⟩
  rw [Multiset.card_cons]
  omega

include hw hW hO hP hT in
set_option maxHeartbeats 3600000 in
theorem assemble
    (c1 : ∀ x (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    2 ≤ x → (∀ a ∈ I, 2 ≤ a) → (∀ b ∈ J, 2 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → 3 + J.sum = x + I.sum →
    2 ∈ x ::ₘ I → 2 ∈ J → (∀ j ∈ J, j ≤ 3) → P x 3 I J)
    (c2 : ∀ x (I J : Multiset ℕ), (x=3 ∨ x=5) → 2 ∈ I → (∃ i ∈ I, 10 ≤ i) →
    (∀ i ∈ I, i=2 ∨ 7 ≤ i) → (∀ j ∈ J, j = 3) →
    x+I.sum=2*(I.card+J.card+2) → 2+J.sum=x+I.sum → P x 2 I J)
    (c3 : ∀ x (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    2 ≤ x → (∀ a ∈ I, 2 ≤ a) → (∀ b ∈ J, 2 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → 2 + J.sum = x + I.sum →
    2 ∈ I → (∀ j ∈ J, j ≤ 3) → 3 ≤ x → x ≤ 5 → (∀ i ∈ I, i ≤ 9) → P x 2 I J)
    {x y : ℕ} {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hx : 2 ≤ x) (hy : 2 ≤ y) (hi : ∀ a ∈ I, 2 ≤ a) (hj : ∀ b ∈ J, 2 ≤ b)
    (sx : x + I.sum = 2*(I.card + J.card + 2)) (sy : y + J.sum = x + I.sum)
    (cx : 2 ∈ x ::ₘ I) (cy : 2 ∈ y ::ₘ J) (lo : ∀ i ∈ y ::ₘ J, i ≤ 3) :
    P x y I J := by
  have low : ∀ i ∈ J, i ≤ 3 := fun i e => lo i (Multiset.mem_cons_of_mem e)
  have l := lo y (Multiset.mem_cons_self _ _)
  rcases show y=3 ∨ y=2 by omega with rfl|rfl
  · exact c1 x I J ih hx hi hj sx sy cx ((Multiset.mem_cons.mp cy).resolve_left (by decide)) low
  have i1 : ∀ i ∈ I, 1 ≤ i := fun i h => Nat.le_trans (by decide) (hi i h)
  have j1 : ∀ i ∈ J, 1 ≤ i := fun i h => Nat.le_trans (by decide) (hj i h)
  have s := sumFaces low
  have many : 2 ≤ J.count 3 := by omega
  by_cases c : x=2
  · subst x
    obtain ⟨z,hz,g⟩ := high (by decide) (by decide) sx sy low
    exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
      (small2 @wt @hw @W @hW T hT)) ⟨by simp,by rw [if_neg (by decide),tsub_zero]; exact ⟨rfl,z,hz,by omega⟩⟩
      (pay (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
  have two := (Multiset.mem_cons.mp cx).resolve_left (Ne.symm c)
  have tc := Multiset.count_pos.mpr two
  by_cases big : 6 ≤ x
  · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
      (huge @wt @hw @W @hW T hT)) ⟨by simpa using two,by rw [if_pos rfl]; omega⟩ (pay (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
  by_cases bound : ∀ i ∈ I, i ≤ 9
  · exact c3 x I J ih hx hi hj sx sy two low (by omega) (by omega) bound
  push Not at bound
  have sz := enough two bound
  have many : 6 ≤ J.count 3 := by omega
  by_cases x4 : x=4
  · subst x
    exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
      (four @wt @hw @W @hW T hT)) (fit bound (stock (a:=2) (Multiset.zero_le _) tc (by decide)) (by simp) (by decide) (by decide)) (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
  by_cases y2 : 2 ∈ J
  · have jc := Multiset.count_pos.mpr y2
    rcases show x=3 ∨ x=5 by omega with rfl|rfl
    · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
      (twinD @wt @hw @W @hW T hT)) (fit bound (Multiset.zero_le _) (by simp) (by decide) (by decide)) (pay (stock (a:=3) (stock (a:=2) (stock (a:=3) (Multiset.zero_le _) many (by decide)) jc (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
    exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
      (twiceFive @wt @hw @W @hW T hT)) (fit bound (stock (a:=2) (Multiset.zero_le _) tc (by decide)) (by simp) (by decide) (by decide)) (pay (stock (a:=3) (stock (a:=2) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) jc (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
  have yy : ∀ j ∈ J, j=3 := by
    intro j e
    have := low j e
    have := hj j e
    have ne : j ≠ 2 := by rintro rfl; contradiction
    omega
  by_cases hD : 3 ∈ I
  · have label := Multiset.count_pos.mpr hD
    rcases show x=3 ∨ x=5 by omega with rfl|rfl
    · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
      (spareD @wt @hw @W @hW T hT)) (fit bound (stock (a:=3) (Multiset.zero_le _) label (by decide)) (by simp) (by decide) (by decide)) (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
    exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
      (moreD @wt @hw @W @hW T hT)) (fit bound (stock (a:=2) (stock (a:=3) (Multiset.zero_le _) label (by decide)) tc (by decide)) (by simp) (by decide) (by decide)) (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
  by_cases hE : 4 ∈ I
  · have label := Multiset.count_pos.mpr hE
    rcases show x=3 ∨ x=5 by omega with rfl|rfl
    · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
      (spareE @wt @hw @W @hW T hT)) (fit bound (stock (a:=4) (Multiset.zero_le _) label (by decide)) (by simp) (by decide) (by decide)) (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
    exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
      (moreE @wt @hw @W @hW T hT)) (fit bound (stock (a:=2) (stock (a:=4) (Multiset.zero_le _) label (by decide)) tc (by decide)) (by simp) (by decide) (by decide)) (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
  by_cases hF : 5 ∈ I
  · have label := Multiset.count_pos.mpr hF
    rcases show x=3 ∨ x=5 by omega with rfl|rfl
    · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
      (spareF @wt @hw @W @hW T hT)) (fit bound (stock (a:=2) (stock (a:=5) (Multiset.zero_le _) label (by decide)) tc (by decide)) (by simp) (by decide) (by decide)) (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
    exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
      (moreF @wt @hw @W @hW T hT)) (fit bound (stock (a:=2) (stock (a:=5) (Multiset.zero_le _) label (by decide)) tc (by decide)) (by simp) (by decide) (by decide)) (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
  by_cases hG : 6 ∈ I
  · have label := Multiset.count_pos.mpr hG
    rcases show x=3 ∨ x=5 by omega with rfl|rfl
    · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
      (spareG @wt @hw @W @hW T hT)) (fit bound (stock (a:=2) (stock (a:=6) (Multiset.zero_le _) label (by decide)) tc (by decide)) (by simp) (by decide) (by decide)) (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
    exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
      (moreG @wt @hw @W @hW T hT)) (fit bound (stock (a:=2) (stock (a:=6) (Multiset.zero_le _) label (by decide)) tc (by decide)) (by simp) (by decide) (by decide)) (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) (by decide) (by decide)) (by decide)

  have t : ∀ i ∈ I, i = 2 ∨ 7 ≤ i := by
    intro i e
    have := hi i e
    by_contra z
    rcases show i=3 ∨ i=4 ∨ i=5 ∨ i=6 by omega with rfl|rfl|rfl|rfl <;> contradiction
  exact c2 x I J (by omega) two bound t yy sx sy

end

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro c1 c2 c3 x y I J ih hx hy hi hj sx sy cx cy lo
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
    c1 c2 c3 ih hx hy hi hj sx sy cx cy lo
end OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1
