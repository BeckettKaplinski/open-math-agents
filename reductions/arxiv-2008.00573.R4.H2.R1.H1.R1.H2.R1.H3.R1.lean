import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1

/-!
# Mixed low degrees with a high degree on the opposite side

Twenty sphere placements handle the case of three threes on the
first side and four threes on the other, with a spare five or at
least three fours. The two marks determine the applicable placements.
Uses the extended gluing lemma and the tile reader from the marked
reduction and the stock and payment arguments from gp11.
-/

namespace OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1
open Finset OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1.ExtendedGlue
def H1 : Prop :=
  let P := fun (x y : ℕ) (I J : Multiset ℕ) =>
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let A := fun (a : Bool → V) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let B := fun (a : Bool → F) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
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
      2≤u → 2≤v → (∀ i ∈ K, 1≤ i) → (∀ j ∈ L, 1≤j) →
      u + K.sum=2*(K.card + L.card + 2) → v + L.sum=u + K.sum → P u v K L) →
    3≤x → 3≤y → (∀ a ∈ I, 3≤a) → (∀ b ∈ J, 3≤b) →
    x + I.sum=2*(I.card + J.card + 2) → y + J.sum=x + I.sum →
    (∀ i ∈ x ::ₘ I, i≤5) → (∃ i ∈ x ::ₘ I, i ≠ 4) → (∃ i ∈ x ::ₘ I, i ≠ 3) →
    (∃ j ∈ y ::ₘ J, 6≤j) →
    (x ::ₘ I).count 3=0 → P x y I J

def H2 : Prop :=
  let P := fun (x y : ℕ) (I J : Multiset ℕ) =>
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let A := fun (a : Bool → V) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let B := fun (a : Bool → F) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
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
      2≤u → 2≤v → (∀ i ∈ K, 1≤ i) → (∀ j ∈ L, 1≤j) →
      u + K.sum=2*(K.card + L.card + 2) → v + L.sum=u + K.sum → P u v K L) →
    3≤x → 3≤y → (∀ a ∈ I, 3≤a) → (∀ b ∈ J, 3≤b) →
    x + I.sum=2*(I.card + J.card + 2) → y + J.sum=x + I.sum →
    (∀ i ∈ x ::ₘ I, i≤5) → (∃ i ∈ x ::ₘ I, i ≠ 4) → (∃ i ∈ x ::ₘ I, i ≠ 3) →
    (∃ j ∈ y ::ₘ J, 6≤j) →
    1≤(x ::ₘ I).count 3 → (x ::ₘ I).count 3≤2 → P x y I J

def H3 : Prop :=
  let P := fun (x y : ℕ) (I J : Multiset ℕ) =>
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let A := fun (a : Bool → V) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let B := fun (a : Bool → F) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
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
      2≤u → 2≤v → (∀ i ∈ K, 1≤ i) → (∀ j ∈ L, 1≤j) →
      u + K.sum=2*(K.card + L.card + 2) → v + L.sum=u + K.sum → P u v K L) →
    3≤x → 3≤y → (∀ a ∈ I, 3≤a) → (∀ b ∈ J, 3≤b) →
    x + I.sum=2*(I.card + J.card + 2) → y + J.sum=x + I.sum →
    (∀ i ∈ x ::ₘ I, i≤5) → (∃ i ∈ x ::ₘ I, i ≠ 4) → (∃ i ∈ x ::ₘ I, i ≠ 3) →
    (∃ j ∈ y ::ₘ J, 6≤j) →
    3≤(x ::ₘ I).count 3 → (y ::ₘ J).count 3≤3 → P x y I J

def H4 : Prop :=
  let P := fun (x y : ℕ) (I J : Multiset ℕ) =>
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let A := fun (a : Bool → V) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let B := fun (a : Bool → F) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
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
      2≤u → 2≤v → (∀ i ∈ K, 1≤ i) → (∀ j ∈ L, 1≤j) →
      u + K.sum=2*(K.card + L.card + 2) → v + L.sum=u + K.sum → P u v K L) →
    3≤x → 3≤y → (∀ a ∈ I, 3≤a) → (∀ b ∈ J, 3≤b) →
    x + I.sum=2*(I.card + J.card + 2) → y + J.sum=x + I.sum →
    (∀ i ∈ x ::ₘ I, i≤5) → (∃ i ∈ x ::ₘ I, i ≠ 4) → (∃ i ∈ x ::ₘ I, i ≠ 3) →
    (∃ j ∈ y ::ₘ J, 6≤j) →
    3≤(x ::ₘ I).count 3 → 4≤(y ::ₘ J).count 3 →
    (x ::ₘ I).count 5=0 → (x ::ₘ I).count 4≤2 → P x y I J

theorem totals {L : Multiset ℕ} (b : ∀ i ∈ L, 3 ≤ i ∧ i ≤ 5) :
    L.card = L.count 3 + L.count 4 + L.count 5 ∧
    L.sum = 3*L.count 3 + 4*L.count 4 + 5*L.count 5 := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons i L ih =>
    obtain ⟨p,q⟩ := ih (fun j hj => b j (Multiset.mem_cons_of_mem hj))
    have := b i (Multiset.mem_cons_self _ _)
    rcases show i=3 ∨ i=4 ∨ i=5 by omega with rfl|rfl|rfl <;> simp <;> omega

theorem plenty {L M : Multiset ℕ} (b : ∀ i ∈ L, 3 ≤ i ∧ i ≤ 5) (s : L.sum=2*(L.card+M.card))
    (d : 3 ≤ L.count 3) (t : 4 ≤ M.count 3) (g : ∃ i ∈ M, 6 ≤ i)
    (u : L.count 5 = 0 → 3 ≤ L.count 4) : (3 ≤ L.count 3 ∧ (L.count 3 = 3 → 3 ≤ L.count 4 + L.count 5) ∧
      (L.count 5 = 0 → 3 ≤ L.count 4 ∧ 4 ≤ L.count 3)) := by
  obtain ⟨z,hz,h⟩ := g
  obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem hz
  simp only [Multiset.card_cons] at s
  rw [Multiset.count_cons,if_neg (show 3≠z by omega),Nat.add_zero] at t
  have l : K.count 3 ≤ K.card := Multiset.count_le_card _ _
  obtain ⟨a,c⟩ := totals b
  exact ⟨d,by omega,fun f => ⟨u f,by omega⟩⟩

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

theorem fit {I A : Multiset ℕ} {n a x : ℕ}
    (m : ∃ z ∈ I, n ≤ z) (l : A ≤ I) (u : ∀ i ∈ A, i ≤ 3)
    (t : a+2 ≤ n ∧ 6 ≤ n) (g : x ≠ 0) :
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
theorem patch0 : T 3 3 3 3 (3 ::ₘ 3 ::ₘ 0) (3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 3
    [1323, 2120, 2010, 3031, 103, 3212] [33, 32, 31, 22, 21, 20, 13, 12, 10, 3, 1, 0]
    [33, 32, 31, 22, 21, 20, 13, 12, 10, 3, 1, 0] [33, 13, 3, 32, 22, 12, 31, 21, 1, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem patch1 : T 2 4 3 3 (3 ::ₘ 4 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 4
    [2302, 4242, 1031, 3114, 1243, 3442, 310, 203] [44, 42, 34, 32, 31, 30, 24, 23, 22, 20, 14, 13, 11, 3, 1, 0]
    [44, 42, 34, 32, 31, 30, 24, 23, 22, 20, 14, 13, 11, 3, 1, 0] [44, 34, 24, 14, 23, 13, 3, 42, 32, 22, 31, 11, 1, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem patch2 : T 3 3 3 4 (3 ::ₘ 3 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 4
    [1001, 4342, 203, 1341, 4104, 4202, 2323, 3013] [44, 42, 40, 34, 33, 32, 31, 23, 22, 20, 14, 11, 10, 3, 1, 0]
    [44, 42, 40, 34, 32, 33, 31, 23, 22, 20, 14, 11, 10, 3, 1, 0] [44, 34, 14, 33, 23, 3, 42, 32, 22, 31, 11, 1, 40, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem patch3 : T 2 4 3 4 (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) (3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 3
    [1010, 2131, 4330, 302, 2012, 4103, 3232] [43, 40, 33, 32, 30, 23, 22, 21, 13, 11, 10, 2, 1, 0]
    [43, 40, 33, 32, 30, 23, 22, 21, 13, 11, 10, 2, 1, 0] [43, 33, 23, 13, 32, 22, 2, 21, 11, 1, 40, 30, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem patch4 : T 1 4 3 4 (3 ::ₘ 3 ::ₘ 5 ::ₘ 5 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 5
    [5355, 340, 4112, 2101, 4043, 4325, 3120, 2030, 2413, 3454] [55, 45, 44, 43, 42, 41, 35, 34, 32, 30, 23, 21, 12, 11, 10, 20, 4, 3, 0]
    [55, 45, 44, 43, 42, 41, 35, 34, 32, 30, 23, 21, 20, 12, 11, 10, 4, 3, 0] [55, 45, 35, 44, 34, 4, 43, 23, 3, 42, 32, 12, 41, 21, 11, 30, 10, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem patch5 : T 3 3 3 0 (3 ::ₘ 3 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 3
    [303, 210, 1212, 3132, 2320, 1031] [33, 32, 30, 22, 21, 20, 13, 12, 11, 3, 1, 0]
    [33, 32, 30, 22, 21, 20, 13, 12, 11, 3, 1, 0] [33, 13, 3, 32, 22, 12, 21, 11, 1, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem patch6 : T 2 4 3 5 (3 ::ₘ 3 ::ₘ 3 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 4
    [3412, 4131, 4224, 3202, 443, 3101, 130, 540, 5204] [54, 50, 44, 43, 42, 41, 32, 31, 24, 22, 20, 30, 13, 11, 10, 4, 3, 0]
    [54, 50, 44, 43, 42, 41, 32, 31, 30, 24, 22, 20, 13, 11, 10, 4, 3, 0] [54, 24, 44, 4, 43, 13, 3, 42, 32, 22, 41, 31, 11, 50, 20, 30, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem patch7 : T 2 4 3 0 (3 ::ₘ 4 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 4
    [2312, 4242, 130, 3004, 243, 3442, 1301, 1213] [44, 42, 34, 32, 31, 30, 24, 23, 22, 21, 13, 11, 10, 4, 3, 0]
    [44, 42, 34, 32, 31, 30, 24, 23, 22, 21, 13, 11, 10, 4, 3, 0] [44, 34, 24, 4, 23, 13, 3, 42, 32, 22, 31, 21, 11, 30, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem patch8 : T 3 4 4 3 (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 4
    [432, 1442, 2304, 210, 1241, 1021, 4334, 330] [44, 43, 42, 34, 33, 30, 24, 21, 20, 14, 12, 11, 3, 2, 1, 0]
    [44, 43, 42, 34, 33, 30, 24, 21, 20, 14, 12, 11, 3, 2, 1, 0] [44, 34, 24, 14, 43, 33, 3, 42, 12, 2, 21, 11, 1, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem patch9 : T 2 4 0 3 (3 ::ₘ 3 ::ₘ 4 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 4
    [2320, 4240, 131, 3014, 243, 3440, 1312, 1223] [44, 40, 34, 32, 31, 30, 24, 23, 20, 22, 13, 12, 11, 4, 3, 1]
    [44, 40, 34, 31, 32, 30, 24, 23, 22, 20, 13, 12, 11, 4, 3, 1] [44, 34, 24, 4, 23, 13, 3, 32, 22, 12, 31, 11, 1, 40, 30, 20] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem patch10 : T 2 4 4 4 (3 ::ₘ 3 ::ₘ 3 ::ₘ 5 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 5
    [110, 4243, 3402, 5452, 4103, 5325, 305, 2131, 4054, 214] [55, 52, 45, 44, 43, 42, 40, 35, 32, 30, 24, 23, 21, 13, 11, 10, 5, 4, 1, 0]
    [55, 52, 45, 44, 43, 42, 40, 35, 32, 30, 24, 23, 21, 13, 11, 10, 5, 4, 1, 0] [55, 45, 35, 5, 44, 24, 4, 43, 23, 13, 52, 42, 32, 21, 11, 1, 40, 30, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem patch11 : T 2 4 0 4 (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) (3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 3
    [1010, 2131, 4330, 302, 2012, 4103, 3232] [43, 40, 33, 32, 30, 23, 22, 21, 13, 11, 10, 2, 1, 0]
    [43, 40, 33, 32, 30, 23, 22, 21, 13, 11, 10, 2, 1, 0] [43, 33, 23, 13, 32, 22, 2, 21, 11, 1, 40, 30, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem patch12 : T 2 2 0 5 (3 ::ₘ 3 ::ₘ 3 ::ₘ 5 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 4
    [3110, 1212, 2032, 1002, 3440, 4340, 3231, 3003] [44, 40, 34, 33, 31, 30, 23, 22, 21, 12, 11, 10, 3, 2, 0]
    [44, 40, 34, 33, 31, 30, 23, 22, 21, 12, 11, 10, 3, 2, 0] [44, 34, 33, 23, 3, 22, 12, 2, 31, 21, 11, 40, 30, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem patch13 : T 2 4 0 5 (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 4
    [3412, 4131, 4224, 3202, 443, 3101, 130, 540, 5204] [54, 50, 44, 43, 42, 41, 32, 31, 24, 22, 20, 30, 13, 11, 10, 4, 3, 0]
    [54, 50, 44, 43, 42, 41, 32, 31, 30, 24, 22, 20, 13, 11, 10, 4, 3, 0] [54, 24, 44, 4, 43, 13, 3, 42, 32, 22, 41, 31, 11, 50, 20, 30, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem patch14 : T 1 4 4 0 (3 ::ₘ 3 ::ₘ 5 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 4
    [1032, 1312, 2301, 324, 2003, 3004, 2131, 4344] [44, 34, 32, 31, 30, 23, 21, 20, 13, 11, 12, 4, 2, 3, 0]
    [44, 34, 32, 31, 30, 23, 21, 20, 13, 12, 11, 4, 2, 3, 0] [44, 34, 4, 23, 13, 3, 32, 12, 2, 31, 21, 11, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem patch15 : T 2 4 0 0 (3 ::ₘ 3 ::ₘ 4 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 4
    [2312, 4242, 130, 3004, 243, 3442, 1301, 1213] [44, 42, 34, 32, 31, 30, 24, 23, 22, 21, 13, 11, 10, 4, 3, 0]
    [44, 42, 34, 32, 31, 30, 24, 23, 22, 21, 13, 11, 10, 4, 3, 0] [44, 34, 24, 4, 23, 13, 3, 42, 32, 22, 31, 21, 11, 30, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem patch16 : T 3 3 0 3 (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) (3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 3
    [303, 1002, 1212, 3231, 2023, 3110] [33, 31, 30, 23, 22, 21, 12, 11, 10, 3, 2, 0]
    [33, 31, 30, 23, 22, 21, 12, 11, 10, 3, 2, 0] [33, 23, 3, 22, 12, 2, 31, 21, 11, 30, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem patch17 : T 3 3 0 4 (3 ::ₘ 3 ::ₘ 3 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 4
    [1001, 4342, 203, 1341, 4104, 4202, 2323, 3013] [44, 42, 40, 34, 33, 32, 31, 23, 22, 20, 14, 11, 10, 3, 1, 0]
    [44, 42, 40, 34, 32, 33, 31, 23, 22, 20, 14, 11, 10, 3, 1, 0] [44, 34, 14, 33, 23, 3, 42, 32, 22, 31, 11, 1, 40, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem patch18 : T 1 4 5 4 (3 ::ₘ 3 ::ₘ 3 ::ₘ 5 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 5
    [5055, 1040, 4212, 3201, 4143, 4025, 220, 3130, 3413, 454] [55, 45, 44, 43, 42, 41, 33, 31, 30, 22, 21, 20, 14, 13, 10, 5, 4, 2, 0]
    [55, 45, 44, 43, 42, 41, 33, 31, 30, 22, 21, 20, 14, 13, 10, 5, 4, 2, 0] [55, 45, 5, 44, 14, 4, 43, 33, 13, 42, 22, 2, 41, 31, 21, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem patch19 : T 3 3 0 0 (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 3
    [323, 1021, 1201, 3230, 2013, 3102] [33, 32, 30, 23, 21, 20, 12, 10, 11, 3, 2, 1]
    [33, 32, 30, 23, 21, 20, 12, 11, 10, 3, 2, 1] [33, 23, 3, 32, 12, 2, 21, 11, 1, 30, 20, 10] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hO hP hT in
set_option maxHeartbeats 900000 in
theorem build33 {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ i ∈ I, 1 ≤ i) (hj : ∀ j ∈ J, 1 ≤ j)
    (sx : 3+I.sum = 2*(I.card + J.card + 2)) (sy : 3+J.sum = 3+I.sum)
    (hx : (3 ≤ (3 ::ₘ I).count 3 ∧ ((3 ::ₘ I).count 3 = 3 → 3 ≤ (3 ::ₘ I).count 4 + (3 ::ₘ I).count 5) ∧
      ((3 ::ₘ I).count 5 = 0 → 3 ≤ (3 ::ₘ I).count 4 ∧ 4 ≤ (3 ::ₘ I).count 3))) (ty : 4 ≤ (3 ::ₘ J).count 3)
    (g : ∃ i ∈ 3 ::ₘ J, 6 ≤ i) : P 3 3 I J := by
  have tj : 3 ≤ J.count 3 := by rw [Multiset.count_cons,if_pos rfl] at ty; omega
  have high : ∃ z ∈ J, 6 ≤ z := by
    obtain ⟨z,h,k⟩ := g
    exact ⟨z,(Multiset.mem_cons.mp h).resolve_left (by omega),k⟩
  have choices : (2 ≤ I.count 3 ∧ 1 ≤ I.count 5) ∨ (1 ≤ I.count 3 ∧ 3 ≤ I.count 4) := by
    simp only [Multiset.count_cons,if_neg (show 4 ≠ 3 by decide), if_neg (show 5 ≠ 3 by decide),if_true] at hx
    omega
  rcases choices with u|u
  · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (patch0 @wt @hw @W @hW T hT)) (pay (stock (a:=5) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) u.1 (by decide)) u.1 (by decide)) u.2 (by decide)) (by decide) (by decide))
      (fit high (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) tj (by decide)) tj (by decide)) (by simp) (by decide) (by decide)) (by decide)
  · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (patch1 @wt @hw @W @hW T hT)) (pay (stock (a:=4) (stock (a:=3) (stock (a:=4) (stock (a:=4) (Multiset.zero_le _) u.2 (by decide)) u.2 (by decide)) u.1 (by decide)) u.2 (by decide)) (by decide) (by decide))
      (fit high (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) tj (by decide)) tj (by decide)) tj (by decide)) (by simp) (by decide) (by decide)) (by decide)
include hw hW hO hP hT in
set_option maxHeartbeats 900000 in
theorem build34 {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ i ∈ I, 1 ≤ i) (hj : ∀ j ∈ J, 1 ≤ j)
    (sx : 3+I.sum = 2*(I.card + J.card + 2)) (sy : 4+J.sum = 3+I.sum)
    (hx : (3 ≤ (3 ::ₘ I).count 3 ∧ ((3 ::ₘ I).count 3 = 3 → 3 ≤ (3 ::ₘ I).count 4 + (3 ::ₘ I).count 5) ∧
      ((3 ::ₘ I).count 5 = 0 → 3 ≤ (3 ::ₘ I).count 4 ∧ 4 ≤ (3 ::ₘ I).count 3))) (ty : 4 ≤ (4 ::ₘ J).count 3)
    (g : ∃ i ∈ 4 ::ₘ J, 6 ≤ i) : P 3 4 I J := by
  have tj : 4 ≤ J.count 3 := by rw [Multiset.count_cons,if_neg (show 3 ≠ 4 by decide)] at ty; omega
  have high : ∃ z ∈ J, 6 ≤ z := by
    obtain ⟨z,h,k⟩ := g
    exact ⟨z,(Multiset.mem_cons.mp h).resolve_left (by omega),k⟩
  have choices : (2 ≤ I.count 3 ∧ 1 ≤ I.count 4 ∧ 1 ≤ I.count 5) ∨ (3 ≤ I.count 3 ∧ 1 ≤ I.count 5) ∨ (2 ≤ I.count 3 ∧ 3 ≤ I.count 5) ∨ (3 ≤ I.count 3 ∧ 1 ≤ I.count 4) := by
    simp only [Multiset.count_cons,if_neg (show 4 ≠ 3 by decide), if_neg (show 5 ≠ 3 by decide),if_true] at hx
    omega
  rcases choices with u|u|u|u
  · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (patch2 @wt @hw @W @hW T hT)) (pay (stock (a:=5) (stock (a:=3) (stock (a:=3) (stock (a:=4) (Multiset.zero_le _) u.2.1 (by decide)) u.1 (by decide)) u.1 (by decide)) u.2.2 (by decide)) (by decide) (by decide))
      (fit high (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) tj (by decide)) tj (by decide)) tj (by decide)) (by simp) (by decide) (by decide)) (by decide)
  · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (patch3 @wt @hw @W @hW T hT)) (pay (stock (a:=5) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) u.1 (by decide)) u.1 (by decide)) u.1 (by decide)) u.2 (by decide)) (by decide) (by decide))
      (fit high (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) tj (by decide)) tj (by decide)) (by simp) (by decide) (by decide)) (by decide)
  · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (patch4 @wt @hw @W @hW T hT)) (pay (stock (a:=5) (stock (a:=3) (stock (a:=3) (stock (a:=5) (stock (a:=5) (Multiset.zero_le _) u.2 (by decide)) u.2 (by decide)) u.1 (by decide)) u.1 (by decide)) u.2 (by decide)) (by decide) (by decide))
      (fit high (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) tj (by decide)) tj (by decide)) tj (by decide)) tj (by decide)) (by simp) (by decide) (by decide)) (by decide)
  · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (patch3 @wt @hw @W @hW T hT)) (pay (stock (a:=4) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) u.1 (by decide)) u.1 (by decide)) u.1 (by decide)) u.2 (by decide)) (by decide) (by decide))
      (fit high (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) tj (by decide)) tj (by decide)) (by simp) (by decide) (by decide)) (by decide)
include hw hW hO hP hT in
set_option maxHeartbeats 900000 in
theorem build35 {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ i ∈ I, 1 ≤ i) (hj : ∀ j ∈ J, 1 ≤ j)
    (sx : 3+I.sum = 2*(I.card + J.card + 2)) (sy : 5+J.sum = 3+I.sum)
    (hx : (3 ≤ (3 ::ₘ I).count 3 ∧ ((3 ::ₘ I).count 3 = 3 → 3 ≤ (3 ::ₘ I).count 4 + (3 ::ₘ I).count 5) ∧
      ((3 ::ₘ I).count 5 = 0 → 3 ≤ (3 ::ₘ I).count 4 ∧ 4 ≤ (3 ::ₘ I).count 3))) (ty : 4 ≤ (5 ::ₘ J).count 3)
    (g : ∃ i ∈ 5 ::ₘ J, 6 ≤ i) : P 3 5 I J := by
  have tj : 4 ≤ J.count 3 := by rw [Multiset.count_cons,if_neg (show 3 ≠ 5 by decide)] at ty; omega
  have high : ∃ z ∈ J, 6 ≤ z := by
    obtain ⟨z,h,k⟩ := g
    exact ⟨z,(Multiset.mem_cons.mp h).resolve_left (by omega),k⟩
  have choices : (2 ≤ I.count 3 ∧ 1 ≤ I.count 5) ∨ (3 ≤ I.count 3 ∧ 2 ≤ I.count 4) := by
    simp only [Multiset.count_cons,if_neg (show 4 ≠ 3 by decide), if_neg (show 5 ≠ 3 by decide),if_true] at hx
    omega
  rcases choices with u|u
  · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (patch5 @wt @hw @W @hW T hT)) (pay (stock (a:=5) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) u.1 (by decide)) u.1 (by decide)) u.2 (by decide)) (by decide) (by decide))
      ⟨(stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) tj (by decide)) tj (by decide)) tj (by decide)),by simp⟩ (by decide)
  · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (patch6 @wt @hw @W @hW T hT)) (pay (stock (a:=4) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=4) (Multiset.zero_le _) u.2 (by decide)) u.1 (by decide)) u.1 (by decide)) u.1 (by decide)) u.2 (by decide)) (by decide) (by decide))
      (fit high (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) tj (by decide)) tj (by decide)) tj (by decide)) (by simp) (by decide) (by decide)) (by decide)
include hw hW hO hP hT in
set_option maxHeartbeats 900000 in
theorem build36 {I J : Multiset ℕ} {y : ℕ} (hy : 6 ≤ y)
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ i ∈ I, 1 ≤ i) (hj : ∀ j ∈ J, 1 ≤ j)
    (sx : 3+I.sum = 2*(I.card + J.card + 2)) (sy : y+J.sum = 3+I.sum)
    (hx : (3 ≤ (3 ::ₘ I).count 3 ∧ ((3 ::ₘ I).count 3 = 3 → 3 ≤ (3 ::ₘ I).count 4 + (3 ::ₘ I).count 5) ∧
      ((3 ::ₘ I).count 5 = 0 → 3 ≤ (3 ::ₘ I).count 4 ∧ 4 ≤ (3 ::ₘ I).count 3))) (ty : 4 ≤ (y ::ₘ J).count 3)
    (g : ∃ i ∈ y ::ₘ J, 6 ≤ i) : P 3 y I J := by
  have tj : 4 ≤ J.count 3 := by rw [Multiset.count_cons,if_neg (show 3 ≠ y by omega)] at ty; omega
  have choices : (2 ≤ I.count 3 ∧ 1 ≤ I.count 5) ∨ (1 ≤ I.count 3 ∧ 3 ≤ I.count 4) := by
    simp only [Multiset.count_cons,if_neg (show 4 ≠ 3 by decide), if_neg (show 5 ≠ 3 by decide),if_true] at hx
    omega
  rcases choices with u|u
  · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (patch5 @wt @hw @W @hW T hT)) (pay (stock (a:=5) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) u.1 (by decide)) u.1 (by decide)) u.2 (by decide)) (by decide) (by decide))
      ⟨(stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) tj (by decide)) tj (by decide)) tj (by decide)),by rw [if_pos rfl]; omega⟩ (by decide)
  · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (patch7 @wt @hw @W @hW T hT)) (pay (stock (a:=4) (stock (a:=3) (stock (a:=4) (stock (a:=4) (Multiset.zero_le _) u.2 (by decide)) u.2 (by decide)) u.1 (by decide)) u.2 (by decide)) (by decide) (by decide))
      ⟨(stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) tj (by decide)) tj (by decide)) tj (by decide)) tj (by decide)),by rw [if_pos rfl]; omega⟩ (by decide)
include hw hW hO hP hT in
set_option maxHeartbeats 900000 in
theorem build43 {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ i ∈ I, 1 ≤ i) (hj : ∀ j ∈ J, 1 ≤ j)
    (sx : 4+I.sum = 2*(I.card + J.card + 2)) (sy : 3+J.sum = 4+I.sum)
    (hx : (3 ≤ (4 ::ₘ I).count 3 ∧ ((4 ::ₘ I).count 3 = 3 → 3 ≤ (4 ::ₘ I).count 4 + (4 ::ₘ I).count 5) ∧
      ((4 ::ₘ I).count 5 = 0 → 3 ≤ (4 ::ₘ I).count 4 ∧ 4 ≤ (4 ::ₘ I).count 3))) (ty : 4 ≤ (3 ::ₘ J).count 3)
    (g : ∃ i ∈ 3 ::ₘ J, 6 ≤ i) : P 4 3 I J := by
  have tj : 3 ≤ J.count 3 := by rw [Multiset.count_cons,if_pos rfl] at ty; omega
  have high : ∃ z ∈ J, 6 ≤ z := by
    obtain ⟨z,h,k⟩ := g
    exact ⟨z,(Multiset.mem_cons.mp h).resolve_left (by omega),k⟩
  have choices : (3 ≤ I.count 3 ∧ 1 ≤ I.count 5) ∨ (2 ≤ I.count 3 ∧ 2 ≤ I.count 4) := by
    simp only [Multiset.count_cons,if_neg (show 3 ≠ 4 by decide), if_neg (show 5 ≠ 4 by decide),if_true] at hx
    omega
  rcases choices with u|u
  · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (patch8 @wt @hw @W @hW T hT)) (pay (stock (a:=5) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) u.1 (by decide)) u.1 (by decide)) u.1 (by decide)) u.2 (by decide)) (by decide) (by decide))
      (fit high (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) tj (by decide)) tj (by decide)) tj (by decide)) (by simp) (by decide) (by decide)) (by decide)
  · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (patch9 @wt @hw @W @hW T hT)) ⟨(stock (a:=3) (stock (a:=3) (stock (a:=4) (stock (a:=4) (Multiset.zero_le _) u.2 (by decide)) u.2 (by decide)) u.1 (by decide)) u.1 (by decide)),by simp⟩
      (fit high (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) tj (by decide)) tj (by decide)) tj (by decide)) (by simp) (by decide) (by decide)) (by decide)
include hw hW hO hP hT in
set_option maxHeartbeats 900000 in
theorem build44 {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ i ∈ I, 1 ≤ i) (hj : ∀ j ∈ J, 1 ≤ j)
    (sx : 4+I.sum = 2*(I.card + J.card + 2)) (sy : 4+J.sum = 4+I.sum)
    (hx : (3 ≤ (4 ::ₘ I).count 3 ∧ ((4 ::ₘ I).count 3 = 3 → 3 ≤ (4 ::ₘ I).count 4 + (4 ::ₘ I).count 5) ∧
      ((4 ::ₘ I).count 5 = 0 → 3 ≤ (4 ::ₘ I).count 4 ∧ 4 ≤ (4 ::ₘ I).count 3))) (ty : 4 ≤ (4 ::ₘ J).count 3)
    (g : ∃ i ∈ 4 ::ₘ J, 6 ≤ i) : P 4 4 I J := by
  have tj : 4 ≤ J.count 3 := by rw [Multiset.count_cons,if_neg (show 3 ≠ 4 by decide)] at ty; omega
  have high : ∃ z ∈ J, 6 ≤ z := by
    obtain ⟨z,h,k⟩ := g
    exact ⟨z,(Multiset.mem_cons.mp h).resolve_left (by omega),k⟩
  have choices : (3 ≤ I.count 3 ∧ 2 ≤ I.count 5) ∨ (3 ≤ I.count 3 ∧ 1 ≤ I.count 4 ∧ 1 ≤ I.count 5) ∨ (4 ≤ I.count 3) := by
    simp only [Multiset.count_cons,if_neg (show 3 ≠ 4 by decide), if_neg (show 5 ≠ 4 by decide),if_true] at hx
    omega
  rcases choices with u|u|u
  · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (patch10 @wt @hw @W @hW T hT)) (pay (stock (a:=5) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=5) (Multiset.zero_le _) u.2 (by decide)) u.1 (by decide)) u.1 (by decide)) u.1 (by decide)) u.2 (by decide)) (by decide) (by decide))
      (fit high (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) tj (by decide)) tj (by decide)) tj (by decide)) tj (by decide)) (by simp) (by decide) (by decide)) (by decide)
  · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (patch10 @wt @hw @W @hW T hT)) (pay (stock (a:=4) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=5) (Multiset.zero_le _) u.2.2 (by decide)) u.1 (by decide)) u.1 (by decide)) u.1 (by decide)) u.2.1 (by decide)) (by decide) (by decide))
      (fit high (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) tj (by decide)) tj (by decide)) tj (by decide)) tj (by decide)) (by simp) (by decide) (by decide)) (by decide)
  · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (patch11 @wt @hw @W @hW T hT)) ⟨(stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) u (by decide)) u (by decide)) u (by decide)) u (by decide)),by simp⟩
      (fit high (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) tj (by decide)) tj (by decide)) (by simp) (by decide) (by decide)) (by decide)
include hw hW hO hP hT in
set_option maxHeartbeats 900000 in
theorem build45 {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ i ∈ I, 1 ≤ i) (hj : ∀ j ∈ J, 1 ≤ j)
    (sx : 4+I.sum = 2*(I.card + J.card + 2)) (sy : 5+J.sum = 4+I.sum)
    (hx : (3 ≤ (4 ::ₘ I).count 3 ∧ ((4 ::ₘ I).count 3 = 3 → 3 ≤ (4 ::ₘ I).count 4 + (4 ::ₘ I).count 5) ∧
      ((4 ::ₘ I).count 5 = 0 → 3 ≤ (4 ::ₘ I).count 4 ∧ 4 ≤ (4 ::ₘ I).count 3))) (ty : 4 ≤ (5 ::ₘ J).count 3)
    (g : ∃ i ∈ 5 ::ₘ J, 6 ≤ i) : P 4 5 I J := by
  have tj : 4 ≤ J.count 3 := by rw [Multiset.count_cons,if_neg (show 3 ≠ 5 by decide)] at ty; omega
  have high : ∃ z ∈ J, 6 ≤ z := by
    obtain ⟨z,h,k⟩ := g
    exact ⟨z,(Multiset.mem_cons.mp h).resolve_left (by omega),k⟩
  have choices : (3 ≤ I.count 3 ∧ 1 ≤ I.count 5) ∨ (4 ≤ I.count 3 ∧ 1 ≤ I.count 4) := by
    simp only [Multiset.count_cons,if_neg (show 3 ≠ 4 by decide), if_neg (show 5 ≠ 4 by decide),if_true] at hx
    omega
  rcases choices with u|u
  · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (patch12 @wt @hw @W @hW T hT)) ⟨(stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=5) (Multiset.zero_le _) u.2 (by decide)) u.1 (by decide)) u.1 (by decide)) u.1 (by decide)),by simp⟩
      (fit high (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) tj (by decide)) tj (by decide)) tj (by decide)) (by simp) (by decide) (by decide)) (by decide)
  · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (patch13 @wt @hw @W @hW T hT)) ⟨(stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=4) (Multiset.zero_le _) u.2 (by decide)) u.1 (by decide)) u.1 (by decide)) u.1 (by decide)) u.1 (by decide)),by simp⟩
      (fit high (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) tj (by decide)) tj (by decide)) tj (by decide)) (by simp) (by decide) (by decide)) (by decide)
include hw hW hO hP hT in
set_option maxHeartbeats 900000 in
theorem build46 {I J : Multiset ℕ} {y : ℕ} (hy : 6 ≤ y)
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ i ∈ I, 1 ≤ i) (hj : ∀ j ∈ J, 1 ≤ j)
    (sx : 4+I.sum = 2*(I.card + J.card + 2)) (sy : y+J.sum = 4+I.sum)
    (hx : (3 ≤ (4 ::ₘ I).count 3 ∧ ((4 ::ₘ I).count 3 = 3 → 3 ≤ (4 ::ₘ I).count 4 + (4 ::ₘ I).count 5) ∧
      ((4 ::ₘ I).count 5 = 0 → 3 ≤ (4 ::ₘ I).count 4 ∧ 4 ≤ (4 ::ₘ I).count 3))) (ty : 4 ≤ (y ::ₘ J).count 3)
    (g : ∃ i ∈ y ::ₘ J, 6 ≤ i) : P 4 y I J := by
  have tj : 4 ≤ J.count 3 := by rw [Multiset.count_cons,if_neg (show 3 ≠ y by omega)] at ty; omega
  have choices : (3 ≤ I.count 3 ∧ 1 ≤ I.count 5) ∨ (2 ≤ I.count 3 ∧ 2 ≤ I.count 4) := by
    simp only [Multiset.count_cons,if_neg (show 3 ≠ 4 by decide), if_neg (show 5 ≠ 4 by decide),if_true] at hx
    omega
  rcases choices with u|u
  · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (patch14 @wt @hw @W @hW T hT)) (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=5) (Multiset.zero_le _) u.2 (by decide)) u.1 (by decide)) u.1 (by decide)) u.1 (by decide)) (by decide) (by decide))
      ⟨(stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) tj (by decide)) tj (by decide)) tj (by decide)) tj (by decide)),by rw [if_pos rfl]; omega⟩ (by decide)
  · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (patch15 @wt @hw @W @hW T hT)) ⟨(stock (a:=3) (stock (a:=3) (stock (a:=4) (stock (a:=4) (Multiset.zero_le _) u.2 (by decide)) u.2 (by decide)) u.1 (by decide)) u.1 (by decide)),by simp⟩
      ⟨(stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) tj (by decide)) tj (by decide)) tj (by decide)) tj (by decide)),by rw [if_pos rfl]; omega⟩ (by decide)
include hw hW hO hP hT in
set_option maxHeartbeats 900000 in
theorem build53 {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ i ∈ I, 1 ≤ i) (hj : ∀ j ∈ J, 1 ≤ j)
    (sx : 5+I.sum = 2*(I.card + J.card + 2)) (sy : 3+J.sum = 5+I.sum)
    (hx : (3 ≤ (5 ::ₘ I).count 3 ∧ ((5 ::ₘ I).count 3 = 3 → 3 ≤ (5 ::ₘ I).count 4 + (5 ::ₘ I).count 5) ∧
      ((5 ::ₘ I).count 5 = 0 → 3 ≤ (5 ::ₘ I).count 4 ∧ 4 ≤ (5 ::ₘ I).count 3))) (ty : 4 ≤ (3 ::ₘ J).count 3)
    (g : ∃ i ∈ 3 ::ₘ J, 6 ≤ i) : P 5 3 I J := by
  have tj : 3 ≤ J.count 3 := by rw [Multiset.count_cons,if_pos rfl] at ty; omega
  have high : ∃ z ∈ J, 6 ≤ z := by
    obtain ⟨z,h,k⟩ := g
    exact ⟨z,(Multiset.mem_cons.mp h).resolve_left (by omega),k⟩
  have choices : (3 ≤ I.count 3) := by
    simp only [Multiset.count_cons,if_neg (show 3 ≠ 5 by decide), if_neg (show 4 ≠ 5 by decide),if_true] at hx
    omega
  · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (patch16 @wt @hw @W @hW T hT)) ⟨(stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) choices (by decide)) choices (by decide)) choices (by decide)),by simp⟩
      (fit high (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) tj (by decide)) tj (by decide)) (by simp) (by decide) (by decide)) (by decide)
include hw hW hO hP hT in
set_option maxHeartbeats 900000 in
theorem build54 {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ i ∈ I, 1 ≤ i) (hj : ∀ j ∈ J, 1 ≤ j)
    (sx : 5+I.sum = 2*(I.card + J.card + 2)) (sy : 4+J.sum = 5+I.sum)
    (hx : (3 ≤ (5 ::ₘ I).count 3 ∧ ((5 ::ₘ I).count 3 = 3 → 3 ≤ (5 ::ₘ I).count 4 + (5 ::ₘ I).count 5) ∧
      ((5 ::ₘ I).count 5 = 0 → 3 ≤ (5 ::ₘ I).count 4 ∧ 4 ≤ (5 ::ₘ I).count 3))) (ty : 4 ≤ (4 ::ₘ J).count 3)
    (g : ∃ i ∈ 4 ::ₘ J, 6 ≤ i) : P 5 4 I J := by
  have tj : 4 ≤ J.count 3 := by rw [Multiset.count_cons,if_neg (show 3 ≠ 4 by decide)] at ty; omega
  have high : ∃ z ∈ J, 6 ≤ z := by
    obtain ⟨z,h,k⟩ := g
    exact ⟨z,(Multiset.mem_cons.mp h).resolve_left (by omega),k⟩
  have choices : (3 ≤ I.count 3 ∧ 1 ≤ I.count 4) ∨ (4 ≤ I.count 3) ∨ (3 ≤ I.count 3 ∧ 2 ≤ I.count 5) := by
    simp only [Multiset.count_cons,if_neg (show 3 ≠ 5 by decide), if_neg (show 4 ≠ 5 by decide),if_true] at hx
    omega
  rcases choices with u|u|u
  · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (patch17 @wt @hw @W @hW T hT)) ⟨(stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=4) (Multiset.zero_le _) u.2 (by decide)) u.1 (by decide)) u.1 (by decide)) u.1 (by decide)),by simp⟩
      (fit high (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) tj (by decide)) tj (by decide)) tj (by decide)) (by simp) (by decide) (by decide)) (by decide)
  · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (patch11 @wt @hw @W @hW T hT)) ⟨(stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) u (by decide)) u (by decide)) u (by decide)) u (by decide)),by simp⟩
      (fit high (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) tj (by decide)) tj (by decide)) (by simp) (by decide) (by decide)) (by decide)
  · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (patch18 @wt @hw @W @hW T hT)) (pay (stock (a:=5) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=5) (Multiset.zero_le _) u.2 (by decide)) u.1 (by decide)) u.1 (by decide)) u.1 (by decide)) u.2 (by decide)) (by decide) (by decide))
      (fit high (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) tj (by decide)) tj (by decide)) tj (by decide)) tj (by decide)) (by simp) (by decide) (by decide)) (by decide)
include hw hW hO hP hT in
set_option maxHeartbeats 900000 in
theorem build55 {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ i ∈ I, 1 ≤ i) (hj : ∀ j ∈ J, 1 ≤ j)
    (sx : 5+I.sum = 2*(I.card + J.card + 2)) (sy : 5+J.sum = 5+I.sum)
    (hx : (3 ≤ (5 ::ₘ I).count 3 ∧ ((5 ::ₘ I).count 3 = 3 → 3 ≤ (5 ::ₘ I).count 4 + (5 ::ₘ I).count 5) ∧
      ((5 ::ₘ I).count 5 = 0 → 3 ≤ (5 ::ₘ I).count 4 ∧ 4 ≤ (5 ::ₘ I).count 3))) (ty : 4 ≤ (5 ::ₘ J).count 3)
    (g : ∃ i ∈ 5 ::ₘ J, 6 ≤ i) : P 5 5 I J := by
  have tj : 4 ≤ J.count 3 := by rw [Multiset.count_cons,if_neg (show 3 ≠ 5 by decide)] at ty; omega
  have choices : (3 ≤ I.count 3) := by
    simp only [Multiset.count_cons,if_neg (show 3 ≠ 5 by decide), if_neg (show 4 ≠ 5 by decide),if_true] at hx
    omega
  · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (patch19 @wt @hw @W @hW T hT)) ⟨(stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) choices (by decide)) choices (by decide)) choices (by decide)),by simp⟩
      ⟨(stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) tj (by decide)) tj (by decide)) tj (by decide)),by simp⟩ (by decide)
include hw hW hO hP hT in
set_option maxHeartbeats 900000 in
theorem build56 {I J : Multiset ℕ} {y : ℕ} (hy : 6 ≤ y)
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ i ∈ I, 1 ≤ i) (hj : ∀ j ∈ J, 1 ≤ j)
    (sx : 5+I.sum = 2*(I.card + J.card + 2)) (sy : y+J.sum = 5+I.sum)
    (hx : (3 ≤ (5 ::ₘ I).count 3 ∧ ((5 ::ₘ I).count 3 = 3 → 3 ≤ (5 ::ₘ I).count 4 + (5 ::ₘ I).count 5) ∧
      ((5 ::ₘ I).count 5 = 0 → 3 ≤ (5 ::ₘ I).count 4 ∧ 4 ≤ (5 ::ₘ I).count 3))) (ty : 4 ≤ (y ::ₘ J).count 3)
    (g : ∃ i ∈ y ::ₘ J, 6 ≤ i) : P 5 y I J := by
  have tj : 4 ≤ J.count 3 := by rw [Multiset.count_cons,if_neg (show 3 ≠ y by omega)] at ty; omega
  have choices : (3 ≤ I.count 3) := by
    simp only [Multiset.count_cons,if_neg (show 3 ≠ 5 by decide), if_neg (show 4 ≠ 5 by decide),if_true] at hx
    omega
  · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (patch19 @wt @hw @W @hW T hT)) ⟨(stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) choices (by decide)) choices (by decide)) choices (by decide)),by simp⟩
      ⟨(stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) tj (by decide)) tj (by decide)) tj (by decide)),by rw [if_pos rfl]; omega⟩ (by decide)
include hw hW hO hP hT in
theorem assemble {x y : ℕ} {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ i ∈ I, 1 ≤ i) (hj : ∀ j ∈ J, 1 ≤ j)
    (sx : x+I.sum = 2*(I.card + J.card + 2)) (sy : y+J.sum = x+I.sum)
    (hx : (3 ≤ (x ::ₘ I).count 3 ∧ ((x ::ₘ I).count 3 = 3 → 3 ≤ (x ::ₘ I).count 4 + (x ::ₘ I).count 5) ∧
      ((x ::ₘ I).count 5 = 0 → 3 ≤ (x ::ₘ I).count 4 ∧ 4 ≤ (x ::ₘ I).count 3))) (ty : 4 ≤ (y ::ₘ J).count 3)
    (g : ∃ i ∈ y ::ₘ J, 6 ≤ i)
    (q : 3≤x ∧ x≤5) (r : 3≤y) : P x y I J := by
  rcases show x=3 ∨ x=4 ∨ x=5 by omega with rfl|rfl|rfl <;>
    rcases show y=3 ∨ y=4 ∨ y=5 ∨ 6≤y by omega with rfl|rfl|rfl|u
  · exact build33 @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy hx ty g
  · exact build34 @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy hx ty g
  · exact build35 @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy hx ty g
  · exact build36 @wt @hw @W @hW @O @hO P hP T hT u ih hi hj sx sy hx ty g
  · exact build43 @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy hx ty g
  · exact build44 @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy hx ty g
  · exact build45 @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy hx ty g
  · exact build46 @wt @hw @W @hW @O @hO P hP T hT u ih hi hj sx sy hx ty g
  · exact build53 @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy hx ty g
  · exact build54 @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy hx ty g
  · exact build55 @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy hx ty g
  · exact build56 @wt @hw @W @hW @O @hO P hP T hT u ih hi hj sx sy hx ty g
end

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1.H3 := by
  intro zero light small rare x y I J ih hx hy hi hj sx sy bx nx mx g
  by_cases a : (x ::ₘ I).count 3 = 0
  · exact zero x y I J ih hx hy hi hj sx sy bx nx mx g a
  by_cases d : 3 ≤ (x ::ₘ I).count 3
  · by_cases t : 4 ≤ (y ::ₘ J).count 3
    · by_cases b : (x ::ₘ I).count 5 = 0 ∧ (x ::ₘ I).count 4 ≤ 2
      · exact rare x y I J ih hx hy hi hj sx sy bx nx mx g d t b.1 b.2
      have h : ∀ i ∈ x ::ₘ I, 3 ≤ i ∧ i ≤ 5 := by
        intro i l
        exact ⟨(Multiset.mem_cons.mp l).elim (fun e => e.symm ▸ hx) (hi i),bx i l⟩
      have s : (x ::ₘ I).sum = 2*((x ::ₘ I).card + (y ::ₘ J).card) := by
        simp only [Multiset.card_cons,Multiset.sum_cons]
        omega
      have z := plenty h s d t g (by omega)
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
        P (by intros; rfl) T (by intros; rfl) ih
        (fun i l => Nat.le_trans (by decide) (hi i l)) (fun j l => Nat.le_trans (by decide) (hj j l))
        sx sy z t g (h x (Multiset.mem_cons_self _ _)) hy
    exact small x y I J ih hx hy hi hj sx sy bx nx mx g d (by omega)
  exact light x y I J ih hx hy hi hj sx sy bx nx mx g (by omega) (by omega)

end OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1
