import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H3_R1

/-!
# Simultaneous leaves with a degree at least eight
When a small joining label is needed on the other side,
the two sums leave at least one spare label above two,
even after choosing a specified label of degree at most five.
-/
namespace SignedLeaves
open Finset OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1.ExtendedGlue OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H3_R1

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
theorem d24b : T 5 1 2 4 (1 ::ₘ 0) (3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 2
    [1200, 210, 201, 2212] [22, 21, 10, 20, 1, 0]
    [22, 21, 20, 10, 1, 0] [22, 21, 1, 10, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem d32 : T 2 4 3 2 (1 ::ₘ 0) (0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 1
    [1011, 2001, 2010] [21, 20, 11, 1, 0]
    [21, 20, 11, 1, 0] [21, 11, 1, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem d325 : T 4 1 3 2 (1 ::ₘ 0) (5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 2
    [1011, 210, 201, 2212] [22, 21, 20, 11, 1, 0]
    [22, 21, 20, 11, 1, 0] [22, 21, 11, 1, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem d324a : T 5 2 3 2 (0) (1 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 1 3
    [102, 123, 130, 1121] [13, 11, 12, 10, 3, 2, 0]
    [13, 11, 12, 10, 3, 2, 0] [13, 3, 12, 2, 11, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem d324b : T 4 2 3 2 (1 ::ₘ 0) (4 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 2
    [2002, 201, 2021, 2111] [22, 11, 21, 20, 2, 1, 0]
    [22, 21, 20, 11, 2, 1, 0] [22, 2, 11, 21, 1, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem d42 : T 2 3 4 2 (0) (1 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 1 2
    [1002, 1020, 21] [12, 10, 1, 2, 0]
    [12, 10, 1, 2, 0] [12, 2, 1, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem d52 : T 1 3 5 2 (0) (1 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 1 2
    [1022, 20, 1] [12, 2, 1, 0]
    [12, 2, 1, 0] [12, 2, 1, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem d424 : T 4 1 4 2 (0) (1 ::ₘ 4 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 1 3
    [1123, 1020, 1002, 21] [13, 12, 10, 1, 2, 0]
    [13, 12, 10, 1, 2, 0] [13, 12, 2, 1, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem d524 : T 3 1 5 2 (0) (1 ::ₘ 4 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 1 3
    [1123, 1022, 20, 1] [13, 12, 2, 1, 0]
    [13, 12, 2, 1, 0] [13, 12, 2, 1, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem d335 : T 6 1 3 3 (1 ::ₘ 0) (1 ::ₘ 5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 3
    [1022, 220, 202, 2221, 2203] [23, 21, 22, 20, 12, 2, 0]
    [23, 21, 22, 20, 12, 2, 0] [23, 22, 12, 2, 21, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem d334 : T 4 1 3 3 (1 ::ₘ 0) (4 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 2
    [1011, 210, 201, 2202] [22, 21, 20, 11, 1, 0]
    [22, 21, 20, 11, 1, 0] [22, 21, 11, 1, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
theorem reserve {J : Multiset ℕ} {z y : ℕ} (t : 1 ∈ J) (yz : y ≤ 5)
    (need : 2*J.card + 8 ≤ y + J.sum)
    (hz : z ∈ J) (lo : 3 ≤ z) (hi : z ≤ 5) :
    ∃ b ∈ J.erase z, 3 ≤ b := by
  obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem hz
  rw [Multiset.erase_cons_head]
  obtain ⟨L,e⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.mp t).resolve_left (by omega))
  subst K
  by_contra h
  have f : ∀ i ∈ L, i ≤ 2 := by
    intro i he
    by_contra hn
    exact h ⟨i,Multiset.mem_cons_of_mem he,by omega⟩
  have := OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1.upperSum f
  simp only [Multiset.sum_cons,Multiset.card_cons] at need
  omega

theorem leftFit {x a : ℕ} {I A : Multiset ℕ}
    (m : ∃ i ∈ I, 8 ≤ i) (h : A ≤ I) (l : ∀ i ∈ A, i ≤ 1)
    (u : a ≤ 6) (b : x ≠ 0) :
    A ≤ I ∧ (if x = 0 then a+2 ≤ x else x=x ∧ ∃ i ∈ I-A, a+2 ≤ i) := by
  obtain ⟨i,hi,p⟩ := m
  exact costs ⟨i,hi,by omega⟩ h l b

theorem otherFit {y a z : ℕ} {J : Multiset ℕ}
    (b : z ∈ J) (m : ∃ i ∈ J.erase z, a+2 ≤ i) (u : y ≠ 0) :
    (z ::ₘ 0 : Multiset ℕ) ≤ J ∧
      (if y = 0 then a+2 ≤ y else y=y ∧ ∃ i ∈ J-(z ::ₘ 0), a+2 ≤ i) := by
  obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem b
  rw [Multiset.erase_cons_head] at m
  rw [if_neg u]
  simpa using m

theorem leafFit {y a z : ℕ} {J : Multiset ℕ}
    (t : 1 ∈ J) (b : z ∈ J) (m : ∃ i ∈ J.erase z, a+2 ≤ i) (l : 3 ≤ z) (u : y ≠ 0) :
    (1 ::ₘ z ::ₘ 0 : Multiset ℕ) ≤ J ∧
      (if y = 0 then a+2 ≤ y else y=y ∧ ∃ i ∈ J-(1 ::ₘ z ::ₘ 0), a+2 ≤ i) := by
  obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem b
  rw [Multiset.erase_cons_head] at m
  have c := (Multiset.mem_cons.mp t).resolve_left (by omega)
  have f := costs (x:=y) (A:=1 ::ₘ 0) m (by simpa using c) (by simp) u
  rw [Multiset.cons_swap 1 z]
  simpa using f

include hw hW hO hP hT in
set_option maxHeartbeats 2300000 in
theorem large {x y : ℕ} {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hx : 2 ≤ x) (hy : 2 ≤ y) (hi : ∀ a ∈ I, 1 ≤ a) (hj : ∀ b ∈ J, 1 ≤ b)
    (sx : x + I.sum = 2*(I.card + J.card + 2)) (sy : y + J.sum = x + I.sum)
    (one : 1 ∈ I) (two : 1 ∈ J) (mx : ∃ i ∈ I, 8 ≤ i) (my : ∃ j ∈ y ::ₘ J, 4 ≤ j)
    (h : (x=2 ∧ 3≤y ∧ y≤5) ∨ (y=2 ∧ 3≤x ∧ x≤5) ∨ (x=3 ∧ y=3)) : P x y I J := by
  have c : 2 ≤ I.card := by
    obtain ⟨i,e,d⟩ := mx
    obtain ⟨K,hh⟩ := Multiset.exists_cons_of_mem one
    rw [hh] at e ⊢
    have g := Multiset.card_pos_iff_exists_mem.mpr ⟨i,(Multiset.mem_cons.mp e).resolve_left (by omega)⟩
    rw [Multiset.card_cons]
    omega
  have e {z : ℕ} := reserve (z:=z) (y:=y) two (by omega) (by omega)
  have avail : ∃ j ∈ J, 3 ≤ j := by
    by_contra hn
    have f := OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1.upperSum (I:=J)
      (fun j hj' => by
        by_contra hn'
        exact hn ⟨j,hj',by omega⟩)
    omega
  have major (l : y ≤ 3) : ∃ j ∈ J, 4 ≤ j := by
    obtain ⟨j,hj',p⟩ := my
    exact ⟨j,(Multiset.mem_cons.mp hj').resolve_left (by omega),p⟩
  rcases h with ⟨rfl,l,r⟩|⟨rfl,l,r⟩|⟨rfl,rfl⟩
  · rcases show y=3 ∨ y=4 ∨ y=5 by omega with rfl|rfl|rfl
    · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (d23 @wt @hw @W @hW T hT)) (leftFit mx (by simp) (by simp) (by decide) (by decide))
        (costs (major (by decide)) (by simpa using two) (by simp) (by decide)) (by decide)
    · by_cases u : ∃ j ∈ J, 4 ≤ j
      · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (d24 @wt @hw @W @hW T hT)) (leftFit mx (by simpa using one) (by simp) (by decide) (by decide))
          (costs u (by simp) (by simp) (by decide)) (by decide)
      obtain ⟨j,v,w⟩ := avail
      have j3 : j=3 := by by_contra hn; exact u ⟨j,v,by omega⟩
      subst j
      exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (d24b @wt @hw @W @hW T hT)) (leftFit mx (by simpa using one) (by simp) (by decide) (by decide))
        (otherFit v (e v (by decide) (by decide)) (by decide)) (by decide)
    · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (d25 @wt @hw @W @hW T hT)) (leftFit mx (by simpa using one) (by simp) (by decide) (by decide))
        (costs avail (by simp) (by simp) (by decide)) (by decide)
  · obtain ⟨j,v,w⟩ := major (by decide)
    rcases show x=3 ∨ x=4 ∨ x=5 by omega with rfl|rfl|rfl
    · rcases show j=4 ∨ j=5 ∨ 6≤j by omega with rfl|rfl|p
      · obtain ⟨q,hq,d⟩ := e v (by decide) (by decide)
        by_cases g : 4 ≤ q
        · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (d324b @wt @hw @W @hW T hT)) (leftFit mx (by simpa using one) (by simp) (by decide) (by decide))
            (otherFit v ⟨q,hq,g⟩ (by decide)) (by decide)
        obtain rfl : q=3 := by omega
        obtain ⟨K,he⟩ := Multiset.exists_cons_of_mem v
        rw [he,Multiset.erase_cons_head] at hq
        have d' : 3 ∈ J := by rw [he]; exact Multiset.mem_cons_of_mem hq
        have f : 4 ∈ J.erase 3 := by
          rw [he]
          exact (Multiset.mem_erase_of_ne (by decide : (4:ℕ) ≠ 3)).mpr (Multiset.mem_cons_self _ _)
        exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (d324a @wt @hw @W @hW T hT)) (leftFit mx (by simp) (by simp) (by decide) (by decide))
          (leafFit two d' ⟨4,f,by decide⟩ (by decide) (by decide)) (by decide)
      · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (d325 @wt @hw @W @hW T hT)) (leftFit mx (by simpa using one) (by simp) (by decide) (by decide))
          (otherFit v (e v (by decide) (by decide)) (by decide)) (by decide)
      · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (d32 @wt @hw @W @hW T hT)) (leftFit mx (by simpa using one) (by simp) (by decide) (by decide))
          (costs ⟨j,v,p⟩ (by simp) (by simp) (by decide)) (by decide)
    · rcases show j=4 ∨ 5≤j by omega with rfl|p
      · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (d424 @wt @hw @W @hW T hT)) (leftFit mx (by simp) (by simp) (by decide) (by decide))
          (leafFit two v (e v (by decide) (by decide)) (by decide) (by decide)) (by decide)
      · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (d42 @wt @hw @W @hW T hT)) (leftFit mx (by simp) (by simp) (by decide) (by decide))
          (costs ⟨j,v,p⟩ (by simpa using two) (by simp) (by decide)) (by decide)
    · rcases show j=4 ∨ 5≤j by omega with rfl|p
      · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (d524 @wt @hw @W @hW T hT)) (leftFit mx (by simp) (by simp) (by decide) (by decide))
          (leafFit two v (e v (by decide) (by decide)) (by decide) (by decide)) (by decide)
      · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (d52 @wt @hw @W @hW T hT)) (leftFit mx (by simp) (by simp) (by decide) (by decide))
          (costs ⟨j,v,p⟩ (by simpa using two) (by simp) (by decide)) (by decide)
  · obtain ⟨j,v,w⟩ := major (by decide)
    rcases show j=4 ∨ j=5 ∨ 6≤j by omega with rfl|rfl|p
    · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (d334 @wt @hw @W @hW T hT)) (leftFit mx (by simpa using one) (by simp) (by decide) (by decide))
        (otherFit v (e v (by decide) (by decide)) (by decide)) (by decide)
    · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (d335 @wt @hw @W @hW T hT)) (leftFit mx (by simpa using one) (by simp) (by decide) (by decide))
        (leafFit two v (e v (by decide) (by decide)) (by decide) (by decide)) (by decide)
    · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (d33 @wt @hw @W @hW T hT)) (leftFit mx (by simpa using one) (by simp) (by decide) (by decide))
        (rich ⟨j,v,p⟩ two (by decide) (by decide)) (by decide)

end
end SignedLeaves

open Finset
theorem OMA.solution : OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H3_R1.H3 := by
  intro x y I J ih hx hy hi hj sx sy one two mx my h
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
  exact SignedLeaves.large @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
    P (by intros; rfl) T (by intros; rfl) ih hx hy hi hj sx sy one two mx my h
