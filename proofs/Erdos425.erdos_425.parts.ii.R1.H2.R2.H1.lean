import OMAReductions.R_Erdos425_erdos_425_parts_ii_R1_H2_R2
import Mathlib

-- Step Erdos425.erdos_425.parts.ii.R1.H2.R2.H1: hypothesis H1 of reduction Erdos425.erdos_425.parts.ii.R1.H2.R2
-- Credit: @Qwert-ly
-- Credit: @Oceanswave
-- Credit: @ZedingZhang. Write T=n^((r+1)/(2r)).

/-!
# Counting covered labels

Use the integers themselves as the edges of a bipartite graph, with the two
chosen factors as endpoints. A shortest closed non-backtracking walk gives
two equal products, which can be padded to the required size. Consequently
short walks from a fixed vertex have distinct endpoints. Pruning with two
different degree cutoffs gives both the rectangle estimate and a bound
charging just one edge per large divisor.

All estimates use natural numbers. For powerful numbers group the cubic
factors in intervals increasing by a factor of four. For the even case
decrease the smaller factor bound by a factor of two to the power r at
each step, so the bound for the nonlinear term halves at each step.
-/

namespace Covered425

open Finset

private def Sparse (A : Finset ℕ) (r : ℕ) : Prop :=
  ∀ S T : Finset ℕ, S ⊆ A → T ⊆ A → S.card = T.card → S.card ≤ r →
    S.prod id = T.prod id → S = T

private lemma sparse_of {A : Finset ℕ} {r : ℕ}
    (h : Erdos425.RProductsDistinct r A) (ha : 2*r ≤ A.card) : Sparse A r := by
  intro S T hs ht he hr hp
  have hc : r - S.card ≤ (A \ (S ∪ T)).card := by
    rw [card_sdiff_of_subset (union_subset hs ht)]
    have hu := card_union_le S T
    omega
  obtain ⟨P, hP, hpc⟩ := exists_subset_card_eq hc
  have d : Disjoint (S ∪ T) P := disjoint_left.mpr fun _ hx hy =>
    (mem_sdiff.mp (hP hy)).2 hx
  have ds := d.mono_left (subset_union_left (s₁ := S) (s₂ := T))
  have dt := d.mono_left (subset_union_right (s₁ := S) (s₂ := T))
  have pa : P ⊆ A := hP.trans sdiff_subset
  have eq : S ∪ P = T ∪ P := h (union_subset hs pa) (union_subset ht pa)
    (by rw [card_union_of_disjoint ds, hpc]; omega)
    (by rw [card_union_of_disjoint dt, hpc]; omega)
    (by rw [prod_union ds, prod_union dt, hp])
  ext x
  by_cases hx : x ∈ P
  · exact iff_of_false (fun h' => disjoint_left.mp ds h' hx)
      (fun h' => disjoint_left.mp dt h' hx)
  · simpa only [mem_union, hx, or_false] using
      (show x ∈ S ∪ P ↔ x ∈ T ∪ P by rw [eq])

private def side (f g : ℕ → ℕ) (i : ℕ) := if i % 2 = 0 then f else g

private lemma side_eq (f g : ℕ → ℕ) {i j : ℕ} (h : i % 2 = j % 2) :
    side f g i = side f g j := by simp only [side, h]

private lemma side_shift (f g : ℕ → ℕ) (i j : ℕ) :
    side (side f g i) (side f g (i+1)) j = side f g (i+j) := by
  by_cases h : j%2 = 0
  · rw [side, if_pos h]
    exact side_eq f g (by omega)
  rw [side, if_neg h]
  exact side_eq f g (by omega)

private structure Walk (E : Finset ℕ) (f g : ℕ → ℕ) (l : ℕ) (v e : ℕ → ℕ) : Prop where
  mem : ∀ i, i < l → e i ∈ E
  src : ∀ i, i < l → side f g i (e i) = v i
  dst : ∀ i, i < l → side f g (i+1) (e i) = v (i+1)
  diff : ∀ i, i+1 < l → e i ≠ e (i+1)

variable {A E : Finset ℕ} {r l : ℕ} {f g v e : ℕ → ℕ}

private lemma Walk.slice (w : Walk E f g l v e) (i t : ℕ) (h : i+t ≤ l) :
    Walk E (side f g i) (side f g (i+1)) t (fun j => v (i+j)) (fun j => e (i+j)) where
  mem j hj := w.mem _ (by omega)
  src j hj := by rw [side_shift]; exact w.src _ (by omega)
  dst j hj := by rw [side_shift, ← Nat.add_assoc]; exact w.dst _ (by omega)
  diff j hj := w.diff (i+j) (by omega)

private lemma Walk.label (w : Walk E f g l v e)
    (fac : ∀ a ∈ E, f a * g a = a) (i : ℕ) (hi : i < l) :
    e i = v i * v (i+1) := by
  rw [← w.src i hi, ← w.dst i hi]
  have h := fac _ (w.mem i hi)
  unfold side
  split_ifs <;> first | exact h.symm | exact (mul_comm _ _ |>.trans h).symm | omega

private lemma cyclic_prod (u : ℕ → ℕ) (t : ℕ) (h : u t = u 0) :
    (∏ i ∈ range t, u (i+1)) = ∏ i ∈ range t, u i := by
  cases t with
  | zero => simp
  | succ t =>
    rw [prod_range_succ (fun i => u (i+1)), prod_range_succ' u, h]

private lemma Walk.contradiction {t : ℕ} (w : Walk E f g (2*t) v e)
    (sub : E ⊆ A) (sp : Sparse A r) (fac : ∀ a ∈ E, f a * g a = a)
    (ht : 0 < t) (hr : t ≤ r) (cl : v (2*t) = v 0)
    (inj : ∀ i j, i < 2*t → j < 2*t → e i = e j → i = j) : False := by
  let a := fun i => e (2*i)
  let b := fun i => e (2*i+1)
  have sa : (range t).image a ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact sub (w.mem (2*i) (by have := mem_range.mp hi; omega))
  have sb : (range t).image b ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact sub (w.mem (2*i+1) (by have := mem_range.mp hi; omega))
  have ia : Set.InjOn a ↑(range t) := by
    intro i hi j hj h
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have := inj (2*i) (2*j) (by omega) (by omega) h
    omega
  have ib : Set.InjOn b ↑(range t) := by
    intro i hi j hj h
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have := inj (2*i+1) (2*j+1) (by omega) (by omega) h
    omega
  have eq : ((range t).image a).prod id = ((range t).image b).prod id := by
    rw [prod_image ia, prod_image ib]
    calc
      _ = ∏ i ∈ range t, v (2*i) * v (2*i+1) := by
        exact prod_congr rfl fun i hi => w.label fac _ (by have := mem_range.mp hi; omega)
      _ = ∏ i ∈ range t, v (2*(i+1)) * v (2*i+1) := by
        rw [prod_mul_distrib, prod_mul_distrib,
          cyclic_prod (fun i => v (2*i)) t cl]
      _ = _ := by
        refine prod_congr rfl fun i hi => ?_
        have := mem_range.mp hi
        rw [mul_comm, show 2*(i+1) = 2*i+1+1 by omega]
        exact (w.label fac (2*i+1) (by omega)).symm
  have same := sp _ _ sa sb (by rw [card_image_of_injOn ia, card_image_of_injOn ib])
    (by rw [card_image_of_injOn ia, card_range]; exact hr) eq
  have hx : a 0 ∈ (range t).image b := by
    rw [← same]
    exact mem_image_of_mem a (mem_range.mpr ht)
  obtain ⟨j, hj, hj'⟩ := mem_image.mp hx
  have := mem_range.mp hj
  have bad := inj (2*j+1) 0 (by omega) (by omega) hj'
  omega

private lemma no_closed (sub : E ⊆ A) (sp : Sparse A r) (fac : ∀ a ∈ E, f a * g a = a)
    (w : Walk E f g l v e) (pos : 0 < l) (ev : l % 2 = 0) (hr : l ≤ 2*r)
    (cl : v l = v 0) : False := by
  induction l using Nat.strong_induction_on generalizing f g v e with
  | h l ih =>
    have unique : ∀ i j, i < j → j ≤ l → j-i < l → i%2 = j%2 → v i ≠ v j := by
      intro i j hij hj hd he eq
      have fac' : ∀ a ∈ E, side f g i a * side f g (i+1) a = a := by
        intro a ha
        unfold side
        split_ifs <;> first | exact fac a ha | exact (mul_comm _ _).trans (fac a ha) | omega
      apply ih (j-i) hd fac' (w.slice i (j-i) (by omega)) (by omega) (by omega) (by omega)
      rw [Nat.add_sub_of_le hij.le, Nat.add_zero, eq]
    have ne : ∀ i j, i < j → j < l → e i ≠ e j := by
      intro i j hij hj eq
      by_cases he : i%2 = j%2
      · apply unique i j hij hj.le (by omega) he
        rw [← w.src i (by omega), ← w.src j hj, eq, side_eq f g he]
      by_cases hc : j = i+1
      · subst j
        exact w.diff i hj eq
      apply unique (i+1) j (by omega) hj.le (by omega) (by omega)
      rw [← w.dst i (by omega), ← w.src j hj, eq,
        side_eq f g (show (i+1)%2 = j%2 by omega)]
    obtain ⟨t, rfl⟩ : ∃ t, l = 2*t := ⟨l/2, by omega⟩
    apply w.contradiction sub sp fac (by omega) (by omega) cl
    intro i j hi hj eq
    exact le_antisymm (le_of_not_gt fun h => ne j i h hi eq.symm)
      (le_of_not_gt fun h => ne i j h hj eq)

private lemma first_eq (sub : E ⊆ A) (sp : Sparse A r) (fac : ∀ a ∈ E, f a * g a = a)
    {v' e' : ℕ → ℕ} (w : Walk E f g l v e) (w' : Walk E f g l v' e')
    (hl : l ≤ r) (pos : 0 < l) (start : v 0 = v' 0) (finish : v l = v' l) :
    e 0 = e' 0 := by
  induction l with
  | zero => exact False.elim (lt_irrefl _ pos)
  | succ m ih =>
    let l := m+1
    by_cases last : e m = e' m
    · by_cases hm : m = 0
      · subst m
        exact last
      have p : Walk E f g m v e :=
        ⟨fun i h => w.mem i (Nat.lt_succ_of_lt h), fun i h => w.src i (Nat.lt_succ_of_lt h),
          fun i h => w.dst i (Nat.lt_succ_of_lt h), fun i h => w.diff i (Nat.lt_succ_of_lt h)⟩
      have q : Walk E f g m v' e' :=
        ⟨fun i h => w'.mem i (Nat.lt_succ_of_lt h), fun i h => w'.src i (Nat.lt_succ_of_lt h),
          fun i h => w'.dst i (Nat.lt_succ_of_lt h), fun i h => w'.diff i (Nat.lt_succ_of_lt h)⟩
      have meet : v m = v' m := by rw [← w.src m (by omega), ← w'.src m (by omega), last]
      exact ih p q (by omega) (by omega) meet
    let V := fun i => if i < l then v i else v' (2*l-i)
    let F := fun i => if i < l then e i else e' (2*l-i-1)
    have left : ∀ i ≤ l, V i = v i := by
      intro i hi
      rcases hi.eq_or_lt with h|h
      · subst i
        simp only [V, lt_self_iff_false, if_false, show 2*l-l = l by omega]
        exact finish.symm
      · exact if_pos h
    have joined : Walk E f g (2*l) V F := by
      constructor
      · intro i hi
        dsimp only [F]
        split
        · exact w.mem i (by omega)
        · exact w'.mem _ (by omega)
      · intro i hi
        by_cases h : i < l
        · rw [left i h.le, show F i = e i from if_pos h]
          exact w.src i h
        dsimp only [V,F]
        rw [if_neg h, if_neg h, side_eq f g (show i%2 = (2*l-i-1+1)%2 by omega),
          w'.dst (2*l-i-1) (by omega), show 2*l-i-1+1 = 2*l-i by omega]
      · intro i hi
        by_cases h : i < l
        · rw [left (i+1) h, show F i = e i from if_pos h]
          exact w.dst i h
        dsimp only [V,F]
        rw [if_neg h, if_neg (show ¬i+1 < l by omega),
          side_eq f g (show (i+1)%2 = (2*l-i-1)%2 by omega),
          w'.src (2*l-i-1) (by omega), show 2*l-i-1 = 2*l-(i+1) by omega]
      · intro i hi
        dsimp only [F]
        by_cases h : i+1 < l
        · rw [if_pos h, if_pos (show i < l by omega)]
          exact w.diff _ h
        rw [if_neg h]
        by_cases h' : i < l
        · rw [if_pos h', show 2*l-(i+1)-1 = m by omega, show i = m by omega]
          exact last
        rw [if_neg h']
        have hh := w'.diff (2*l-(i+1)-1) (by omega)
        rw [show 2*l-(i+1)-1+1 = 2*l-i-1 by omega] at hh
        exact Ne.symm hh
    exfalso
    apply no_closed sub sp fac joined (by omega) (by omega) (by omega)
    rw [left 0 (Nat.zero_le _)]
    dsimp only [V]
    rw [if_neg (show ¬2*l < l by omega), Nat.sub_self, start]

private noncomputable def reach (E U : Finset ℕ) (f g : ℕ → ℕ) (l x z : ℕ) : Finset ℕ := by
  classical
  exact U.filter fun y => ∃ v e : ℕ → ℕ, Walk E f g l v e ∧ v 0 = x ∧ v l = y ∧
    (0 < l → e 0 ≠ z)

private lemma mem_reach {U : Finset ℕ} {x y z : ℕ} :
    y ∈ reach E U f g l x z ↔ y ∈ U ∧
      ∃ v e : ℕ → ℕ, Walk E f g l v e ∧ v 0 = x ∧ v l = y ∧ (0 < l → e 0 ≠ z) := by
  classical
  unfold reach
  exact mem_filter

private lemma prepend_edge {a : ℕ} (ha : a ∈ E)
    (w : Walk E g f l v e) (hx : v 0 = g a) (hz : 0 < l → e 0 ≠ a) :
    Walk E f g (l+1) (fun i => Nat.casesOn (motive := fun _ => ℕ) i (f a) v)
      (fun i => Nat.casesOn (motive := fun _ => ℕ) i a e) := by
  have sh (i : ℕ) : side f g (i+1) = side g f i := by
    unfold side
    split_ifs <;> first | rfl | omega
  constructor
  · rintro (_|i) hi
    · exact ha
    · exact w.mem i (by omega)
  · rintro (_|i) hi
    · rfl
    · change side f g (i+1) (e i) = v i
      rw [sh, w.src i (by omega)]
  · rintro (_|i) hi
    · exact hx.symm
    · change side f g (i+1+1) (e i) = v (i+1)
      rw [sh, w.dst i (by omega)]
  · rintro (_|i) hi
    · exact Ne.symm (hz (by omega))
    · exact w.diff i (by omega)

private def Thick (E U : Finset ℕ) (f : ℕ → ℕ) (p : ℕ) : Prop :=
  ∀ x ∈ U, p < (E.filter fun a => f a = x).card

private lemma expansion {U V : Finset ℕ} {p q x : ℕ}
    (sub : E ⊆ A) (sp : Sparse A r) (fac : ∀ a ∈ E, f a * g a = a)
    (ff : ∀ a ∈ E, f a ∈ U) (gg : ∀ a ∈ E, g a ∈ V)
    (du : Thick E U f p) (dv : Thick E V g q)
    (hl : l ≤ r) (hx : x ∈ U) (z : ℕ) :
    p^((l+1)/2) * q^(l/2) ≤ (reach E (if l%2 = 0 then U else V) f g l x z).card := by
  classical
  induction l generalizing f g U V p q x z with
  | zero =>
    change 1 ≤ (reach E U f g 0 x z).card
    apply card_pos.mpr
    refine ⟨x, mem_reach.mpr ⟨hx, (fun _ => x), (fun _ => 0), ?_, rfl, rfl, ?_⟩⟩
    · constructor <;> intros <;> omega
    · intro h
      omega
  | succ l ih =>
    let Y := if (l+1)%2 = 0 then U else V
    have hy : Y = (if l%2 = 0 then V else U) := by
      unfold Y
      split_ifs <;> first | rfl | omega
    let D := (E.filter fun a => f a = x).erase z
    let B := fun a => reach E Y g f l (g a) a
    have md (a : ℕ) (ha : a ∈ D) : a ≠ z ∧ a ∈ E ∧ f a = x :=
      ⟨(mem_erase.mp ha).1, mem_filter.mp (mem_erase.mp ha).2⟩
    have prepend (a y : ℕ) (ha : a ∈ D) (hy' : y ∈ B a) :
        ∃ v e : ℕ → ℕ, Walk E f g (l+1) v e ∧ v 0 = x ∧ v (l+1) = y ∧ e 0 = a := by
      obtain ⟨v,e,w,hx',he,hz⟩ := (mem_reach.mp hy').2
      exact ⟨_, _, prepend_edge (md a ha).2.1 w hx' hz, (md a ha).2.2, he, rfl⟩
    have dis : (D : Set ℕ).PairwiseDisjoint B := by
      intro a ha b hb hab
      apply disjoint_left.mpr
      intro y h₁ h₂
      obtain ⟨v,e,w,hx',he,ha'⟩ := prepend a y ha h₁
      obtain ⟨v',e',w',hx'',he',hb'⟩ := prepend b y hb h₂
      exact hab (ha'.symm.trans ((first_eq sub sp fac w w' hl (Nat.succ_pos _)
        (hx'.trans hx''.symm) (he.trans he'.symm)).trans hb'))
    have inc : D.biUnion B ⊆ reach E Y f g (l+1) x z := by
      intro y hy'
      obtain ⟨a,ha,hya⟩ := mem_biUnion.mp hy'
      obtain ⟨v,e,w,hx',he,ha'⟩ := prepend a y ha hya
      exact mem_reach.mpr ⟨(mem_reach.mp hya).1, v,e,w,hx',he,
        fun _ h => (md a ha).1 (ha'.symm.trans h)⟩
    have dp : p ≤ D.card := by
      have h := du x hx
      unfold D
      refine le_trans ?_ pred_card_le_card_erase
      clear * - h
      omega
    calc
      _ = p * (q^((l+1)/2) * p^(l/2)) := by
        rw [show (l+1+1)/2 = l/2+1 by clear * - l; omega, pow_succ]
        ac_rfl
      _ ≤ D.card * (q^((l+1)/2) * p^(l/2)) := Nat.mul_le_mul_right _ dp
      _ = ∑ _a ∈ D, q^((l+1)/2) * p^(l/2) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ a ∈ D, (B a).card := by
        refine sum_le_sum fun a ha => ?_
        unfold B
        rw [hy]
        exact ih (f := g) (g := f) (x := g a) (z := a)
          (fun b hb => (mul_comm _ _).trans (fac b hb)) gg ff dv du
          (by clear * - hl; omega) (gg _ (md a ha).2.1)
      _ = (D.biUnion B).card := (card_biUnion dis).symm
      _ ≤ _ := card_le_card inc

private lemma prune {U V : Finset ℕ} {p q k : ℕ}
    (sub : E ⊆ A) (sp : Sparse A r) (fac : ∀ a ∈ E, f a * g a = a)
    (ff : ∀ a ∈ E, f a ∈ U) (gg : ∀ a ∈ E, g a ∈ V)
    (hk : 2*k ≤ r) (big : U.card*p + V.card*q < E.card) :
    (p*q)^k ≤ U.card := by
  generalize hn : U.card + V.card = n
  induction n using Nat.strong_induction_on generalizing E U V with
  | h n ih =>
    by_cases du : Thick E U f p
    · by_cases dv : Thick E V g q
      · obtain ⟨a,ha⟩ := card_pos.mp (show 0 < E.card by omega)
        have h := expansion sub sp fac ff gg du dv hk (ff a ha) 0
        rw [show (2*k+1)/2 = k by omega, show 2*k/2 = k by omega, ← mul_pow,
          if_pos (show (2*k)%2 = 0 by omega)] at h
        exact h.trans (card_le_card fun _ hx => (mem_reach.mp hx).1)
      unfold Thick at dv
      push Not at dv
      obtain ⟨y,hy,hd⟩ := dv
      let B := E.filter fun a => ¬g a = y
      have bs : B ⊆ E := filter_subset _ _
      have vs : ∀ a ∈ B, g a ∈ V.erase y := fun a ha =>
        mem_erase.mpr ⟨(mem_filter.mp ha).2, gg a (bs ha)⟩
      have hb : U.card*p + (V.erase y).card*q < B.card := by
        have hc : (E.filter fun a => g a = y).card + B.card = E.card :=
          card_filter_add_card_filter_not _
        rw [← card_erase_add_one hy, add_mul, one_mul] at big
        clear * - big hc hd
        omega
      exact ih _ (show U.card + (V.erase y).card < n by
        have := card_erase_lt_of_mem hy
        omega) (bs.trans sub) (fun a ha => fac a (bs ha)) (fun a ha => ff a (bs ha))
        vs hb rfl
    unfold Thick at du
    push Not at du
    obtain ⟨x,hx,hd⟩ := du
    let B := E.filter fun a => ¬f a = x
    have bs : B ⊆ E := filter_subset _ _
    have us : ∀ a ∈ B, f a ∈ U.erase x := fun a ha =>
      mem_erase.mpr ⟨(mem_filter.mp ha).2, ff a (bs ha)⟩
    have hb : (U.erase x).card*p + V.card*q < B.card := by
      have hc : (E.filter fun a => f a = x).card + B.card = E.card :=
        card_filter_add_card_filter_not _
      rw [← card_erase_add_one hx, add_mul, one_mul] at big
      clear * - big hc hd
      omega
    exact (ih _ (show (U.erase x).card + V.card < n by
      have := card_erase_lt_of_mem hx
      omega) (bs.trans sub) (fun a ha => fac a (bs ha)) us (fun a ha => gg a (bs ha))
      hb rfl).trans card_erase_le

private lemma rounded {m d : ℕ} (hd : 0 < d) (h : 4*d ≤ m) :
    m ≤ 4*d*(m/(2*d)) := by
  have h' := (Nat.div_lt_iff_lt_mul (show 0 < 2*d by omega)).mp
    (Nat.lt_succ_self (m/(2*d)))
  nlinarith only [h', h]

private lemma rectangle {U V : Finset ℕ} {k W : ℕ}
    (sub : E ⊆ A) (sp : Sparse A r) (fac : ∀ a ∈ E, f a * g a = a)
    (ff : ∀ a ∈ E, f a ∈ U) (gg : ∀ a ∈ E, g a ∈ V)
    (hk : 2*k ≤ r) (kp : 0 < k) (hw : U.card * (U.card*V.card)^k ≤ W^(2*k)) :
    E.card ≤ 8*(U.card + V.card + W) := by
  by_cases small : E.card ≤ 8*(U.card+V.card)
  · omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < E.card by omega)
  have hu := card_pos.mpr (show U.Nonempty from ⟨_,ff a ha⟩)
  have hv := card_pos.mpr (show V.Nonempty from ⟨_,gg a ha⟩)
  let m := E.card-1
  let p := m/(2*U.card)
  let q := m/(2*V.card)
  have big : U.card*p + V.card*q < E.card := by
    have up : p*(2*U.card) ≤ m := Nat.div_mul_le_self _ _
    have vq : q*(2*V.card) ≤ m := Nat.div_mul_le_self _ _
    have ml : m < E.card := by unfold m; omega
    nlinarith only [up,vq,ml]
  have h := prune sub sp fac ff gg hk big
  have p' : m ≤ 4*U.card*p := rounded hu (by unfold m; omega)
  have q' : m ≤ 4*V.card*q := rounded hv (by unfold m; omega)
  have bound : m^(2*k) ≤ (4*W)^(2*k) := by
    calc
      _ = (m*m)^k := by rw [pow_mul, sq]
      _ ≤ (4*U.card*p*(4*V.card*q))^k := Nat.pow_le_pow_left (Nat.mul_le_mul p' q') _
      _ = (p*q)^k * (U.card*V.card)^k * 4^(2*k) := by
        rw [pow_mul, ← mul_pow, ← mul_pow]
        ring
      _ ≤ W^(2*k) * 4^(2*k) := Nat.mul_le_mul_right _
        ((Nat.mul_le_mul_right _ h).trans hw)
      _ = _ := by rw [← mul_pow, mul_comm]
  have hmw : m ≤ 4*W := (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _)
    (by omega : 2*k ≠ 0)).mp bound
  unfold m at hmw
  omega

private lemma one_side {U V : Finset ℕ} {k W : ℕ}
    (sub : E ⊆ A) (sp : Sparse A r) (fac : ∀ a ∈ E, f a * g a = a)
    (ff : ∀ a ∈ E, f a ∈ U) (gg : ∀ a ∈ E, g a ∈ V)
    (hk : 2*k ≤ r) (kp : 0 < k) (hw : U.card^(k+1) ≤ W^k) :
    E.card ≤ V.card + U.card + W := by
  by_cases sm : E.card ≤ V.card
  · omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < E.card by omega)
  have hu := card_pos.mpr (show U.Nonempty from ⟨_,ff a ha⟩)
  let m := E.card - V.card - 1
  let p := m/U.card
  have hp : p*U.card ≤ m := Nat.div_mul_le_self _ _
  have big : U.card*p + V.card*1 < E.card := by
    rw [mul_comm, mul_one]
    unfold m at hp
    omega
  have h := prune sub sp fac ff gg hk big
  rw [mul_one] at h
  have h' : (p*U.card)^k ≤ W^k := by
    rw [mul_pow]
    exact (Nat.mul_le_mul_right _ h).trans (by rw [← pow_succ']; exact hw)
  have le := (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) kp.ne').mp h'
  have rem : m < (p+1)*U.card := (Nat.div_lt_iff_lt_mul hu).mp (Nat.lt_succ_self _)
  rw [add_mul, one_mul] at rem
  unfold m at rem
  omega

private def Powerful (d : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ d → p^2 ∣ d

private lemma representation {d : ℕ} (hd : 0 < d) (h : Powerful d) :
    ∃ b c : ℕ, 0 < b ∧ 0 < c ∧ b^2*c^3 = d := by
  let u := fun p => (d.factorization p - 3*(d.factorization p % 2))/2
  let z := fun p => d.factorization p % 2
  let b := ∏ p ∈ d.primeFactors, p ^ u p
  let c := ∏ p ∈ d.primeFactors, p ^ z p
  have eq : b^2*c^3 = d := by
    unfold b c
    rw [← prod_pow, ← prod_pow, ← prod_mul_distrib]
    refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization hd.ne').symm
    apply prod_congr rfl
    intro p hp
    obtain ⟨pp, pd, dn⟩ := Nat.mem_primeFactors.mp hp
    have h2 : 2 ≤ d.factorization p := (pp.pow_dvd_iff_le_factorization dn).mp (h p pp pd)
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    unfold u z
    omega
  refine ⟨b,c,?_,?_,eq⟩
  · by_contra! hb
    have := Nat.eq_zero_of_le_zero hb
    rw [this, zero_pow (by decide : 2 ≠ 0), zero_mul] at eq
    exact hd.ne' eq.symm
  · by_contra! hc
    have := Nat.eq_zero_of_le_zero hc
    rw [this, zero_pow (by decide : 3 ≠ 0), mul_zero] at eq
    exact hd.ne' eq.symm

private lemma interval_card (n : ℕ) : (Icc 1 n).card = n := by simp

private lemma cubic_count {X L W : ℕ} (hl : 0 < L) (hw : X < (W+1)^2*L)
    (rep : ∀ d ∈ E, ∃ b c : ℕ, 0 < b ∧ L ≤ c ∧ b^2*c^3 = d ∧ d ≤ X) :
    E.card ≤ 8*W := by
  classical
  induction W using Nat.strong_induction_on generalizing E L with
  | h W ih =>
    have bound (b c : ℕ) (hc : L ≤ c) (h : b^2*c^3 ≤ X) : b*L ≤ W := by
      by_contra! h'
      have hle : (W+1)^2*L ≤ b^2*c^3 := by
        calc
          _ ≤ (b*L)^2*L := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h' _)
          _ = b^2*L^3 := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _)
      exact hw.not_ge (hle.trans h)
    by_cases empty : E = ∅
    · simp [empty]
    have wp : 0 < W := by
      obtain ⟨d,hd⟩ := nonempty_iff_ne_empty.mpr empty
      obtain ⟨b,c,hb,hc,eq,le⟩ := rep d hd
      exact (Nat.mul_pos hb hl).trans_le (bound b c hc (eq.trans_le le))
    let P := fun d => ∃ b c : ℕ, 0 < b ∧ L ≤ c ∧ c ≤ 4*L ∧ b^2*c^3 = d
    have small : (E.filter P).card ≤ 4*W := by
      let B := Icc 1 (W/L) ×ˢ Icc 1 (4*L)
      have sub : E.filter P ⊆ B.image (fun a => a.1^2*a.2^3) := by
        intro d hd
        obtain ⟨hd,hp⟩ := mem_filter.mp hd
        obtain ⟨b,c,hb,hc,hc',eq⟩ := hp
        obtain ⟨_,_,_,_,_,le⟩ := rep d hd
        have hb' := (Nat.le_div_iff_mul_le hl).mpr (bound b c hc (eq.trans_le le))
        exact mem_image.mpr ⟨(b,c), mem_product.mpr
          ⟨mem_Icc.mpr ⟨hb,hb'⟩, mem_Icc.mpr ⟨hl.trans_le hc,hc'⟩⟩, eq⟩
      refine (card_le_card sub).trans (card_image_le.trans ?_)
      unfold B
      rw [card_product, interval_card, interval_card]
      nlinarith only [Nat.div_mul_le_self W L]
    have large : (E.filter fun d => ¬P d).card ≤ 8*(W/2) := by
      have h' : X < (W/2+1)^2*(4*L) := by
        apply hw.trans_le
        calc
          _ ≤ (2*(W/2+1))^2*L := Nat.mul_le_mul_right _
            (Nat.pow_le_pow_left (by omega) _)
          _ = _ := by ring
      apply ih (W/2) (by omega) (by positivity : 0 < 4*L) h'
      intro d hd
      obtain ⟨hd,hn⟩ := mem_filter.mp hd
      obtain ⟨b,c,hb,hc,eq,le⟩ := rep d hd
      exact ⟨b,c,hb,le_of_not_ge (fun h => hn ⟨b,c,hb,hc,h,eq⟩),eq,le⟩
    have hc := card_filter_add_card_filter_not (s := E) P
    clear * - hc small large
    omega

private noncomputable def powers (n : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 n).filter Powerful

private lemma mem_powers {n a : ℕ} : a ∈ powers n ↔ a ∈ Icc 1 n ∧ Powerful a := by
  classical
  unfold powers
  exact mem_filter

private lemma powers_card (n : ℕ) : (powers n).card ≤ 8*Nat.sqrt n := by
  classical
  apply cubic_count (L := 1) (X := n) (by decide)
    (by rw [mul_one]; exact Nat.lt_succ_sqrt' n)
  intro d hd
  obtain ⟨h,hp⟩ := mem_powers.mp hd
  obtain ⟨h1,h2⟩ := mem_Icc.mp h
  obtain ⟨b,c,hb,hc,eq⟩ := representation h1 hp
  exact ⟨b,c,hb,hc,eq,h2⟩

private lemma pos_factors {a b c : ℕ} (ha : 0 < a) (eq : b*c = a) :
    0 < b ∧ 0 < c ∧ b ≤ a ∧ c ≤ a := by
  have hb : 0 < b := Nat.pos_of_ne_zero fun h => ha.ne' (by rw [← eq,h,zero_mul])
  have hc : 0 < c := Nat.pos_of_ne_zero fun h => ha.ne' (by rw [← eq,h,mul_zero])
  exact ⟨hb,hc,Nat.le_of_dvd ha ⟨c,eq.symm⟩,Nat.le_of_dvd ha ⟨b,eq.symm.trans (mul_comm _ _)⟩⟩

private lemma block {U V C W k : ℕ} (sub : E ⊆ A) (sp : Sparse A (2*k))
    (fac : ∀ a ∈ E, f a * g a = a) (pos : ∀ a ∈ E, 0 < a)
    (ff : ∀ a ∈ E, f a ≤ U) (gg : ∀ a ∈ E, g a ≤ V)
    (kp : 0 < k) (hc : U*V ≤ C) (hw : U*C^k ≤ W^(2*k)) :
    E.card ≤ 8*(U+V+W) := by
  have h := rectangle (U := Icc 1 U) (V := Icc 1 V) (W := W) sub sp fac
    (fun a ha => mem_Icc.mpr ⟨(pos_factors (pos a ha) (fac a ha)).1, ff a ha⟩)
    (fun a ha => mem_Icc.mpr ⟨(pos_factors (pos a ha) (fac a ha)).2.1, gg a ha⟩)
    (le_refl _) kp (by
      rw [interval_card, interval_card]
      exact (Nat.mul_le_mul_left U (Nat.pow_le_pow_left hc _)).trans hw)
  rwa [interval_card, interval_card] at h

private lemma bands {U V W B C n T k : ℕ}
    (sub : E ⊆ A) (sp : Sparse A (2*k)) (fac : ∀ a ∈ E, f a * g a = a)
    (pos : ∀ a ∈ E, 0 < a) (le : ∀ a ∈ E, a ≤ n)
    (ff : ∀ a ∈ E, f a ≤ U) (gg : ∀ a ∈ E, g a ≤ T)
    (kp : 0 < k) (hb : B = 2^(2*k)) (bl : 2 ≤ B)
    (hc : U*V ≤ C) (hv : B*n ≤ (U+1)*V) (hw : U*C^k ≤ W^(2*k)) :
    E.card + 8*min V (2*T) ≤ 64*U + 16*W + 24*T := by
  induction U using Nat.strong_induction_on generalizing E V W with
  | h U ih =>
    by_cases hz : U = 0
    · have emp : E = ∅ := eq_empty_iff_forall_notMem.mpr fun a ha =>
        ((pos_factors (pos a ha) (fac a ha)).1.not_ge ((ff a ha).trans hz.le))
      rw [emp, card_empty]
      have hmin := min_le_right V (2*T)
      clear * - hmin
      omega
    by_cases ht : T ≤ V
    · have h := block sub sp fac pos ff gg kp ((Nat.mul_le_mul_left U ht).trans hc) hw
      have hmin := min_le_right V (2*T)
      clear * - h hmin
      omega
    let u := U/B
    have bu : u*B ≤ U := Nat.div_mul_le_self _ _
    have us : 2*u ≤ U := by
      rw [mul_comm 2 u]
      exact (Nat.mul_le_mul_left u bl).trans bu
    have us' : u < U := by clear * - us hz; omega
    have lt : U < (u+1)*B := (Nat.div_lt_iff_lt_mul (by clear * - bl; omega : 0 < B)).mp
      (Nat.lt_succ_self _)
    let D := E.filter fun a => f a ≤ u
    let F := E.filter fun a => ¬f a ≤ u
    have de : D ⊆ E := filter_subset _ _
    have fe : F ⊆ E := filter_subset _ _
    have fv : ∀ a ∈ F, g a ≤ V := by
      intro a ha
      have hfa : u+1 ≤ f a := lt_of_not_ge (mem_filter.mp ha).2
      have uf : U+1 ≤ f a*B := Nat.le_trans lt (Nat.mul_le_mul_right B hfa)
      have nv : n ≤ f a*V := by
        refine Nat.le_of_mul_le_mul_left ?_ (by clear * - bl; omega : 0 < B)
        calc
          _ ≤ (U+1)*V := hv
          _ ≤ f a*B*V := Nat.mul_le_mul_right _ uf
          _ = _ := by ac_rfl
      exact Nat.le_of_mul_le_mul_left
        ((fac a (fe ha)).trans_le ((le a (fe ha)).trans nv))
        (lt_of_lt_of_le (Nat.succ_pos _) hfa)
    have upper : F.card ≤ 8*(U+V+W) :=
      block (fe.trans sub) sp (fun a ha => fac a (fe ha)) (fun a ha => pos a (fe ha))
        (fun a ha => ff a (fe ha)) fv kp hc hw
    have hc' : u*(B*V) ≤ C := by
      rw [← mul_assoc]
      exact (Nat.mul_le_mul_right _ bu).trans hc
    have hv' : B*n ≤ (u+1)*(B*V) := by
      rw [← mul_assoc]
      exact hv.trans (Nat.mul_le_mul_right _ lt)
    have hw' : u*C^k ≤ (W/2+1)^(2*k) := by
      refine Nat.le_of_mul_le_mul_left ?_ (by clear * - bl; omega : 0 < B)
      calc
        _ = u*B*C^k := by ac_rfl
        _ ≤ U*C^k := Nat.mul_le_mul_right _ bu
        _ ≤ W^(2*k) := hw
        _ ≤ (2*(W/2+1))^(2*k) := Nat.pow_le_pow_left (by clear * - W; omega) _
        _ = _ := by rw [mul_pow, hb]
    have lower : D.card + 8*min (B*V) (2*T) ≤ 64*u + 16*(W/2+1) + 24*T :=
      ih u us' (de.trans sub) (fun a ha => fac a (de ha)) (fun a ha => pos a (de ha))
        (fun a ha => le a (de ha)) (fun _ ha => (mem_filter.mp ha).2)
        (fun a ha => gg a (de ha)) hc' hv' hw'
    have hmin : 2*V ≤ min (B*V) (2*T) :=
      le_min (Nat.mul_le_mul_right V bl) (Nat.mul_le_mul_left _ (le_of_not_ge ht))
    have hmin' := min_le_left V (2*T)
    have sum : D.card + F.card = E.card := card_filter_add_card_filter_not _
    clear * - sum lower upper us us' hmin hmin'
    omega

private lemma balanced {n T k : ℕ}
    (sub : E ⊆ A) (sp : Sparse A (2*k)) (fac : ∀ a ∈ E, f a * g a = a)
    (pos : ∀ a ∈ E, 0 < a) (le : ∀ a ∈ E, a ≤ n)
    (ord : ∀ a ∈ E, f a ≤ g a) (gg : ∀ a ∈ E, g a ≤ T)
    (kp : 0 < k) (st : Nat.sqrt n ≤ T) (top : n^(2*k+1) ≤ (T+1)^(2*(2*k))) :
    E.card ≤ (88 + 32*2^(2*k))*(T+1) := by
  let S := Nat.sqrt n
  let B : ℕ := 2^(2*k)
  have bl : 2 ≤ B := by
    exact (show (2 : ℕ)^1 ≤ 2^(2*k) from Nat.pow_le_pow_right (by decide) (by omega))
  have ff : ∀ a ∈ E, f a ≤ S := by
    intro a ha
    exact Nat.le_sqrt.mpr ((Nat.mul_le_mul_left _ (ord a ha)).trans
      ((fac a ha).trans_le (le a ha)))
  have hc : S*(B*(S+1)) ≤ 2*B*n := by
    have h1 : S*S ≤ n := Nat.sqrt_le n
    have h2 : S ≤ n := Nat.sqrt_le_self n
    calc
      _ = B*(S*S+S) := by ring
      _ ≤ B*(n+n) := Nat.mul_le_mul_left _ (Nat.add_le_add h1 h2)
      _ = _ := by ring
  have hv : B*n ≤ (S+1)*(B*(S+1)) := by
    calc
      _ ≤ B*(S+1)^2 := Nat.mul_le_mul_left _ (Nat.lt_succ_sqrt' n).le
      _ = _ := by ring
  have hw : S*(2*B*n)^k ≤ (2*B*(T+1))^(2*k) := by
    have main : S*n^k ≤ (T+1)^(2*k) := by
      apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp
      calc
        _ = S^2*n^(2*k) := by rw [mul_pow, pow_mul']
        _ ≤ n*n^(2*k) := Nat.mul_le_mul_right _ (Nat.sqrt_le' n)
        _ = n^(2*k+1) := (pow_succ' _ _).symm
        _ ≤ _ := by rw [← pow_mul, mul_comm (2*k) 2]; exact top
    rw [mul_pow (2*B) n, mul_pow (2*B) (T+1), mul_left_comm]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by positivity) (by omega)) main
  have h := bands sub sp fac pos le ff gg kp rfl bl hc hv hw
  calc
    _ ≤ 64*S + 16*(2*B*(T+1)) + 24*T := (Nat.le_add_right _ _).trans h
    _ ≤ 64*(T+1) + 16*(2*B*(T+1)) + 24*(T+1) := by
      change S ≤ T at st
      exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (st.trans (Nat.le_succ _)))
        (le_refl _)) (Nat.mul_le_mul_left _ (Nat.le_succ _))
    _ = (88 + 32*B)*(T+1) := by ring

private def cutoff (n r s : ℕ) :=
  Nat.findGreatest (fun t => t^(2*r) ≤ n^s) n

private lemma fits {n s a : ℕ} (le : a ≤ n) (h : a^(2*r) ≤ n^s) :
    a ≤ cutoff n r s :=
  Nat.le_findGreatest (P := fun t => t^(2*r) ≤ n^s) le h

private lemma cutoff_le (n r s : ℕ) : cutoff n r s ≤ n :=
  Nat.findGreatest_le _

private lemma cutoff_pow {n : ℕ} (hn : 0 < n) (r s : ℕ) :
    (cutoff n r s)^(2*r) ≤ n^s :=
  Nat.findGreatest_spec (P := fun t => t^(2*r) ≤ n^s) (m := 1) hn
    (by rw [one_pow]; exact Nat.pow_pos hn)

private lemma cutoff_top {n : ℕ} (hn : 0 < n) (hr : 1 ≤ r) :
    n^(r+1) ≤ (cutoff n r (r+1)+1)^(2*r) := by
  by_cases h : cutoff n r (r+1)+1 ≤ n
  · exact le_of_not_ge fun h' => (Nat.not_succ_le_self _) (fits h h')
  exact (Nat.pow_le_pow_right hn (show r+1 ≤ 2*r by omega)).trans
    (Nat.pow_le_pow_left (le_of_not_ge h) _)

private lemma sqrt_cutoff {n : ℕ} (hn : 0 < n) (r : ℕ) :
    Nat.sqrt n ≤ cutoff n r (r+1) := by
  apply fits (Nat.sqrt_le_self _)
  rw [pow_mul]
  exact (Nat.pow_le_pow_left (Nat.sqrt_le' n) r).trans
    (Nat.pow_le_pow_right hn (Nat.le_succ _))

private lemma small_power {n M T : ℕ} (hn : 0 < n) (hr : 2 ≤ r)
    (hm : M^(2*r) ≤ n^(r-1)) (ht : n^(r+1) ≤ (T+1)^(2*r)) :
    M^(r/2+1) ≤ (T+1)^(r/2) := by
  have ex : (r-1)*(r/2+1) ≤ (r+1)*(r/2) := by
    have le : r-1 ≤ 2*(r/2) := by omega
    calc
      _ = (r-1)*(r/2) + (r-1) := by rw [mul_add, mul_one]
      _ ≤ (r-1)*(r/2) + 2*(r/2) := Nat.add_le_add (le_refl _) le
      _ = _ := by rw [← add_mul, show r-1+2 = r+1 by omega]
  apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by omega : 2*r ≠ 0)).mp
  rw [pow_right_comm M, pow_right_comm (T+1)]
  calc
    _ ≤ (n^(r-1))^(r/2+1) := Nat.pow_le_pow_left hm _
    _ ≤ (n^(r+1))^(r/2) := by rw [← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right hn ex
    _ ≤ _ := Nat.pow_le_pow_left ht _

private def Large (n r a : ℕ) : Prop :=
  ∃ d : ℕ, d ∣ a ∧ (d.Prime ∨ Powerful d) ∧ n^(r+1) < d^(2*r)

private lemma large_bound {n : ℕ} (hn : 0 < n) (hr : 2 ≤ r)
    (sub : E ⊆ A) (sp : Sparse A r) (bounds : E ⊆ Icc 1 n)
    (cov : ∀ a ∈ E, Large n r a) :
    E.card ≤ Nat.primeCounting n + 10*(cutoff n r (r+1)+1) := by
  classical
  let M := cutoff n r (r-1)
  let T := cutoff n r (r+1)
  let D := n.primesLE ∪ powers n
  have witnesses : ∀ a ∈ E, ∃ u d : ℕ, u*d = a ∧ u ∈ Icc 1 M ∧ d ∈ D := by
    intro a ha
    obtain ⟨d,⟨u,eq⟩,kind,gt⟩ := cov a ha
    have fac : u*d = a := (mul_comm _ _).trans eq.symm
    obtain ⟨ha1,ha2⟩ := mem_Icc.mp (bounds ha)
    obtain ⟨hu,hd,hua,hda⟩ := pos_factors ha1 fac
    have dn := hda.trans ha2
    refine ⟨u,d,fac,mem_Icc.mpr ⟨hu, fits (hua.trans ha2) ?_⟩,mem_union.mpr ?_⟩
    · refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos hn : 0 < n^(r+1))
      calc
        _ ≤ u^(2*r)*d^(2*r) := Nat.mul_le_mul_left _ gt.le
        _ = a^(2*r) := by rw [← mul_pow, fac]
        _ ≤ n^(2*r) := Nat.pow_le_pow_left ha2 _
        _ = _ := by rw [← pow_add, show r-1+(r+1) = 2*r by omega]
    · rcases kind with pp|hp
      · exact Or.inl (Nat.mem_primesLE.mpr ⟨dn,pp⟩)
      · exact Or.inr (mem_powers.mpr ⟨mem_Icc.mpr ⟨hd,dn⟩,hp⟩)
  choose! f g h using witnesses
  have hm : M^(2*r) ≤ n^(r-1) := cutoff_pow hn _ _
  have mt : M ≤ T := fits (cutoff_le _ _ _) (hm.trans
    (Nat.pow_le_pow_right hn (by omega : r-1 ≤ r+1)))
  have main := one_side (U := Icc 1 M) (V := D) (k := r/2) (W := T+1)
    (f := f) (g := g) sub sp (fun a ha => (h a ha).1) (fun a ha => (h a ha).2.1)
    (fun a ha => (h a ha).2.2) (by omega) (by omega)
    (by rw [interval_card]; exact small_power hn hr hm (cutoff_top hn (by omega)))
  rw [interval_card] at main
  have hd : D.card ≤ Nat.primeCounting n + 8*T := by
    refine (card_union_le n.primesLE (powers n)).trans ?_
    rw [Nat.primesLE_card_eq_primeCounting]
    exact Nat.add_le_add_left ((powers_card n).trans
      (Nat.mul_le_mul_left _ (sqrt_cutoff hn r))) _
  change E.card ≤ Nat.primeCounting n + 10*(T+1)
  clear * - main mt hd
  omega

private lemma powerful_bound {T : ℕ} (hr : 2 ≤ r)
    (sub : E ⊆ A) (sp : Sparse A r) (fac : ∀ a ∈ E, f a * g a = a)
    (pos : ∀ a ∈ E, 0 < a) (ff : ∀ a ∈ E, f a ≤ T) (gg : ∀ a ∈ E, g a ≤ T)
    (pow : ∀ a ∈ E, Powerful (f a)) :
    E.card ≤ 136*T := by
  classical
  have pf : ∀ a ∈ E, f a ∈ powers T := fun a ha => mem_powers.mpr
    ⟨mem_Icc.mpr ⟨(pos_factors (pos a ha) (fac a ha)).1,ff a ha⟩, pow a ha⟩
  have pg : ∀ a ∈ E, g a ∈ Icc 1 T := fun a ha =>
    mem_Icc.mpr ⟨(pos_factors (pos a ha) (fac a ha)).2.1,gg a ha⟩
  have hw : (powers T).card * ((powers T).card * (Icc 1 T).card)^1 ≤ (8*T)^(2*1) := by
    rw [interval_card, pow_one, ← mul_assoc, ← sq]
    calc
      _ ≤ (8*Nat.sqrt T)^2*T := Nat.mul_le_mul_right _
        (Nat.pow_le_pow_left (powers_card T) _)
      _ = 64*(Nat.sqrt T)^2*T := by ring
      _ ≤ 64*T*T := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sqrt_le' T))
      _ = _ := by ring
  have main := rectangle sub sp fac pf pg (k := 1) (W := 8*T) hr (by decide) hw
  rw [interval_card] at main
  have hp := (powers_card T).trans (Nat.mul_le_mul_left 8 (Nat.sqrt_le_self T))
  omega

private def Small (n r a : ℕ) : Prop :=
  ∃ u v : ℕ, u*v = a ∧ u^(2*r) ≤ n^(r+1) ∧ v^(2*r) ≤ n^(r+1) ∧
    (Even r ∨ Powerful u)

private lemma small_bound {n : ℕ} (hn : 0 < n) (hr : 2 ≤ r)
    (sub : E ⊆ A) (sp : Sparse A r) (bounds : E ⊆ Icc 1 n)
    (cov : ∀ a ∈ E, Small n r a) :
    E.card ≤ (136 + 32*2^r)*(cutoff n r (r+1)+1) := by
  classical
  let T := cutoff n r (r+1)
  have pos : ∀ a ∈ E, 0 < a := fun a ha => (mem_Icc.mp (bounds ha)).1
  have le : ∀ a ∈ E, a ≤ n := fun a ha => (mem_Icc.mp (bounds ha)).2
  have pairs : ∀ a ∈ E, ∃ u v : ℕ, u*v = a ∧ u ≤ T ∧ v ≤ T ∧ (Even r ∨ Powerful u) := by
    intro a ha
    obtain ⟨u,v,eq,hu,hv,h⟩ := cov a ha
    have hp := pos_factors (pos a ha) eq
    exact ⟨u,v,eq,fits (hp.2.2.1.trans (le a ha)) hu,
      fits (hp.2.2.2.trans (le a ha)) hv,h⟩
  by_cases he : Even r
  · have ordered : ∀ a ∈ E, ∃ u v : ℕ, u*v = a ∧ u ≤ v ∧ v ≤ T := by
      intro a ha
      obtain ⟨u,v,eq,hu,hv,_⟩ := pairs a ha
      rcases le_total u v with h|h
      · exact ⟨u,v,eq,h,hv⟩
      · exact ⟨v,u,(mul_comm _ _).trans eq,h,hu⟩
    obtain ⟨k,hk⟩ := he
    rw [← two_mul] at hk
    subst r
    choose! f g h using ordered
    have main := balanced (f := f) (g := g) (T := T) sub sp (fun a ha => (h a ha).1)
      pos le (fun a ha => (h a ha).2.1) (fun a ha => (h a ha).2.2)
      (by omega) (sqrt_cutoff hn _) (cutoff_top hn (by omega))
    exact main.trans (Nat.mul_le_mul_right _ (by omega))
  choose! f g h using pairs
  have main := powerful_bound (f := f) (g := g) (T := T) hr sub sp
    (fun a ha => (h a ha).1) pos (fun a ha => (h a ha).2.1)
    (fun a ha => (h a ha).2.2.1) (fun a ha => (h a ha).2.2.2.resolve_left he)
  exact main.trans (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_succ _))

private lemma count {n : ℕ} (hn : 0 < n) (hr : 2 ≤ r)
    (bounds : A ⊆ Icc 1 n) (distinct : Erdos425.RProductsDistinct r A)
    (cov : ∀ a ∈ A, Large n r a ∨ Small n r a) :
    A.card - Nat.primeCounting n ≤ (2*r + 146 + 32*2^r)*(cutoff n r (r+1)+1) := by
  classical
  by_cases ha : 2*r ≤ A.card
  · have sp := sparse_of distinct ha
    let P := Large n r
    let L := A.filter P
    let R := A.filter fun a => ¬P a
    have ls : L ⊆ A := filter_subset _ _
    have rs : R ⊆ A := filter_subset _ _
    have hL := large_bound hn hr ls sp (ls.trans bounds) (fun _ h => (mem_filter.mp h).2)
    have hR := small_bound hn hr rs sp (rs.trans bounds)
      (fun a h => (cov a (rs h)).resolve_left (mem_filter.mp h).2)
    have sum : L.card + R.card = A.card := card_filter_add_card_filter_not P
    calc
      _ ≤ 10*(cutoff n r (r+1)+1) + (136 + 32*2^r)*(cutoff n r (r+1)+1) := by omega
      _ ≤ _ := by rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  exact (Nat.sub_le _ _).trans ((le_of_not_ge ha).trans
    (by rw [mul_add, mul_one]; omega))

private theorem result : OMA.R_Erdos425_erdos_425_parts_ii_R1_H2_R2.H1 := by
  intro r hr
  by_cases one : r = 1
  · subst r
    refine ⟨1,1,?_⟩
    intro n _
    change ∀ A : Finset ℕ, A ⊆ Icc 1 n → Erdos425.RProductsDistinct 1 A →
      (∀ a ∈ A, Large n 1 a ∨ Small n 1 a) → (A.card - Nat.primeCounting n)^(2*1) ≤ 1*n^(1+1)
    intro A bounds _ _
    have h := card_le_card bounds
    rw [interval_card] at h
    rw [one_mul]
    exact Nat.pow_le_pow_left ((Nat.sub_le _ _).trans h) _
  let C := 2*r + 146 + 32*2^r
  refine ⟨(C*2)^(2*r),1,?_⟩
  intro n hn
  change ∀ A : Finset ℕ, A ⊆ Icc 1 n → Erdos425.RProductsDistinct r A →
    (∀ a ∈ A, Large n r a ∨ Small n r a) →
    (A.card - Nat.primeCounting n)^(2*r) ≤ (C*2)^(2*r)*n^(r+1)
  intro A bounds distinct cov
  have h := count hn (show 2 ≤ r by omega) bounds distinct cov
  let T := cutoff n r (r+1)
  have tp : 0 < T := (Nat.sqrt_pos.mpr hn).trans_le (sqrt_cutoff hn r)
  calc
    _ ≤ (C*(T+1))^(2*r) := Nat.pow_le_pow_left h _
    _ ≤ (C*(2*T))^(2*r) := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _
    _ = (C*2)^(2*r)*T^(2*r) := by rw [← mul_assoc, mul_pow]
    _ ≤ _ := Nat.mul_le_mul_left _ (cutoff_pow hn _ _)

end Covered425

theorem OMA.solution : OMA.R_Erdos425_erdos_425_parts_ii_R1_H2_R2.H1 := by
  exact Covered425.result
