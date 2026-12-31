import OMAReductions.R_sundaram_partial_row_sums_character_table_symmetric_group_R1
import Mathlib

/-!
# Sundaram's conjecture: the row of the sign character

List the partitions of n in increasing lexicographic order of their weakly decreasing part
sequences. The partial sums of (-1)^(n - number of parts) are nonnegative. S. Sundaram, On a
positivity conjecture in the character table of S_n (2019), notes that this would follow from her
conjecture. It is proved for every n in L. Yang, An asymptotic form of Sundaram's conjecture, arXiv
2612.28218 (December 2026), Lemma 6.2 (C4) and Section 9.4. No priority is claimed. The other rows
of the character table are not touched.

The proof below is different from Yang's and was found before his article was consulted. Let A(m, t) be
the signed number of partitions of t with parts at most m. An induction on the largest part shows
that a partial sum at t with parts at most 2r + 2 lies between 0 and
A(2r, t) + A(2r + 1, t + 1), a quantity that does not decrease when r grows.

Proof and Lean text by GPT-6.3 Astra; plan and assembly by Claude Opus 5.6.
-/

section
namespace Sund

open OMA.S_sundaram_partial_row_sums_character_table_symmetric_group (key LexLE)
open Classical

def Good (v : List ℕ) : Prop :=
  v.Pairwise (fun a b => b ≤ a) ∧ ∀ i ∈ v, 0 < i

def Below (v : List ℕ) (m : ℕ) : Prop := ∀ i ∈ v, i ≤ m

theorem good_cons {k : ℕ} {v : List ℕ} :
    Good (k :: v) ↔ 0 < k ∧ Good v ∧ Below v k := by
  rw [Good, List.pairwise_cons, List.forall_mem_cons]
  exact ⟨fun h => ⟨h.2.1, ⟨h.1.2, h.2.2⟩, h.1.1⟩,
    fun h => ⟨⟨h.2.2, h.2.1.1⟩, h.1, h.2.1.2⟩⟩

theorem below_cons {k m : ℕ} {v : List ℕ} (h : Good (k :: v)) :
    Below (k :: v) m ↔ k ≤ m := by
  refine ⟨fun b => b k List.mem_cons_self, fun e => ?_⟩
  rw [Below, List.forall_mem_cons]
  exact ⟨e, fun i hi => le_trans ((good_cons.mp h).2.2 i hi) e⟩

theorem parts_key {n : ℕ} (p : Nat.Partition n) :
    (key p : Multiset ℕ) = p.parts := by
  rw [key, Multiset.coe_reverse, Multiset.sort_eq]

theorem key_inj {n : ℕ} : Function.Injective (key (n := n)) := by
  intro p q h
  apply Nat.Partition.ext
  rw [← parts_key p, ← parts_key q, h]

theorem good_key {n : ℕ} (p : Nat.Partition n) : Good (key p) := by
  constructor
  · rw [key, List.pairwise_reverse]
    exact Multiset.pairwise_sort _ _
  · intro i hi
    apply p.parts_pos
    rw [← parts_key, Multiset.mem_coe]
    exact hi

theorem sum_key {n : ℕ} (p : Nat.Partition n) : (key p).sum = n := by
  rw [← Multiset.sum_coe, parts_key, p.parts_sum]

theorem exists_key {n : ℕ} {v : List ℕ} (g : Good v) (s : v.sum = n) :
    ∃ p : Nat.Partition n, key p = v := by
  let p : Nat.Partition n := ⟨v, fun {i} hi => g.2 i (Multiset.mem_coe.mp hi),
    by rw [Multiset.sum_coe, s]⟩
  have e : (key p : Multiset ℕ) = v := parts_key p
  exact ⟨p, (Multiset.coe_eq_coe.mp e).eq_of_pairwise' (good_key p).1 g.1⟩

noncomputable def pool (t : ℤ) : Finset (List ℕ) :=
  (Finset.univ.image (key (n := t.toNat))).filter fun v => (v.sum : ℤ) = t

theorem mem_pool {v : List ℕ} {t : ℤ} :
    v ∈ pool t ↔ Good v ∧ (v.sum : ℤ) = t := by
  rw [pool, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨p, _, rfl⟩, e⟩
    exact ⟨good_key p, e⟩
  · rintro ⟨g, e⟩
    obtain ⟨p, h⟩ := exists_key (n := t.toNat) g (by omega)
    exact ⟨⟨p, Finset.mem_univ _, h⟩, e⟩

noncomputable def block (m : ℕ) (t : ℤ) : Finset (List ℕ) :=
  (pool t).filter fun v => Below v m

def Before (v w : List ℕ) : Prop := v = w ∨ List.Lex (· < ·) v w

noncomputable def cut (w : List ℕ) : Finset (List ℕ) :=
  (pool w.sum).filter fun v => Before v w

theorem mem_block {m : ℕ} {t : ℤ} {v : List ℕ} :
    v ∈ block m t ↔ Good v ∧ (v.sum : ℤ) = t ∧ Below v m := by
  rw [block, Finset.mem_filter, mem_pool, and_assoc]

theorem mem_cut {v w : List ℕ} :
    v ∈ cut w ↔ Good v ∧ v.sum = w.sum ∧ Before v w := by
  rw [cut, Finset.mem_filter, mem_pool, and_assoc, Int.ofNat_inj]

theorem before_head {j k : ℕ} {u v : List ℕ} (h : Before (j :: u) (k :: v)) :
    j ≤ k := by
  rcases h with h | h
  · cases h
    exact le_rfl
  · cases h with
    | rel e => exact le_of_lt e
    | cons => exact le_rfl

theorem before_same {k : ℕ} {u v : List ℕ} :
    Before (k :: u) (k :: v) ↔ Before u v := by
  simp only [Before, List.cons.injEq, true_and, List.lex_cons_iff]

theorem before_below {u v : List ℕ} {m : ℕ} (g : Good u) (e : Before u v)
    (b : Below v m) : Below u m := by
  cases u with
  | nil => exact fun i hi => by cases hi
  | cons i u =>
    rw [below_cons g]
    cases v with
    | nil => rcases e with e | e <;> cases e
    | cons j v => exact le_trans (before_head e) (b j List.mem_cons_self)

theorem block_split (m : ℕ) (t : ℤ) :
    block (m+1) t = block m t ∪
      (block (m+1) (t - ↑(m+1 : ℕ))).image (List.cons (m+1)) := by
  ext v
  rw [Finset.mem_union, Finset.mem_image, mem_block, mem_block]
  constructor
  · rintro ⟨g, s, b⟩
    cases v with
    | nil => exact Or.inl ⟨g, s, fun i hi => by cases hi⟩
    | cons j u =>
      rw [below_cons g] at b
      by_cases h : j ≤ m
      · exact Or.inl ⟨g, s, (below_cons g).mpr h⟩
      · have hj : j = m+1 := by omega
        subst j
        rw [List.sum_cons] at s
        obtain ⟨_, gu, bu⟩ := good_cons.mp g
        exact Or.inr ⟨u, mem_block.mpr ⟨gu, by omega, bu⟩, rfl⟩
  · rintro (⟨g, s, b⟩ | ⟨u, h, rfl⟩)
    · exact ⟨g, s, fun i hi => Nat.le_succ_of_le (b i hi)⟩
    · obtain ⟨g, s, b⟩ := mem_block.mp h
      have gc := good_cons.mpr ⟨Nat.succ_pos m, g, b⟩
      exact ⟨gc, by rw [List.sum_cons]; omega, (below_cons gc).mpr le_rfl⟩

theorem cut_split {m : ℕ} {v : List ℕ} (g : Good ((m+1) :: v)) :
    cut ((m+1) :: v) = block m (↑(m+1 : ℕ) + (v.sum : ℤ)) ∪
      (cut v).image (List.cons (m+1)) := by
  ext w
  rw [Finset.mem_union, Finset.mem_image, mem_block, mem_cut, List.sum_cons]
  constructor
  · rintro ⟨gw, s, e⟩
    cases w with
    | nil => exact Or.inl ⟨gw, by omega, fun i hi => by cases hi⟩
    | cons j u =>
      have hj := before_head e
      by_cases h : j ≤ m
      · exact Or.inl ⟨gw, by omega, (below_cons gw).mpr h⟩
      · have he : j = m+1 := by omega
        subst j
        rw [List.sum_cons] at s
        exact Or.inr ⟨u, mem_cut.mpr ⟨(good_cons.mp gw).2.1, by omega, before_same.mp e⟩, rfl⟩
  · rintro (⟨gw, s, b⟩ | ⟨u, h, rfl⟩)
    · refine ⟨gw, by omega, Or.inr ?_⟩
      cases w with
      | nil => exact List.Lex.nil
      | cons j u => exact List.Lex.rel (Nat.lt_succ_of_le (b j List.mem_cons_self))
    · obtain ⟨gu, s, e⟩ := mem_cut.mp h
      have bu := before_below gu e (good_cons.mp g).2.2
      exact ⟨good_cons.mpr ⟨Nat.succ_pos _, gu, bu⟩, by rw [List.sum_cons, s],
        before_same.mpr e⟩


def wt : List ℕ → ℤ
  | [] => 1
  | k :: u => (-1 : ℤ) ^ (k-1) * wt u

theorem wt_eq {u : List ℕ} (g : Good u) :
    u.length ≤ u.sum ∧ wt u = (-1 : ℤ) ^ (u.sum - u.length) := by
  induction u with
  | nil => exact ⟨le_rfl, by rw [wt, List.sum_nil, Nat.zero_sub, pow_zero]⟩
  | cons k u ih =>
    obtain ⟨hk, gu, _⟩ := good_cons.mp g
    obtain ⟨h, e⟩ := ih gu
    rw [List.length_cons, List.sum_cons, wt, e, ← pow_add]
    exact ⟨by omega, congrArg (fun i : ℕ => (-1 : ℤ)^i) (by omega)⟩

theorem sum_split (m : ℕ) (t : ℤ) (s : Finset (List ℕ)) :
    ∑ u ∈ block m t ∪ s.image (List.cons (m+1)), wt u =
      (∑ u ∈ block m t, wt u) + (-1 : ℤ)^m * ∑ u ∈ s, wt u := by
  have d : Disjoint (block m t) (s.image (List.cons (m+1))) := by
    apply Finset.disjoint_left.mpr
    intro u h hu
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
    exact Nat.not_succ_le_self m ((mem_block.mp h).2.2 _ List.mem_cons_self)
  have hi : Function.Injective (List.cons (m+1)) := fun _ _ h => (List.cons.inj h).2
  rw [Finset.sum_union d, Finset.sum_image hi.injOn, Finset.mul_sum]
  simp only [wt, Nat.add_sub_cancel]

noncomputable def A (m : ℕ) (t : ℤ) : ℤ := ∑ v ∈ block m t, wt v

noncomputable def P (w : List ℕ) : ℤ := ∑ v ∈ cut w, wt v

theorem A_step (m : ℕ) (t : ℤ) :
    A (m+1) t = A m t + (-1 : ℤ)^m * A (m+1) (t - ↑(m+1 : ℕ)) := by
  unfold A
  rw [block_split, sum_split]

theorem P_step {m : ℕ} {v : List ℕ} (g : Good ((m+1) :: v)) :
    P ((m+1) :: v) = A m (↑(m+1 : ℕ) + (v.sum : ℤ)) + (-1 : ℤ)^m * P v := by
  unfold A P
  rw [cut_split g, sum_split]

theorem A_negative (m : ℕ) {t : ℤ} (ht : t < 0) : A m t = 0 := by
  apply Finset.sum_eq_zero
  intro v h
  have s := (mem_block.mp h).2.1
  omega

theorem A_base {t : ℤ} (ht : 0 < t) : A 0 t = 0 := by
  apply Finset.sum_eq_zero
  intro v h
  obtain ⟨g, s, b⟩ := mem_block.mp h
  cases v with
  | nil => rw [List.sum_nil] at s; omega
  | cons i v => exact False.elim ((Nat.not_le_of_gt (good_cons.mp g).1) (b _ List.mem_cons_self))

theorem good_nil : Good [] := ⟨List.Pairwise.nil, fun i hi => by cases hi⟩

theorem good_zero {v : List ℕ} (g : Good v) (h : v.sum = 0) : v = [] := by
  have e := (wt_eq g).1
  exact List.length_eq_zero_iff.mp (by omega)

theorem A_zero (m : ℕ) : A m 0 = 1 := by
  have e : block m 0 = {[]} := by
    ext v
    rw [mem_block, Finset.mem_singleton]
    constructor
    · rintro ⟨g, s, _⟩
      exact good_zero g (by omega)
    · rintro rfl
      exact ⟨good_nil, rfl, fun i hi => by cases hi⟩
  rw [A, e, Finset.sum_singleton, wt]

theorem P_nil : P [] = 1 := by
  have e : cut [] = {[]} := by
    ext v
    rw [mem_cut, Finset.mem_singleton]
    constructor
    · rintro ⟨g, s, _⟩
      exact good_zero g s
    · rintro rfl
      exact ⟨good_nil, rfl, Or.inl rfl⟩
  rw [P, e, Finset.sum_singleton, wt]

theorem P_key {n : ℕ} (p : Nat.Partition n) :
    P (key p) = ∑ q ∈ Finset.univ.filter (fun q => LexLE q p),
      (-1 : ℤ) ^ (n - q.parts.card) := by
  have e : cut (key p) =
      (Finset.univ.filter (fun q => LexLE q p)).image key := by
    ext v
    rw [mem_cut, Finset.mem_image]
    constructor
    · rintro ⟨g, s, h⟩
      obtain ⟨q, rfl⟩ := exists_key g (s.trans (sum_key p))
      refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact Or.imp (fun e => key_inj e) id h
    · rintro ⟨q, h, rfl⟩
      refine ⟨good_key q, by rw [sum_key, sum_key], ?_⟩
      exact Or.imp (congrArg key) id (Finset.mem_filter.mp h).2
  rw [P, e, Finset.sum_image key_inj.injOn]
  apply Finset.sum_congr rfl
  intro q _
  rw [(wt_eq (good_key q)).2, sum_key, key, List.length_reverse, Multiset.length_sort]

end Sund
end

section
namespace Sund

theorem sign_even (r : ℕ) : (-1 : ℤ)^(2*r) = 1 := by
  rw [pow_mul, show (-1 : ℤ)^2 = 1 by decide, one_pow]

theorem sign_odd (r : ℕ) : (-1 : ℤ)^(2*r+1) = -1 := by
  rw [pow_succ, sign_even, one_mul]

theorem A_odd (r : ℕ) (t : ℤ) :
    A (2*r+1) t = A (2*r) t + A (2*r+1) (t - ↑(2*r+1 : ℕ)) := by
  rw [A_step, sign_even, one_mul]

theorem A_even (r : ℕ) (t : ℤ) :
    A (2*r+2) t = A (2*r+1) t - A (2*r+2) (t - ↑(2*r+2 : ℕ)) := by
  rw [A_step (2*r+1), sign_odd, neg_one_mul, ← sub_eq_add_neg]

def diff (b : ℕ) (f : ℤ → ℤ) (t : ℤ) : ℤ := f t - f (t - b)

def strip (r : ℕ) : ℕ → (ℤ → ℤ) → (ℤ → ℤ)
  | 0, f => f
  | l+1, f => strip (r+1) l (diff (2*(r+1)) f)

theorem diff_comm (a b : ℕ) (f : ℤ → ℤ) : diff a (diff b f) = diff b (diff a f) := by
  funext t
  simp only [diff, show t - ↑a - ↑b = t - ↑b - ↑a by omega]
  omega

theorem strip_last (r l : ℕ) (f : ℤ → ℤ) :
    strip r (l+1) f = strip r l (diff (2*(r+l+1)) f) := by
  induction l generalizing r f with
  | zero => rfl
  | succ l ih =>
    rw [strip, ih, strip, diff_comm, show r+1+l = r+(l+1) by omega]

theorem strip_add_shift (r l b : ℕ) (f : ℤ → ℤ) (t : ℤ) :
    strip r l (fun u => f u + f (u - b)) t =
      strip r l f t + strip r l f (t - b) := by
  induction l generalizing r f with
  | zero => rfl
  | succ l ih =>
    have h : diff (2*(r+1)) (fun u => f u + f (u - b)) =
        fun u => diff (2*(r+1)) f u + diff (2*(r+1)) f (u - b) := by
      funext u
      simp only [diff, show u - ↑(2*(r+1) : ℕ) - ↑b = u - ↑b - ↑(2*(r+1) : ℕ) by omega]
      omega
    rw [strip, h, ih, strip]

theorem diff_zero {f : ℤ → ℤ} (h : ∀ t, t < 0 → f t = 0) (b : ℕ) :
    ∀ t, t < 0 → diff b f t = 0 := by
  intro t ht
  rw [diff, h t ht, h _ (by omega), sub_zero]

theorem recover_diff {b : ℕ} (hb : 0 < b) {f : ℤ → ℤ}
    (z : ∀ t, t < 0 → f t = 0) (h : ∀ t, 0 ≤ diff b f t) (t : ℤ) : 0 ≤ f t := by
  suffices aux : ∀ n : ℕ, ∀ u : ℤ, u < n → 0 ≤ f u by
    exact aux (t.toNat+1) t (by omega)
  intro n
  induction n with
  | zero =>
    intro u hu
    rw [z u (by omega)]
  | succ n ih =>
    intro u hu
    have e := h u
    rw [diff] at e
    have e' := ih (u-b) (by omega)
    omega

theorem recover_strip (r l : ℕ) (f : ℤ → ℤ) (z : ∀ t, t < 0 → f t = 0)
    (h : ∀ t, 0 ≤ strip r l f t) : ∀ t, 0 ≤ f t := by
  induction l generalizing r f with
  | zero => exact h
  | succ l ih =>
    rw [strip] at h
    exact recover_diff (by omega : 0 < 2*(r+1)) z
      (ih (r+1) _ (diff_zero z _) h)

theorem strip_first (r l m : ℕ) (h : ∀ t, 0 ≤ strip r (l+1) (A m) t) :
    ∀ t, 0 ≤ diff (2*(r+1)) (A m) t := by
  rw [strip] at h
  exact recover_strip (r+1) l _ (diff_zero (fun _ e => A_negative m e) _) h

theorem diff_odd (r : ℕ) :
    diff (2*(2*r+1)) (A (2*r+1)) =
    fun t => A (2*r) t + A (2*r) (t - ↑(2*r+1 : ℕ)) := by
  funext t
  rw [diff, A_odd r t, A_odd r (t - ↑(2*r+1 : ℕ)),
    show t - ↑(2*r+1 : ℕ) - ↑(2*r+1 : ℕ) = t - ↑(2*(2*r+1) : ℕ) by omega]
  omega

theorem diff_even (r : ℕ) :
    diff (2*(2*r+2)) (A (2*r+2)) = diff (2*(r+1)) (A (2*r+1)) := by
  funext t
  rw [diff, diff, A_even r t, A_even r (t - ↑(2*r+2 : ℕ)),
    show t - ↑(2*r+2 : ℕ) - ↑(2*r+2 : ℕ) = t - ↑(2*(2*r+2) : ℕ) by omega,
    show 2*(r+1) = 2*r+2 by omega]
  omega

theorem strip_odd (r : ℕ) (h : ∀ t, 0 ≤ strip r r (A (2*r)) t) :
    ∀ t, 0 ≤ strip r (r+1) (A (2*r+1)) t := by
  intro t
  rw [strip_last, show r+r+1 = 2*r+1 by omega, diff_odd, strip_add_shift]
  exact add_nonneg (h _) (h _)

theorem strip_even (r : ℕ) : ∀ t, 0 ≤ strip r r (A (2*r)) t := by
  induction r with
  | zero =>
    intro t
    change 0 ≤ A 0 t
    rcases lt_trichotomy t 0 with h | h | h
    · rw [A_negative _ h]
    · rw [h, A_zero]
      decide
    · rw [A_base h]
  | succ r ih =>
    intro t
    rw [strip_last, show r+1+r+1 = 2*r+2 by omega, show 2*(r+1) = 2*r+2 by omega,
      diff_even]
    exact strip_odd r ih t

theorem A_even_nonneg (r : ℕ) (t : ℤ) : 0 ≤ A (2*r) t :=
  recover_strip r r _ (fun _ e => A_negative _ e) (strip_even r) t

theorem A_odd_nonneg (r : ℕ) (t : ℤ) : 0 ≤ A (2*r+1) t :=
  recover_strip r (r+1) _ (fun _ e => A_negative _ e) (strip_odd r (strip_even r)) t

theorem shift_odd (r : ℕ) (t : ℤ) :
    A (2*r+1) t ≤ A (2*r+1) (t + ↑(2*r+2 : ℕ)) := by
  have h := strip_first r r _ (strip_odd r (strip_even r)) (t + ↑(2*r+2 : ℕ))
  rw [diff, show 2*(r+1) = 2*r+2 by omega, add_sub_cancel_right] at h
  exact sub_nonneg.mp h

theorem shift_even (r : ℕ) (t : ℤ) (ht : 0 < t) :
    A (2*r) t ≤ A (2*r) (t + ↑(2*r+2 : ℕ)) := by
  cases r with
  | zero =>
    change A 0 t ≤ A 0 _
    rw [A_base ht, A_base (by omega)]
  | succ r =>
    have h := strip_first (r+1) r _ (strip_even (r+1)) (t + ↑(2*(r+1)+2 : ℕ))
    rw [diff, show 2*(r+1+1) = 2*(r+1)+2 by omega, add_sub_cancel_right] at h
    exact sub_nonneg.mp h

noncomputable def cap (r : ℕ) (t : ℤ) : ℤ :=
  A (2*r) t + A (2*r+1) (t+1)

theorem cap_step (r : ℕ) (t : ℤ) :
    cap (r+1) t - cap r t =
      A (2*r+2) (t - ↑(2*r+1 : ℕ) - ↑(2*r+2 : ℕ)) +
      A (2*(r+1)+1) (t - ↑(2*r+2 : ℕ) - ↑(2*(r+1)+1 : ℕ)) := by
  have e₁ := A_odd r t
  have e₂ := A_even r t
  have e₃ := A_even r (t+1)
  have e₄ := A_odd (r+1) (t+1)
  have e₅ := A_even r (t - ↑(2*r+1 : ℕ))
  have e₆ := A_odd (r+1) (t - ↑(2*r+2 : ℕ))
  rw [show t+1 - ↑(2*r+2 : ℕ) = t - ↑(2*r+1 : ℕ) by omega] at e₃
  rw [show t+1 - ↑(2*(r+1)+1 : ℕ) = t - ↑(2*r+2 : ℕ) by omega] at e₄
  unfold cap
  rw [show 2*(r+1) = 2*r+2 by omega] at e₄ e₆ ⊢
  omega

theorem cap_mono {r s : ℕ} (h : r ≤ s) (t : ℤ) : cap r t ≤ cap s t := by
  induction s, h using Nat.le_induction with
  | base => exact le_rfl
  | succ i _ ih =>
    apply le_trans ih
    rw [← sub_nonneg, cap_step, ← show 2*(i+1) = 2*i+2 by omega]
    exact add_nonneg (A_even_nonneg _ _) (A_odd_nonneg _ _)

theorem odd_le_cap (r : ℕ) (t : ℤ) : A (2*r+1) t ≤ cap r t := by
  have h := shift_odd r (t - ↑(2*r+1 : ℕ))
  rw [show t - ↑(2*r+1 : ℕ) + ↑(2*r+2 : ℕ) = t+1 by omega] at h
  rw [cap, A_odd r t]
  exact add_le_add_right h _

theorem cap_le_shift (r : ℕ) (t : ℤ) (ht : 0 < t) :
    cap r t ≤ A (2*r+1) (t + ↑(2*r+2 : ℕ)) := by
  rw [cap, A_odd r (t + ↑(2*r+2 : ℕ)),
    show t + ↑(2*r+2 : ℕ) - ↑(2*r+1 : ℕ) = t+1 by omega]
  exact add_le_add_left (shift_even r t ht) _

end Sund
end

section
namespace Sund

def BoundedSum (w : List ℕ) : Prop :=
  0 ≤ P w ∧ ∀ r : ℕ, Below w (2*r+2) → P w ≤ cap r w.sum

theorem shifted_bound {w : List ℕ} (g : Good w) (h : BoundedSum w)
    (r : ℕ) (b : Below w (2*r+2)) :
    P w ≤ A (2*r+1) ((w.sum : ℤ) + ↑(2*r+2 : ℕ)) := by
  by_cases e : w.sum = 0
  · have s := shift_odd r 0
    rw [A_zero] at s
    rw [e, good_zero g e, P_nil]
    exact s
  · exact le_trans (h.2 r b) (cap_le_shift r _ (by omega))

theorem odd_bound {r : ℕ} {v : List ℕ} (g : Good ((2*r+1) :: v))
    (ih : BoundedSum v) : BoundedSum ((2*r+1) :: v) := by
  obtain ⟨_, gv, b⟩ := good_cons.mp g
  have u := shifted_bound gv ih r fun i hi => Nat.le_succ_of_le (b i hi)
  rw [show (v.sum : ℤ) + ↑(2*r+2 : ℕ) = ↑(2*r+1 : ℕ) + (v.sum : ℤ) + 1 by omega] at u
  constructor
  · rw [P_step g, sign_even, one_mul]
    exact add_nonneg (A_even_nonneg _ _) ih.1
  · intro s bs
    have hrs : r ≤ s := by
      rw [below_cons g] at bs
      omega
    apply le_trans _ (cap_mono hrs _)
    rw [P_step g, sign_even, one_mul, List.sum_cons, Int.natCast_add, cap]
    exact add_le_add_right u _

theorem even_bound {r : ℕ} {v : List ℕ} (g : Good ((2*r+2) :: v))
    (ih : BoundedSum v) : BoundedSum ((2*r+2) :: v) := by
  obtain ⟨_, gv, b⟩ := good_cons.mp g
  have u := shifted_bound gv ih r b
  rw [add_comm (v.sum : ℤ)] at u
  constructor
  · rw [P_step (m := 2*r+1) g, sign_odd, neg_one_mul, ← sub_eq_add_neg]
    exact sub_nonneg.mpr u
  · intro s bs
    have hrs : r ≤ s := by
      rw [below_cons g] at bs
      omega
    apply le_trans _ (cap_mono hrs _)
    apply le_trans _ (odd_le_cap r _)
    rw [P_step (m := 2*r+1) g, sign_odd, neg_one_mul, ← sub_eq_add_neg,
      List.sum_cons, Int.natCast_add]
    exact sub_le_self _ ih.1

theorem row_bounds {w : List ℕ} (g : Good w) : BoundedSum w := by
  induction w with
  | nil =>
    constructor
    · rw [P_nil]
      decide
    · intro r _
      rw [P_nil, List.sum_nil, Int.natCast_zero]
      have h := odd_le_cap r 0
      rw [A_zero] at h
      exact h
  | cons k v ih =>
    have h := ih (good_cons.mp g).2.1
    have hk := (good_cons.mp g).1
    have e : ∃ r : ℕ, k = 2*r+1 ∨ k = 2*r+2 := ⟨(k-1)/2, by omega⟩
    obtain ⟨r, rfl | rfl⟩ := e
    · exact odd_bound g h
    · exact even_bound g h

theorem signRow :
    OMA.R_sundaram_partial_row_sums_character_table_symmetric_group_R1.H1 := by
  intro n _ μ
  rw [← P_key μ]
  exact (row_bounds (good_key μ)).1

end Sund
end

/-- The partial sums of the sign over initial segments of the partitions are nonnegative. -/
theorem OMA.solution : OMA.R_sundaram_partial_row_sums_character_table_symmetric_group_R1.H1 := Sund.signRow
