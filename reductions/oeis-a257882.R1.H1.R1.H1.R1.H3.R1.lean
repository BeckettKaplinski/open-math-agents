import OMAReductions.R_oeis_a257882_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @kumagi
namespace OMA.R_oeis_a257882_R1_H1_R1_H1_R1_H3_R1
open OMA.S_oeis_a257882 Finset
open scoped Classical

/-- A deterministic estimate for signed walks with nonnegative final
height. Charge an excess above the current rank to that direction only. -/
def H1 : Prop := ∀ (n : ℕ) (w c : ℕ → ℤ),
    (∀ i < n, w i ≠ 0) → 0 ≤ ∑ i ∈ range n, w i →
    (∀ i < n, 0 ≤ c i) → 25 * (∑ i ∈ range n, c i) ≤ 27*(n:ℤ)^2 →
    (∀ i < n, ∀ s : ℤ, s = 1 ∨ s = -1 → 0 < s*w i →
      20*(s*w i) ≤ 20*((((range i).filter (fun j => 0 < s*w j)).card : ℤ)+2) + c i) →
    1600 * (∑ i ∈ range n, max 0 (-w i)) ≤ 249*(n:ℤ)^2 + 2400*n

/-- A test using the two sets at time i alone. On either ray, consider
any cutoff b with a legal destination at or beyond it. If all unused
displacements before b hit old vertices, they should number at most
i/10 up to a nonnegative error whose sum is at most n²/250. -/
def H2 : Prop := ∀ d : ℤ, ∃ M : ℕ, ∀ n ≥ M, ∃ e : ℕ → ℕ,
    25 * (∑ i ∈ range n, (e i : ℤ)) ≤ (n:ℤ)^2 ∧
    ∀ i < n, ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ b : ℤ, 0 < b →
    (∃ r ≥ b, 0 < x 0 d i + s*r ∧ (¬∃ j ≤ i, y 0 d j = s*r) ∧
      (¬∃ j ≤ i, x 0 d j = x 0 d i + s*r)) →
    let W := (Ico 1 b).filter (fun k => ¬∃ j ≤ i, y 0 d j = s*k)
    (∀ k ∈ W, ∃ j ≤ i, x 0 d j = x 0 d i + s*k) → 10*W.card ≤ i + e i

lemma one_side (w c : ℕ → ℤ) (n : ℕ)
    (h : ∀ i < n, 0 < w i →
      20*w i ≤ 20*((((range i).filter (fun j => 0 < w j)).card : ℤ)+2) + c i) :
    let S := (range n).filter (fun j => 0 < w j)
    20 * (∑ i ∈ range n, max 0 (w i)) ≤
      10*(S.card:ℤ)*(S.card+3) + ∑ i ∈ S, c i := by
  induction n with
  | zero => simp
  | succ n ih =>
    specialize ih (fun i hi => h i (by omega))
    dsimp only at ih ⊢
    have hn : n ∉ (range n).filter (fun j => 0 < w j) := by simp
    rw [sum_range_succ, range_add_one, filter_insert]
    by_cases pos : 0 < w n
    · rw [if_pos pos, card_insert_of_notMem hn, sum_insert hn, max_eq_right pos.le]
      push_cast
      linarith [h n (by omega) pos]
    · rw [if_neg pos, max_eq_left (by omega : w n ≤ 0), add_zero]
      exact ih

lemma balance (n p q D A B : ℤ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hn : p+q=n) (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 25*(A+B) ≤ 27*n^2)
    (u : 20*D ≤ 10*p*(p+3)+A) (v : 20*D ≤ 10*q*(q+3)+B) :
    1600*D ≤ 249*n^2 + 2400*n := by
  have h : 0 ≤ n := by omega
  by_cases h₁ : 20*p ≤ 9*n
  · nlinarith [mul_nonneg (show 0 ≤ 9*n-20*p by omega) (show 0 ≤ 9*n+20*p by omega)]
  by_cases h₂ : 20*q ≤ 9*n
  · nlinarith [mul_nonneg (show 0 ≤ 9*n-20*q by omega) (show 0 ≤ 9*n+20*q by omega)]
  have aux := mul_nonneg (show 0 ≤ n-10*(p-q) by omega) (show 0 ≤ n+10*(p-q) by omega)
  nlinarith [congrArg (fun t : ℤ => t^2) hn]

theorem walk : H1 := by
  intro n w c nz ht hc budget stepBound
  let P := (range n).filter (fun i => 0 < w i)
  let Q := (range n).filter (fun i => 0 < -w i)
  have eq : Q = (range n).filter (fun i => ¬0 < w i) := by
    apply filter_congr
    intro i hi
    have := nz i (mem_range.mp hi)
    omega
  have card : (P.card:ℤ) + Q.card = n := by
    rw [eq]
    exact_mod_cast (card_filter_add_card_filter_not (s := range n)
      (fun i => 0 < w i)).trans (card_range n)
  have ub : (∑ i ∈ range n, max 0 (-w i)) ≤ ∑ i ∈ range n, max 0 (w i) := by
    have t : (∑ i ∈ range n, max 0 (w i)) =
        (∑ i ∈ range n, max 0 (-w i)) + ∑ i ∈ range n, w i := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by omega
    omega
  refine balance n P.card Q.card _ (∑ i ∈ P, c i) (∑ i ∈ Q, c i)
    (by positivity) (by positivity) card ?_ ?_ ?_ ?_ ?_
  · exact sum_nonneg fun i hi => hc i (mem_range.mp (mem_filter.mp hi).1)
  · exact sum_nonneg fun i hi => hc i (mem_range.mp (mem_filter.mp hi).1)
  · unfold P
    rw [eq, sum_filter_add_sum_filter_not]
    exact budget
  · apply le_trans (mul_le_mul_of_nonneg_left ub (by decide : (0:ℤ) ≤ 20))
    apply one_side
    intro i hi
    simpa using stepBound i hi 1 (Or.inl rfl)
  · apply one_side (fun i => -w i)
    intro i hi
    simpa using stepBound i hi (-1) (Or.inr rfl)

/-- The measured ray in the actual direction always has a legal endpoint,
and all shorter unused displacements land at old positions. -/
lemma ray (d : ℤ) (i : ℕ) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (hp : 0 < s*y 0 d (i+1)) :
    let b := s*y 0 d (i+1)
    let W := (Ico 1 b).filter (fun k => ¬∃ j ≤ i, y 0 d j = s*k)
    (0 < x 0 d i + s*b ∧ (¬∃ j ≤ i, y 0 d j = s*b) ∧
      (¬∃ j ≤ i, x 0 d j = x 0 d i + s*b)) ∧
    (∀ k ∈ W, ∃ j ≤ i, x 0 d j = x 0 d i + s*k) := by
  intro b W
  have same : s*b = y 0 d (i+1) := by unfold b; rcases hs with rfl|rfl <;> simp
  constructor
  · rw [same]
    have pos := (Kimberling.basics 0 d le_rfl).2.2.2.1 i
    rw [Kimberling.x_add] at pos
    rcases Kimberling.choices 0 d i with ⟨_,_,u,v,_⟩|⟨_,u,v,_⟩ <;> exact ⟨pos,u,v⟩
  · intro k hk
    obtain ⟨hk,hd⟩ := mem_filter.mp hk
    obtain ⟨lo,hi⟩ := mem_Ico.mp hk
    by_contra bad
    rcases hs with rfl|rfl
    · simp only [one_mul] at same hp
      rcases Kimberling.choices 0 d i with ⟨_,neg,_⟩|⟨_,_,_,_,opt⟩
      · omega
      have := opt (1*k) (by omega) hd bad
      omega
    · simp only [neg_one_mul] at same hp
      rcases Kimberling.choices 0 d i with ⟨g,_,_,_,opt⟩|⟨pos,_⟩
      · have := opt (-1*k) (by omega) (by omega) hd bad
        omega
      omega

lemma count_ray (d : ℤ) (i : ℕ) (s b : ℤ) (hs : s = 1 ∨ s = -1) :
    let W := (Ico 1 b).filter (fun k => ¬∃ j ≤ i, y 0 d j = s*k)
    let P := (range i).filter (fun j => 0 < s*y 0 d (j+1))
    b ≤ (P.card:ℤ) + 2 + W.card ∧
    ((∀ k ∈ W, ∃ j ≤ i, x 0 d j = x 0 d i + s*k) → W.card ≤ i+1) := by
  intro W P
  have inv (k : ℤ) : s*(s*k) = k := by rcases hs with rfl|rfl <;> simp
  constructor
  · let T := P.image (fun j => s*y 0 d (j+1))
    have inc : Ico 1 b ⊆ W ∪ insert (s*y 0 d 0) T := by
      intro k hk
      by_cases seen : ∃ j ≤ i, y 0 d j = s*k
      · obtain ⟨j,hj,he⟩ := seen
        apply mem_union_right
        have key : s*y 0 d j = k := by rw [he, inv]
        cases j with
        | zero => exact mem_insert.mpr (Or.inl key.symm)
        | succ j =>
          apply mem_insert_of_mem
          refine mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,key⟩
          rw [key]
          exact (mem_Ico.mp hk).1
      exact mem_union_left _ (mem_filter.mpr ⟨hk,seen⟩)
    have h := (card_le_card inc).trans (card_union_le _ _)
    rw [Int.card_Ico] at h
    have t : T.card ≤ P.card := card_image_le
    have := card_insert_le (s*y 0 d 0) T
    omega
  · intro hits
    apply le_trans _ (card_range (i+1)).le
    apply card_le_card_of_surjOn (fun j => s*(x 0 d j - x 0 d i))
    intro k hk
    obtain ⟨j,hj,he⟩ := hits k hk
    refine ⟨j,mem_range.mpr (by omega),?_⟩
    change s*(x 0 d j - x 0 d i) = k
    rw [he, add_sub_cancel_left, inv]

/-- The error budget follows, for example, from a bound on the
number of exceptional times. Only the old vertices can block a ray. -/
lemma sparse (h : ∀ d : ℤ, ∃ M : ℕ, ∀ n ≥ M, ∃ E : Finset ℕ, 250*E.card ≤ n ∧
    ∀ i < n, i ∉ E → ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ b : ℤ, 0 < b →
    (∃ r ≥ b, 0 < x 0 d i + s*r ∧ (¬∃ j ≤ i, y 0 d j = s*r) ∧
      (¬∃ j ≤ i, x 0 d j = x 0 d i + s*r)) →
    let W := (Ico 1 b).filter (fun k => ¬∃ j ≤ i, y 0 d j = s*k)
    (∀ k ∈ W, ∃ j ≤ i, x 0 d j = x 0 d i + s*k) → 10*W.card ≤ i) : H2 := by
  intro d
  obtain ⟨M,hM⟩ := h d
  refine ⟨M,fun n hn => ?_⟩
  obtain ⟨E,hE,reg⟩ := hM n hn
  refine ⟨fun i => if i ∈ E then 10*n else 0,?_,?_⟩
  · have b : 250*(((range n ∩ E).card):ℤ) ≤ n := by
      exact_mod_cast (le_trans (Nat.mul_le_mul_left 250 (card_le_card inter_subset_right)) hE :
        250*(range n ∩ E).card ≤ n)
    simp only [Nat.cast_ite, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero]
    rw [sum_ite_mem _ _ (fun _ => 10*(n:ℤ)), sum_const, nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_right b (Int.natCast_nonneg n)]
  · intro i hi s hs b hb free W hits
    change 10*W.card ≤ i + (if i ∈ E then 10*n else 0)
    by_cases ex : i ∈ E
    · rw [if_pos ex]
      have cap : W.card ≤ i+1 := (count_ray d i s b hs).2 hits
      omega
    rw [if_neg ex, add_zero]
    exact reg i hi ex s hs b hb free hits

lemma budget (n : ℕ) (e : ℕ → ℕ) (h : 25 * (∑ i ∈ range n, (e i : ℤ)) ≤ (n:ℤ)^2) :
    25 * (∑ i ∈ range n, (2*(i:ℤ) + 2*(e i : ℤ))) ≤ 27*(n:ℤ)^2 := by
  have a : 2*(∑ i ∈ range n, (i:ℤ)) ≤ (n:ℤ)^2 := by
    have t : 2 * (∑ i ∈ range n, i) ≤ n^2 := by
      rw [mul_comm, sum_range_id_mul_two, sq]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    rw [← Nat.cast_sum]
    exact_mod_cast t
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  linarith

theorem main : H1 → H2 → OMA.R_oeis_a257882_R1_H1_R1_H1_R1.H3 := by
  intro bound test d
  obtain ⟨M,hM⟩ := test d
  let a := max 0 (-y 0 d 0)
  refine ⟨max M (2400+1600*a.toNat)+1, ?_⟩
  rintro (_|n) hn
  · omega
  obtain ⟨e,he,regular⟩ := hM n (by omega)
  let w := fun i => y 0 d (i+1)
  let c := fun i : ℕ => 2*(i:ℤ) + 2*(e i:ℤ)
  have basics := Kimberling.basics 0 d le_rfl
  have ht : 0 ≤ ∑ i ∈ range n, w i := by
    have eq : w = fun i => x 0 d (i+1) - x 0 d i := by
      funext i
      unfold w
      rw [Kimberling.x_add, add_sub_cancel_left]
    rw [eq, sum_range_sub, show x 0 d 0 = 0 from rfl, sub_zero]
    exact basics.2.2.1 n
  have hc : ∀ i < n, 0 ≤ c i := by
    intro i _
    unfold c
    positivity
  have total : 1600 * (∑ i ∈ range n, max 0 (-w i)) ≤ 249*(n:ℤ)^2 + 2400*n := by
    apply bound n w c (fun i _ => basics.2.2.2.2 i) ht hc (budget n e he)
    intro i hi s hs hp
    obtain ⟨free,hits⟩ := ray d i s hs hp
    obtain ⟨len,_⟩ := count_ray d i s (s*y 0 d (i+1)) hs
    unfold c w
    have := regular i hi s hs (s*y 0 d (i+1)) hp ⟨_, le_rfl, free⟩ hits
    omega
  rw [sum_range_succ']
  change 32*((∑ i ∈ range n, max 0 (-w i)) + a) ≤ 5*((↑(n+1:ℕ):ℤ)^2)
  have big : 2400 + 1600*a ≤ (n:ℤ) := by omega
  have pos : 1 ≤ (n:ℤ) := by omega
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right big (Int.natCast_nonneg n),
    mul_le_mul_of_nonneg_left pos (show 0 ≤ a from le_max_left _ _)]

end OMA.R_oeis_a257882_R1_H1_R1_H1_R1_H3_R1
