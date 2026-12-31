import OMAReductions.R_oeis_a257882_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @kumagi
-- Source: https://oeis.org/A257882
-- Uses the Rule 1 choices and injectivity lemmas of Kimberling
-- in the first reduction, and treats the ray problem in #423480.
namespace OMA.R_oeis_a257882_R1_H1_R1_H1_R1_H3_R1_H2_R1
open OMA.S_oeis_a257882 Finset
open scoped Classical

/-- A bound at sixteen samples per scale controls the total
excess, even if the initial part of the sequence is arbitrary. -/
def H1 : Prop := ∀ m : ℕ → ℕ,
    (∃ M : ℕ, ∀ a k : ℕ, 17 ≤ a → a ≤ 32 → M ≤ a*2^k →
      1200 * (∑ i ∈ range (a*2^k), (m i)^2) ≤ (a*2^k)^3) →
    ∃ C : ℕ, ∀ n : ℕ,
      80 * (∑ i ∈ range n, (10*m i - (i+1))) ≤ 3*n^2 + C

/-- On the chosen ray count smaller positive magnitudes still
missing in that direction. This statistic only needs y. -/
def H2 : Prop := ∀ d : ℤ,
    let R := fun (i : ℕ) =>
      let v := y 0 d (i+1)
      let s : ℤ := if 0 < v then 1 else -1
      ((Ico 1 |v|).filter fun k => ¬∃ j ≤ i, y 0 d j = s*k).card
    ∃ M : ℕ, ∀ a k : ℕ, 17 ≤ a → a ≤ 32 → M ≤ a*2^k →
      1400 * (∑ i ∈ range (a*2^k), (R i)^2) ≤ (a*2^k)^3

/-- On descents count missing small positive moves and old
positions more than floor(i/4) above the current one. -/
def H3 : Prop := ∀ d : ℤ,
    let T := fun (i : ℕ) =>
      if y 0 d (i+1) < 0 then
        let c := ((i/4 : ℕ):ℤ)
        ((Ioc 0 c).filter fun k => ¬∃ j ≤ i, y 0 d j = k).card +
          ((range (i+1)).filter fun j => x 0 d i + c < x 0 d j).card
      else 0
    ∃ M : ℕ, ∀ a k : ℕ, 17 ≤ a → a ≤ 32 → M ≤ a*2^k →
      10000 * (∑ i ∈ range (a*2^k), (T i)^2) ≤ (a*2^k)^3

lemma samples (n : ℕ) (hn : 16 ≤ n) :
    ∃ a k : ℕ, 17 ≤ a ∧ a ≤ 32 ∧ n ≤ a*2^k ∧ 16*(a*2^k) ≤ 17*n := by
  let k := n.log2-4
  have l : 4 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr hn
  have h := Nat.log2_self_le (show n ≠ 0 by omega)
  have j := Nat.lt_log2_self (n := n)
  rw [show n.log2 = 4+k by unfold k; omega, pow_add] at h
  rw [show n.log2+1 = 5+k by unfold k; omega, pow_add] at j
  have pos : 0 < 2^k := by positivity
  let b := n/2^k
  have lo : 16 ≤ b := (Nat.le_div_iff_mul_le pos).mpr h
  have hi : b < 32 := (Nat.div_lt_iff_lt_mul pos).mpr j
  have lt : n < (b+1)*2^k := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self b)
  have bn : b*2^k ≤ n := Nat.div_mul_le_self _ _
  refine ⟨b+1,k,by omega,by omega,lt.le,?_⟩
  rw [add_mul,one_mul]
  omega

lemma interpolate (m : ℕ → ℕ) (M : ℕ)
    (test : ∀ a k : ℕ, 17 ≤ a → a ≤ 32 → M ≤ a*2^k →
      1200 * (∑ i ∈ range (a*2^k), (m i)^2) ≤ (a*2^k)^3)
    (n : ℕ) (hn : max M 16 ≤ n) :
    1000 * (∑ i ∈ range n, (m i)^2) ≤ n^3 := by
  obtain ⟨a,k,lo,hi,cov,rat⟩ := samples n (by omega)
  have c := test a k lo hi (by omega)
  have s : (∑ i ∈ range n, (m i)^2) ≤ ∑ i ∈ range (a*2^k), (m i)^2 :=
    sum_le_sum_of_subset (range_mono cov)
  have cub := Nat.pow_le_pow_left rat 3
  rw [mul_pow 16, mul_pow 17] at cub
  omega

lemma abel (f : ℕ → ℕ) (n : ℕ) :
    n * (∑ i ∈ range n, f i) =
      (∑ j ∈ range n, ∑ i ∈ range j, f i) +
      ∑ i ∈ range n, (i+1)*f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ f, sum_range_succ (fun j => ∑ i ∈ range j, f i),
      sum_range_succ (fun i => (i+1)*f i)]
    nlinarith

lemma sum_sq (n : ℕ) : 3 * (∑ i ∈ range n, i^2) ≤ n^3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add]
    have e : (n+1)^3 = n^3+3*n^2+3*n+1 := by ring
    omega

lemma point (i v : ℕ) : (i+1)*(10*v-(i+1)) ≤ 25*v^2 := by
  by_cases h : i+1 ≤ 10*v
  · rw [Nat.mul_sub]
    have p : 4*((i+1)*(10*v)) ≤ 4*((i+1)*(i+1)+25*v^2) := by
      zify
      nlinarith [sq_nonneg ((i:ℤ)+1-5*(v:ℤ))]
    omega
  rw [Nat.sub_eq_zero_of_le (by omega),mul_zero]
  omega

/-- The factor 3/80 comes from multiplying by i+1 and
summing by parts, then closing the induction using the cube. -/
theorem excess : H1 := by
  intro m test
  obtain ⟨M,test⟩ := test
  let L := max M 16
  let f := fun i => 10*m i - (i+1)
  let C := 80 * (∑ i ∈ range L, f i)
  refine ⟨C,?_⟩
  intro n
  change 80 * (∑ i ∈ range n, f i) ≤ 3*n^2 + C
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases low : n ≤ L
    · have b : (∑ i ∈ range n, f i) ≤ ∑ i ∈ range L, f i :=
        sum_le_sum_of_subset (range_mono low)
      unfold C
      omega
    have pos : 0 < n := by omega
    have mom := interpolate m M test n (le_of_not_ge low)
    have w : 80 * (∑ i ∈ range n, (i+1)*f i) ≤ 2*n^3 := by
      have h : (∑ i ∈ range n, (i+1)*f i) ≤ ∑ i ∈ range n, 25*(m i)^2 :=
        sum_le_sum (fun i _ => point i (m i))
      rw [← mul_sum] at h
      omega
    have p : (∑ j ∈ range n, 80 * (∑ i ∈ range j, f i)) ≤
        ∑ j ∈ range n, (3*j^2+C) :=
      sum_le_sum fun j hj => ih j (mem_range.mp hj)
    rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_range, smul_eq_mul] at p
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [mul_left_comm, abel, mul_add, mul_add n, show n*(3*n^2) = 3*n^3 by ring]
    have := sum_sq n
    omega

/-- Splitting the unchosen positive ray at an arbitrary height
uses only two cardinalities. No translated intersection remains. -/
theorem split_ray (d : ℤ) (i : ℕ) (b c : ℤ) :
    let W := (Ico 1 b).filter (fun k => ¬∃ j ≤ i, y 0 d j = k)
    (∀ k ∈ W, ∃ j ≤ i, x 0 d j = x 0 d i + k) →
    W.card ≤ ((Ioc 0 c).filter (fun k => ¬∃ j ≤ i, y 0 d j = k)).card +
      ((range (i+1)).filter fun j => x 0 d i + c < x 0 d j).card := by
  intro W hits
  let L := (Ioc 0 c).filter (fun k => ¬∃ j ≤ i, y 0 d j = k)
  let U := (range (i+1)).filter fun j => x 0 d i + c < x 0 d j
  have sub : W ⊆ L ∪ U.image (fun j => x 0 d j - x 0 d i) := by
    intro k hk
    obtain ⟨hk',fresh⟩ := mem_filter.mp hk
    have := (mem_Ico.mp hk').1
    by_cases low : k ≤ c
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,low⟩,fresh⟩)
    obtain ⟨j,hj,e⟩ := hits k hk
    exact mem_union_right _ (mem_image.mpr
      ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,by omega⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

/-- On the chosen ray, its actual step caps every fully blocked
initial segment. A legal negative step rules out an ascent. -/
theorem local_bound (d : ℤ) (i : ℕ) (s b : ℤ) (hs : s = 1 ∨ s = -1)
    (free : ∃ r ≥ b, 0 < x 0 d i + s*r ∧ (¬∃ j ≤ i, y 0 d j = s*r) ∧
      (¬∃ j ≤ i, x 0 d j = x 0 d i + s*r)) (hb : 0 < b) :
    let R := fun (i : ℕ) =>
      let v := y 0 d (i+1)
      let s : ℤ := if 0 < v then 1 else -1
      ((Ico 1 |v|).filter fun k => ¬∃ j ≤ i, y 0 d j = s*k).card
    let T := fun (i : ℕ) =>
      if y 0 d (i+1) < 0 then
        let c := ((i/4 : ℕ):ℤ)
        ((Ioc 0 c).filter fun k => ¬∃ j ≤ i, y 0 d j = k).card +
          ((range (i+1)).filter fun j => x 0 d i + c < x 0 d j).card
      else 0
    let W := (Ico 1 b).filter (fun k => ¬∃ j ≤ i, y 0 d j = s*k)
    (∀ k ∈ W, ∃ j ≤ i, x 0 d j = x 0 d i + s*k) → W.card ≤ max (R i) (T i) := by
  intro R T W hits
  by_cases used : 0 < s*y 0 d (i+1)
  · have live := (OMA.R_oeis_a257882_R1_H1_R1_H1_R1_H3_R1.ray d i s hs used).1
    have le : b ≤ s*y 0 d (i+1) := by
      by_contra! lt
      exact live.2.2 (hits _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨used,lt⟩,live.2.1⟩))
    have same : (if 0 < y 0 d (i+1) then (1:ℤ) else -1) = s ∧
        |y 0 d (i+1)| = s*y 0 d (i+1) := by
      rcases hs with rfl|rfl
      · rw [one_mul] at used ⊢
        rw [if_pos used,abs_of_pos used]
        exact ⟨rfl,rfl⟩
      · rw [neg_one_mul] at used ⊢
        rw [if_neg (by omega),abs_of_neg (by omega)]
        exact ⟨rfl,rfl⟩
    apply le_trans _ (le_max_left _ _)
    dsimp only [R]
    rw [same.1,same.2]
    exact card_le_card (filter_subset_filter _ (Ico_subset_Ico_right le))
  rcases hs with rfl|rfl
  · have nz := (Kimberling.basics 0 d le_rfl).2.2.2.2 i
    rw [one_mul] at used
    have neg : y 0 d (i+1) < 0 := by omega
    apply le_trans _ (le_max_right _ _)
    dsimp only [T]
    rw [if_pos neg]
    simp only [W,one_mul] at hits ⊢
    exact split_ray d i b ((i/4:ℕ):ℤ) hits
  · rw [neg_one_mul] at used
    obtain ⟨r,hr,pos,miss,land⟩ := free
    rw [neg_one_mul] at pos miss land
    rcases Kimberling.choices 0 d i with ⟨_,neg,_⟩|⟨_,_,_,no,_⟩
    · omega
    · exact False.elim (no (-r) (by omega) (by omega) miss land)

lemma combine (R T : ℕ → ℕ) (n : ℕ)
    (hr : 1400 * (∑ i ∈ range n, (R i)^2) ≤ n^3)
    (ht : 10000 * (∑ i ∈ range n, (T i)^2) ≤ n^3) :
    1200 * (∑ i ∈ range n, (max (R i) (T i))^2) ≤ n^3 := by
  have h : (∑ i ∈ range n, (max (R i) (T i))^2) ≤
      ∑ i ∈ range n, ((R i)^2+(T i)^2) := by
    apply sum_le_sum
    intro i _
    rcases le_total (R i) (T i) with le|le
    · rw [max_eq_right le]
      omega
    rw [max_eq_left le]
    omega
  rw [sum_add_distrib] at h
  omega

lemma allowance (f : ℕ → ℕ) (C n : ℕ) (hn : C+405 ≤ n)
    (hf : 80 * (∑ i ∈ range n, f i) ≤ 3*n^2 + C) :
    25 * (∑ i ∈ range n, ((f i + 1 : ℕ):ℤ)) ≤ (n:ℤ)^2 := by
  have size : 5*C + 400*n ≤ n^2 := by
    have := Nat.mul_le_mul_left n hn
    nlinarith
  rw [← Nat.cast_sum]
  have : 25 * (∑ i ∈ range n, (f i+1)) ≤ n^2 := by
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one]
    omega
  exact_mod_cast this

/-- It suffices to prove one joint moment bound, allowing the two
statistics to trade off at different sampling times. -/
theorem joint (transform : H1) (test : ∀ d : ℤ,
    let R := fun (i : ℕ) =>
      let v := y 0 d (i+1)
      let s : ℤ := if 0 < v then 1 else -1
      ((Ico 1 |v|).filter fun k => ¬∃ j ≤ i, y 0 d j = s*k).card
    let T := fun (i : ℕ) =>
      if y 0 d (i+1) < 0 then
        let c := ((i/4 : ℕ):ℤ)
        ((Ioc 0 c).filter fun k => ¬∃ j ≤ i, y 0 d j = k).card +
          ((range (i+1)).filter fun j => x 0 d i + c < x 0 d j).card
      else 0
    ∃ M : ℕ, ∀ a k : ℕ, 17 ≤ a → a ≤ 32 → M ≤ a*2^k →
      1200 * (∑ i ∈ range (a*2^k), (max (R i) (T i))^2) ≤ (a*2^k)^3) :
    OMA.R_oeis_a257882_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro d
  let R := fun (i : ℕ) =>
      let v := y 0 d (i+1)
      let s : ℤ := if 0 < v then 1 else -1
      ((Ico 1 |v|).filter fun k => ¬∃ j ≤ i, y 0 d j = s*k).card
  let T := fun (i : ℕ) =>
      if y 0 d (i+1) < 0 then
        let c := ((i/4 : ℕ):ℤ)
        ((Ioc 0 c).filter fun k => ¬∃ j ≤ i, y 0 d j = k).card +
          ((range (i+1)).filter fun j => x 0 d i + c < x 0 d j).card
      else 0
  let m := fun i => max (R i) (T i)
  obtain ⟨C,hC⟩ := transform m (test d)
  let f := fun i => 10*m i - (i+1)
  refine ⟨C+405,fun n hn => ⟨fun i => f i + 1, allowance f C n hn (hC n),?_⟩⟩
  intro i _ s hs b hb free W hits
  have cap : W.card ≤ m i := local_bound d i s b hs free hb hits
  change 10 * W.card ≤ i + (10*m i-(i+1)+1)
  omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a257882_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro transform rank tail
  apply joint transform
  intro d
  let R := fun (i : ℕ) =>
      let v := y 0 d (i+1)
      let s : ℤ := if 0 < v then 1 else -1
      ((Ico 1 |v|).filter fun k => ¬∃ j ≤ i, y 0 d j = s*k).card
  let T := fun (i : ℕ) =>
      if y 0 d (i+1) < 0 then
        let c := ((i/4 : ℕ):ℤ)
        ((Ioc 0 c).filter fun k => ¬∃ j ≤ i, y 0 d j = k).card +
          ((range (i+1)).filter fun j => x 0 d i + c < x 0 d j).card
      else 0
  obtain ⟨A,hA⟩ := rank d
  obtain ⟨B,hB⟩ := tail d
  refine ⟨max A B,fun a k lo hi hn => ?_⟩
  exact combine R T _ (hA a k lo hi (by omega)) (hB a k lo hi (by omega))

end OMA.R_oeis_a257882_R1_H1_R1_H1_R1_H3_R1_H2_R1
