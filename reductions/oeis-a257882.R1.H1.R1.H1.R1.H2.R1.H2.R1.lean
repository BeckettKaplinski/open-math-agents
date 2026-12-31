import OMAReductions.R_oeis_a257882_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @kumagi
-- Source: https://oeis.org/A257882
-- Uses the Rule 1 injectivity and positivity lemmas of @Brean0
-- in the first reduction, and treats the two-scale question in #423441.
namespace OMA.R_oeis_a257882_R1_H1_R1_H1_R1_H2_R1_H2_R1
open OMA.S_oeis_a257882 Finset
open scoped Classical

/-- Two successive drops either use a missing short displacement
or give a large jump in one of the parity subsequences. -/
def H1 : Prop := ∀ (X Y : ℕ → ℤ), Function.Injective Y →
    (∀ i, X (i+1) = X i + Y (i+1)) → ∀ n : ℕ,
    let D := fun (N : ℕ) => (((range N).filter fun i =>
      Y (i+1) < 0 ∧ Y (i+2) < 0).card : ℤ)
    let H := ((Icc (1:ℤ) (2*(n:ℤ)/5)).filter fun q => ¬∃ j ≤ n, Y j = -q)
    16*(n:ℤ)^2 * (D (2*n) - D n - 2*H.card) ≤
      25 * ∑ i ∈ range (2*n), (X (i+2) - X i)^2

/-- Second moment of the non-seed moves at dyadic times. -/
def H2 : Prop := ∀ d : ℤ, ∃ K : ℕ, ∀ k ≥ K,
    let n : ℕ := 2^k
    10 * (∑ i ∈ range n, (y 0 d (i+1))^2) ≤ (n:ℤ)^3

/-- Missing negative moves at a single dyadic time. -/
def H3 : Prop := ∀ d : ℤ, ∃ K : ℕ, ∀ k ≥ K,
    let n : ℕ := 2^k
    1000 * ((Icc (1:ℤ) (2*(n:ℤ)/5)).filter fun q => ¬∃ j ≤ n, y 0 d j = -q).card ≤ n

/-- Quadratic variation along the even and odd positions. -/
def H4 : Prop := ∀ d : ℤ, ∃ K : ℕ, ∀ k ≥ K,
    let n : ℕ := 2^k
    1000 * (∑ i ∈ range n, (x 0 d (i+2) - x 0 d i)^2) ≤ (n:ℤ)^3

lemma large (X : ℕ → ℤ) (n : ℕ) :
    let G := (range (2*n)).filter fun i => 4*(n:ℤ) < 5*(X i - X (i+2))
    16*(n:ℤ)^2 * G.card ≤ 25 * ∑ i ∈ range (2*n), (X (i+2)-X i)^2 := by
  intro G
  have a : (∑ _i ∈ G, 16*(n:ℤ)^2) ≤ ∑ i ∈ G, 25*(X (i+2)-X i)^2 := by
    apply sum_le_sum
    intro i hi
    have h := (mem_filter.mp hi).2
    have w := mul_self_le_mul_self (show 0 ≤ 4*(n:ℤ) by positivity) h.le
    nlinarith
  have b : (∑ i ∈ G, (X (i+2)-X i)^2) ≤
      ∑ i ∈ range (2*n), (X (i+2)-X i)^2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  rw [sum_const, nsmul_eq_mul, ← mul_sum] at a
  nlinarith

theorem block : H1 := by
  intro X Y inj step n D H
  let P := fun i => Y (i+1) < 0 ∧ Y (i+2) < 0
  let G := (range (2*n)).filter fun i => 4*(n:ℤ) < 5*(X i - X (i+2))
  let S := fun (r : ℕ) => (range (2*n)).filter fun i =>
    n ≤ i ∧ Y (i+r+1) < 0 ∧ 5*(-Y (i+r+1)) ≤ 2*(n:ℤ)
  have small (r : ℕ) : (S r).card ≤ H.card := by
    apply card_le_card_of_injOn (fun i => -Y (i+r+1))
    · intro i hi
      obtain ⟨_,lo,neg,h⟩ := mem_filter.mp hi
      change -Y (i+r+1) ∈ H
      apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
      rintro ⟨j,hj,eq⟩
      have := inj (show Y j = Y (i+r+1) by omega)
      omega
    · intro i _ j _ he
      have := inj (neg_injective he)
      omega
  have sub : (range (2*n)).filter P ⊆
      ((range n).filter P ∪ S 0) ∪ (S 1 ∪ G) := by
    intro i hi
    obtain ⟨hi,neg,neg'⟩ := mem_filter.mp hi
    by_cases old : i < n
    · exact mem_union_left _ (mem_union_left _
        (mem_filter.mpr ⟨mem_range.mpr old,neg,neg'⟩))
    by_cases a : 5*(-Y (i+1)) ≤ 2*(n:ℤ)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,by omega,neg,a⟩))
    apply mem_union_right
    by_cases b : 5*(-Y (i+2)) ≤ 2*(n:ℤ)
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,by omega,neg',b⟩)
    apply mem_union_right
    refine mem_filter.mpr ⟨hi,?_⟩
    have e : X (i+2) = X (i+1)+Y (i+2) := step (i+1)
    have := step i
    omega
  have h := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
  have count : D (2*n) - D n - 2*H.card ≤ G.card := by
    have r := small 0
    have t := small 1
    unfold D
    unfold P at h
    omega
  exact (mul_le_mul_of_nonneg_left count (by positivity : 0 ≤ 16*(n:ℤ)^2)).trans (large X n)

/-- Distinct displacements cannot all have magnitude close to
3n/10. Count integer points in the two intervals for each sign. -/
lemma outside (f : ℕ → ℤ) (inj : Function.Injective f) (n : ℕ)
    (r : ℤ) (hr : 0 ≤ r) :
    let A := (range n).filter fun i => r ≤ |10*|f i| - 3*(n:ℤ)|
    5*(n:ℤ) ≤ 5*A.card + 2*r + 10 := by
  intro A
  let a := (3*(n:ℤ)-r+9)/10
  let b := (3*(n:ℤ)+r)/10
  let U := Icc a b ∪ Icc (-b) (-a)
  have sub : (range n).image f ⊆ A.image f ∪ U := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    by_cases h : r ≤ |10*|f i| - 3*(n:ℤ)|
    · exact mem_union_left _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,h⟩,rfl⟩)
    apply mem_union_right
    have := abs_lt.mp (not_le.mp h)
    unfold U a b
    rw [mem_union,mem_Icc,mem_Icc]
    rcases le_total 0 (f i) with pos|neg
    · rw [abs_of_nonneg pos] at this
      omega
    rw [abs_of_nonpos neg] at this
    omega
  have size := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le (card_union_le _ _)))
  rw [card_image_of_injective _ inj,card_range,Int.card_Icc,Int.card_Icc] at size
  unfold a b at size
  omega

lemma spread (f : ℕ → ℤ) (inj : Function.Injective f) (n : ℕ) (hn : 40 ≤ n) :
    (n:ℤ)^3 ≤ ∑ i ∈ range n, (10*|f i| - 3*(n:ℤ))^2 := by
  let z := fun i => 10*|f i| - 3*(n:ℤ)
  let A := fun r => (range n).filter fun i => r ≤ |z i|
  have one : 5*(n:ℤ) ≤ 5*(A n).card + 2*n + 10 :=
    outside f inj n n (by positivity)
  have two : 5*(n:ℤ) ≤ 5*(A (2*n)).card + 2*(2*n) + 10 :=
    outside f inj n (2*n) (by positivity)
  have cnt : (n:ℤ) ≤ (A n).card + 3*(A (2*n)).card := by omega
  have lb : (∑ i ∈ range n,
       ((if (n:ℤ) ≤ |z i| then (n:ℤ)^2 else 0) +
        (if 2*(n:ℤ) ≤ |z i| then 3*(n:ℤ)^2 else 0))) ≤
      ∑ i ∈ range n, (z i)^2 := by
    apply sum_le_sum
    intro i _
    have eq := sq_abs (z i)
    by_cases h : 2*(n:ℤ) ≤ |z i|
    · rw [if_pos (by omega : (n:ℤ) ≤ |z i|),if_pos h]
      nlinarith [mul_self_le_mul_self (by positivity) h]
    rw [if_neg h,add_zero]
    split
    · rename_i p
      nlinarith [mul_self_le_mul_self (by positivity) p]
    exact sq_nonneg _
  rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul] at lb
  change (n:ℤ)^3 ≤ ∑ i ∈ range n, (z i)^2
  apply le_trans _ lb
  have h := mul_le_mul_of_nonneg_right cnt (sq_nonneg (n:ℤ))
  unfold A at h
  linarith

/-- The final height is nonnegative, so downward travel is at
most half the total. Apply the square bound to the latter. -/
theorem travel (d : ℤ) (n : ℕ) (pos : 40 ≤ n)
    (energy : 10 * (∑ i ∈ range n, (y 0 d (i+1))^2) ≤ (n:ℤ)^3) :
    20 * (∑ i ∈ range n, max 0 (-y 0 d (i+1))) ≤ 3*(n:ℤ)^2 := by
  have total : 0 ≤ ∑ i ∈ range n, y 0 d (i+1) := by
    have eq : (fun i => y 0 d (i+1)) = fun i => x 0 d (i+1)-x 0 d i := by
      funext i
      rw [Kimberling.x_add,add_sub_cancel_left]
    rw [eq,sum_range_sub,show x 0 d 0 = 0 from rfl,sub_zero]
    exact (Kimberling.basics 0 d le_rfl).2.2.1 n
  have cost : (∑ i ∈ range n,
      (120*(n:ℤ)*max 0 (-y 0 d (i+1)) + 60*n*y 0 d (i+1) +
        (10*|y 0 d (i+1)| - 3*(n:ℤ))^2)) ≤
      ∑ i ∈ range n, (100*(y 0 d (i+1))^2 + 9*(n:ℤ)^2) := by
    apply sum_le_sum
    intro i _
    rcases le_total 0 (y 0 d (i+1)) with h|h
    · rw [max_eq_left (by omega),abs_of_nonneg h]
      exact le_of_eq (by ring)
    rw [max_eq_right (by omega),abs_of_nonpos h]
    exact le_of_eq (by ring)
  have s := spread (fun i => y 0 d (i+1))
    (fun i j h => Nat.succ.inj ((Kimberling.basics 0 d le_rfl).2.1 h)) n pos
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    sum_const,card_range,nsmul_eq_mul] at cost
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℤ) by omega)
  linarith only [energy,cost,s,mul_nonneg (Int.natCast_nonneg n) total]

lemma growth (cert : H1) (d : ℤ) (n : ℕ) (pos : 0 < n)
    (missing : 1000 * ((Icc (1:ℤ) (2*(n:ℤ)/5)).filter fun q => ¬∃ j ≤ n, y 0 d j = -q).card ≤ n)
    (parity : 1000 * (∑ i ∈ range (2*n), (x 0 d (i+2) - x 0 d i)^2)
      ≤ ((↑(2*n:ℕ):ℤ))^3) :
    let D := fun (N : ℕ) => (((range N).filter fun i =>
      y 0 d (i+1) < 0 ∧ y 0 d (i+2) < 0).card : ℤ)
    2000*(D (2*n) - D n) ≤ 29*(n:ℤ) := by
  intro D
  let H := ((Icc (1:ℤ) (2*(n:ℤ)/5)).filter fun q => ¬∃ j ≤ n, y 0 d j = -q)
  have b : 16*(n:ℤ)^2 * (D (2*n)-D n-2*H.card) ≤
      25 * ∑ i ∈ range (2*n), (x 0 d (i+2)-x 0 d i)^2 :=
    cert _ _ (Kimberling.basics 0 d le_rfl).2.1 (Kimberling.x_add 0 d) n
  have h : 1000*(H.card:ℤ) ≤ n := by change 1000*H.card ≤ n at missing; omega
  have p : 0 < (n:ℤ) := by omega
  push_cast at parity
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℤ)^2 by positivity)
  linarith only [parity,b,mul_le_mul_of_nonneg_left h (sq_nonneg (n:ℤ))]

/-- Iterating from any valid scale costs just an additive constant.
In particular the estimate does not assume regularity near the seed. -/
theorem dyadic (cert : H1) (holes : H3) (stride : H4) (d : ℤ) :
    let D := fun (N : ℕ) => (((range N).filter fun i =>
      y 0 d (i+1) < 0 ∧ y 0 d (i+2) < 0).card : ℤ)
    ∃ K C : ℕ, ∀ k ≥ K, 2000*D (2^k) ≤ 29*((2^k:ℕ):ℤ) + 2000*C := by
  intro D
  obtain ⟨L,l⟩ := holes d
  obtain ⟨R,r⟩ := stride d
  let K := max L R
  refine ⟨K,2^K,?_⟩
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    have h : D (2^K) ≤ ((2^K:ℕ):ℤ) := by
      unfold D
      exact Int.ofNat_le.mpr ((card_le_card (filter_subset _ _)).trans (card_range _).le)
    linarith [Int.natCast_nonneg (2^K)]
  | succ k hk ih =>
    have p : 2000*(D (2*2^k) - D (2^k)) ≤ 29*((2^k:ℕ):ℤ) := by
      have u := r (k+1) (by unfold K at hk; omega)
      dsimp only at u
      rw [pow_succ'] at u
      exact growth cert d _ (by positivity) (l k (by unfold K at hk; omega)) u
    rw [pow_succ']
    push_cast at *
    linarith

/-- All sufficiently late powers of two work simultaneously. -/
theorem eventual (cert : H1) (moves : H2) (holes : H3) (stride : H4) (d : ℤ) :
    let Q := fun n : ℕ => ∑ i ∈ range n, max 0 (-y 0 d (i+1))
    let D := fun (N : ℕ) => (((range N).filter fun i =>
      y 0 d (i+1) < 0 ∧ y 0 d (i+2) < 0).card : ℤ)
    ∃ J : ℕ, ∀ k ≥ J, let m : ℕ := 2^k
      8*Q (2*m) + 12*(m:ℤ)*(D (2*m) + D (4*m)) + 36*m ≤ 6*(m:ℤ)^2 := by
  intro Q D
  obtain ⟨K,C,h⟩ := dyadic cert holes stride d
  obtain ⟨L,l⟩ := moves d
  refine ⟨K+L+200*C+300,?_⟩
  intro k hk m
  have a := h (k+1) (by omega)
  have b := h (k+2) (by omega)
  have t := l (k+1) (by omega)
  dsimp only at t
  have e : 2^(k+1) = 2*m := pow_succ' 2 k
  have f : 2^(k+2) = 4*m := by rw [pow_succ',e]; ring
  rw [e] at a t
  rw [f] at b
  have p : 0 < m := by unfold m; positivity
  have q : 20*Q (2*m) ≤ 3*((↑(2*m:ℕ):ℤ))^2 :=
    travel d _ (by have : k < m := Nat.lt_two_pow_self; omega) t
  have big : 200*(C:ℤ)+300 ≤ (m:ℤ) := by
    have : k < m := Nat.lt_two_pow_self
    omega
  push_cast at a b q
  have bound : 2000*(D (2*m)+D (4*m)) + 6000 ≤ 194*(m:ℤ) := by linarith
  linarith only [q,mul_le_mul_of_nonneg_left bound (Int.natCast_nonneg m),sq_nonneg (m:ℤ)]

/-- A sharp lower benchmark for H2. The extremal nonzero
magnitudes are 1,1,2,2,... and parity accounts for the last one. -/
theorem packing (f : ℕ → ℤ) (inj : Function.Injective f)
    (nz : ∀ i, f i ≠ 0) (S : Finset ℕ) :
    let n := (S.card:ℤ)
    n*(n+1)*(n+2) + 3*(n+1)*(n%2) ≤ 12 * ∑ i ∈ S, (f i)^2 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · obtain ⟨i,hi,hm⟩ := S.exists_max_image (fun j => |f j|) h
      have sub : insert (0:ℤ) (S.image f) ⊆ Icc (-|f i|) |f i| := by
        intro v hv
        rcases mem_insert.mp hv with rfl|hv
        · exact mem_Icc.mpr ⟨by simp,abs_nonneg _⟩
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
        exact mem_Icc.mpr (abs_le.mp (hm j hj))
      have no : (0:ℤ) ∉ S.image f := by
        intro bad
        obtain ⟨j,_,e⟩ := mem_image.mp bad
        exact nz j e
      have size := card_le_card sub
      rw [card_insert_of_notMem no, card_image_of_injective _ inj, Int.card_Icc] at size
      have pos := abs_nonneg (f i)
      have r : (S.card:ℤ) + (S.card:ℤ)%2 ≤ 2*|f i| := by omega
      have b := mul_self_le_mul_self (by omega) r
      have prev := ih (S.erase i) (erase_ssubset hi)
      dsimp only at prev ⊢
      have e : ((S.erase i).card:ℤ) = S.card-1 := by
        have := card_erase_add_one hi
        omega
      rw [e] at prev
      rw [← sum_erase_add _ _ hi]
      have q : ((S.card:ℤ)-1)%2 = 1-(S.card:ℤ)%2 := by omega
      rw [q] at prev
      have eq := sq_abs (f i)
      have split : (S.card:ℤ)%2 = 0 ∨ (S.card:ℤ)%2 = 1 := by omega
      rcases split with a|a <;> rw [a] at b prev ⊢ <;> linarith only [b,prev,eq]
    · rw [not_nonempty_iff_eq_empty.mp h]
      simp

theorem minimum (d : ℤ) (n : ℕ) :
    (n:ℤ)*(n+1)*(n+2) + 3*(n+1)*((n:ℤ)%2) ≤
      12 * ∑ i ∈ range n, (y 0 d (i+1))^2 := by
  have facts := Kimberling.basics 0 d le_rfl
  have h := packing (fun i => y 0 d (i+1))
    (fun i j e => Nat.succ.inj (facts.2.1 e)) facts.2.2.2.2 (range n)
  rwa [card_range] at h

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a257882_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro cert moves holes stride d M
  obtain ⟨J,h⟩ := eventual cert moves holes stride d
  refine ⟨2^(M+J),?_,h (M+J) (by omega)⟩
  have := Nat.lt_two_pow_self (n := M+J)
  omega

end OMA.R_oeis_a257882_R1_H1_R1_H1_R1_H2_R1_H2_R1
