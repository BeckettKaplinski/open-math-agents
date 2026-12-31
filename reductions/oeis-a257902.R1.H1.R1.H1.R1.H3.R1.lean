import OMAReductions.R_oeis_a257902_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @kumagi
namespace OMA.R_oeis_a257902_R1_H1_R1_H1_R1_H3_R1
open OMA.S_oeis_a257902
open OMA.R_oeis_a257902_R1 (spec x_succ x_pos y_ne_zero y_inj x_inj)
open Finset

-- Source: https://oeis.org/A257902
-- We use @perturbedmuffin's spec in the first reduction.
-- Adapted my bit mask simulation from #423595. The first divergence
-- argument comes from @Zihanbubu in #391449.
open scoped Pointwise Classical

/-- Prefix and low-target part of the transfer, for every seed. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → ∀ d z : ℤ, 0 ≤ d → 0 < z →
    (n < 208 ∧ z ≤ y 0 0 n ∨ 208 ≤ n ∧ z ≤ 105) →
    ∃ k : ℕ, 7*k ≤ 9*n ∧ y 0 d k = z

/-- One upper envelope on the reference run. -/
def H2 : Prop := ∀ n : ℕ, 208 ≤ n → y 0 0 n ≤ 9*(↑(n/16):ℤ)

/-- A single interval comparison per seed and scale. The comparison
is between long ascent origins and the total population in a shifted
interval. A candidate for [l,r) in experiments is [18m,26m). -/
def H3 : Prop := ∀ m : ℕ, 12 ≤ m → ∀ d : ℕ, d ≤ 64*m → ∃ l r : ℤ,
    ((range (32*m)).filter fun i =>
      l + 8*m ≤ x 0 d i ∧ x 0 d i < r + 9*m).card <
    ((range (32*m)).filter fun i =>
      l ≤ x 0 d i ∧ x 0 d i < r ∧ 9*(m:ℤ) < y 0 d (i+1)).card

/-- Incrementing a mask flips exactly the bits through its first zero. -/
lemma first_zero (v F : ℕ) (clear : F.testBit v = false)
    (low : ∀ i < v, F.testBit i = true) :
    (F ^^^ (F+1)) + 1 = 2^(v+1) := by
  induction v generalizing F with
  | zero =>
    have h : F % 2 = 0 := by simp [Nat.testBit_zero] at clear; omega
    have q : (F ^^^ (F+1))/2 = 0 := by
      rw [Nat.xor_div_two, show (F+1)/2 = F/2 by omega, Nat.xor_self]
    have p : (F ^^^ (F+1)) % 2 = 1 := by
      change (F ^^^ (F+1)) % 2^1 = 1
      rw [Nat.xor_mod_two_pow,pow_one,h,show (F+1)%2=1 by omega]
      rfl
    norm_num
    omega
  | succ v ih =>
    have h : F % 2 = 1 := by simpa [Nat.testBit_zero] using low 0 (by omega)
    rw [Nat.testBit_succ] at clear
    specialize ih (F/2) clear (fun i hi => by
      rw [← Nat.testBit_succ]
      exact low _ (by omega))
    have q : (F ^^^ (F+1))/2 = F/2 ^^^ (F/2+1) := by
      rw [Nat.xor_div_two, show (F+1)/2 = F/2+1 by omega]
    have p : (F ^^^ (F+1)) % 2 = 1 := by
      change (F ^^^ (F+1)) % 2^1 = 1
      rw [Nat.xor_mod_two_pow,pow_one,h,show (F+1)%2=0 by omega]
      rfl
    rw [pow_succ]
    omega

lemma nonneg (d : ℤ) (i : ℕ) : 0 ≤ x 0 d i := by
  cases i with
  | zero => exact le_rfl
  | succ i => exact (x_pos 0 d i).le

/-- Every nonnegative vertex below the destination is old or is
the translate of a previously used displacement. -/
lemma blocked (d : ℤ) (i : ℕ) (v : ℕ) (hv : (v:ℤ) < x 0 d (i+1)) :
    (∃ j ≤ i, x 0 d j = v) ∨ (∃ j ≤ i, y 0 d j = v - x 0 d i) := by
  by_cases z : v = 0
  · exact Or.inl ⟨0,Nat.zero_le _,by rw [z]; rfl⟩
  by_contra! bad
  have h := (spec 0 d i).2 (v - x 0 d i) (by omega) bad.2
    (fun j hj => by rw [add_sub_cancel]; exact bad.1 j hj)
  rw [x_succ] at hv
  omega

lemma height (d : ℤ) (n : ℕ) : x 0 d n ≤ 2*(n:ℤ) := by
  cases n with
  | zero => change (0:ℤ) ≤ 2*↑(0:ℕ); simp
  | succ i =>
    let S := range (i+1)
    have inc : range (x 0 d (i+1)).toNat ⊆
        S.image (fun j => (x 0 d j).toNat) ∪ S.image (fun j => (x 0 d i + y 0 d j).toNat) := by
      intro v hv
      have := mem_range.mp hv
      rcases blocked d i v (by omega) with ⟨j,hj,e⟩|⟨j,hj,e⟩
      · exact mem_union_left _ (mem_image.mpr ⟨j,mem_range.mpr (by omega),by omega⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨j,mem_range.mpr (by omega),by omega⟩)
    have h := (card_le_card inc).trans ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le card_image_le))
    unfold S at h
    simp only [card_range] at h
    omega

lemma translated (D B u v : ℕ) (hu : u ≤ B) :
    (D*2^u / 2^B).testBit v = D.testBit (B-u+v) := by
  have eq : D*2^u / 2^B = D >>> (B-u) := by
    rw [Nat.shiftRight_eq_div_pow,show 2^B = 2^u * 2^(B-u) by rw [← pow_add, Nat.add_sub_of_le hu],
      ← Nat.div_div_eq_div_mul,Nat.mul_div_cancel _ (by positivity)]
  rw [eq,Nat.testBit_shiftRight]

lemma advance (d : ℤ) (i B A D : ℕ) (size : 2*i ≤ B)
    (ax : ∀ t : ℕ, A.testBit t = true ↔ ∃ j ≤ i, x 0 d j = t)
    (dy : ∀ t : ℕ, D.testBit t = true ↔ ∃ j ≤ i, y 0 d j = (t:ℤ) - B) :
    let F := A ||| (D*2^(x 0 d i).toNat / 2^B)
    ((F ^^^ (F+1))+1)/2 = 2^(x 0 d (i+1)).toNat := by
  intro F
  let v := (x 0 d (i+1)).toNat
  have u0 := nonneg d i
  have uB := height d i
  have v0 := x_pos 0 d i
  have tv : (v:ℤ) = x 0 d (i+1) := Int.toNat_of_nonneg v0.le
  have landing (t : ℕ) : F.testBit t = true ↔
      (∃ j ≤ i, x 0 d j = t) ∨ (∃ j ≤ i, y 0 d j = t - x 0 d i) := by
    unfold F
    rw [Nat.testBit_or, Bool.or_eq_true, translated _ _ _ _ (by omega),ax,dy,
      show (↑(B-(x 0 d i).toNat+t):ℤ)-B = t - x 0 d i by omega]
  have clear : F.testBit v = false := by
    rw [← Bool.not_eq_true,landing]
    obtain ⟨_,fresh,unused⟩ := (spec 0 d i).1
    rintro (⟨j,hj,e⟩|⟨j,hj,e⟩)
    · exact unused j hj (e.trans tv)
    · apply fresh j hj
      rw [x_succ] at tv
      omega
  have all : ∀ t < v, F.testBit t = true := fun t ht => (landing t).mpr (blocked d i t (by omega))
  rw [first_zero v F clear all, pow_succ, Nat.mul_div_cancel _ (by decide)]

/-- Exact simulation on a bounded prefix. Bit t of D represents
the signed difference t-B, including the initial seed. -/
theorem simulate (B : ℕ) :
    let run := fun (d n : ℕ) => Nat.rec (motive := fun _ => ℕ × ℕ × ℕ)
      (1,1,2^(B+d))
      (fun _ p =>
        let u := p.1
        let A := p.2.1
        let D := p.2.2
        let F := A ||| (D*u / 2^B)
        let v := ((F ^^^ (F+1))+1)/2
        (v,A ||| v,D ||| (2^B*v/u))) n
    ∀ d n : ℕ, 2*n ≤ B →
      (run d n).1 = 2^(x 0 d n).toNat ∧
      (∀ t : ℕ, (run d n).2.1.testBit t = true ↔ ∃ j ≤ n, x 0 d j = t) ∧
      (∀ t : ℕ, (run d n).2.2.testBit t = true ↔ ∃ j ≤ n, y 0 d j = (t:ℤ)-B) := by
  intro run d n
  induction n with
  | zero =>
    intro _
    change 1 = 2^(x 0 d 0).toNat ∧
      (∀ t : ℕ, (2^0:ℕ).testBit t = true ↔ ∃ j ≤ 0, x 0 d j = t) ∧
      (∀ t : ℕ, (2^(B+d):ℕ).testBit t = true ↔ ∃ j ≤ 0, y 0 d j = (t:ℤ)-B)
    rw [show x 0 d 0 = 0 from rfl]
    refine ⟨rfl,?_,?_⟩
    · intro t
      rw [Nat.testBit_two_pow,decide_eq_true_eq]
      simp [show x 0 d 0 = 0 from rfl,eq_comm]
    · intro t
      rw [Nat.testBit_two_pow,decide_eq_true_eq]
      simp only [Nat.le_zero, exists_eq_left,show y 0 d 0 = d from rfl]
      omega
  | succ i ih =>
    intro size
    obtain ⟨u,ax,dy⟩ := ih (by omega)
    let p := run d i
    let F := p.2.1 ||| (p.2.2*p.1 / 2^B)
    let V := ((F ^^^ (F+1))+1)/2
    have v : V = 2^(x 0 d (i+1)).toNat := by
      unfold V F p
      rw [u]
      exact advance d i B _ _ (by omega) ax dy
    have u0 := nonneg d i
    have ub := height d i
    have v0 := x_pos 0 d i
    have delta := x_succ 0 d i
    have next : run d (i+1) =
        (V,p.2.1 ||| V,p.2.2 ||| (2^B*V/p.1)) := rfl
    rw [next]
    refine ⟨v,?_,?_⟩
    · intro t
      change (p.2.1 ||| V).testBit t = true ↔ _
      rw [Nat.testBit_or,Bool.or_eq_true, v, Nat.testBit_two_pow,decide_eq_true_eq,ax]
      constructor
      · rintro (⟨j,hj,e⟩|e)
        · exact ⟨j,by omega,e⟩
        exact ⟨i+1,le_rfl,by omega⟩
      · rintro ⟨j,hj,e⟩
        by_cases h : j = i+1
        · right; subst j; omega
        exact Or.inl ⟨j,by omega,e⟩
    · intro t
      change (p.2.2 ||| (2^B*V/p.1)).testBit t = true ↔ _
      rw [Nat.testBit_or,Bool.or_eq_true, v,u,← pow_add,Nat.pow_div (by omega) (by decide),
        Nat.testBit_two_pow,decide_eq_true_eq,dy]
      constructor
      · rintro (⟨j,hj,e⟩|e)
        · exact ⟨j,by omega,e⟩
        exact ⟨i+1,le_rfl,by omega⟩
      · rintro ⟨j,hj,e⟩
        by_cases h : j = i+1
        · right; subst j; omega
        exact Or.inl ⟨j,by omega,e⟩

lemma ceiling (n L : ℕ) :
    let B := 2*n
    let run := fun (d n : ℕ) => Nat.rec (motive := fun _ => ℕ × ℕ × ℕ)
      (1,1,2^(B+d))
      (fun _ p =>
        let u := p.1
        let A := p.2.1
        let D := p.2.2
        let F := A ||| (D*u / 2^B)
        let v := ((F ^^^ (F+1))+1)/2
        (v,A ||| v,D ||| (2^B*v/u))) n
    (run 0 n).2.2 < 2^(B+L+1) → ∀ j ≤ n, y 0 0 j ≤ (L:ℤ) := by
  intro B run bound j hj
  have bits : ∀ t : ℕ, (run 0 n).2.2.testBit t = true ↔ ∃ j ≤ n, y 0 0 j = (t:ℤ)-B := by
    simpa only [Nat.cast_zero] using (simulate B 0 n le_rfl).2.2
  by_contra! bad
  let t := (y 0 0 j + B).toNat
  have yes := (bits t).mpr ⟨j,hj,by unfold t; omega⟩
  have no := Nat.testBit_lt_two_pow (lt_of_lt_of_le bound
    (Nat.pow_le_pow_right (by decide : 2 > 0) (show B+L+1 ≤ t by unfold t; omega)))
  exact Bool.false_ne_true (no.symm.trans yes)

/-- Once the reference walk is bounded above by L, every larger
seed takes the same moves. It suffices to verify masks for 0,...,L. -/
lemma certify (n L q : ℕ) (cap : ∀ j ≤ n, y 0 0 j ≤ (L:ℤ)) :
    let B := 2*n
    let run := fun (d n : ℕ) => Nat.rec (motive := fun _ => ℕ × ℕ × ℕ)
      (1,1,2^(B+d))
      (fun _ p =>
        let u := p.1
        let A := p.2.1
        let D := p.2.2
        let F := A ||| (D*u / 2^B)
        let v := ((F ^^^ (F+1))+1)/2
        (v,A ||| v,D ||| (2^B*v/u))) n
    (List.range (L+1)).all (fun d =>
      decide (((run d n).2.2 >>> (B+1)) % 2^q = 2^q-1)) = true →
    ∀ d z : ℤ, 0 ≤ d → 0 < z → z ≤ q → ∃ k ≤ n, y 0 d k = z := by
  intro B run ok d z hd hz hq
  have hit (r : ℕ) (hr : r ≤ L) : ∃ j ≤ n, y 0 r j = z := by
    have e : ((run r n).2.2 >>> (B+1)) % 2^q = 2^q-1 :=
      of_decide_eq_true (List.all_eq_true.mp ok r (List.mem_range.mpr (by omega)))
    have t := congrArg (fun a : ℕ => a.testBit (z.toNat-1)) e
    have bits : ∀ t : ℕ, (run r n).2.2.testBit t = true ↔ ∃ j ≤ n, y 0 r j = (t:ℤ)-B :=
      (simulate B r n le_rfl).2.2
    rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,
      decide_eq_true (show z.toNat-1 < q by omega),Bool.true_and,bits,
      show (↑(B+1+(z.toNat-1)):ℤ)-B = z by omega] at t
    exact t
  by_cases small : d ≤ L
  · simpa only [Int.toNat_of_nonneg hd] using hit d.toNat (by omega)
  obtain ⟨j,hj,e⟩ := hit 0 (by omega)
  rw [Nat.cast_zero] at e
  have pos : 0 < j := by
    by_contra! bad
    have : y 0 0 j = 0 := by rw [show j=0 by omega]; rfl
    omega
  have avoid : ∀ k : ℕ, 0 < k → k ≤ n → y 0 0 k ≠ d :=
    fun k _ hk => ne_of_lt ((cap _ hk).trans_lt (by omega))
  have same := (OMA.R_oeis_a257902_R1_H1_R1_H1_R1.first_split d n).mpr avoid
  exact ⟨j,hj,(same j pos hj).trans e⟩

set_option maxHeartbeats 2200000 in
lemma slab1 : (∀ j ≤ 1, y 0 0 j ≤ 1) ∧
    (∀ d z : ℤ, 0 ≤ d → 0 < z → z ≤ 1 → ∃ k ≤ 1, y 0 d k = z) :=
  ⟨ceiling 1 1 (by decide +kernel),
    certify 1 1 1 (ceiling 1 1 (by decide +kernel)) (by decide +kernel)⟩

set_option maxHeartbeats 2200000 in
lemma slab2 : (∀ j ≤ 3, y 0 0 j ≤ 2) ∧
    (∀ d z : ℤ, 0 ≤ d → 0 < z → z ≤ 2 → ∃ k ≤ 2, y 0 d k = z) :=
  ⟨ceiling 3 2 (by decide +kernel),
    certify 2 2 2 (ceiling 2 2 (by decide +kernel)) (by decide +kernel)⟩

set_option maxHeartbeats 2200000 in
lemma slab4 : (∀ j ≤ 6, y 0 0 j ≤ 4) ∧
    (∀ d z : ℤ, 0 ≤ d → 0 < z → z ≤ 4 → ∃ k ≤ 5, y 0 d k = z) :=
  ⟨ceiling 6 4 (by decide +kernel),
    certify 5 4 4 (ceiling 5 4 (by decide +kernel)) (by decide +kernel)⟩

set_option maxHeartbeats 2200000 in
lemma slab7 : (∀ j ≤ 10, y 0 0 j ≤ 6) ∧
    (∀ d z : ℤ, 0 ≤ d → 0 < z → z ≤ 6 → ∃ k ≤ 9, y 0 d k = z) :=
  ⟨ceiling 10 6 (by decide +kernel),
    certify 9 6 6 (ceiling 9 6 (by decide +kernel)) (by decide +kernel)⟩

set_option maxHeartbeats 2200000 in
lemma slab11 : (∀ j ≤ 12, y 0 0 j ≤ 7) ∧
    (∀ d z : ℤ, 0 ≤ d → 0 < z → z ≤ 7 → ∃ k ≤ 11, y 0 d k = z) :=
  ⟨ceiling 12 7 (by decide +kernel),
    certify 11 7 7 (ceiling 11 7 (by decide +kernel)) (by decide +kernel)⟩

set_option maxHeartbeats 2200000 in
lemma slab13 : (∀ j ≤ 16, y 0 0 j ≤ 9) ∧
    (∀ d z : ℤ, 0 ≤ d → 0 < z → z ≤ 9 → ∃ k ≤ 15, y 0 d k = z) :=
  ⟨ceiling 16 9 (by decide +kernel),
    certify 15 9 9 (ceiling 15 9 (by decide +kernel)) (by decide +kernel)⟩

set_option maxHeartbeats 2200000 in
lemma slab17 : (∀ j ≤ 20, y 0 0 j ≤ 11) ∧
    (∀ d z : ℤ, 0 ≤ d → 0 < z → z ≤ 11 → ∃ k ≤ 20, y 0 d k = z) :=
  ⟨ceiling 20 11 (by decide +kernel),
    certify 20 11 11 (ceiling 20 11 (by decide +kernel)) (by decide +kernel)⟩

set_option maxHeartbeats 2200000 in
lemma slab21 : (∀ j ≤ 28, y 0 0 j ≤ 15) ∧
    (∀ d z : ℤ, 0 ≤ d → 0 < z → z ≤ 15 → ∃ k ≤ 27, y 0 d k = z) :=
  ⟨ceiling 28 15 (by decide +kernel),
    certify 27 15 15 (ceiling 27 15 (by decide +kernel)) (by decide +kernel)⟩

set_option maxHeartbeats 2200000 in
lemma slab29 : (∀ j ≤ 36, y 0 0 j ≤ 19) ∧
    (∀ d z : ℤ, 0 ≤ d → 0 < z → z ≤ 19 → ∃ k ≤ 35, y 0 d k = z) :=
  ⟨ceiling 36 19 (by decide +kernel),
    certify 35 19 19 (ceiling 35 19 (by decide +kernel)) (by decide +kernel)⟩

set_option maxHeartbeats 2200000 in
lemma slab37 : (∀ j ≤ 48, y 0 0 j ≤ 25) ∧
    (∀ d z : ℤ, 0 ≤ d → 0 < z → z ≤ 25 → ∃ k ≤ 47, y 0 d k = z) :=
  ⟨ceiling 48 25 (by decide +kernel),
    certify 47 25 25 (ceiling 47 25 (by decide +kernel)) (by decide +kernel)⟩

set_option maxHeartbeats 2200000 in
lemma slab49 : (∀ j ≤ 63, y 0 0 j ≤ 33) ∧
    (∀ d z : ℤ, 0 ≤ d → 0 < z → z ≤ 33 → ∃ k ≤ 63, y 0 d k = z) :=
  ⟨ceiling 63 33 (by decide +kernel),
    certify 63 33 33 (ceiling 63 33 (by decide +kernel)) (by decide +kernel)⟩

set_option maxHeartbeats 2200000 in
lemma slab64 : (∀ j ≤ 81, y 0 0 j ≤ 42) ∧
    (∀ d z : ℤ, 0 ≤ d → 0 < z → z ≤ 42 → ∃ k ≤ 81, y 0 d k = z) :=
  ⟨ceiling 81 42 (by decide +kernel),
    certify 81 42 42 (ceiling 81 42 (by decide +kernel)) (by decide +kernel)⟩

set_option maxHeartbeats 2200000 in
lemma slab82 : (∀ j ≤ 102, y 0 0 j ≤ 53) ∧
    (∀ d z : ℤ, 0 ≤ d → 0 < z → z ≤ 53 → ∃ k ≤ 105, y 0 d k = z) :=
  ⟨ceiling 102 53 (by decide +kernel),
    certify 105 55 53 (ceiling 105 55 (by decide +kernel)) (by decide +kernel)⟩

set_option maxHeartbeats 2200000 in
lemma slab103 : (∀ j ≤ 130, y 0 0 j ≤ 67) ∧
    (∀ d z : ℤ, 0 ≤ d → 0 < z → z ≤ 67 → ∃ k ≤ 132, y 0 d k = z) :=
  ⟨ceiling 130 67 (by decide +kernel),
    certify 132 68 67 (ceiling 132 68 (by decide +kernel)) (by decide +kernel)⟩

set_option maxHeartbeats 2200000 in
lemma slab131 : (∀ j ≤ 164, y 0 0 j ≤ 84) ∧
    (∀ d z : ℤ, 0 ≤ d → 0 < z → z ≤ 84 → ∃ k ≤ 167, y 0 d k = z) :=
  ⟨ceiling 164 84 (by decide +kernel),
    certify 167 86 84 (ceiling 167 86 (by decide +kernel)) (by decide +kernel)⟩

set_option maxHeartbeats 2200000 in
lemma slab165 : (∀ j ≤ 207, y 0 0 j ≤ 105) ∧
    (∀ d z : ℤ, 0 ≤ d → 0 < z → z ≤ 105 → ∃ k ≤ 207, y 0 d k = z) :=
  ⟨ceiling 207 105 (by decide +kernel),
    certify 207 105 105 (ceiling 207 105 (by decide +kernel)) (by decide +kernel)⟩

set_option maxHeartbeats 1200000 in
theorem short_run : H1 := by
  intro n hn d z hd hz cond
  by_cases h1 : n ≤ 1
  · have := slab1.1 n h1
    obtain ⟨k,hk,e⟩ := slab1.2 d z hd hz (by omega)
    exact ⟨k,by omega,e⟩
  by_cases h2 : n ≤ 3
  · have := slab2.1 n h2
    obtain ⟨k,hk,e⟩ := slab2.2 d z hd hz (by omega)
    exact ⟨k,by omega,e⟩
  by_cases h4 : n ≤ 6
  · have := slab4.1 n h4
    obtain ⟨k,hk,e⟩ := slab4.2 d z hd hz (by omega)
    exact ⟨k,by omega,e⟩
  by_cases h7 : n ≤ 10
  · have := slab7.1 n h7
    obtain ⟨k,hk,e⟩ := slab7.2 d z hd hz (by omega)
    exact ⟨k,by omega,e⟩
  by_cases h11 : n ≤ 12
  · have := slab11.1 n h11
    obtain ⟨k,hk,e⟩ := slab11.2 d z hd hz (by omega)
    exact ⟨k,by omega,e⟩
  by_cases h13 : n ≤ 16
  · have := slab13.1 n h13
    obtain ⟨k,hk,e⟩ := slab13.2 d z hd hz (by omega)
    exact ⟨k,by omega,e⟩
  by_cases h17 : n ≤ 20
  · have := slab17.1 n h17
    obtain ⟨k,hk,e⟩ := slab17.2 d z hd hz (by omega)
    exact ⟨k,by omega,e⟩
  by_cases h21 : n ≤ 28
  · have := slab21.1 n h21
    obtain ⟨k,hk,e⟩ := slab21.2 d z hd hz (by omega)
    exact ⟨k,by omega,e⟩
  by_cases h29 : n ≤ 36
  · have := slab29.1 n h29
    obtain ⟨k,hk,e⟩ := slab29.2 d z hd hz (by omega)
    exact ⟨k,by omega,e⟩
  by_cases h37 : n ≤ 48
  · have := slab37.1 n h37
    obtain ⟨k,hk,e⟩ := slab37.2 d z hd hz (by omega)
    exact ⟨k,by omega,e⟩
  by_cases h49 : n ≤ 63
  · have := slab49.1 n h49
    obtain ⟨k,hk,e⟩ := slab49.2 d z hd hz (by omega)
    exact ⟨k,by omega,e⟩
  by_cases h64 : n ≤ 81
  · have := slab64.1 n h64
    obtain ⟨k,hk,e⟩ := slab64.2 d z hd hz (by omega)
    exact ⟨k,by omega,e⟩
  by_cases h82 : n ≤ 102
  · have := slab82.1 n h82
    obtain ⟨k,hk,e⟩ := slab82.2 d z hd hz (by omega)
    exact ⟨k,by omega,e⟩
  by_cases h103 : n ≤ 130
  · have := slab103.1 n h103
    obtain ⟨k,hk,e⟩ := slab103.2 d z hd hz (by omega)
    exact ⟨k,by omega,e⟩
  by_cases h131 : n ≤ 164
  · have := slab131.1 n h131
    obtain ⟨k,hk,e⟩ := slab131.2 d z hd hz (by omega)
    exact ⟨k,by omega,e⟩
  have bound : z ≤ 105 := by
    rcases cond with ⟨lt,ub⟩|⟨_,lt⟩
    · exact ub.trans (slab165.1 n (by omega))
    exact lt
  obtain ⟨k,hk,e⟩ := slab165.2 d z hd hz bound
  exact ⟨k,by omega,e⟩

lemma at_time (n d z : ℕ) :
    let B := 2*(n+1)
    let run := fun (d n : ℕ) => Nat.rec (motive := fun _ => ℕ × ℕ × ℕ)
      (1,1,2^(B+d))
      (fun _ p =>
        let u := p.1
        let A := p.2.1
        let D := p.2.2
        let F := A ||| (D*u / 2^B)
        let v := ((F ^^^ (F+1))+1)/2
        (v,A ||| v,D ||| (2^B*v/u))) n
    (run d (n+1)).2.2.testBit (B+z) = true →
    (run d n).2.2.testBit (B+z) = false → y 0 d (n+1) = (z:ℤ) := by
  intro B run yes no
  have hit : ∃ j ≤ n+1, y 0 d j = (↑(B+z):ℤ)-B :=
    ((simulate B d (n+1) le_rfl).2.2 (B+z)).mp yes
  obtain ⟨j,hj,e⟩ := hit
  have h : j = n+1 := by
    by_contra bad
    have k : (run d n).2.2.testBit (B+z) = true :=
      ((simulate B d n (by unfold B; omega)).2.2 (B+z)).mpr ⟨j,by omega,e⟩
    exact Bool.false_ne_true (no.symm.trans k)
  subst j
  omega

/-- Even for the triangular test itself, the factor 9/7 on the
initial range is attained. The earlier positive seed at j = 5
delays the reference move at n = 7 until index 9. -/
theorem sharp : y 0 0 5 = 4 ∧ y 0 0 7 = 6 ∧
    ∀ k : ℕ, y 0 (y 0 0 5) k = y 0 0 7 ↔ k = 9 := by
  have a : y 0 0 5 = 4 := at_time 4 0 4 (by decide +kernel) (by decide +kernel)
  have b : y 0 0 7 = 6 := at_time 6 0 6 (by decide +kernel) (by decide +kernel)
  have c : y 0 4 9 = 6 := at_time 8 4 6 (by decide +kernel) (by decide +kernel)
  refine ⟨a,b,fun k => ?_⟩
  rw [a,b]
  exact ⟨fun eq => y_inj 0 4 (eq.trans c.symm),fun eq => eq.symm ▸ c⟩

/-- For a set S of omitted differences in [p,q], each long ascent
from u forces every point of u+S to have been visited earlier.
The integer sumset bound then accounts for all holes at once. -/
theorem holes (d : ℤ) (N : ℕ) (l r p q : ℤ) (hp : 0 < p)
    (S : Finset ℤ) (hs : S.Nonempty)
    (band : ∀ z ∈ S, p ≤ z ∧ z ≤ q)
    (miss : ∀ z ∈ S, ∀ k ≤ N, y 0 d k ≠ z) :
    let O := (range N).filter fun i => l ≤ x 0 d i ∧ x 0 d i < r ∧ q < y 0 d (i+1)
    let T := (range N).filter fun i => l+p ≤ x 0 d i ∧ x 0 d i < r+q
    O.Nonempty → O.card + S.card - 1 ≤ T.card := by
  intro O T ho
  have inc : O.image (x 0 d) + S ⊆ T.image (x 0 d) := by
    intro v hv
    obtain ⟨u,hu,z,hz,rfl⟩ := mem_add.mp hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨rng,left,right,long⟩ := mem_filter.mp hi
    have lt := mem_range.mp rng
    obtain ⟨lo,up⟩ := band z hz
    have old : ∃ j ≤ i, x 0 d j = x 0 d i + z := by
      by_contra! fresh
      have := nonneg d i
      have best := (spec 0 d i).2 z (by omega) (fun j hj => miss z hz j (by omega)) fresh
      omega
    obtain ⟨j,hj,e⟩ := old
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,e⟩
  have h := (cauchy_davenport_add_of_linearOrder_isCancelAdd
    (ho.image (x 0 d)) hs).trans (card_le_card inc)
  rwa [card_image_of_injective _ (x_inj 0 d),card_image_of_injective _ (x_inj 0 d)] at h

theorem cover_band (h : H3) (m : ℕ) (hm : 12 ≤ m) (d z : ℤ) (hd : 0 ≤ d)
    (lo : 8*(m:ℤ) ≤ z) (hi : z ≤ 9*(m:ℤ)) : ∃ k ≤ 32*m, y 0 d k = z := by
  have small (t : ℕ) (ht : t ≤ 64*m) : ∃ k ≤ 32*m, y 0 t k = z := by
    obtain ⟨l,r,lt⟩ := h m hm t ht
    by_contra! miss
    have cost := holes t (32*m) l r (8*m) (9*m) (by omega) {z} (singleton_nonempty _)
      (by simpa using And.intro lo hi) (by simpa using miss)
    have count := cost (card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) lt))
    rw [card_singleton,Nat.add_sub_cancel] at count
    exact (not_lt_of_ge count) lt
  by_cases modest : d ≤ 64*(m:ℤ)
  · simpa only [Int.toNat_of_nonneg hd] using small d.toNat (by omega)
  obtain ⟨k,hk,eq⟩ := small 0 (by omega)
  rw [Nat.cast_zero] at eq
  have pos : 0 < k := by
    by_contra! bad
    have : y 0 0 k = 0 := by rw [show k=0 by omega]; rfl
    omega
  have avoid : ∀ j : ℕ, 0 < j → j ≤ 32*m → y 0 0 j ≠ d := by
    rintro (_|j) hj le
    · omega
    have ub := height 0 (j+1)
    rw [x_succ] at ub
    have := nonneg 0 j
    omega
  have same := (OMA.R_oeis_a257902_R1_H1_R1_H1_R1.first_split d (32*m)).mpr avoid
  exact ⟨k,hk,(same k pos hk).trans eq⟩

/-- Consecutive bands [8m,9m] overlap. Thus the interval comparison
alone, with the certified base case, yields a linear deadline for
every positive difference, independent of the seed. -/
theorem deadline (h : H3) (d z : ℤ) (hd : 0 ≤ d) (hz : 0 < z) :
    ∃ k ≤ max 207 (32*((z.toNat+8)/9)), y 0 d k = z := by
  by_cases small : z ≤ 105
  · obtain ⟨k,hk,e⟩ := slab165.2 d z hd hz small
    exact ⟨k,by omega,e⟩
  let m := (z.toNat+8)/9
  obtain ⟨k,hk,e⟩ := cover_band h m (by unfold m; omega) d z hd
    (by unfold m; omega) (by unfold m; omega)
  exact ⟨k,by unfold m at hk; omega,e⟩

theorem all_seeds (base : H1) (upper : H2) (h : H3) (n : ℕ) (hn : 0 < n)
    (d z : ℤ) (hd : 0 ≤ d) (hz : 0 < z) (le : z ≤ y 0 0 n) :
    ∃ k ≤ 2*n, y 0 d k = z := by
  by_cases init : n < 208 ∧ z ≤ y 0 0 n ∨ 208 ≤ n ∧ z ≤ 105
  · obtain ⟨k,hk,e⟩ := base n hn d z hd hz init
    exact ⟨k,by omega,e⟩
  have cap := upper n (by omega)
  let m := max 12 ((z.toNat+8)/9)
  obtain ⟨k,hk,e⟩ := cover_band h m (by unfold m; omega) d z hd
    (by unfold m; omega) (by unfold m; omega)
  exact ⟨k,by unfold m at hk; omega,e⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a257902_R1_H1_R1_H1_R1.H3 := by
  intro base upper h n j hj lt pos up
  exact all_seeds base upper h n (by omega) (y 0 0 j) (y 0 0 n) pos.le up le_rfl

end OMA.R_oeis_a257902_R1_H1_R1_H1_R1_H3_R1
