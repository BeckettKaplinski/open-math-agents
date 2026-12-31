import OMAReductions.R_oeis_a257902_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @kumagi
namespace OMA.R_oeis_a257902_R1_H1_R1_H1_R1_H2_R1_H2_R1
open OMA.S_oeis_a257902
open OMA.R_oeis_a257902_R1 (spec x_succ x_pos y_ne_zero y_inj x_inj)
open Finset

-- Source: https://oeis.org/A257902
-- We use @perturbedmuffin's spec in the first reduction.
-- Adapted my bit mask simulation from #423595, adding a gap counter
-- for the inversion question in @Zihanbubu's #403281.
open scoped Classical

/-- The small gaps are certified by exact replay below. -/
def H1 : Prop := ∀ z : ℕ, 1 ≤ z → z < 256 →
    3 * ((range (3*z)).filter fun i => ∃ j < i, x 0 0 j = x 0 0 i + (z:ℤ)).card ≤ z

/-- At each scale there are only 256 comparisons. The statistics
use excursions of size at least g, with no exact-gap condition.
A single cut c must work for all gaps between g and h.
P and Q allow exceptional highs and lows to be charged once
instead of distorting many prefix maxima or suffix minima. -/
def H2 : Prop := ∀ k a : ℕ, 256 ≤ a → a < 512 →
    let g := a * 2^k
    let h := (a+1)*2^k-1
    let I := range (3*h)
    ∃ (c : ℤ) (P Q : Finset ℕ),
      let U := I.filter fun j => j ∈ P ∨ x 0 0 j ≤ c ∧
        ∃ i ∈ I, i ∉ Q ∧ j < i ∧ x 0 0 i + g ≤ x 0 0 j
      let L := I.filter fun i => i ∈ Q ∨ c < x 0 0 i + h ∧
        ∃ j < i, j ∉ P ∧ x 0 0 i + g ≤ x 0 0 j
      3 * (U.card + L.card) ≤ g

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
theorem simulate (B z : ℕ) :
    let run := fun (d n : ℕ) => Nat.rec (motive := fun _ => ℕ × ℕ × ℕ × ℕ)
      (1,1,2^(B+d),0)
      (fun _ p =>
        let u := p.1
        let A := p.2.1
        let D := p.2.2.1
        let F := A ||| (D*u / 2^B)
        let v := ((F ^^^ (F+1))+1)/2
        (v,A ||| v,D ||| (2^B*v/u),p.2.2.2 + A/(v*2^z)%2)) n
    ∀ d n : ℕ, 2*n ≤ B →
      (run d n).1 = 2^(x 0 d n).toNat ∧
      (∀ t : ℕ, (run d n).2.1.testBit t = true ↔ ∃ j ≤ n, x 0 d j = t) ∧
      (∀ t : ℕ, (run d n).2.2.1.testBit t = true ↔ ∃ j ≤ n, y 0 d j = (t:ℤ)-B) ∧
      (run d n).2.2.2 =
        ((range (n+1)).filter fun i => ∃ j < i, x 0 d j = x 0 d i + (z:ℤ)).card := by
  intro run d n
  induction n with
  | zero =>
    intro _
    change 1 = 2^(x 0 d 0).toNat ∧
      (∀ t : ℕ, (2^0:ℕ).testBit t = true ↔ ∃ j ≤ 0, x 0 d j = t) ∧
      (∀ t : ℕ, (2^(B+d):ℕ).testBit t = true ↔ ∃ j ≤ 0, y 0 d j = (t:ℤ)-B) ∧
      0 = ((range 1).filter fun i => ∃ j < i, x 0 d j = x 0 d i + (z:ℤ)).card
    rw [show x 0 d 0 = 0 from rfl]
    refine ⟨rfl,?_,?_,?_⟩
    · intro t
      rw [Nat.testBit_two_pow,decide_eq_true_eq]
      simp [show x 0 d 0 = 0 from rfl,eq_comm]
    · intro t
      rw [Nat.testBit_two_pow,decide_eq_true_eq]
      simp only [Nat.le_zero, exists_eq_left,show y 0 d 0 = d from rfl]
      omega
    · simp [range_one, filter_singleton]
  | succ i ih =>
    intro size
    obtain ⟨u,ax,dy,cnt⟩ := ih (by omega)
    let p := run d i
    let F := p.2.1 ||| (p.2.2.1*p.1 / 2^B)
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
        (V,p.2.1 ||| V,p.2.2.1 ||| (2^B*V/p.1),p.2.2.2 + p.2.1/(V*2^z)%2) := rfl
    rw [next]
    refine ⟨v,?_,?_,?_⟩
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
      change (p.2.2.1 ||| (2^B*V/p.1)).testBit t = true ↔ _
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
    · let R := fun l => ∃ j < l, x 0 d j = x 0 d l + (z:ℤ)
      have old : R (i+1) ↔ p.2.1/(V*2^z)%2 = 1 := by
        have atBit := ax ((x 0 d (i+1)).toNat + z)
        rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq] at atBit
        rw [v,← pow_add,atBit]
        constructor
        · rintro ⟨j,hj,e⟩
          exact ⟨j,by omega,by omega⟩
        · rintro ⟨j,hj,e⟩
          exact ⟨j,by omega,by omega⟩
      have fresh : i+1 ∉ (range (i+1)).filter R := by simp
      change p.2.2.2 + p.2.1/(V*2^z)%2 = ((range (i+1+1)).filter R).card
      rw [range_add_one,filter_insert,cnt]
      by_cases yes : R (i+1)
      · rw [if_pos yes,card_insert_of_notMem fresh,old.mp yes]
      · rw [if_neg yes,show p.2.1/(V*2^z)%2 = 0 by
          have h := mt old.mpr yes
          omega, add_zero]

lemma batch (lo count : ℕ) :
    let check := fun (z : ℕ) =>
      let B := 6*z
      let run := fun (d n : ℕ) => Nat.rec (motive := fun _ => ℕ × ℕ × ℕ × ℕ)
        (1,1,2^(B+d),0)
        (fun _ p =>
          let u := p.1
          let A := p.2.1
          let D := p.2.2.1
          let F := A ||| (D*u / 2^B)
          let v := ((F ^^^ (F+1))+1)/2
          (v,A ||| v,D ||| (2^B*v/u),p.2.2.2 + A/(v*2^z)%2)) n
      decide (45 * (run 0 (3*z-1)).2.2.2 ≤ 14*z)
    (List.range' lo count).all check = true →
    ∀ z : ℕ, 1 ≤ z → lo ≤ z → z < lo+count →
      45 * ((range (3*z)).filter fun i => ∃ j < i, x 0 0 j = x 0 0 i + (z:ℤ)).card ≤ 14*z := by
  intro check ok z hz hl hu
  have e := List.all_eq_true.mp ok z (List.mem_range'_1.mpr ⟨hl,hu⟩)
  unfold check at e
  have h := of_decide_eq_true e
  have cnt := (simulate (6*z) z 0 (3*z-1) (by omega)).2.2.2
  rw [cnt, Nat.cast_zero,show 3*z-1+1=3*z by omega] at h
  exact h

lemma exact_count (z r : ℕ) :
    let B := 6*z
    let run := fun (d n : ℕ) => Nat.rec (motive := fun _ => ℕ × ℕ × ℕ × ℕ)
      (1,1,2^(B+d),0)
      (fun _ p =>
        let u := p.1
        let A := p.2.1
        let D := p.2.2.1
        let F := A ||| (D*u / 2^B)
        let v := ((F ^^^ (F+1))+1)/2
        (v,A ||| v,D ||| (2^B*v/u),p.2.2.2 + A/(v*2^z)%2)) n
    0 < z → (run 0 (3*z-1)).2.2.2 = r →
    ((range (3*z)).filter fun i => ∃ j < i, x 0 0 j = x 0 0 i + (z:ℤ)).card = r := by
  intro B run hz h
  have cnt := (simulate B z 0 (3*z-1) (by unfold B; omega)).2.2.2
  unfold run at h
  rw [cnt, Nat.cast_zero, show 3*z-1+1=3*z by omega] at h
  exact h

theorem sharp45 : ((range (3*45)).filter fun i => ∃ j < i,
    x 0 0 j = x 0 0 i + ((45:ℕ):ℤ)).card = 14 :=
  exact_count 45 14 (by decide) (by decide +kernel)

set_option maxHeartbeats 3500000 in
theorem small_tail (z : ℕ) (hz : 4 ≤ z) (hlt : z < 256) :
    45 * ((range (3*z)).filter fun i => ∃ j < i, x 0 0 j = x 0 0 i + (z:ℤ)).card ≤ 14*z := by
  by_cases h0 : z < 32
  · exact batch 4 28 (by decide +kernel) z (by omega) (by omega) (by omega)
  by_cases h1 : z < 64
  · exact batch 32 32 (by decide +kernel) z (by omega) (by omega) (by omega)
  by_cases h2 : z < 96
  · exact batch 64 32 (by decide +kernel) z (by omega) (by omega) (by omega)
  by_cases h3 : z < 128
  · exact batch 96 32 (by decide +kernel) z (by omega) (by omega) (by omega)
  by_cases h4 : z < 160
  · exact batch 128 32 (by decide +kernel) z (by omega) (by omega) (by omega)
  by_cases h5 : z < 192
  · exact batch 160 32 (by decide +kernel) z (by omega) (by omega) (by omega)
  by_cases h6 : z < 224
  · exact batch 192 32 (by decide +kernel) z (by omega) (by omega) (by omega)
  exact batch 224 32 (by decide +kernel) z (by omega) (by omega) (by omega)

theorem small : H1 := by
  intro z hz lt
  by_cases tiny : z < 4
  · interval_cases z
    · rw [exact_count 1 0 (by decide) (by decide +kernel)]
      decide
    · rw [exact_count 2 0 (by decide) (by decide +kernel)]
      decide
    · rw [exact_count 3 1 (by decide) (by decide +kernel)]
  have := small_tail z (by omega) lt
  omega

/-- The same two counts bound every exact gap in the whole band.
The upper endpoint is used for a pair below the cut, and the lower
endpoint for a pair above it. Within each class a fixed gap makes
the charging injective. -/
theorem cut_bound (f : ℕ → ℤ) (inj : Function.Injective f) (N M : ℕ) (len : N ≤ M)
    (g z h : ℕ) (lo : g ≤ z) (hi : z ≤ h) (c : ℤ) (P Q : Finset ℕ) :
    let U := (range M).filter fun j => j ∈ P ∨ f j ≤ c ∧
      ∃ i ∈ range M, i ∉ Q ∧ j < i ∧ f i + g ≤ f j
    let L := (range M).filter fun i => i ∈ Q ∨ c < f i + h ∧
      ∃ j < i, j ∉ P ∧ f i + g ≤ f j
    ((range N).filter fun i => ∃ j < i, f j = f i + (z:ℤ)).card ≤ U.card + L.card := by
  intro U L
  let E := (range N).filter fun i => ∃ j < i, f j = f i + (z:ℤ)
  have sub : E.image f ⊆ U.image (fun j => f j - z) ∪ L.image f := by
    intro v hv
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hv
    obtain ⟨hn,j,lt,e⟩ := mem_filter.mp hi'
    have := mem_range.mp hn
    have im : i ∈ range M := mem_range.mpr (by omega)
    have jm : j ∈ range M := mem_range.mpr (by omega)
    by_cases exc : j ∈ P
    · exact mem_union_left _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨jm,Or.inl exc⟩,by omega⟩)
    by_cases exl : i ∈ Q
    · exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨im,Or.inl exl⟩,rfl⟩)
    by_cases low : f j ≤ c
    · apply mem_union_left
      refine mem_image.mpr ⟨j,?_,by omega⟩
      exact mem_filter.mpr ⟨jm,Or.inr ⟨low,i,im,exl,lt,by omega⟩⟩
    · apply mem_union_right
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨im,Or.inr ⟨by omega,j,lt,exc,by omega⟩⟩,rfl⟩
  have count := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))
  rwa [card_image_of_injective _ inj] at count

/-- Keep the leading nine binary digits of z. The omitted low k
bits generate one complete interval of 2^k gaps. -/
lemma locate (z : ℕ) (hz : 256 ≤ z) :
    ∃ k a : ℕ, 256 ≤ a ∧ a < 512 ∧ a*2^k ≤ z ∧ z ≤ (a+1)*2^k-1 := by
  let k := z.log2 - 8
  let a := z / 2^k
  have pos : 0 < 2^k := by positivity
  have lg : 8 ≤ z.log2 := (Nat.le_log2 (by omega)).mpr hz
  have eq : z.log2 = 8+k := by unfold k; omega
  have low := Nat.log2_self_le (show z ≠ 0 by omega)
  have high := Nat.lt_log2_self (n := z)
  rw [eq, pow_add] at low
  rw [show z.log2+1=9+k by omega,pow_add] at high
  refine ⟨k,a,(Nat.le_div_iff_mul_le pos).mpr low,(Nat.div_lt_iff_lt_mul pos).mpr high,
    Nat.div_mul_le_self _ _,?_⟩
  have step : z < (a+1)*2^k := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self a)
  omega

theorem main : H1 → H2 → OMA.R_oeis_a257902_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro small test z hz
  have pos : 1 ≤ z.toNat := by omega
  rw [← Int.toNat_of_nonneg hz.le]
  simp only [Int.toNat_natCast]
  by_cases short : z.toNat < 256
  · exact small _ pos short
  obtain ⟨k,a,ha,top,lo,hi⟩ := locate z.toNat (by omega)
  obtain ⟨c,P,Q,budget⟩ := test k a ha top
  have count := cut_bound (x 0 0) (x_inj 0 0) (3*z.toNat) (3*((a+1)*2^k-1))
    (Nat.mul_le_mul_left 3 hi) _ _ _ lo hi c P Q
  exact (Nat.mul_le_mul_left 3 count).trans (budget.trans lo)

end OMA.R_oeis_a257902_R1_H1_R1_H1_R1_H2_R1_H2_R1
