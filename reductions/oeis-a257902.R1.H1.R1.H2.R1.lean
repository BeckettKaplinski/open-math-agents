import OMAReductions.R_oeis_a257902_R1_H1_R1
import Mathlib

-- Credit: @kumagi
namespace OMA.R_oeis_a257902_R1_H1_R1_H2_R1
open OMA.S_oeis_a257902
open OMA.R_oeis_a257902_R1 (spec x_succ x_pos y_ne_zero y_inj)
open Finset

-- Source: https://oeis.org/A257902
-- We use @perturbedmuffin's spec in the first reduction.
-- The finite seed test in the negative branch notes by @MonMothma1ABY
-- motivated the mask representation and the uniformity lemma.
-- This adapts my mask calculation in #423595 to arbitrary positive
-- starts, together with a one-move shift as in #423539.

/-- A sharp uniform bound, with no restrictions on the sizes of the seeds. -/
def H1 : Prop := ∀ a d : ℕ, 1 ≤ a → ∀ z : ℕ, 1 ≤ z → z ≤ 32 →
    ∃ j ≤ 68, y a d j = (z:ℤ)

/-- One finite square test per further target. -/
def H2 : Prop := ∀ z : ℕ, 32 < z → ∃ n : ℕ, ∀ a d : ℕ, 1 ≤ a →
    a ≤ 2*n+1 → d ≤ 2*n+3 → ∃ j ≤ (if a = 1 then n else n+1), y a d j = (z:ℤ)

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

lemma nonneg (a : ℕ) (d : ℤ) (i : ℕ) : 0 ≤ x a d i := by
  cases i with
  | zero => exact Int.natCast_nonneg _
  | succ i => exact (x_pos a d i).le

lemma blocked (a : ℕ) (d : ℤ) (i v : ℕ) (hv : (v:ℤ) < x a d (i+1)) :
    v = 0 ∨ (∃ j ≤ i, x a d j = v) ∨ (∃ j ≤ i, y a d j = v - x a d i) := by
  by_contra! bad
  have h := (spec a d i).2 (v - x a d i) (by omega) bad.2.2
    (fun j hj => by rw [add_sub_cancel]; exact bad.2.1 j hj)
  rw [x_succ] at hv
  omega

lemma after (a : ℕ) (d : ℤ) (i : ℕ) : x a d (i+1) ≤ 2*((i:ℤ)+1)+1 := by
  let S := range (i+1)
  have inc : range (x a d (i+1)).toNat ⊆ insert 0
      (S.image (fun j => (x a d j).toNat) ∪ S.image (fun j => (x a d i + y a d j).toNat)) := by
    intro v hv
    have := mem_range.mp hv
    rcases blocked a d i v (by omega) with z|⟨j,hj,e⟩|⟨j,hj,e⟩
    · exact mem_insert.mpr (Or.inl z)
    · exact mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨j,mem_range.mpr (by omega),by omega⟩))
    · exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨j,mem_range.mpr (by omega),by omega⟩))
  have h := (card_le_card inc).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) 1))
  unfold S at h
  simp only [card_range] at h
  omega

lemma height (a : ℕ) (d : ℤ) (n : ℕ) : x a d n ≤ max (a:ℤ) (2*n+1) := by
  cases n with
  | zero => exact le_max_left _ _
  | succ i =>
    have := after a d i
    omega

lemma translated (D B u v : ℕ) (hu : u ≤ B) :
    (D*2^u / 2^B).testBit v = D.testBit (B-u+v) := by
  have eq : D*2^u / 2^B = D >>> (B-u) := by
    rw [Nat.shiftRight_eq_div_pow,show 2^B = 2^u * 2^(B-u) by rw [← pow_add, Nat.add_sub_of_le hu],
      ← Nat.div_div_eq_div_mul,Nat.mul_div_cancel _ (by positivity)]
  rw [eq,Nat.testBit_shiftRight]

lemma advance (a : ℕ) (d : ℤ) (i B A D : ℕ) (size : max a (2*i+1) ≤ B)
    (ax : ∀ t : ℕ, A.testBit t = true ↔ ∃ j ≤ i, x a d j = t)
    (dy : ∀ t : ℕ, D.testBit t = true ↔ ∃ j ≤ i, y a d j = (t:ℤ) - B) :
    let F := 2^0 ||| (A ||| (D*2^(x a d i).toNat / 2^B))
    ((F ^^^ (F+1))+1)/2 = 2^(x a d (i+1)).toNat := by
  intro F
  let v := (x a d (i+1)).toNat
  have u0 := nonneg a d i
  have uB := height a d i
  have v0 := x_pos a d i
  have tv : (v:ℤ) = x a d (i+1) := Int.toNat_of_nonneg v0.le
  have landing (t : ℕ) : F.testBit t = true ↔
      t = 0 ∨ (∃ j ≤ i, x a d j = t) ∨ (∃ j ≤ i, y a d j = t - x a d i) := by
    unfold F
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm (a := 0),
      Nat.testBit_or, Bool.or_eq_true, translated _ _ _ _ (by omega),ax,dy,
      show (↑(B-(x a d i).toNat+t):ℤ)-B = t - x a d i by omega]
  have clear : F.testBit v = false := by
    rw [← Bool.not_eq_true,landing]
    obtain ⟨_,fresh,unused⟩ := (spec a d i).1
    rintro (e|⟨j,hj,e⟩|⟨j,hj,e⟩)
    · omega
    · exact unused j hj (e.trans tv)
    · apply fresh j hj
      rw [x_succ] at tv
      omega
  have all : ∀ t < v, F.testBit t = true := fun t ht => (landing t).mpr (blocked a d i t (by omega))
  rw [first_zero v F clear all, pow_succ, Nat.mul_div_cancel _ (by decide)]

/-- Exact simulation on a bounded prefix. Bit t of D represents
the signed difference t-B, including the initial seed. -/
theorem simulate (B : ℕ) :
    let run := fun (a d n : ℕ) => Nat.rec (motive := fun _ => ℕ × ℕ × ℕ)
      (2^a,2^a,2^(B+d))
      (fun _ p =>
        let u := p.1
        let A := p.2.1
        let D := p.2.2
        let F := 2^0 ||| (A ||| (D*u / 2^B))
        let v := ((F ^^^ (F+1))+1)/2
        (v,A ||| v,D ||| (2^B*v/u))) n
    ∀ a d n : ℕ, max a (2*n+1) ≤ B →
      (run a d n).1 = 2^(x a d n).toNat ∧
      (∀ t : ℕ, (run a d n).2.1.testBit t = true ↔ ∃ j ≤ n, x a d j = t) ∧
      (∀ t : ℕ, (run a d n).2.2.testBit t = true ↔ ∃ j ≤ n, y a d j = (t:ℤ)-B) := by
  intro run a d n
  induction n with
  | zero =>
    intro _
    change 2^a = 2^(x a d 0).toNat ∧
      (∀ t : ℕ, (2^a:ℕ).testBit t = true ↔ ∃ j ≤ 0, x a d j = t) ∧
      (∀ t : ℕ, (2^(B+d):ℕ).testBit t = true ↔ ∃ j ≤ 0, y a d j = (t:ℤ)-B)
    rw [show x a d 0 = a from rfl]
    refine ⟨rfl,?_,?_⟩
    · intro t
      rw [Nat.testBit_two_pow,decide_eq_true_eq]
      simp [show x a d 0 = a from rfl,eq_comm]
    · intro t
      rw [Nat.testBit_two_pow,decide_eq_true_eq]
      simp only [Nat.le_zero, exists_eq_left,show y a d 0 = d from rfl]
      omega
  | succ i ih =>
    intro size
    obtain ⟨u,ax,dy⟩ := ih (by omega)
    let p := run a d i
    let F := 2^0 ||| (p.2.1 ||| (p.2.2*p.1 / 2^B))
    let V := ((F ^^^ (F+1))+1)/2
    have v : V = 2^(x a d (i+1)).toNat := by
      unfold V F p
      rw [u]
      exact advance a d i B _ _ (by omega) ax dy
    have u0 := nonneg a d i
    have ub := height a d i
    have v0 := x_pos a d i
    have delta := x_succ a d i
    have next : run a d (i+1) =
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

/-- Until a positive seed d is itself selected by the reference
walk, forbidding it does not alter any move. -/
lemma shadow (a d : ℕ) (N : ℕ) (avoid : ∀ j ≤ N, y a 0 j ≠ d) :
    ∀ j ≤ N, x a d j = x a 0 j ∧ (0 < j → y a d j = y a 0 j) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    cases j with
    | zero => exact ⟨rfl,by omega⟩
    | succ i =>
      have prev (k) (hk : k ≤ i) := ih k (by omega) (by omega)
      have cur := (prev i le_rfl).1
      obtain ⟨⟨ld,dd,xd⟩,bd⟩ := spec a d i
      obtain ⟨⟨lz,dz,xz⟩,bz⟩ := spec a 0 i
      have eq : y a d (i+1) = y a 0 (i+1) := by
        apply le_antisymm
        · apply bd _ (by omega)
          · intro k hk
            by_cases h : k = 0
            · subst k
              exact (avoid _ hj).symm
            rw [(prev k hk).2 (by omega)]
            exact dz k hk
          · intro k hk
            rw [cur,← x_succ,(prev k hk).1]
            exact xz k hk
        · apply bz _ (by omega)
          · intro k hk
            by_cases h : k = 0
            · subst k
              exact (y_ne_zero a d i).symm
            rw [← (prev k hk).2 (by omega)]
            exact dd k hk
          · intro k hk
            rw [← cur,← x_succ,← (prev k hk).1]
            exact xd k hk
      exact ⟨by rw [x_succ,x_succ a 0,eq,cur],fun _ => eq⟩

/-- The last inequality in a row controls *all* d above 37, by
shadowing d = 0. For a = 1, reserve one move for a possible shift. -/
lemma rectangle (lo count : ℕ) :
    let B := 137
    let run := fun (a d n : ℕ) => Nat.rec (motive := fun _ => ℕ × ℕ × ℕ)
      (2^a,2^a,2^(B+d))
      (fun _ p =>
        let u := p.1
        let A := p.2.1
        let D := p.2.2
        let F := 2^0 ||| (A ||| (D*u / 2^B))
        let v := ((F ^^^ (F+1))+1)/2
        (v,A ||| v,D ||| (2^B*v/u))) n
    let test := fun a =>
      let n := if a = 1 then 67 else 68
      let mask := fun d => (run a d n).2.2
      (List.range 38).all (fun d => decide ((mask d >>> (B+1)) % 2^32 = 2^32-1)) &&
        decide (mask 0 < 2^(B+38))
    (List.range' lo count).all test = true →
    ∀ a : ℕ, a ≤ 135 → lo ≤ a → a < lo + count →
    ∀ d z : ℕ, 1 ≤ z → z ≤ 32 → ∃ j ≤ (if a = 1 then 67 else 68), y a d j = (z:ℤ) := by
  intro B run test ok a ha low high d z hz h
  have row := List.all_eq_true.mp ok a (List.mem_range'_1.mpr ⟨low,high⟩)
  let n := if a = 1 then 67 else 68
  let mask := fun d => (run a d n).2.2
  have size : max a (2*n+1) ≤ B := by unfold n B; split <;> omega
  have bits (r t : ℕ) : (mask r).testBit t = true ↔ ∃ j ≤ n, y a r j = (t:ℤ)-B :=
    (simulate B a r n size).2.2 t
  obtain ⟨band,ceiling⟩ := Bool.and_eq_true_iff.mp row
  have hit (r : ℕ) (hr : r < 38) : ∃ j ≤ n, y a r j = (z:ℤ) := by
    have e : (mask r >>> (B+1)) % 2^32 = 2^32-1 :=
      of_decide_eq_true (List.all_eq_true.mp band r (List.mem_range.mpr hr))
    have t := congrArg (fun q : ℕ => q.testBit (z-1)) e
    rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,
      decide_eq_true (show z-1 < 32 by omega), Bool.true_and,bits,
      show (↑(B+1+(z-1)):ℤ)-B = z by omega] at t
    exact t
  by_cases small : d < 38
  · exact hit d small
  have upper : mask 0 < 2^(B+38) := of_decide_eq_true ceiling
  have avoid : ∀ j ≤ n, y a 0 j ≠ d := by
    intro j hj eq
    have no := Nat.testBit_lt_two_pow (lt_of_lt_of_le upper
      (Nat.pow_le_pow_right (by decide : 2 > 0) (show B+38 ≤ B+d by omega)))
    have yes := (bits 0 (B+d)).mpr ⟨j,hj,by rw [Nat.cast_zero]; omega⟩
    exact Bool.false_ne_true (no.symm.trans yes)
  obtain ⟨j,hj,e⟩ := hit 0 (by decide)
  rw [Nat.cast_zero] at e
  have pos : 0 < j := by
    by_contra! hj'
    have : y a 0 j = 0 := by rw [show j=0 by omega]; rfl
    omega
  exact ⟨j,hj,((shadow a d n avoid j hj).2 pos).trans e⟩

set_option maxHeartbeats 2000000 in
lemma rows1 (a : ℕ) (ha : a ≤ 135) (h : 1 ≤ a) (k : a ≤ 9) :
    ∀ d z : ℕ, 1 ≤ z → z ≤ 32 → ∃ j ≤ (if a = 1 then 67 else 68), y a d j = (z:ℤ) :=
  rectangle 1 9 (by decide +kernel) a ha h (by omega)

set_option maxHeartbeats 2000000 in
lemma rows10 (a : ℕ) (ha : a ≤ 135) (h : 10 ≤ a) (k : a ≤ 18) :
    ∀ d z : ℕ, 1 ≤ z → z ≤ 32 → ∃ j ≤ (if a = 1 then 67 else 68), y a d j = (z:ℤ) :=
  rectangle 10 9 (by decide +kernel) a ha h (by omega)

set_option maxHeartbeats 2000000 in
lemma rows19 (a : ℕ) (ha : a ≤ 135) (h : 19 ≤ a) (k : a ≤ 27) :
    ∀ d z : ℕ, 1 ≤ z → z ≤ 32 → ∃ j ≤ (if a = 1 then 67 else 68), y a d j = (z:ℤ) :=
  rectangle 19 9 (by decide +kernel) a ha h (by omega)

set_option maxHeartbeats 2000000 in
lemma rows28 (a : ℕ) (ha : a ≤ 135) (h : 28 ≤ a) (k : a ≤ 36) :
    ∀ d z : ℕ, 1 ≤ z → z ≤ 32 → ∃ j ≤ (if a = 1 then 67 else 68), y a d j = (z:ℤ) :=
  rectangle 28 9 (by decide +kernel) a ha h (by omega)

set_option maxHeartbeats 2000000 in
lemma rows37 (a : ℕ) (ha : a ≤ 135) (h : 37 ≤ a) (k : a ≤ 45) :
    ∀ d z : ℕ, 1 ≤ z → z ≤ 32 → ∃ j ≤ (if a = 1 then 67 else 68), y a d j = (z:ℤ) :=
  rectangle 37 9 (by decide +kernel) a ha h (by omega)

set_option maxHeartbeats 2000000 in
lemma rows46 (a : ℕ) (ha : a ≤ 135) (h : 46 ≤ a) (k : a ≤ 54) :
    ∀ d z : ℕ, 1 ≤ z → z ≤ 32 → ∃ j ≤ (if a = 1 then 67 else 68), y a d j = (z:ℤ) :=
  rectangle 46 9 (by decide +kernel) a ha h (by omega)

set_option maxHeartbeats 2000000 in
lemma rows55 (a : ℕ) (ha : a ≤ 135) (h : 55 ≤ a) (k : a ≤ 63) :
    ∀ d z : ℕ, 1 ≤ z → z ≤ 32 → ∃ j ≤ (if a = 1 then 67 else 68), y a d j = (z:ℤ) :=
  rectangle 55 9 (by decide +kernel) a ha h (by omega)

set_option maxHeartbeats 2000000 in
lemma rows64 (a : ℕ) (ha : a ≤ 135) (h : 64 ≤ a) (k : a ≤ 72) :
    ∀ d z : ℕ, 1 ≤ z → z ≤ 32 → ∃ j ≤ (if a = 1 then 67 else 68), y a d j = (z:ℤ) :=
  rectangle 64 9 (by decide +kernel) a ha h (by omega)

set_option maxHeartbeats 2000000 in
lemma rows73 (a : ℕ) (ha : a ≤ 135) (h : 73 ≤ a) (k : a ≤ 81) :
    ∀ d z : ℕ, 1 ≤ z → z ≤ 32 → ∃ j ≤ (if a = 1 then 67 else 68), y a d j = (z:ℤ) :=
  rectangle 73 9 (by decide +kernel) a ha h (by omega)

set_option maxHeartbeats 2000000 in
lemma rows82 (a : ℕ) (ha : a ≤ 135) (h : 82 ≤ a) (k : a ≤ 90) :
    ∀ d z : ℕ, 1 ≤ z → z ≤ 32 → ∃ j ≤ (if a = 1 then 67 else 68), y a d j = (z:ℤ) :=
  rectangle 82 9 (by decide +kernel) a ha h (by omega)

set_option maxHeartbeats 2000000 in
lemma rows91 (a : ℕ) (ha : a ≤ 135) (h : 91 ≤ a) (k : a ≤ 99) :
    ∀ d z : ℕ, 1 ≤ z → z ≤ 32 → ∃ j ≤ (if a = 1 then 67 else 68), y a d j = (z:ℤ) :=
  rectangle 91 9 (by decide +kernel) a ha h (by omega)

set_option maxHeartbeats 2000000 in
lemma rows100 (a : ℕ) (ha : a ≤ 135) (h : 100 ≤ a) (k : a ≤ 108) :
    ∀ d z : ℕ, 1 ≤ z → z ≤ 32 → ∃ j ≤ (if a = 1 then 67 else 68), y a d j = (z:ℤ) :=
  rectangle 100 9 (by decide +kernel) a ha h (by omega)

set_option maxHeartbeats 2000000 in
lemma rows109 (a : ℕ) (ha : a ≤ 135) (h : 109 ≤ a) (k : a ≤ 117) :
    ∀ d z : ℕ, 1 ≤ z → z ≤ 32 → ∃ j ≤ (if a = 1 then 67 else 68), y a d j = (z:ℤ) :=
  rectangle 109 9 (by decide +kernel) a ha h (by omega)

set_option maxHeartbeats 2000000 in
lemma rows118 (a : ℕ) (ha : a ≤ 135) (h : 118 ≤ a) (k : a ≤ 126) :
    ∀ d z : ℕ, 1 ≤ z → z ≤ 32 → ∃ j ≤ (if a = 1 then 67 else 68), y a d j = (z:ℤ) :=
  rectangle 118 9 (by decide +kernel) a ha h (by omega)

set_option maxHeartbeats 2000000 in
lemma rows127 (a : ℕ) (ha : a ≤ 135) (h : 127 ≤ a) (_k : a ≤ 135) :
    ∀ d z : ℕ, 1 ≤ z → z ≤ 32 → ∃ j ≤ (if a = 1 then 67 else 68), y a d j = (z:ℤ) :=
  rectangle 127 9 (by decide +kernel) a ha h (by omega)

lemma first (a d : ℕ) (ha : 1 < a) :
    x a d 1 = 1 ∧ y a d 1 = 1-(a:ℤ) := by
  obtain ⟨⟨lo,_,_⟩,best⟩ := spec a d 0
  have x0 : x a d 0 = a := rfl
  have y0 : y a d 0 = d := rfl
  have h := best (1-(a:ℤ)) (by omega)
    (fun j hj => by rw [show j=0 by omega]; omega)
    (fun j hj => by rw [show j=0 by omega]; omega)
  have step := x_succ a d 0
  simp only [Nat.zero_add] at lo h step
  omega

/-- A large initial position contributes exactly one extra move
through this horizon. Its two extra forbidden values cannot intervene. -/
lemma shift (a d n : ℕ) (ha : 2*n+1 < a) :
    ∀ j ≤ n, x a d (j+1) = x 1 d j ∧ (0 < j → y a d (j+1) = y 1 d j) := by
  obtain ⟨start,drop⟩ := first a d (by omega)
  have bound (k) (hk : k ≤ n) : x 1 d k < (a:ℤ) := by
    have h := height 1 d k
    rw [Nat.cast_one] at h
    omega
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    cases j with
    | zero => exact ⟨start,by omega⟩
    | succ i =>
      have prev (k) (hk : k ≤ i) := ih k (by omega) (by omega)
      have cur := (prev i le_rfl).1
      obtain ⟨⟨la,da,xa⟩,ba⟩ := spec a d (i+1)
      obtain ⟨⟨lz,dz,xz⟩,bz⟩ := spec 1 d i
      have eq : y a d (i+1+1) = y 1 d (i+1) := by
        apply le_antisymm
        · apply ba _ (by omega)
          · rintro (_|k) hk
            · exact dz 0 (by omega)
            by_cases h : k = 0
            · rw [h, drop]
              have := bound i (by omega)
              omega
            rw [(prev k (by omega)).2 (by omega)]
            exact dz k (by omega)
          · rw [cur,← x_succ]
            rintro (_|k) hk
            · exact (bound _ hj).ne'
            rw [(prev k (by omega)).1]
            exact xz k (by omega)
        · apply bz _ (by omega)
          · intro k hk
            by_cases h : k = 0
            · subst k
              exact da 0 (by omega)
            rw [← (prev k hk).2 (by omega)]
            exact da (k+1) (by omega)
          · intro k hk
            rw [← cur,← x_succ,← (prev k hk).1]
            exact xa (k+1) (by omega)
      exact ⟨by rw [x_succ,x_succ 1 d,eq,cur],fun _ => eq⟩

lemma from_one (a d n z : ℕ) (ha : 2*n+1 < a) (hz : 0 < z) :
    (∃ j ≤ n+1, y a d j = (z:ℤ)) ↔ (∃ j ≤ n, y 1 d j = (z:ℤ)) := by
  constructor
  · rintro ⟨(_|j),hj,h⟩
    · exact ⟨0,by omega,h⟩
    by_cases p : j = 0
    · subst j
      have h' := (first a d (by omega)).2
      rw [Nat.zero_add] at h
      omega
    exact ⟨j,by omega,((shift a d n ha j (by omega)).2 (by omega)).symm.trans h⟩
  · rintro ⟨j,hj,h⟩
    by_cases p : j = 0
    · subst j
      exact ⟨0,by omega,h⟩
    exact ⟨j+1,by omega,((shift a d n ha j hj).2 (by omega)).trans h⟩

lemma high (a d n : ℕ) (hd : 2*n+1 < d) :
    ∀ j ≤ n, y a 0 j ≠ d := by
  intro j hj
  cases j with
  | zero => change (0:ℤ) ≠ ↑d; omega
  | succ i =>
    have h := after a 0 i
    rw [x_succ] at h
    have := nonneg a 0 i
    omega

/-- A finite test for the exact uniform deadline n+1. The row for
position 1 must finish by n since it also models arbitrarily large starts. -/
theorem window (n z : ℕ) (hz : 0 < z) :
    (∀ a d : ℕ, 1 ≤ a → ∃ j ≤ n+1, y a d j = (z:ℤ)) ↔
    (∀ a d : ℕ, 1 ≤ a → a ≤ 2*n+1 → d ≤ 2*n+3 →
      ∃ j ≤ (if a = 1 then n else n+1), y a d j = (z:ℤ)) := by
  constructor
  · intro all a d ha _ _
    split
    · subst a
      exact (from_one (2*n+2) d n z (by omega) hz).mp (all _ _ (by omega))
    exact all a d ha
  · intro test a d ha
    have row (c : ℕ) (hc : 1 ≤ c) (lc : c ≤ 2*n+1) :
        ∃ j ≤ (if c = 1 then n else n+1), y c d j = (z:ℤ) := by
      by_cases small : d ≤ 2*n+3
      · exact test c d hc lc small
      obtain ⟨j,hj,e⟩ := test c 0 hc lc (by omega)
      rw [Nat.cast_zero] at e
      have pos : 0 < j := by
        by_contra! bad
        have : y c 0 j = 0 := by rw [show j=0 by omega]; rfl
        omega
      have mv := shadow c d (n+1) (high c d (n+1) (by omega))
      exact ⟨j,hj,((mv j (by split at hj <;> omega)).2 pos).trans e⟩
    by_cases small : a ≤ 2*n+1
    · obtain ⟨j,hj,e⟩ := row a ha small
      exact ⟨j,by split at hj <;> omega,e⟩
    exact (from_one a d n z (by omega) hz).mpr (row 1 le_rfl (by omega))

lemma early : ¬ ∃ j ≤ 67, y 82 22 j = 32 := by
  have check :
    let B := 137
    let run := fun (a d n : ℕ) => Nat.rec (motive := fun _ => ℕ × ℕ × ℕ)
      (2^a,2^a,2^(B+d))
      (fun _ p =>
        let u := p.1
        let A := p.2.1
        let D := p.2.2
        let F := 2^0 ||| (A ||| (D*u / 2^B))
        let v := ((F ^^^ (F+1))+1)/2
        (v,A ||| v,D ||| (2^B*v/u))) n
    (run 82 22 67).2.2.testBit 169 = false := by decide +kernel
  have test := (simulate 137 82 22 67 (by decide)).2.2 169
  rintro ⟨j,hj,e⟩
  exact Bool.false_ne_true (check.symm.trans (test.mpr ⟨j,hj,by norm_num;exact e⟩))

/-- Pointwise occurrence implies a deadline uniform in both seeds.
This also shows that requiring a successful finite window for each
target does not impose an extra growth assumption. -/
theorem uniform (z : ℕ) (hz : 0 < z)
    (pointwise : ∀ a d : ℕ, 1 ≤ a → ∃ j, y a d j = (z:ℤ)) :
    ∃ n : ℕ, ∀ a d : ℕ, 1 ≤ a → ∃ j ≤ n+1, y a d j = (z:ℤ) := by
  have each (a : ℕ) : ∃ m : ℕ, 1 ≤ a → ∀ d : ℕ, ∃ j ≤ m, y a d j = (z:ℤ) := by
    by_cases ha : 1 ≤ a
    · have runs (d : ℕ) := pointwise a d ha
      choose f hf using runs
      let k := f 0
      let S := range (2*k+2)
      refine ⟨S.sup f,fun _ d => ?_⟩
      by_cases small : d ≤ 2*k+1
      · exact ⟨f d,le_sup (f := f) (show d ∈ S from mem_range.mpr (by omega)),hf d⟩
      have hit : y a 0 k = (z:ℤ) := by simpa only [Nat.cast_zero] using hf 0
      have pos : 0 < k := by
        by_contra! bad
        have : y a 0 k = 0 := by rw [show k=0 by omega]; rfl
        omega
      have mv := (shadow a d k (high a d k (by omega)) k le_rfl).2 pos
      exact ⟨k,le_sup (f := f) (show 0 ∈ S from mem_range.mpr (by omega)),mv.trans hit⟩
    exact ⟨0, fun h => (ha h).elim⟩
  choose m hm using each
  let T := range (2*m 1+2)
  refine ⟨T.sup m,?_⟩
  intro a d ha
  by_cases small : a ≤ 2*m 1+1
  · obtain ⟨j,hj,e⟩ := hm a ha d
    have := le_sup (f := m) (show a ∈ T from mem_range.mpr (by omega))
    exact ⟨j,by omega,e⟩
  obtain ⟨j,hj,e⟩ := (from_one a d (m 1) z (by omega) hz).mpr (hm 1 le_rfl d)
  have := le_sup (f := m) (show 1 ∈ T from mem_range.mpr (by omega))
  exact ⟨j,by omega,e⟩

theorem first32 : H1 := by
  intro a d ha z hz top
  apply (window 67 z hz).mpr _ a d ha
  intro c r hc h _
  change c ≤ 135 at h
  by_cases h0 : c ≤ 9
  · exact rows1 c h (by omega) h0 r z hz top
  by_cases h1 : c ≤ 18
  · exact rows10 c h (by omega) h1 r z hz top
  by_cases h2 : c ≤ 27
  · exact rows19 c h (by omega) h2 r z hz top
  by_cases h3 : c ≤ 36
  · exact rows28 c h (by omega) h3 r z hz top
  by_cases h4 : c ≤ 45
  · exact rows37 c h (by omega) h4 r z hz top
  by_cases h5 : c ≤ 54
  · exact rows46 c h (by omega) h5 r z hz top
  by_cases h6 : c ≤ 63
  · exact rows55 c h (by omega) h6 r z hz top
  by_cases h7 : c ≤ 72
  · exact rows64 c h (by omega) h7 r z hz top
  by_cases h8 : c ≤ 81
  · exact rows73 c h (by omega) h8 r z hz top
  by_cases h9 : c ≤ 90
  · exact rows82 c h (by omega) h9 r z hz top
  by_cases h10 : c ≤ 99
  · exact rows91 c h (by omega) h10 r z hz top
  by_cases h11 : c ≤ 108
  · exact rows100 c h (by omega) h11 r z hz top
  by_cases h12 : c ≤ 117
  · exact rows109 c h (by omega) h12 r z hz top
  by_cases h13 : c ≤ 126
  · exact rows118 c h (by omega) h13 r z hz top
  exact rows127 c h (by omega) h r z hz top

theorem sharp (j : ℕ) : y 82 22 j = 32 ↔ j = 68 := by
  obtain ⟨m,hm,e⟩ := first32 82 22 (by decide) 32 (by decide) (by decide)
  have eq : m = 68 := by
    by_contra bad
    exact early ⟨m,by omega,e⟩
  subst m
  exact ⟨fun h => y_inj 82 22 (h.trans e.symm),fun h => h.symm ▸ e⟩

theorem main : H1 → H2 → OMA.R_oeis_a257902_R1_H1_R1.H2 := by
  intro small large a d ha _ hd z hz
  have hit : ∃ j, y (↑a.toNat) (↑d.toNat) j = (z.toNat:ℤ) := by
    by_cases h : z.toNat ≤ 32
    · obtain ⟨j,_,e⟩ := small a.toNat d.toNat (by omega) z.toNat (by omega) h
      exact ⟨j,e⟩
    obtain ⟨n,rows⟩ := large z.toNat (by omega)
    obtain ⟨j,_,e⟩ := (window n z.toNat (by omega)).mpr rows a.toNat d.toNat (by omega)
    exact ⟨j,e⟩
  rwa [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hd, Int.toNat_of_nonneg hz.le] at hit

end OMA.R_oeis_a257902_R1_H1_R1_H2_R1
