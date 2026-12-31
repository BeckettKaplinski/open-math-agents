import OMAReductions.R_oeis_a257902_R1_H2_R1
import Mathlib

-- Credit: @kumagi
namespace OMA.R_oeis_a257902_R1_H2_R1_H1_R1
open OMA.S_oeis_a257902
open OMA.R_oeis_a257902_R1 (spec x_succ x_pos y_ne_zero y_inj)
open Finset

-- Source: https://oeis.org/A257902
-- We use @perturbedmuffin's spec in the first reduction.
-- The finite seed test in the parent notes by @MonMothma1ABY
-- motivated the mask representation and the uniformity lemma.

/-- The first 100 negative differences by time 1298. -/
def H1 : Prop := ∀ d : ℤ, 0 ≤ d → ∀ b : ℕ, 1 ≤ b → b ≤ 100 →
    ∃ j ≤ 1298, y 0 d j = -(b:ℤ)

/-- For each further magnitude seek one finite horizon.
The state consists of the power of two at the current vertex,
the vertex mask and the difference mask with offset B. -/
def H2 : Prop := ∀ b : ℕ, 100 < b → ∃ n ≥ b,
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
    ∀ d ≤ B, (run d n).2.2.testBit (B-b) = true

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

lemma band (d n : ℕ) :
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
    100 ≤ B → ((run d n).2.2 >>> (B-100)) % 2^100 = 2^100-1 →
    ∀ b : ℕ, 1 ≤ b → b ≤ 100 → ∃ j ≤ n, y 0 d j = -(b:ℤ) := by
  intro B run h test b hb h'
  have t := congrArg (fun q : ℕ => q.testBit (100-b)) test
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,
    decide_eq_true (show 100-b < 100 by omega), Bool.true_and] at t
  have bits : ∀ t : ℕ, (run d n).2.2.testBit t = true ↔ ∃ j ≤ n, y 0 d j = (t:ℤ)-B :=
    (simulate B d n le_rfl).2.2
  rw [bits] at t
  rwa [show -(b:ℤ) = (↑(B-100+(100-b)):ℤ) - B by omega]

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

lemma absent (d n b : ℕ) :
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
    b ≤ B → (run d n).2.2.testBit (B-b) = false → ¬ ∃ j ≤ n, y 0 d j = -(b:ℤ) := by
  intro B run h miss
  have bits : (run d n).2.2.testBit (B-b) = true ↔ ∃ j ≤ n, y 0 d j = (↑(B-b):ℤ)-B :=
    (simulate B d n le_rfl).2.2 _
  rw [miss,show (↑(B-b):ℤ)-B = -(b:ℤ) by omega] at bits
  exact fun hit => Bool.false_ne_true (bits.mpr hit)

lemma reference : ∀ j ≤ 431, y 0 0 j ≤ 217 :=
  ceiling 431 217 (by decide +kernel)

lemma late : ¬ ∃ j ≤ 1297, y 0 35 j = -69 :=
  absent 35 1297 69 (by decide) (by decide +kernel)

/-- Check consecutive seeds starting at lo. Each list entry gives
the number of moves to simulate for that seed, not the moves. -/
lemma batch :
    let ok := fun (d n : ℕ) =>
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
      decide (100 ≤ B ∧ n ≤ 1298 ∧
        ((run d n).2.2 >>> (B-100)) % 2^100 = 2^100-1)
    let verify := fun (l : List ℕ) =>
      l.foldr (fun n (k : ℕ → Bool) d => ok d n && k (d+1)) (fun _ => true)
    ∀ (l : List ℕ) (lo : ℕ), verify l lo = true → ∀ d : ℕ, lo ≤ d → d < lo+l.length →
      ∀ b : ℕ, 1 ≤ b → b ≤ 100 → ∃ j ≤ 1298, y 0 d j = -(b:ℤ) := by
  intro ok verify l
  induction l with
  | nil =>
    intro lo _ d ld ud
    simp at ud
    omega
  | cons n l ih =>
    intro lo test d ld ud b hb h
    change (ok lo n && verify l (lo+1)) = true at test
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp test
    simp only [List.length_cons] at ud
    by_cases eq : d = lo
    · subst d
      unfold ok at first
      obtain ⟨hl,hu,pass⟩ := of_decide_eq_true first
      obtain ⟨j,hj,e⟩ := band lo n hl pass b hb h
      exact ⟨j,hj.trans hu,e⟩
    exact ih _ rest d (by omega) (by omega) b hb h

/-- Until a positive seed d is itself selected by the reference
walk, forbidding it does not alter any move. -/
lemma shadow (d : ℤ) (N : ℕ) (avoid : ∀ j ≤ N, y 0 0 j ≠ d) :
    ∀ j ≤ N, x 0 d j = x 0 0 j ∧ (0 < j → y 0 d j = y 0 0 j) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    cases j with
    | zero => exact ⟨rfl,by omega⟩
    | succ i =>
      have prev (k) (hk : k ≤ i) := ih k (by omega) (by omega)
      have cur := (prev i le_rfl).1
      obtain ⟨⟨ld,dd,xd⟩,bd⟩ := spec 0 d i
      obtain ⟨⟨lz,dz,xz⟩,bz⟩ := spec 0 0 i
      have eq : y 0 d (i+1) = y 0 0 (i+1) := by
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
              exact (y_ne_zero 0 d i).symm
            rw [← (prev k hk).2 (by omega)]
            exact dd k hk
          · intro k hk
            rw [← cur,← x_succ,← (prev k hk).1]
            exact xd k hk
      exact ⟨by rw [x_succ,x_succ 0 0,eq,cur],fun _ => eq⟩

lemma high (d : ℤ) (n : ℕ) (hd : 2*(n:ℤ) < d) :
    ∀ j ≤ n, y 0 0 j ≠ d := by
  intro j hj
  cases j with
  | zero => change (0:ℤ) ≠ d; omega
  | succ i =>
    have := height 0 (i+1)
    rw [x_succ] at this
    have := nonneg 0 i
    omega

/-- Exact finite characterization for one negative target. In particular
pointwise occurrence implies a bound on waiting time uniform in d. -/
theorem finite_test (b : ℕ) (hb : 0 < b) :
    (∀ d : ℤ, 0 ≤ d → ∃ j, y 0 d j = -(b:ℤ)) ↔
      ∃ n ≥ b, ∀ d : ℕ, d ≤ 2*n → ∃ j ≤ n, y 0 d j = -(b:ℤ) := by
  constructor
  · intro all
    obtain ⟨m,hm⟩ := all 0 le_rfl
    have times (d : ℕ) : ∃ j, y 0 d j = -(b:ℤ) := all _ (by simp)
    choose f hf using times
    let S := range (2*m+1)
    let n := max b (max m (S.sup f))
    refine ⟨n,by unfold n; omega,?_⟩
    intro d _
    by_cases small : d ≤ 2*m
    · have hi : f d ≤ S.sup f := le_sup (f := f) (show d ∈ S from mem_range.mpr (by omega))
      exact ⟨f d,by unfold n; omega,hf d⟩
    · have pos : 0 < m := by
        by_contra! hm'
        have := (show y 0 0 m = 0 by rw [show m=0 by omega]; rfl)
        omega
      have mv := (shadow d m (high d m (by omega)) m le_rfl).2 pos
      exact ⟨m,by unfold n; omega,mv.trans hm⟩
  · rintro ⟨n,_,test⟩ d hd
    by_cases small : d ≤ 2*(n:ℤ)
    · obtain ⟨j,_,eq⟩ := test d.toNat (by omega)
      rw [Int.toNat_of_nonneg hd] at eq
      exact ⟨j,eq⟩
    · obtain ⟨j,hj,eq⟩ := test 0 (by omega)
      rw [Nat.cast_zero] at eq
      have pos : 0 < j := by
        by_contra! hz
        have : y 0 0 j = 0 := by rw [show j=0 by omega]; rfl
        omega
      exact ⟨j,((shadow d n (high d n (by omega)) j hj).2 pos).trans eq⟩

set_option maxHeartbeats 2000000 in
lemma cover0 (d : ℕ) (ld : 0 ≤ d) (ud : d ≤ 21) :
    ∀ b : ℕ, 1 ≤ b → b ≤ 100 → ∃ j ≤ 1298, y 0 d j = -(b:ℤ) := by
  apply batch [431,430,372,247,347,441,468,675,398,455,453,413,484,298,366,309,398,211,435,522,664,326]
    0 (by decide +kernel) d ld
  change d < 22
  omega

set_option maxHeartbeats 2000000 in
lemma cover22 (d : ℕ) (ld : 22 ≤ d) (ud : d ≤ 43) :
    ∀ b : ℕ, 1 ≤ b → b ≤ 100 → ∃ j ≤ 1298, y 0 d j = -(b:ℤ) := by
  apply batch [312,604,250,456,422,582,272,288,625,255,776,268,641,1298,397,578,962,963,290,408,290,751]
    22 (by decide +kernel) d ld
  change d < 44
  omega

set_option maxHeartbeats 2000000 in
lemma cover44 (d : ℕ) (ld : 44 ≤ d) (ud : d ≤ 65) :
    ∀ b : ℕ, 1 ≤ b → b ≤ 100 → ∃ j ≤ 1298, y 0 d j = -(b:ℤ) := by
  apply batch [510,416,410,512,332,464,1123,787,432,568,246,275,802,334,382,642,396,238,542,284,298,372]
    44 (by decide +kernel) d ld
  change d < 66
  omega

set_option maxHeartbeats 2000000 in
lemma cover66 (d : ℕ) (ld : 66 ≤ d) (ud : d ≤ 87) :
    ∀ b : ℕ, 1 ≤ b → b ≤ 100 → ∃ j ≤ 1298, y 0 d j = -(b:ℤ) := by
  apply batch [534,566,236,490,316,462,862,226,354,960,266,604,402,252,286,522,272,640,269,230,323,264]
    66 (by decide +kernel) d ld
  change d < 88
  omega

set_option maxHeartbeats 2000000 in
lemma cover88 (d : ℕ) (ld : 88 ≤ d) (ud : d ≤ 109) :
    ∀ b : ℕ, 1 ≤ b → b ≤ 100 → ∃ j ≤ 1298, y 0 d j = -(b:ℤ) := by
  apply batch [248,224,508,244,633,549,616,1128,320,516,318,438,594,900,388,396,254,254,290,620,440,568]
    88 (by decide +kernel) d ld
  change d < 110
  omega

set_option maxHeartbeats 2000000 in
lemma cover110 (d : ℕ) (ld : 110 ≤ d) (ud : d ≤ 131) :
    ∀ b : ℕ, 1 ≤ b → b ≤ 100 → ∃ j ≤ 1298, y 0 d j = -(b:ℤ) := by
  apply batch [240,715,891,362,619,264,284,352,374,292,286,320,318,421,503,416,340,336,358,548,346,453]
    110 (by decide +kernel) d ld
  change d < 132
  omega

set_option maxHeartbeats 2000000 in
lemma cover132 (d : ℕ) (ld : 132 ≤ d) (ud : d ≤ 153) :
    ∀ b : ℕ, 1 ≤ b → b ≤ 100 → ∃ j ≤ 1298, y 0 d j = -(b:ℤ) := by
  apply batch [388,424,1165,337,440,529,326,378,528,344,344,332,384,336,432,372,389,348,346,314,403,402]
    132 (by decide +kernel) d ld
  change d < 154
  omega

set_option maxHeartbeats 2000000 in
lemma cover154 (d : ℕ) (ld : 154 ≤ d) (ud : d ≤ 175) :
    ∀ b : ℕ, 1 ≤ b → b ≤ 100 → ∃ j ≤ 1298, y 0 d j = -(b:ℤ) := by
  apply batch [349,385,646,414,574,507,460,514,495,400,925,502,382,428,408,488,388,729,432,396,510,460]
    154 (by decide +kernel) d ld
  change d < 176
  omega

set_option maxHeartbeats 2000000 in
lemma cover176 (d : ℕ) (ld : 176 ≤ d) (ud : d ≤ 197) :
    ∀ b : ℕ, 1 ≤ b → b ≤ 100 → ∃ j ≤ 1298, y 0 d j = -(b:ℤ) := by
  apply batch [458,462,373,452,360,526,441,515,395,435,525,536,418,416,404,412,412,404,503,410,400,415]
    176 (by decide +kernel) d ld
  change d < 198
  omega

set_option maxHeartbeats 2000000 in
lemma cover198 (d : ℕ) (ld : 198 ≤ d) (ud : d ≤ 217) :
    ∀ b : ℕ, 1 ≤ b → b ≤ 100 → ∃ j ≤ 1298, y 0 d j = -(b:ℤ) := by
  apply batch [415,790,411,411,527,611,669,521,846,419,419,749,419,430,427,499,631,691,463,617]
    198 (by decide +kernel) d ld
  change d < 218
  omega

theorem first_hundred : H1 := by
  intro d hd b hb h
  by_cases big : 217 < d
  · obtain ⟨j,hj,eq⟩ := band 0 431 (by decide) (by decide +kernel) b hb h
    rw [Nat.cast_zero] at eq
    have pos : 0 < j := by
      by_contra! bad
      have : y 0 0 j = 0 := by rw [show j=0 by omega]; rfl
      omega
    have sh := shadow d 431 (fun k hk => ne_of_lt ((reference k hk).trans_lt big))
    exact ⟨j,by omega,((sh j hj).2 pos).trans eq⟩
  rw [← Int.toNat_of_nonneg hd]
  by_cases h0 : d.toNat ≤ 21
  · exact cover0 _ (by omega) h0 b hb h
  by_cases h1 : d.toNat ≤ 43
  · exact cover22 _ (by omega) h1 b hb h
  by_cases h2 : d.toNat ≤ 65
  · exact cover44 _ (by omega) h2 b hb h
  by_cases h3 : d.toNat ≤ 87
  · exact cover66 _ (by omega) h3 b hb h
  by_cases h4 : d.toNat ≤ 109
  · exact cover88 _ (by omega) h4 b hb h
  by_cases h5 : d.toNat ≤ 131
  · exact cover110 _ (by omega) h5 b hb h
  by_cases h6 : d.toNat ≤ 153
  · exact cover132 _ (by omega) h6 b hb h
  by_cases h7 : d.toNat ≤ 175
  · exact cover154 _ (by omega) h7 b hb h
  by_cases h8 : d.toNat ≤ 197
  · exact cover176 _ (by omega) h8 b hb h
  exact cover198 _ (by omega) (by omega) b hb h

/-- The bound cannot be lowered even by one move. -/
theorem sharp (j : ℕ) : y 0 35 j = -69 ↔ j = 1298 := by
  obtain ⟨m,hm,eq⟩ := first_hundred 35 (by decide) 69 (by decide) (by decide)
  have h : m = 1298 := by
    by_contra bad
    exact late ⟨m,by omega,eq⟩
  subst m
  exact ⟨fun e => y_inj 0 35 (e.trans eq.symm),fun e => e.symm ▸ eq⟩

theorem main : H1 → H2 → OMA.R_oeis_a257902_R1_H2_R1.H1 := by
  intro small large a d ha ha' hd z hz
  have a0 : a = 0 := by omega
  subst a
  let b := (-z).toNat
  have eq : z = -(b:ℤ) := by unfold b; omega
  rw [eq]
  by_cases h : b ≤ 100
  · obtain ⟨j,_,e⟩ := small d hd b (by omega) h
    exact ⟨j,e⟩
  apply (finite_test b (by omega)).mpr _ d hd
  obtain ⟨n,hn,test⟩ := large b (by omega)
  refine ⟨n,hn,?_⟩
  intro t ht
  have q := ((simulate (2*n) t n le_rfl).2.2 (2*n-b)).mp (test t ht)
  rwa [show -(b:ℤ) = (↑(2*n-b):ℤ) - ↑(2*n:ℕ) by omega]

end OMA.R_oeis_a257902_R1_H2_R1_H1_R1
