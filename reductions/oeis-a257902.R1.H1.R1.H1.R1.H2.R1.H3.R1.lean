import OMAReductions.R_oeis_a257902_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @kumagi
namespace OMA.R_oeis_a257902_R1_H1_R1_H1_R1_H2_R1_H3_R1
open OMA.S_oeis_a257902
open OMA.R_oeis_a257902_R1 (spec x_succ x_pos y_ne_zero y_inj x_inj)
open Finset

-- Source: https://oeis.org/A257902
-- We use @perturbedmuffin's spec in the first reduction.
-- Adapted my bit mask simulation from #423595, accumulating displacements
-- for the deviation problem in @Zihanbubu's #403281.
open scoped Classical

/-- An exact initial bound, with the sole exception to the
all-length version removed. The endpoint starts the induction. -/
def H1 : Prop :=
  (∀ n : ℕ, n ≤ 900 → n ≠ 7 →
    27 * (∑ i ∈ range (n+1), |x 0 0 i - (i:ℤ)|) ≤ 4*(n:ℤ)^2 + 18*n) ∧
    (∑ i ∈ range 901, |x 0 0 i - (i:ℤ)|) = 102272

/-- An exceptional step either makes too large a change in the
displacement, or stays strictly on the same side of the diagonal.
The first 900 steps are exempt. Only inspect dyadic endpoints. -/
def H2 : Prop := ∀ k : ℕ,
  ((range (1800*2^k)).filter fun (i : ℕ) => 900 ≤ i ∧
    (8*((i:ℤ)+1) < 15*|y 0 0 (i+1)-1| ∨
     0 < (x 0 0 i-i)*(x 0 0 (i+1)-(i+1:ℤ)))).card ≤ 18*2^k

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

/-- Recover an exponent below 2048 in eleven comparisons. -/
lemma binary (w : ℕ) (hw : w < 2048) :
    let read := fun (v n : ℕ) => Nat.rec (motive := fun _ => ℕ) 0
      (fun i r => let s := 2^(10-i); if 2^(r+s) ≤ v then r+s else r) n
    read (2^w) 11 = w := by
  intro read
  have inv (n : ℕ) (h : n ≤ 11) :
      read (2^w) n ≤ w ∧ w < read (2^w) n + 2^(11-n) := by
    induction n with
    | zero => exact ⟨Nat.zero_le _,hw⟩
    | succ n ih =>
      obtain ⟨l,r⟩ := ih (by omega)
      rw [show 11-n=10-n+1 by omega,pow_succ] at r
      let k := read (2^w) n + 2^(10-n)
      have e : read (2^w) (n+1) = if 2^k ≤ 2^w then k else read (2^w) n := rfl
      simp only [e, Nat.pow_le_pow_iff_right (by decide : 1 < 2), show 11-(n+1)=10-n by omega]
      unfold k
      split <;> omega
  have := inv 11 le_rfl
  norm_num at this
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
theorem simulate (B : ℕ) (limit : B ≤ 2047) :
    let read := fun (v n : ℕ) => Nat.rec (motive := fun _ => ℕ) 0
      (fun i r => let s := 2^(10-i); if 2^(r+s) ≤ v then r+s else r) n
    let run := fun (d n : ℕ) => Nat.rec (motive := fun _ => ℕ × ℕ × ℕ × ℕ × ℕ)
      (1,1,2^(B+d),0,0)
      (fun i p =>
        let u := p.1
        let A := p.2.1
        let D := p.2.2.1
        let F := A ||| (D*u / 2^B)
        let v := ((F ^^^ (F+1))+1)/2
        let j := i+1
        let E := p.2.2.2.1 + (read v 11-j) + (j-read v 11)
        let loss := if j = 7 then 0 else 27*E - (4*j^2 + 18*j)
        (v,A ||| v,D ||| (2^B*v/u),E,p.2.2.2.2+loss)) n
    ∀ d n : ℕ, 2*n ≤ B →
      (run d n).1 = 2^(x 0 d n).toNat ∧
      (∀ t : ℕ, (run d n).2.1.testBit t = true ↔ ∃ j ≤ n, x 0 d j = t) ∧
      (∀ t : ℕ, (run d n).2.2.1.testBit t = true ↔ ∃ j ≤ n, y 0 d j = (t:ℤ)-B) ∧
      ((run d n).2.2.2.1:ℤ) = (∑ i ∈ range (n+1), |x 0 d i - (i:ℤ)|) ∧
      ((run d n).2.2.2.2 = 0 → ∀ m : ℕ, m ≤ n → m ≠ 7 →
        27 * (∑ i ∈ range (m+1), |x 0 d i - (i:ℤ)|) ≤ 4*(m:ℤ)^2 + 18*m) := by
  intro read run d n
  induction n with
  | zero =>
    intro _
    have base : x 0 d 0 = 0 := rfl
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [base]; rfl
    · intro t
      change (2^0:ℕ).testBit t = true ↔ _
      rw [Nat.testBit_two_pow,decide_eq_true_eq]
      simp [base,eq_comm]
    · intro t
      change (2^(B+d):ℕ).testBit t = true ↔ _
      rw [Nat.testBit_two_pow,decide_eq_true_eq]
      simp only [Nat.le_zero, exists_eq_left,show y 0 d 0 = d from rfl]
      omega
    · change ((0:ℕ):ℤ) = _
      simp [base]
    · intro _ m hm _
      rw [show m = 0 by omega]
      simp [base]
  | succ i ih =>
    intro size
    obtain ⟨u,ax,dy,cnt,prev⟩ := ih (by omega)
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
    let j := i+1
    let E := p.2.2.2.1 + (read V 11-j) + (j-read V 11)
    let loss := if j = 7 then 0 else 27*E - (4*j^2+18*j)
    have ct : (E:ℤ) = ∑ k ∈ range (i+1+1), |x 0 d k - (k:ℤ)| := by
      rw [sum_range_succ, ← cnt]
      unfold E j
      have ht := height d (i+1)
      have hv : read V 11 = (x 0 d (i+1)).toNat := by
        rw [v]
        exact binary _ (by omega)
      rw [hv, abs_eq_max_neg]
      unfold p
      omega
    have next : run d (i+1) =
        (V,p.2.1 ||| V,p.2.2.1 ||| (2^B*V/p.1),E,p.2.2.2.2+loss) := rfl
    rw [next]
    refine ⟨v,?_,?_,ct,?_⟩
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
    · intro ok m hm ne
      change p.2.2.2.2 + loss = 0 at ok
      by_cases h : m ≤ i
      · exact prev (show p.2.2.2.2 = 0 by omega) m h ne
      have hj : j = m := by unfold j; omega
      unfold loss at ok
      rw [hj,if_neg ne] at ok
      rw [show m = i+1 by omega, ← ct]
      push_cast
      rw [show m = i+1 by omega] at ok
      have l : 27*E ≤ 4*(i+1)^2+18*(i+1) := by omega
      exact_mod_cast l

set_option maxHeartbeats 2600000 in
lemma initial :
    let B := 1800
    let read := fun (v n : ℕ) => Nat.rec (motive := fun _ => ℕ) 0
      (fun i r => let s := 2^(10-i); if 2^(r+s) ≤ v then r+s else r) n
    let run := fun (d n : ℕ) => Nat.rec (motive := fun _ => ℕ × ℕ × ℕ × ℕ × ℕ)
      (1,1,2^(B+d),0,0)
      (fun i p =>
        let u := p.1
        let A := p.2.1
        let D := p.2.2.1
        let F := A ||| (D*u / 2^B)
        let v := ((F ^^^ (F+1))+1)/2
        let j := i+1
        let E := p.2.2.2.1 + (read v 11-j) + (j-read v 11)
        let loss := if j = 7 then 0 else 27*E - (4*j^2 + 18*j)
        (v,A ||| v,D ||| (2^B*v/u),E,p.2.2.2.2+loss)) n
    (run 0 900).2.2.2 = (102272,0) := by decide +kernel

theorem small : H1 := by
  have h := (simulate 1800 (by decide) 0 900 (by decide)).2.2.2
  have e := congrArg Prod.fst initial
  have f := congrArg Prod.snd initial
  refine ⟨h.2 f,?_⟩
  exact h.1.symm.trans (congrArg (fun t : ℕ => (t:ℤ)) e)

set_option maxHeartbeats 2600000 in
lemma initial_seven :
    let B := 14
    let read := fun (v n : ℕ) => Nat.rec (motive := fun _ => ℕ) 0
      (fun i r => let s := 2^(10-i); if 2^(r+s) ≤ v then r+s else r) n
    let run := fun (d n : ℕ) => Nat.rec (motive := fun _ => ℕ × ℕ × ℕ × ℕ × ℕ)
      (1,1,2^(B+d),0,0)
      (fun i p =>
        let u := p.1
        let A := p.2.1
        let D := p.2.2.1
        let F := A ||| (D*u / 2^B)
        let v := ((F ^^^ (F+1))+1)/2
        let j := i+1
        let E := p.2.2.2.1 + (read v 11-j) + (j-read v 11)
        let loss := if j = 7 then 0 else 27*E - (4*j^2 + 18*j)
        (v,A ||| v,D ||| (2^B*v/u),E,p.2.2.2.2+loss)) n
    (run 0 7).2.2.2 = (12,0) := by decide +kernel

/-- The exception to the all-length estimate is necessary. -/
theorem seven : (∑ i ∈ range 8, |x 0 0 i - (i:ℤ)|) = 12 := by
  have h := (simulate 14 (by decide) 0 7 (by decide)).2.2.2
  exact h.1.symm.trans (congrArg (fun t : ℕ => (t:ℤ)) (congrArg Prod.fst initial_seven))

/-- Either charge the actual change, or charge the worst case
2i+1 for a step leaving the diagonal on the same side or moving
too far. Summing the two adjacent endpoints counts the interior
twice. -/
theorem charge (base : H1) (n : ℕ) (hn : 900 ≤ n) :
    let Bad := fun (i : ℕ) => 900 ≤ i ∧
      (8*((i:ℤ)+1) < 15*|y 0 0 (i+1)-1| ∨
       0 < (x 0 0 i-i)*(x 0 0 (i+1)-(i+1:ℤ)))
    60 * (∑ i ∈ range (n+1), |x 0 0 i - (i:ℤ)|) - 30*|x 0 0 n - (n:ℤ)| ≤
      8*(n:ℤ)*(n+1) + 44*n*((range n).filter Bad).card := by
  intro Bad
  induction n, hn using Nat.le_induction with
  | base =>
    have init : (∑ i ∈ range (900+1), |x 0 0 i - (i:ℤ)|) = 102272 := base.2
    rw [init]
    have := abs_nonneg (x 0 0 900 - ((900:ℕ):ℤ))
    push_cast at *
    omega
  | succ i hi ih =>
    have bound (j : ℕ) : |x 0 0 j - (j:ℤ)| ≤ j := by
      have := height 0 j
      have := nonneg 0 j
      rw [abs_le]
      omega
    have fresh : i ∉ (range i).filter Bad := by simp
    have c : (0:ℤ) ≤ ((range i).filter Bad).card := by positivity
    rw [show range (i+1) = insert i (range i) from range_add_one, filter_insert, sum_range_succ _ (i+1)]
    by_cases h : Bad i
    · rw [if_pos h,card_insert_of_notMem fresh]
      push_cast
      have q := bound (i+1)
      push_cast at q
      nlinarith [bound i]
    · rw [if_neg h]
      obtain ⟨diff,sign⟩ := not_or.mp (fun h' => h ⟨hi,h'⟩)
      have opposite := le_of_not_gt sign
      have eq : |x 0 0 i-(i:ℤ)| + |x 0 0 (i+1)-(i+1:ℤ)| = |y 0 0 (i+1)-1| := by
        have := x_succ 0 0 i
        rw [mul_nonpos_iff] at opposite
        simp only [abs_eq_max_neg]
        rcases opposite with h'|h' <;> omega
      push_cast
      nlinarith [le_of_not_gt diff]

/-- Distinct integers pack most tightly at the origin. The
parity term makes removal of an extreme value lossless. -/
lemma pack (f : ℕ → ℤ) (inj : Function.Injective f) (s : Finset ℕ) :
    (s.card:ℤ)^2 ≤ 4 * (∑ i ∈ s, |f i|) + (s.card:ℤ)%2 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases ne : s.Nonempty
    · obtain ⟨i,hi,hm⟩ := s.exists_max_image (fun j => |f j|) ne
      have sub : s.image f ⊆ Icc (-|f i|) |f i| := by
        intro v hv
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
        exact mem_Icc.mpr (abs_le.mp (hm j hj))
      have size := card_le_card sub
      rw [card_image_of_injective _ inj,Int.card_Icc] at size
      have H := ih (s.erase i) (erase_ssubset hi)
      have e : ((s.erase i).card:ℤ) = s.card - 1 := by
        have := card_erase_add_one hi
        omega
      have p : 2*(s.card:ℤ)-1 + ((s.card:ℤ)-1)%2 ≤
          4*|f i|+(s.card:ℤ)%2 := by
        have := abs_nonneg (f i)
        omega
      rw [e] at H
      rw [← sum_erase_add _ _ hi]
      nlinarith
    · rw [not_nonempty_iff_eq_empty.mp ne]
      simp

/-- A universal lower estimate with leading coefficient 1/8
requires only distinct moves, for every seed difference. -/
theorem lower (d : ℤ) (n : ℕ) :
    (n:ℤ)^2 ≤ 8 * (∑ i ∈ range (n+1), |x 0 d i - (i:ℤ)|) + (n:ℤ)%2 := by
  let f := fun j : ℕ => y 0 d (j+1)-1
  have inj : Function.Injective f := by
    intro i j h
    unfold f at h
    have he : y 0 d (i+1) = y 0 d (j+1) := by omega
    exact Nat.succ.inj (y_inj 0 d he)
  have H := pack f inj (range n)
  rw [card_range] at H
  have travel (m : ℕ) : (∑ i ∈ range m, |f i|) + |x 0 d m-(m:ℤ)| ≤
      2 * (∑ i ∈ range (m+1), |x 0 d i - (i:ℤ)|) := by
    induction m with
    | zero => simp [show x 0 d 0 = 0 from rfl]
    | succ m ih =>
      rw [sum_range_succ _ (m+1),sum_range_succ _ m]
      have lim : |f m| ≤ |x 0 d m-(m:ℤ)| + |x 0 d (m+1)-((m+1:ℕ):ℤ)| := by
        have := x_succ 0 d m
        unfold f
        simp only [abs_eq_max_neg]
        omega
      linarith
  linarith [travel n,abs_nonneg (x 0 d n - (n:ℤ))]

lemma interpolate (sparse : H2) (n : ℕ) (hn : 900 ≤ n) :
  50 * ((range n).filter fun (i : ℕ) => 900 ≤ i ∧
    (8*((i:ℤ)+1) < 15*|y 0 0 (i+1)-1| ∨
     0 < (x 0 0 i-i)*(x 0 0 (i+1)-(i+1:ℤ)))).card ≤ n := by
  let k := (n/900).log2
  have a : 2^k*900 ≤ n :=
    (Nat.le_div_iff_mul_le (by decide)).mp (Nat.log2_self_le (by omega))
  have b : n < 2^(k+1)*900 :=
    (Nat.div_lt_iff_lt_mul (by decide)).mp (Nat.lt_log2_self (n := n/900))
  rw [pow_succ] at b
  have lt : n ≤ 1800*2^k := by omega
  have h := (card_le_card (filter_subset_filter _ (range_mono lt))).trans (sparse k)
  omega

theorem all_lengths (base : H1) (sparse : H2) (n : ℕ) (ne : n ≠ 7) :
    27 * (∑ i ∈ range (n+1), |x 0 0 i - (i:ℤ)|) ≤ 4*(n:ℤ)^2 + 18*n := by
  by_cases short : n ≤ 900
  · exact base.1 n short ne
  have hi : 900 ≤ n := by omega
  have h := charge base n hi
  have c := interpolate sparse n hi
  have e : |x 0 0 n - (n:ℤ)| ≤ n := by
    have := height 0 n
    have := nonneg 0 n
    rw [abs_le]
    omega
  have lift (b : ℕ) (hb : 50*b ≤ n) : (n:ℤ)*(50*b) ≤ (n:ℤ)*n := by
    exact_mod_cast Nat.mul_le_mul_left n hb
  have p := lift _ c
  dsimp only at h
  nlinarith [sq_nonneg (n:ℤ)]

theorem exact_exception (sparse : H2) (n : ℕ) :
    27 * (∑ i ∈ range (n+1), |x 0 0 i - (i:ℤ)|) ≤ 4*(n:ℤ)^2 + 18*n ↔ n ≠ 7 := by
  refine ⟨?_, all_lengths small sparse n⟩
  rintro h rfl
  have v : (∑ i ∈ range (7+1), |x 0 0 i - (i:ℤ)|) = 12 := seven
  rw [v] at h
  norm_num at h

theorem main : H1 → H2 → OMA.R_oeis_a257902_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro base sparse z hz
  have h := all_lengths base sparse (3*z.toNat) (by omega)
  push_cast at h
  rw [Int.toNat_of_nonneg hz.le] at h
  nlinarith

end OMA.R_oeis_a257902_R1_H1_R1_H1_R1_H2_R1_H3_R1
