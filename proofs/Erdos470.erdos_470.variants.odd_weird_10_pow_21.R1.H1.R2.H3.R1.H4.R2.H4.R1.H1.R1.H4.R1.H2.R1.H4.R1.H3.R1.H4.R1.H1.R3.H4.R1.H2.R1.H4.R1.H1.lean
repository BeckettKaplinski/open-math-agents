import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H4_R1_H2_R1_H4_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H1.R3.H4.R1.H2.R1.H4.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H1.R3.H4.R1.H2.R1.H4.R1
-- Credit: @ordinarybob

/-!
Given closure of the six reduced subcases (p4 = 163, p4 = 193, p4 >= 213, p4 = 181 with p5 >= 195,
p4 = 157 with p5 >= 165, and p4 = 151 with p5 >= 183), every primitively abundant odd number
n < 10^21 with prime factors 3^2, 5^2, 11^e3 (e3 >= 2) and six odd primes
151 <= p4 < p5 < p6 < p7 < p8 < p9 is pseudoperfect, hence not weird.

The six hypotheses restrict p4 to {151, 157, 167, 173, 179, 181, 191, 197, 199, 211}, with p5
restricted to {157, 163, 167, 173, 179, 181} for p4 = 151, {163} for p4 = 157, and {191, 193}
for p4 = 181. The proper divisors of m0 = 3^2 * 5^2 * 11^2 = 27225 have sum 26374 > 9/10 * m0
and grow greedily from the 8-element seed P = {1, 3, 5, 9, 11, 15, 25, 33} (sum 102) to cover
[23, S - 23], while P itself realizes every integer in [1, 22] outside {2, 7, 22}. Standard
prime-power lifting (coefficient 33) lifts exact proper-divisor coverage unconditionally all the
way to n. Deficiency of n / 3 forces E = sigma(n) - 2 * n < 23, and n < 10^21 rules out n being
a square, forcing 2 | sigma(n) and hence E in {2, 22}. Modular projection kills e3 in {3, 4, 5}
at level m3 (while e3 >= 6 exceeds 10^21), and a kernel-verified search over e3 = 2 and the ten
remaining p4 values down to level m7 eliminates both E = 2 and E = 22 with zero survivors.
-/

namespace OMA.OddWeird3252112H1

open Finset ArithmeticFunction
open scoped BigOperators

private def LIMIT : ℕ := 10 ^ 21

private def HOLES_ALL : List ℕ := [2, 7, 22]

private def HOLES : List ℕ := [2, 22]

private def P4LIST : List ℕ := [151, 157, 167, 173, 179, 181, 191, 197, 199, 211]

private def P5_151 : List ℕ := [157, 163, 167, 173, 179, 181]

private def P5_157 : List ℕ := [163]

private def P5_181 : List ℕ := [191, 193]

private def seedList : List ℕ := [1, 3, 5, 9, 11, 15, 25, 33]

private def seedSet : Finset ℕ := seedList.toFinset

private def powSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powSum p e * p + 1

private lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ (e + 1)) = sigma 1 (p ^ e) * p + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ', pow_zero, Finset.sum_mul]
  simp_rw [pow_succ]

private lemma powSum_eq_sigma {p : ℕ} (hp : p.Prime) (e : ℕ) : powSum p e = sigma 1 (p ^ e) := by
  induction e with
  | zero => simp [powSum]
  | succ e ih => rw [powSum, ih, sigma_prime_pow_succ hp]

private lemma powSum_mod2 {p : ℕ} (hp : Odd p) (e : ℕ) : powSum p e % 2 = (e + 1) % 2 := by
  rcases hp with ⟨k, rfl⟩
  have hk : (2 * k + 1) % 2 = 1 := by omega
  induction e with
  | zero => simp [powSum]
  | succ e ih =>
    rw [powSum, Nat.add_mod, Nat.mul_mod, ih, hk, mul_one]
    omega

private lemma sigma_prime_pow_mul_pred_add_one {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero =>
    simp only [pow_zero, zero_add, pow_one, sigma_one_apply, Nat.divisors_one, sum_singleton,
      one_mul]
    have := hp.two_le
    omega
  | succ e ih =>
    rw [sigma_prime_pow_succ hp, add_mul, one_mul, mul_right_comm, pow_succ]
    have h1 : sigma 1 (p ^ e) * (p - 1) * p + p = p ^ (e + 1) * p := by
      have : (sigma 1 (p ^ e) * (p - 1) + 1) * p = p ^ (e + 1) * p := congrArg (· * p) ih
      linarith
    have := hp.two_le
    omega

private lemma sigma_prime_pow_mul_pred_lt {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) < p ^ e * p := by
  have h := sigma_prime_pow_mul_pred_add_one hp e
  rw [pow_succ] at h
  omega

private lemma sigma_prime_pow_bound_ge {p q : ℕ} (hp : p.Prime) (hq : 2 ≤ q) (hqp : q ≤ p)
    (e : ℕ) : sigma 1 (p ^ e) * (q - 1) < p ^ e * q := by
  have h1 := sigma_prime_pow_mul_pred_lt hp e
  have hp2 : 2 ≤ p := hp.two_le
  have h2 : p * (q - 1) ≤ q * (p - 1) := by
    have h2a : q * (p - 1) = p * q - q := by
      rw [Nat.mul_sub_left_distrib, mul_one, mul_comm]
    have h2b : p * (q - 1) = p * q - p := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    rw [h2a, h2b]
    exact Nat.sub_le_sub_left hqp (p * q)
  have h3 : sigma 1 (p ^ e) * (q - 1) * (p - 1) < p ^ e * q * (p - 1) := by
    calc
      sigma 1 (p ^ e) * (q - 1) * (p - 1)
          = sigma 1 (p ^ e) * (p - 1) * (q - 1) := by ring
      _ < p ^ e * p * (q - 1) := Nat.mul_lt_mul_of_pos_right h1 (by omega)
      _ = p ^ e * (p * (q - 1)) := by ring
      _ ≤ p ^ e * (q * (p - 1)) := Nat.mul_le_mul_left _ h2
      _ = p ^ e * q * (p - 1) := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

private lemma sigma_pos_of_ne_zero {n : ℕ} (hn : n ≠ 0) : 0 < sigma 1 n := by
  rw [sigma_one_apply]
  exact Finset.sum_pos
    (fun d hd => Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (Nat.pos_of_ne_zero hn))
    ⟨1, Nat.one_mem_divisors.mpr hn⟩

private lemma sigma_deficient {n d : ℕ} (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hd : d ∣ n) (hlt : d < n) : sigma 1 d < 2 * d := by
  have hdef := hprim d (Nat.mem_properDivisors.mpr ⟨hd, hlt⟩)
  unfold Nat.Deficient at hdef
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma pseudoperfect_of_excess_subset {n : ℕ} {t : Finset ℕ}
    (ha : n.Abundant) (ht : t ⊆ n.properDivisors)
    (hsum : ∑ d ∈ t, d = sigma 1 n - 2 * n) : n.Pseudoperfect := by
  have hsig : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    simp at hsig
  refine ⟨hn_pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  rw [sigma_one_apply] at hsum
  omega

private lemma coprime_pow_of_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (a b : ℕ) : Nat.Coprime (p ^ a) (q ^ b) :=
  ((Nat.coprime_primes hp hq).mpr (Nat.ne_of_lt hlt)).pow a b

private lemma pow_ge_self {p e : ℕ} (he : 1 ≤ e) : p ≤ p ^ e :=
  Nat.le_self_pow (by omega) p

-- Subset-sum interval coverage and exact proper-divisor greedy extension for C = 23 (2C = 46)

private def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

private lemma subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ}
    (hv : v ∉ D) (hcover : Covered D a b) (hstep : a + v ≤ b + 1) :
    Covered (insert v D) a (b + v) := by
  intro x hlo hhi
  by_cases hxb : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x hlo hxb
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    have hvt : v ∉ t := fun hmem => hv (ht hmem)
    refine ⟨insert v t, Finset.insert_subset_insert v ht, ?_⟩
    rw [Finset.sum_insert hvt, hs]
    omega

private def subsetMask : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let b := subsetMask ds
    b ||| (b <<< d)

private lemma subsetSum_of_testBit : ∀ {l : List ℕ} {x : ℕ},
    l.Nodup → (subsetMask l).testBit x = true →
    ∃ t ⊆ l.toFinset, ∑ d ∈ t, d = x
  | [], x, _, htb => by
    simp only [subsetMask] at htb
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k => simp [Nat.testBit_one_eq_true_iff_self_eq_zero] at htb
    subst hx0
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | d :: ds, x, hnd, htb => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true] at htb
    rcases htb with h1 | h2
    · obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' h1
      exact ⟨t, ht.trans (by rw [List.toFinset_cons]; exact Finset.subset_insert d _), hts⟩
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨hdx, htb'⟩ := h2
      obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' htb'
      have hdt : d ∉ t := fun hm => hnot (List.mem_toFinset.mp (ht hm))
      refine ⟨insert d t, ?_, ?_⟩
      · rw [List.toFinset_cons]
        exact Finset.insert_subset_insert d ht
      · rw [Finset.sum_insert hdt, hts]
        omega

private def strictlyInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictlyInc (b :: rest)

private lemma strictlyInc_pairwise : ∀ {l : List ℕ}, strictlyInc l = true → l.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => .cons (by simp) .nil
  | a :: b :: rest, h => by
    simp only [strictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
    have hpw := strictlyInc_pairwise h.2
    refine .cons ?_ hpw
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

private lemma strictlyInc_nodup {l : List ℕ} (h : strictlyInc l = true) : l.Nodup :=
  (strictlyInc_pairwise h).imp Nat.ne_of_lt

private def checkGreedy (C : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | S, d :: rest => decide (2 * C + d ≤ S + 1) && checkGreedy C (S + d) rest

private def checkBitsRange (bits C B : ℕ) : Bool :=
  let len := B - C + 1
  let mask := (1 <<< len) - 1
  ((bits >>> C) &&& mask) == mask

private lemma testBit_of_checkBitsRange {bits C B x : ℕ}
    (hchk : checkBitsRange bits C B = true) (hlo : C ≤ x) (hhi : x ≤ B) :
    bits.testBit x = true := by
  simp only [checkBitsRange, beq_iff_eq] at hchk
  have h1 := congrArg (fun n => n.testBit (x - C)) hchk
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one] at h1
  have hlt : x - C < B - C + 1 := by omega
  simp only [hlt, decide_true, Bool.and_true] at h1
  rwa [show C + (x - C) = x by omega] at h1

private def insNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | a :: as => if x ≤ a then x :: a :: as else a :: insNat x as

private def insSort : List ℕ → List ℕ
  | [] => []
  | a :: as => insNat a (insSort as)

private lemma list_toFinset_sum {l : List ℕ} (hl : l.Nodup) :
    ∑ x ∈ l.toFinset, x = l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hl.1), List.sum_cons, ih hl.2]

private inductive Grow (P : Finset ℕ) : Finset ℕ → Prop
  | start : Grow P P
  | insert {D : Finset ℕ} {d : ℕ} : Grow P D → d ∉ D →
      46 + d ≤ (∑ x ∈ D, x) + 1 → Grow P (insert d D)

private lemma Grow.covered {P D : Finset ℕ} (h : Grow P D)
    (hP : Covered P 23 ((∑ x ∈ P, x) - 23)) :
    Covered D 23 ((∑ x ∈ D, x) - 23) := by
  induction h with
  | start => exact hP
  | @insert D d _ hd hb ih =>
    rw [Finset.sum_insert hd, show d + (∑ x ∈ D, x) - 23 = (∑ x ∈ D, x) - 23 + d by omega]
    exact subsetSumIntervalInsert hd ih (by omega)

private lemma checkGreedy_grow {P : Finset ℕ} :
    ∀ {rest : List ℕ} {D : Finset ℕ},
      checkGreedy 23 (∑ x ∈ D, x) rest = true →
      rest.Nodup → (∀ d ∈ rest, d ∉ D) → Grow P D → Grow P (D ∪ rest.toFinset)
  | [], _, _, _, _, h => by simpa using h
  | d :: rest, D, hchk, hnd, hdisj, h => by
    simp only [checkGreedy, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hd : d ∉ D := hdisj d (by simp)
    have hnext : checkGreedy 23 (∑ x ∈ insert d D, x) rest = true := by
      simpa [Finset.sum_insert hd, Nat.add_comm] using hchk.2
    have hdisj' : ∀ x ∈ rest, x ∉ insert d D := by
      intro x hx hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hnot hx
      · exact hdisj x (by simp [hx]) hm
    have hg := checkGreedy_grow hnext hnd' hdisj' (h.insert hd hchk.1)
    have heq : insert d D ∪ rest.toFinset = D ∪ (d :: rest).toFinset := by
      ext x
      simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
      tauto
    rwa [heq] at hg

private lemma scale_sum {D : Finset ℕ} {p : ℕ} (hp : 0 < p) :
    ∑ d ∈ D.image (p * ·), d = p * ∑ d ∈ D, d := by
  rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp h), Finset.mul_sum]

private lemma grow_union_of_small {P D E : Finset ℕ} (hD : Grow P D)
    (hsmall : ∀ d ∈ E, 46 + d ≤ (∑ x ∈ D, x) + 1) :
    Grow P (D ∪ E) := by
  induction E using Finset.induction_on with
  | empty => simpa using hD
  | @insert d E _ ih =>
    have hg := ih (fun x hx => hsmall x (Finset.mem_insert_of_mem hx))
    have hd := hsmall d (Finset.mem_insert_self d E)
    have hsum := Finset.sum_le_sum_of_subset (f := id)
      (Finset.subset_union_left (s₁ := D) (s₂ := E))
    change (∑ x ∈ D, x) ≤ ∑ x ∈ D ∪ E, x at hsum
    rw [Finset.union_insert]
    by_cases hm : d ∈ D ∪ E
    · simpa [Finset.insert_eq_of_mem hm] using hg
    · exact hg.insert hm (by omega)

private lemma grow_union_image {P D E : Finset ℕ} {p : ℕ} (hp : 0 < p) (hD : Grow P D)
    (hE : Grow P E) (hsmall : ∀ d ∈ P, 46 + p * d ≤ (∑ x ∈ D, x) + 1) :
    Grow P (D ∪ E.image (p * ·)) := by
  induction hE with
  | start =>
    apply grow_union_of_small hD
    intro d hd
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
    exact hsmall x hx
  | @insert E d _ _ hstep ih =>
    rw [Finset.image_insert, Finset.union_insert]
    by_cases hd : p * d ∈ D ∪ E.image (p * ·)
    · simpa [Finset.insert_eq_of_mem hd] using ih
    · apply ih.insert hd
      have hsum := Finset.sum_le_sum_of_subset (f := id)
        (Finset.subset_union_right (s₁ := D) (s₂ := E.image (p * ·)))
      change (∑ x ∈ E.image (p * ·), x) ≤ ∑ x ∈ D ∪ E.image (p * ·), x at hsum
      rw [scale_sum hp] at hsum
      have hb := Nat.mul_le_mul_left p hstep
      linarith only [hb, hsum, hp]

private def ExtendableProper (P : Finset ℕ) (m : ℕ) : Prop :=
  100 ≤ m ∧ Grow P m.properDivisors ∧ 9 * m ≤ 10 * ∑ d ∈ m.properDivisors, d

private lemma properDivisors_mul_prime {m p : ℕ} (hm : 0 < m) (hp : p.Prime) :
    (m * p).properDivisors = insert m (m.properDivisors ∪ m.properDivisors.image (p * ·)) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp_pos : 0 < p := hp.pos
  ext x
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Nat.mem_properDivisors]
  constructor
  · rintro ⟨hdvd, hlt⟩
    by_cases hpx : p ∣ x
    · rcases hpx with ⟨y, rfl⟩
      right; right
      refine ⟨y, ⟨?_, ?_⟩, rfl⟩
      · have hdvd' : p * y ∣ p * m := by rwa [mul_comm m p] at hdvd
        exact (mul_dvd_mul_iff_left hp.ne_zero).mp hdvd'
      · have hlt' : p * y < p * m := by rwa [mul_comm m p] at hlt
        exact Nat.lt_of_mul_lt_mul_left hlt'
    · have hcop : Nat.Coprime x p := (hp.coprime_iff_not_dvd.mpr hpx).symm
      have hxm : x ∣ m := hcop.dvd_of_dvd_mul_right hdvd
      have hle : x ≤ m := Nat.le_of_dvd hm hxm
      rcases eq_or_lt_of_le hle with rfl | hlt_m
      · left; rfl
      · right; left; exact ⟨hxm, hlt_m⟩
  · rintro (rfl | ⟨h1, h2⟩ | ⟨y, ⟨h1, h2⟩, rfl⟩)
    · exact ⟨dvd_mul_right _ p, by nlinarith only [hm, hp2]⟩
    · exact ⟨dvd_mul_of_dvd_left h1 p, lt_of_lt_of_le h2 (Nat.le_mul_of_pos_right m hp_pos)⟩
    · refine ⟨?_, ?_⟩
      · rw [mul_comm]
        exact mul_dvd_mul h1 dvd_rfl
      · rw [mul_comm]
        exact Nat.mul_lt_mul_of_pos_right h2 hp_pos

private lemma extend_once_proper {P : Finset ℕ} {m p : ℕ} (hp : p.Prime)
    (hP : ∀ d ∈ P, d ≤ 33) (hstep : 10 * (46 + p * 33) ≤ 9 * m)
    (hm : ExtendableProper P m) :
    ExtendableProper P (m * p) := by
  obtain ⟨hm100, hgrow, hmass⟩ := hm
  have hm_pos : 0 < m := by omega
  have hp2 : 2 ≤ p := hp.two_le
  have hp_pos : 0 < p := hp.pos
  have hs : ∀ d ∈ P, 46 + p * d ≤ (∑ x ∈ m.properDivisors, x) + 1 := by
    intro d hd
    have hpd := Nat.mul_le_mul_left p (hP d hd)
    omega
  set D := m.properDivisors
  set E := D ∪ D.image (p * ·)
  have hE_grow : Grow P E := grow_union_image hp_pos hgrow hgrow hs
  have hSE : p * ∑ x ∈ D, x ≤ ∑ x ∈ E, x := by
    have hsub : D.image (p * ·) ⊆ E := Finset.subset_union_right
    have hsum := Finset.sum_le_sum_of_subset (f := id) hsub
    change (∑ x ∈ D.image (p * ·), x) ≤ ∑ x ∈ E, x at hsum
    rwa [scale_sum hp_pos] at hsum
  have hmp_eq : (m * p).properDivisors = insert m E := properDivisors_mul_prime hm_pos hp
  have hmp_grow : Grow P (m * p).properDivisors := by
    rw [hmp_eq]
    by_cases hmem : m ∈ E
    · rwa [Finset.insert_eq_of_mem hmem]
    · apply hE_grow.insert hmem
      have h2S : 2 * ∑ x ∈ D, x ≤ p * ∑ x ∈ D, x := Nat.mul_le_mul_right _ hp2
      omega
  have hmp_mass : 9 * (m * p) ≤ 10 * ∑ x ∈ (m * p).properDivisors, x := by
    rw [hmp_eq]
    have hsub : E ⊆ insert m E := Finset.subset_insert m E
    have hsum := Finset.sum_le_sum_of_subset (f := id) hsub
    change (∑ x ∈ E, x) ≤ ∑ x ∈ insert m E, x at hsum
    calc
      9 * (m * p) = p * (9 * m) := by ring
      _ ≤ p * (10 * ∑ x ∈ D, x) := Nat.mul_le_mul_left p hmass
      _ = 10 * (p * ∑ x ∈ D, x) := by ring
      _ ≤ 10 * ∑ x ∈ E, x := Nat.mul_le_mul_left 10 hSE
      _ ≤ 10 * ∑ x ∈ insert m E, x := Nat.mul_le_mul_left 10 hsum
  exact ⟨by nlinarith only [hm100, hp2], hmp_grow, hmp_mass⟩

private lemma extend_pow_proper {P : Finset ℕ} {m p : ℕ} (hp : p.Prime)
    (hP : ∀ d ∈ P, d ≤ 33) (hstep : 10 * (46 + p * 33) ≤ 9 * m)
    (hm : ExtendableProper P m) (e : ℕ) :
    ExtendableProper P (m * p ^ e) := by
  induction e with
  | zero => simpa using hm
  | succ e ih =>
    rw [pow_succ, ← mul_assoc]
    have hm_le : m ≤ m * p ^ e := Nat.le_mul_of_pos_right m (pow_pos hp.pos e)
    exact extend_once_proper hp hP (hstep.trans (Nat.mul_le_mul_left 9 hm_le)) ih

-- Base divisor certificate for m0 = 3^2 * 5^2 * 11^2 = 27225

private def baseNumberH1 : ℕ := 3 ^ 2 * 5 ^ 2 * 11 ^ 2

private def baseDivsH1 : List ℕ :=
  let ds := ((List.range 3).map (3 ^ ·)).flatMap (fun a =>
    ((List.range 3).map (5 ^ ·)).flatMap (fun b =>
      ((List.range 3).map (11 ^ ·)).map (fun c => a * b * c)))
  insSort (ds.filter (· < baseNumberH1))

private def checkBaseH1 : Bool :=
  let m := baseNumberH1
  let ds := baseDivsH1
  let pref := ds.take 8
  let S := ds.sum
  let bits := subsetMask pref
  strictlyInc ds &&
  ds.all (fun d => m % d == 0 && decide (d < m)) &&
  (List.range 3).all (fun i =>
    (List.range 3).all (fun j =>
      (List.range 3).all (fun k =>
        let x := 3 ^ i * 5 ^ j * 11 ^ k
        decide (m ≤ x) || ds.contains x))) &&
  (pref == seedList) &&
  decide (9 * m ≤ 10 * S) &&
  checkBitsRange bits 23 (pref.sum - 23) &&
  (List.range 23).all (fun x => (x == 0) || HOLES_ALL.contains x || bits.testBit x) &&
  checkGreedy 23 pref.sum (ds.drop 8)

private theorem base_H1_ok : checkBaseH1 = true := by decide +kernel

private lemma seed_le33 : ∀ d ∈ seedSet, d ≤ 33 := by
  intro d hd
  simp only [seedSet, seedList, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd
  omega

private lemma seed_sub_base : seedSet ⊆ baseNumberH1.properDivisors := by
  intro d hd
  simp only [seedSet, seedList, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact Nat.mem_properDivisors.mpr ⟨by decide, by decide⟩

private lemma baseSeedH1 :
    Covered seedSet 23 ((∑ d ∈ seedSet, d) - 23) ∧
      (∀ x, 0 < x → x < 23 → x ∉ HOLES_ALL → ∃ t ⊆ seedSet, ∑ d ∈ t, d = x) ∧
      ExtendableProper seedSet baseNumberH1 := by
  have hchk := base_H1_ok
  set m := baseNumberH1 with hm_def
  set ds := baseDivsH1 with hds_def
  set pref := ds.take 8 with hpref_def
  set rest := ds.drop 8 with hrest_def
  simp only [checkBaseH1, ← hm_def, ← hds_def, ← hpref_def, ← hrest_def,
    Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨hinc, hdvd⟩, hcomp⟩, hpref_eq⟩, hratio⟩, hbits⟩, hsmall_cov⟩, hgreedy⟩ := hchk
  have hnd : ds.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = ds := List.take_append_drop 8 ds
  have hnd_split : (pref ++ rest).Nodup := hsplit.symm ▸ hnd
  have hnd_pref : pref.Nodup := (List.nodup_append.mp hnd_split).1
  have hnd_rest : rest.Nodup := (List.nodup_append.mp hnd_split).2.1
  have hdisj_pr : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hmem
    exact (List.nodup_append.mp hnd_split).2.2 d (List.mem_toFinset.mp hmem) d hd rfl
  have hP_sum : ∑ d ∈ pref.toFinset, d = pref.sum := list_toFinset_sum hnd_pref
  have hD_eq : pref.toFinset ∪ rest.toFinset = ds.toFinset := by
    rw [← List.toFinset_append, hsplit]
  have hD_sum : ∑ d ∈ ds.toFinset, d = ds.sum := list_toFinset_sum hnd
  have hds_eq : ds.toFinset = m.properDivisors := by
    ext x
    constructor
    · intro hx
      have ⟨hmod, hlt⟩ := hdvd x (List.mem_toFinset.mp hx)
      exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hmod, hlt⟩
    · intro hx
      obtain ⟨hx_dvd, hx_lt⟩ := Nat.mem_properDivisors.mp hx
      have hm_val : m = 3 ^ 2 * 5 ^ 2 * 11 ^ 2 := rfl
      rw [hm_val] at hx_dvd
      obtain ⟨x2, c, hx2, hc, rfl⟩ := Nat.dvd_mul.mp hx_dvd
      obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hx2
      obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp ha
      obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp hb
      obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 11)).mp hc
      have hres := hcomp i (List.mem_range.mpr (by omega)) j (List.mem_range.mpr (by omega))
        k (List.mem_range.mpr (by omega))
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem] at hres
      rcases hres with hge | hmem
      · omega
      · exact List.mem_toFinset.mpr hmem
  have hP_fin : pref.toFinset = seedSet := by rw [hpref_eq]; rfl
  have hgrow : Grow seedSet m.properDivisors := by
    rw [← hds_eq, ← hD_eq, ← hP_fin]
    exact checkGreedy_grow (hP_sum.symm ▸ hgreedy) hnd_rest hdisj_pr Grow.start
  refine ⟨?_, ?_, ?_, hgrow, ?_⟩
  · intro x hlo hhi
    rw [← hP_fin, hP_sum] at hhi
    rw [← hP_fin]
    exact subsetSum_of_testBit hnd_pref (testBit_of_checkBitsRange hbits hlo hhi)
  · intro x hx_pos hx_lt hx_nh
    have hr := hsmall_cov x (List.mem_range.mpr hx_lt)
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at hr
    rcases hr with (hx0 | hmem) | htb
    · omega
    · exact absurd hmem hx_nh
    · rw [← hP_fin]
      exact subsetSum_of_testBit hnd_pref htb
  · show 100 ≤ 3 ^ 2 * 5 ^ 2 * 11 ^ 2; decide
  · rw [← hds_eq, hD_sum]; exact hratio

-- Odd-step abundancy and product bounds + modular projection + fuel-bounded verifiers

private def hasSmallFactor (p : ℕ) : Bool :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31].any (fun d => decide (d < p) && p % d == 0)

private lemma not_hasSmallFactor_of_prime {p : ℕ} (hp : p.Prime) :
    hasSmallFactor p = false := by
  simp only [hasSmallFactor, List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    not_and]
  intro d hd hlt hmod
  have hd_dvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
  rcases hp.eq_one_or_self_of_dvd d hd_dvd with h1 | hself
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    omega
  · omega

private def oddProd (c : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => c * oddProd (c + 2) k

private def oddAbNum (c : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => c * oddAbNum (c + 2) k

private def oddAbDen (c : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => (c - 1) * oddAbDen (c + 2) k

private lemma oddAbDen_pos (c : ℕ) (hc : 2 ≤ c) : ∀ k, 0 < oddAbDen c k
  | 0 => by simp [oddAbDen]
  | k + 1 => by
    dsimp only [oddAbDen]
    exact Nat.mul_pos (by omega) (oddAbDen_pos (c + 2) (by omega) k)

private lemma oddAb_bound1 {c q1 a1 : ℕ}
    (hc : 2 ≤ c) (hq1 : q1.Prime) (h1 : c ≤ q1) :
    sigma 1 (q1 ^ a1) * oddAbDen c 1 < q1 ^ a1 * oddAbNum c 1 := by
  dsimp only [oddAbDen, oddAbNum]
  have hb1 := sigma_prime_pow_bound_ge hq1 hc h1 a1
  simpa only [mul_one] using hb1

private lemma oddAb_bound2 {c q1 q2 a1 a2 : ℕ}
    (hc : 2 ≤ c) (hq1 : q1.Prime) (hq2 : q2.Prime)
    (h1 : c ≤ q1) (h2 : c + 2 ≤ q2) (h12 : q1 < q2) :
    sigma 1 (q1 ^ a1 * q2 ^ a2) * oddAbDen c 2 <
      (q1 ^ a1 * q2 ^ a2) * oddAbNum c 2 := by
  have hcop12 : Nat.Coprime (q1 ^ a1) (q2 ^ a2) := coprime_pow_of_lt hq1 hq2 h12 a1 a2
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop12]
  have hb1 := sigma_prime_pow_bound_ge hq1 hc h1 a1
  have hb2 := oddAb_bound1 (c := c + 2) (a1 := a2) (by omega) hq2 h2
  have hmul := Nat.mul_lt_mul'' hb1 hb2
  have hlhs : sigma 1 (q1 ^ a1) * sigma 1 (q2 ^ a2) * oddAbDen c 2 =
      sigma 1 (q1 ^ a1) * (c - 1) * (sigma 1 (q2 ^ a2) * oddAbDen (c + 2) 1) := by
    dsimp only [oddAbDen]; ring
  have hrhs : q1 ^ a1 * q2 ^ a2 * oddAbNum c 2 =
      q1 ^ a1 * c * (q2 ^ a2 * oddAbNum (c + 2) 1) := by
    dsimp only [oddAbNum]; ring
  rw [hlhs, hrhs]
  exact hmul

private lemma oddAb_bound3 {c q1 q2 q3 a1 a2 a3 : ℕ}
    (hc : 2 ≤ c) (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (h1 : c ≤ q1) (h2 : c + 2 ≤ q2) (h3 : c + 4 ≤ q3)
    (h12 : q1 < q2) (h23 : q2 < q3) :
    sigma 1 (q1 ^ a1 * q2 ^ a2 * q3 ^ a3) * oddAbDen c 3 <
      (q1 ^ a1 * q2 ^ a2 * q3 ^ a3) * oddAbNum c 3 := by
  have hcop1 : Nat.Coprime (q1 ^ a1) (q2 ^ a2 * q3 ^ a3) :=
    (coprime_pow_of_lt hq1 hq2 h12 a1 a2).mul_right
      (coprime_pow_of_lt hq1 hq3 (h12.trans h23) a1 a3)
  have hsig : sigma 1 (q1 ^ a1 * q2 ^ a2 * q3 ^ a3) =
      sigma 1 (q1 ^ a1) * sigma 1 (q2 ^ a2 * q3 ^ a3) := by
    rw [show q1 ^ a1 * q2 ^ a2 * q3 ^ a3 = q1 ^ a1 * (q2 ^ a2 * q3 ^ a3) by ring,
      isMultiplicative_sigma.map_mul_of_coprime hcop1]
  rw [hsig]
  have hb1 := sigma_prime_pow_bound_ge hq1 hc h1 a1
  have hb2 := oddAb_bound2 (c := c + 2) (a1 := a2) (a2 := a3) (by omega) hq2 hq3 h2 (by omega) h23
  have hmul := Nat.mul_lt_mul'' hb1 hb2
  have hlhs : sigma 1 (q1 ^ a1) * sigma 1 (q2 ^ a2 * q3 ^ a3) * oddAbDen c 3 =
      sigma 1 (q1 ^ a1) * (c - 1) * (sigma 1 (q2 ^ a2 * q3 ^ a3) * oddAbDen (c + 2) 2) := by
    dsimp only [oddAbDen]; ring
  have hrhs : q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * oddAbNum c 3 =
      q1 ^ a1 * c * (q2 ^ a2 * q3 ^ a3 * oddAbNum (c + 2) 2) := by
    dsimp only [oddAbNum]; ring
  rw [hlhs, hrhs]
  exact hmul

private lemma oddAb_bound4 {c q1 q2 q3 q4 a1 a2 a3 a4 : ℕ}
    (hc : 2 ≤ c) (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (h1 : c ≤ q1) (h2 : c + 2 ≤ q2) (h3 : c + 4 ≤ q3) (h4 : c + 6 ≤ q4)
    (h12 : q1 < q2) (h23 : q2 < q3) (h34 : q3 < q4) :
    sigma 1 (q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4) * oddAbDen c 4 <
      (q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4) * oddAbNum c 4 := by
  have hcop1 : Nat.Coprime (q1 ^ a1) (q2 ^ a2 * q3 ^ a3 * q4 ^ a4) :=
    ((coprime_pow_of_lt hq1 hq2 h12 a1 a2).mul_right
      (coprime_pow_of_lt hq1 hq3 (h12.trans h23) a1 a3)).mul_right
      (coprime_pow_of_lt hq1 hq4 ((h12.trans h23).trans h34) a1 a4)
  have hsig : sigma 1 (q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4) =
      sigma 1 (q1 ^ a1) * sigma 1 (q2 ^ a2 * q3 ^ a3 * q4 ^ a4) := by
    rw [show q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 = q1 ^ a1 * (q2 ^ a2 * q3 ^ a3 * q4 ^ a4) by ring,
      isMultiplicative_sigma.map_mul_of_coprime hcop1]
  rw [hsig]
  have hb1 := sigma_prime_pow_bound_ge hq1 hc h1 a1
  have hb3 := oddAb_bound3 (c := c + 2) (a1 := a2) (a2 := a3) (a3 := a4) (by omega)
    hq2 hq3 hq4 h2 (by omega) (by omega) h23 h34
  have hmul := Nat.mul_lt_mul'' hb1 hb3
  have hlhs : sigma 1 (q1 ^ a1) * sigma 1 (q2 ^ a2 * q3 ^ a3 * q4 ^ a4) * oddAbDen c 4 =
      sigma 1 (q1 ^ a1) * (c - 1) * (sigma 1 (q2 ^ a2 * q3 ^ a3 * q4 ^ a4) * oddAbDen (c + 2) 3) := by
    dsimp only [oddAbDen]; ring
  have hrhs : q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * oddAbNum c 4 =
      q1 ^ a1 * c * (q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * oddAbNum (c + 2) 3) := by
    dsimp only [oddAbNum]; ring
  rw [hlhs, hrhs]
  exact hmul

private lemma oddAb_bound5 {c q1 q2 q3 q4 q5 a1 a2 a3 a4 a5 : ℕ}
    (hc : 2 ≤ c) (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime) (hq5 : q5.Prime)
    (h1 : c ≤ q1) (h2 : c + 2 ≤ q2) (h3 : c + 4 ≤ q3) (h4 : c + 6 ≤ q4) (h5 : c + 8 ≤ q5)
    (h12 : q1 < q2) (h23 : q2 < q3) (h34 : q3 < q4) (h45 : q4 < q5) :
    sigma 1 (q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5) * oddAbDen c 5 <
      (q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5) * oddAbNum c 5 := by
  have hcop1 : Nat.Coprime (q1 ^ a1) (q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5) :=
    (((coprime_pow_of_lt hq1 hq2 h12 a1 a2).mul_right
      (coprime_pow_of_lt hq1 hq3 (h12.trans h23) a1 a3)).mul_right
      (coprime_pow_of_lt hq1 hq4 ((h12.trans h23).trans h34) a1 a4)).mul_right
      (coprime_pow_of_lt hq1 hq5 (((h12.trans h23).trans h34).trans h45) a1 a5)
  have hsig : sigma 1 (q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5) =
      sigma 1 (q1 ^ a1) * sigma 1 (q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5) := by
    rw [show q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 =
      q1 ^ a1 * (q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5) by ring,
      isMultiplicative_sigma.map_mul_of_coprime hcop1]
  rw [hsig]
  have hb1 := sigma_prime_pow_bound_ge hq1 hc h1 a1
  have hb4 := oddAb_bound4 (c := c + 2) (a1 := a2) (a2 := a3) (a3 := a4) (a4 := a5) (by omega)
    hq2 hq3 hq4 hq5 h2 (by omega) (by omega) (by omega) h23 h34 h45
  have hmul := Nat.mul_lt_mul'' hb1 hb4
  have hlhs : sigma 1 (q1 ^ a1) * sigma 1 (q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5) * oddAbDen c 5 =
      sigma 1 (q1 ^ a1) * (c - 1) *
        (sigma 1 (q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5) * oddAbDen (c + 2) 4) := by
    dsimp only [oddAbDen]; ring
  have hrhs : q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * oddAbNum c 5 =
      q1 ^ a1 * c * (q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * oddAbNum (c + 2) 4) := by
    dsimp only [oddAbNum]; ring
  rw [hlhs, hrhs]
  exact hmul

private lemma ab_contradiction {m R s c k : ℕ}
    (_ : 0 < R) (hden_pos : 0 < oddAbDen c k)
    (hab : 2 * (m * R) < s * sigma 1 R)
    (hbound : sigma 1 R * oddAbDen c k < R * oddAbNum c k)
    (hdead : s * oddAbNum c k ≤ 2 * m * oddAbDen c k) : False := by
  have h1 : 2 * (m * R) * oddAbDen c k < s * sigma 1 R * oddAbDen c k :=
    Nat.mul_lt_mul_of_pos_right hab hden_pos
  have h2 : s * sigma 1 R * oddAbDen c k ≤ s * (R * oddAbNum c k) := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left s (le_of_lt hbound)
  have h3 : s * (R * oddAbNum c k) ≤ 2 * m * oddAbDen c k * R := by
    calc
      s * (R * oddAbNum c k) = (s * oddAbNum c k) * R := by ring
      _ ≤ (2 * m * oddAbDen c k) * R := Nat.mul_le_mul_right R hdead
  have h4 : 2 * (m * R) * oddAbDen c k = 2 * m * oddAbDen c k * R := by ring
  omega

private def extGcdNat (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, s0, _ => s0
  | fuel + 1, r0, r1, s0, s1 =>
    if r1 == 0 then s0
    else
      let q := r0 / r1
      extGcdNat m fuel r1 (r0 % r1) s1 ((s0 + m - (q * s1) % m) % m)

private def findInv (a m : ℕ) : ℕ :=
  if m ≤ 1 then 0
  else extGcdNat m 100 (a % m) m 1 0

private def modKillsOne (m s min_tail E : ℕ) : Bool :=
  let g := Nat.gcd (2 * m) s
  if E % g == 0 then
    let s_red := s / g
    let a := (2 * m) / g
    let b := E / g
    let u := findInv a s_red
    let r0 := (s_red - (b * u) % s_red) % s_red
    let k := if min_tail ≤ r0 then 0 else (min_tail - r0 + s_red - 1) / s_red
    let r1 := r0 + k * s_red
    let rMin := if r1 % 2 = 0 then r1 + s_red else r1
    decide (0 < s_red) &&
    ((a * u) % s_red == 1 % s_red) &&
    (((s_red % 2 == 0) && (r0 % 2 == 0)) || decide (LIMIT ≤ m * rMin))
  else true

private lemma modKillsOne_sound {m s min_tail E R : ℕ}
    (hs_pos : 0 < s) (hmin : min_tail ≤ R) (hlim : m * R < LIMIT) (hodd : Odd R)
    (hdvd : s ∣ 2 * m * R + E) (hchk : modKillsOne m s min_tail E = true) : False := by
  set g := Nat.gcd (2 * m) s
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right (2 * m) hs_pos
  have hg_2m : g ∣ 2 * m := Nat.gcd_dvd_left (2 * m) s
  have hg_s : g ∣ s := Nat.gcd_dvd_right (2 * m) s
  have hg_E : g ∣ E := (Nat.dvd_add_right (dvd_mul_of_dvd_left hg_2m R)).mp (hg_s.trans hdvd)
  have hE_mod : E % g = 0 := Nat.mod_eq_zero_of_dvd hg_E
  set s_red := s / g
  set a := (2 * m) / g
  set b := E / g
  set u := findInv a s_red
  set r0 := (s_red - (b * u) % s_red) % s_red
  set k := if min_tail ≤ r0 then 0 else (min_tail - r0 + s_red - 1) / s_red
  set r1 := r0 + k * s_red
  set rMin := if r1 % 2 = 0 then r1 + s_red else r1
  have hchk' : (0 < s_red ∧ (a * u) % s_red = 1 % s_red) ∧
      ((s_red % 2 = 0 ∧ r0 % 2 = 0) ∨ LIMIT ≤ m * rMin) := by
    dsimp only [modKillsOne] at hchk
    rw [if_pos (beq_iff_eq.mpr hE_mod)] at hchk
    simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] using hchk
  obtain ⟨⟨hs_red_pos, hinv⟩, hkill⟩ := hchk'
  have hs_red_dvd : s_red ∣ a * R + b := by
    have h1 : g * s_red = s := Nat.mul_div_cancel' hg_s
    have h2 : g * a = 2 * m := Nat.mul_div_cancel' hg_2m
    have h3 : g * b = E := Nat.mul_div_cancel' hg_E
    have h4 : g * s_red ∣ g * (a * R + b) := by
      rw [h1, mul_add, ← mul_assoc, h2, h3]
      exact hdvd
    exact (Nat.mul_dvd_mul_iff_left hg_pos).mp h4
  have hdvd_u : s_red ∣ (a * u) * R + b * u := by
    have h5 : u * (a * R + b) = (a * u) * R + b * u := by ring
    exact h5 ▸ dvd_mul_of_dvd_right hs_red_dvd u
  have hmod0 : (R % s_red + (b * u) % s_red) % s_red = 0 := by
    have h0 := Nat.mod_eq_zero_of_dvd hdvd_u
    rw [Nat.add_mod, Nat.mul_mod, hinv, ← Nat.mul_mod, Nat.one_mul] at h0
    exact h0
  have hr0_eq : R % s_red = r0 := by
    have hrc_dvd : s_red ∣ R % s_red + (b * u) % s_red := Nat.dvd_of_mod_eq_zero hmod0
    rcases hrc_dvd with ⟨t, ht⟩
    have hlt1 : R % s_red < s_red := Nat.mod_lt R hs_red_pos
    have hlt2 : (b * u) % s_red < s_red := Nat.mod_lt _ hs_red_pos
    have ht_le : t ≤ 1 := by nlinarith only [ht, hlt1, hlt2]
    dsimp only [r0]
    interval_cases t
    · have hr : R % s_red = 0 := by omega
      have hc : (b * u) % s_red = 0 := by omega
      rw [hr, hc, Nat.sub_zero, Nat.mod_self]
    · have hsum : R % s_red + (b * u) % s_red = s_red := by omega
      have hsub_lt : s_red - (b * u) % s_red < s_red := by omega
      rw [Nat.mod_eq_of_lt hsub_lt]
      omega
  have hR_eq : R = r0 + (R / s_red) * s_red := by
    have hdm := Nat.mod_add_div R s_red
    rw [hr0_eq, mul_comm] at hdm
    exact hdm.symm
  have hR_odd : R % 2 = 1 := Nat.odd_iff.mp hodd
  rcases hkill with ⟨hs_ev, hr0_ev⟩ | hbig
  · have hR_ev : R % 2 = 0 := by
      rw [hR_eq, Nat.add_mod, Nat.mul_mod, hs_ev, hr0_ev]
      norm_num
    omega
  · have hk_le : k ≤ R / s_red := by
      dsimp only [k]
      split_ifs with hle
      · exact Nat.zero_le _
      · have hlt_mul : min_tail - r0 + s_red - 1 < (R / s_red + 1) * s_red := by
          have : (R / s_red + 1) * s_red = (R / s_red) * s_red + s_red := by ring
          omega
        have hlt_div : (min_tail - r0 + s_red - 1) / s_red < R / s_red + 1 :=
          Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        omega
    have hr1_le : r1 ≤ R := by
      dsimp only [r1]
      have := Nat.mul_le_mul_right s_red hk_le
      omega
    have hrMin_le : rMin ≤ R := by
      dsimp only [rMin]
      split_ifs with hev
      · have hne : r1 ≠ R := by
          intro h
          rw [h] at hev
          omega
        have hk_lt : k < R / s_red := by
          by_contra hge
          have hkeq : k = R / s_red := by omega
          apply hne
          dsimp only [r1]
          rw [hkeq, ← hR_eq]
        have hk1 : k + 1 ≤ R / s_red := by omega
        have := Nat.mul_le_mul_right s_red hk1
        have hstep : r1 + s_red = r0 + (k + 1) * s_red := by dsimp only [r1]; ring
        omega
      · exact hr1_le
    have hmul := Nat.mul_le_mul_left m hrMin_le
    omega

private def checkP7Loop (m s E : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, p7 =>
    decide (LIMIT ≤ m * oddProd p7 3) ||
    decide (s * oddAbNum p7 3 ≤ 2 * m * oddAbDen p7 3) ||
    ((hasSmallFactor p7 ||
      (List.range 2).all (fun e7' =>
        let e7 := e7' + 1
        let m2 := m * p7 ^ e7
        let min2 := oddProd (p7 + 2) 2
        decide (LIMIT ≤ m2 * min2) ||
        (let s2 := s * powSum p7 e7
         decide (2 * m2 ≤ s2) ||
         decide (s2 * oddAbNum (p7 + 2) 2 ≤ 2 * m2 * oddAbDen (p7 + 2) 2) ||
         modKillsOne m2 s2 min2 E))) &&
     checkP7Loop m s E fuel (p7 + 2))

private def checkP6Loop (m s E : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, p6 =>
    decide (LIMIT ≤ m * oddProd p6 4) ||
    decide (s * oddAbNum p6 4 ≤ 2 * m * oddAbDen p6 4) ||
    ((hasSmallFactor p6 ||
      (List.range 2).all (fun e6' =>
        let e6 := e6' + 1
        let m2 := m * p6 ^ e6
        let min3 := oddProd (p6 + 2) 3
        decide (LIMIT ≤ m2 * min3) ||
        (let s2 := s * powSum p6 e6
         decide (2 * m2 ≤ s2) ||
         decide (s2 * oddAbNum (p6 + 2) 3 ≤ 2 * m2 * oddAbDen (p6 + 2) 3) ||
         modKillsOne m2 s2 min3 E ||
         checkP7Loop m2 s2 E 700 (p6 + 2)))) &&
     checkP6Loop m s E fuel (p6 + 2))

private def checkP5One (m4 s4 p5 E : ℕ) : Bool :=
  let min4 := oddProd (p5 + 2) 4
  (List.range 2).all (fun e5' =>
    let e5 := e5' + 1
    let m5 := m4 * p5 ^ e5
    decide (LIMIT ≤ m5 * min4) ||
    (let s5 := s4 * powSum p5 e5
     decide (2 * m5 ≤ s5) ||
     decide (s5 * oddAbNum (p5 + 2) 4 ≤ 2 * m5 * oddAbDen (p5 + 2) 4) ||
     modKillsOne m5 s5 min4 E ||
     checkP6Loop m5 s5 E 500 (p5 + 2)))

private def checkP5Loop (m4 s4 E : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, p5 =>
    decide (LIMIT ≤ m4 * oddProd p5 5) ||
    decide (s4 * oddAbNum p5 5 ≤ 2 * m4 * oddAbDen p5 5) ||
    ((hasSmallFactor p5 || checkP5One m4 s4 p5 E) &&
     checkP5Loop m4 s4 E fuel (p5 + 2))

private def checkE3Ge3 : Bool :=
  [3, 4, 5].all (fun e3 =>
    let m3 := 225 * 11 ^ e3
    let s3 := 403 * powSum 11 e3
    HOLES.all (fun E => modKillsOne m3 s3 (oddProd 151 6) E))

private def checkP4ForE (E : ℕ) : Bool :=
  P4LIST.all (fun p4 =>
    let min5 := oddProd (p4 + 2) 5
    (List.range 2).all (fun e4' =>
      let e4 := e4' + 1
      let m4 := 27225 * p4 ^ e4
      decide (LIMIT ≤ m4 * min5) ||
      (let s4 := 53599 * powSum p4 e4
       decide (2 * m4 ≤ s4) ||
       decide (s4 * oddAbNum (p4 + 2) 5 ≤ 2 * m4 * oddAbDen (p4 + 2) 5) ||
       modKillsOne m4 s4 min5 E ||
       (if p4 = 151 then P5_151.all (fun p5 => checkP5One m4 s4 p5 E)
        else if p4 = 157 then P5_157.all (fun p5 => checkP5One m4 s4 p5 E)
        else if p4 = 181 then P5_181.all (fun p5 => checkP5One m4 s4 p5 E)
        else checkP5Loop m4 s4 E 150 (p4 + 2)))))

private theorem e3_ge3_killed : checkE3Ge3 = true := by decide +kernel

private theorem all_E2_killed : checkP4ForE 2 = true := by decide +kernel

private theorem all_E22_killed : checkP4ForE 22 = true := by decide +kernel

-- Unconditional lifting to n and E in {2, 22}

private lemma two_dvd_sigma_n {n e3 p4 e4 p5 e5 p6 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (he3_ge : 2 ≤ e3) (hp4_ge : 151 ≤ p4) (hp4_pr : p4.Prime) (hp4_odd : Odd p4) (he4_pos : 0 < e4)
    (hp5_ge : p4 + 2 ≤ p5) (hp5_pr : p5.Prime) (hp5_odd : Odd p5) (he5_pos : 0 < e5)
    (hp6_ge : p5 + 2 ≤ p6) (hp6_pr : p6.Prime) (hp6_odd : Odd p6) (he6_pos : 0 < e6)
    (hp7_ge : p6 + 2 ≤ p7) (hp7_pr : p7.Prime) (hp7_odd : Odd p7) (he7_pos : 0 < e7)
    (hp8_ge : p7 + 2 ≤ p8) (hp8_pr : p8.Prime) (hp8_odd : Odd p8) (he8_pos : 0 < e8)
    (hp9_ge : p8 + 2 ≤ p9) (hp9_pr : p9.Prime) (hp9_odd : Odd p9) (he9_pos : 0 < e9)
    (hn_eq : n = 3 ^ 2 * 5 ^ 2 * 11 ^ e3 * p4 ^ e4 * p5 ^ e5 *
      p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)
    (hlim : n < LIMIT) : 2 ∣ sigma 1 n := by
  have h3_pr : Nat.Prime 3 := by decide
  have h5_pr : Nat.Prime 5 := by decide
  have h11_pr : Nat.Prime 11 := by decide
  by_contra hndvd
  have hodd_n : sigma 1 n % 2 = 1 := by omega
  have hsig_n : sigma 1 n =
      sigma 1 (3 ^ 2) * sigma 1 (5 ^ 2) * sigma 1 (11 ^ e3) *
      sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5) * sigma 1 (p6 ^ e6) *
      sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8) * sigma 1 (p9 ^ e9) := by
    rw [hn_eq]
    have hc9 : Nat.Coprime (3 ^ 2 * 5 ^ 2 * 11 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) (p9 ^ e9) :=
      (((((((coprime_pow_of_lt h3_pr hp9_pr (by omega) 2 e9).mul_left
        (coprime_pow_of_lt h5_pr hp9_pr (by omega) 2 e9)).mul_left
        (coprime_pow_of_lt h11_pr hp9_pr (by omega) e3 e9)).mul_left
        (coprime_pow_of_lt hp4_pr hp9_pr (by omega) e4 e9)).mul_left
        (coprime_pow_of_lt hp5_pr hp9_pr (by omega) e5 e9)).mul_left
        (coprime_pow_of_lt hp6_pr hp9_pr (by omega) e6 e9)).mul_left
        (coprime_pow_of_lt hp7_pr hp9_pr (by omega) e7 e9)).mul_left
        (coprime_pow_of_lt hp8_pr hp9_pr (by omega) e8 e9)
    have hc8 : Nat.Coprime (3 ^ 2 * 5 ^ 2 * 11 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) (p8 ^ e8) :=
      ((((((coprime_pow_of_lt h3_pr hp8_pr (by omega) 2 e8).mul_left
        (coprime_pow_of_lt h5_pr hp8_pr (by omega) 2 e8)).mul_left
        (coprime_pow_of_lt h11_pr hp8_pr (by omega) e3 e8)).mul_left
        (coprime_pow_of_lt hp4_pr hp8_pr (by omega) e4 e8)).mul_left
        (coprime_pow_of_lt hp5_pr hp8_pr (by omega) e5 e8)).mul_left
        (coprime_pow_of_lt hp6_pr hp8_pr (by omega) e6 e8)).mul_left
        (coprime_pow_of_lt hp7_pr hp8_pr (by omega) e7 e8)
    have hc7 : Nat.Coprime (3 ^ 2 * 5 ^ 2 * 11 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) (p7 ^ e7) :=
      (((((coprime_pow_of_lt h3_pr hp7_pr (by omega) 2 e7).mul_left
        (coprime_pow_of_lt h5_pr hp7_pr (by omega) 2 e7)).mul_left
        (coprime_pow_of_lt h11_pr hp7_pr (by omega) e3 e7)).mul_left
        (coprime_pow_of_lt hp4_pr hp7_pr (by omega) e4 e7)).mul_left
        (coprime_pow_of_lt hp5_pr hp7_pr (by omega) e5 e7)).mul_left
        (coprime_pow_of_lt hp6_pr hp7_pr (by omega) e6 e7)
    have hc6 : Nat.Coprime (3 ^ 2 * 5 ^ 2 * 11 ^ e3 * p4 ^ e4 * p5 ^ e5) (p6 ^ e6) :=
      ((((coprime_pow_of_lt h3_pr hp6_pr (by omega) 2 e6).mul_left
        (coprime_pow_of_lt h5_pr hp6_pr (by omega) 2 e6)).mul_left
        (coprime_pow_of_lt h11_pr hp6_pr (by omega) e3 e6)).mul_left
        (coprime_pow_of_lt hp4_pr hp6_pr (by omega) e4 e6)).mul_left
        (coprime_pow_of_lt hp5_pr hp6_pr (by omega) e5 e6)
    have hc5 : Nat.Coprime (3 ^ 2 * 5 ^ 2 * 11 ^ e3 * p4 ^ e4) (p5 ^ e5) :=
      (((coprime_pow_of_lt h3_pr hp5_pr (by omega) 2 e5).mul_left
        (coprime_pow_of_lt h5_pr hp5_pr (by omega) 2 e5)).mul_left
        (coprime_pow_of_lt h11_pr hp5_pr (by omega) e3 e5)).mul_left
        (coprime_pow_of_lt hp4_pr hp5_pr (by omega) e4 e5)
    have hc4 : Nat.Coprime (3 ^ 2 * 5 ^ 2 * 11 ^ e3) (p4 ^ e4) :=
      ((coprime_pow_of_lt h3_pr hp4_pr (by omega) 2 e4).mul_left
        (coprime_pow_of_lt h5_pr hp4_pr (by omega) 2 e4)).mul_left
        (coprime_pow_of_lt h11_pr hp4_pr (by omega) e3 e4)
    have hc3 : Nat.Coprime (3 ^ 2 * 5 ^ 2) (11 ^ e3) :=
      (coprime_pow_of_lt h3_pr h11_pr (by omega) 2 e3).mul_left
        (coprime_pow_of_lt h5_pr h11_pr (by omega) 2 e3)
    have hc2 : Nat.Coprime (3 ^ 2) (5 ^ 2) := coprime_pow_of_lt h3_pr h5_pr (by omega) 2 2
    rw [isMultiplicative_sigma.map_mul_of_coprime hc9,
      isMultiplicative_sigma.map_mul_of_coprime hc8,
      isMultiplicative_sigma.map_mul_of_coprime hc7,
      isMultiplicative_sigma.map_mul_of_coprime hc6,
      isMultiplicative_sigma.map_mul_of_coprime hc5,
      isMultiplicative_sigma.map_mul_of_coprime hc4,
      isMultiplicative_sigma.map_mul_of_coprime hc3,
      isMultiplicative_sigma.map_mul_of_coprime hc2]
  have hfac_odd : ∀ {a b : ℕ}, (a * b) % 2 = 1 → a % 2 = 1 ∧ b % 2 = 1 := by
    intro a b h
    rw [Nat.mul_mod] at h
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
      simp [ha, hb] at h ⊢
  rw [hsig_n] at hodd_n
  obtain ⟨hodd8, hp9_sig⟩ := hfac_odd hodd_n
  obtain ⟨hodd7, hp8_sig⟩ := hfac_odd hodd8
  obtain ⟨hodd6, hp7_sig⟩ := hfac_odd hodd7
  obtain ⟨hodd5, hp6_sig⟩ := hfac_odd hodd6
  obtain ⟨hodd4, hp5_sig⟩ := hfac_odd hodd5
  obtain ⟨_, hp4_sig⟩ := hfac_odd hodd4
  have he4_ev : e4 % 2 = 0 := by rw [← powSum_eq_sigma hp4_pr, powSum_mod2 hp4_odd] at hp4_sig; omega
  have he5_ev : e5 % 2 = 0 := by rw [← powSum_eq_sigma hp5_pr, powSum_mod2 hp5_odd] at hp5_sig; omega
  have he6_ev : e6 % 2 = 0 := by rw [← powSum_eq_sigma hp6_pr, powSum_mod2 hp6_odd] at hp6_sig; omega
  have he7_ev : e7 % 2 = 0 := by rw [← powSum_eq_sigma hp7_pr, powSum_mod2 hp7_odd] at hp7_sig; omega
  have he8_ev : e8 % 2 = 0 := by rw [← powSum_eq_sigma hp8_pr, powSum_mod2 hp8_odd] at hp8_sig; omega
  have he9_ev : e9 % 2 = 0 := by rw [← powSum_eq_sigma hp9_pr, powSum_mod2 hp9_odd] at hp9_sig; omega
  have h11 : 11 ^ 2 ≤ 11 ^ e3 := Nat.pow_le_pow_right (by omega) he3_ge
  have h4 : 151 ^ 2 ≤ p4 ^ e4 :=
    (Nat.pow_le_pow_left hp4_ge 2).trans (Nat.pow_le_pow_right hp4_pr.pos (by omega))
  have h5 : 153 ^ 2 ≤ p5 ^ e5 :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right hp5_pr.pos (by omega))
  have h6 : 155 ^ 2 ≤ p6 ^ e6 :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right hp6_pr.pos (by omega))
  have h7 : 157 ^ 2 ≤ p7 ^ e7 :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right hp7_pr.pos (by omega))
  have h8 : 159 ^ 2 ≤ p8 ^ e8 :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right hp8_pr.pos (by omega))
  have h9 : 161 ^ 2 ≤ p9 ^ e9 :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right hp9_pr.pos (by omega))
  have hmul : 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 151 ^ 2 * 153 ^ 2 * 155 ^ 2 * 157 ^ 2 * 159 ^ 2 * 161 ^ 2 ≤ n := by
    rw [hn_eq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h11) h4) h5) h6) h7) h8) h9
  have hL : LIMIT ≤ 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 151 ^ 2 * 153 ^ 2 * 155 ^ 2 * 157 ^ 2 * 159 ^ 2 * 161 ^ 2 := by
    decide
  omega

private lemma excess_in_holes {n e3 p4 e4 p5 e5 p6 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (he3_ge : 2 ≤ e3)
    (hp4_mem : p4 ∈ P4LIST) (hp4_pr : p4.Prime) (hp4_odd : Odd p4) (he4_pos : 0 < e4)
    (hp5_ge : p4 + 2 ≤ p5) (hp5_pr : p5.Prime) (hp5_odd : Odd p5) (he5_pos : 0 < e5)
    (hp6_ge : p5 + 2 ≤ p6) (hp6_pr : p6.Prime) (hp6_odd : Odd p6) (he6_pos : 0 < e6)
    (hp7_ge : p6 + 2 ≤ p7) (hp7_pr : p7.Prime) (hp7_odd : Odd p7) (he7_pos : 0 < e7)
    (hp8_ge : p7 + 2 ≤ p8) (hp8_pr : p8.Prime) (hp8_odd : Odd p8) (he8_pos : 0 < e8)
    (hp9_ge : p8 + 2 ≤ p9) (hp9_pr : p9.Prime) (hp9_odd : Odd p9) (he9_pos : 0 < e9)
    (hn_eq : n = 3 ^ 2 * 5 ^ 2 * 11 ^ e3 * p4 ^ e4 * p5 ^ e5 *
      p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)
    (hlim : n < LIMIT) (hab : n.Abundant) (hnp : ¬ n.Pseudoperfect)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) :
    sigma 1 n - 2 * n ∈ HOLES := by
  have h3_pr : Nat.Prime 3 := by decide
  have h5_pr : Nat.Prime 5 := by decide
  have h11_pr : Nat.Prime 11 := by decide
  have hsig_gt : 2 * n < sigma 1 n := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp hab
  have hp4_bounds : 151 ≤ p4 ∧ p4 ≤ 211 := by
    simp only [P4LIST, List.mem_cons, List.not_mem_nil, or_false] at hp4_mem
    omega
  have hp4_ge151 : 151 ≤ p4 := hp4_bounds.1
  have hp4_le211 : p4 ≤ 211 := hp4_bounds.2
  set m3 := 3 ^ 2 * 5 ^ 2 * 11 ^ e3
  set m4 := m3 * p4 ^ e4
  set m5 := m4 * p5 ^ e5
  set m6 := m5 * p6 ^ e6
  set m7 := m6 * p7 ^ e7
  set M := m7 * p8 ^ e8
  have hn_M : n = M * p9 ^ e9 := hn_eq
  have h11_pow : 11 ^ 2 ≤ 11 ^ e3 := Nat.pow_le_pow_right (by omega) he3_ge
  have hp4_pow : p4 ≤ p4 ^ e4 := pow_ge_self he4_pos
  have hp5_pow : p5 ≤ p5 ^ e5 := pow_ge_self he5_pos
  have hp6_pow : p6 ≤ p6 ^ e6 := pow_ge_self he6_pos
  have hp7_pow : p7 ≤ p7 ^ e7 := pow_ge_self he7_pos
  have hp8_pow : p8 ≤ p8 ^ e8 := pow_ge_self he8_pos
  have hp9_pow : p9 ≤ p9 ^ e9 := pow_ge_self he9_pos
  have hm3_ge : 27225 ≤ m3 := by
    dsimp only [m3]
    calc
      27225 = 3 ^ 2 * 5 ^ 2 * 11 ^ 2 := by decide
      _ ≤ 3 ^ 2 * 5 ^ 2 * 11 ^ e3 := Nat.mul_le_mul_left _ h11_pow
  have hm4_ge : 4110975 ≤ m4 := by
    dsimp only [m4]
    calc
      4110975 = 27225 * 151 := by decide
      _ ≤ m3 * p4 ^ e4 := Nat.mul_le_mul hm3_ge (hp4_ge151.trans hp4_pow)
  have hm5_ge : 628979175 ≤ m5 := by
    dsimp only [m5]
    calc
      628979175 = 4110975 * 153 := by decide
      _ ≤ m4 * p5 ^ e5 := Nat.mul_le_mul hm4_ge ((by omega : 153 ≤ p5).trans hp5_pow)
  have hm6_ge : 97491772125 ≤ m6 := by
    dsimp only [m6]
    calc
      97491772125 = 628979175 * 155 := by decide
      _ ≤ m5 * p6 ^ e6 := Nat.mul_le_mul hm5_ge ((by omega : 155 ≤ p6).trans hp6_pow)
  have hm7_ge : 15306208223625 ≤ m7 := by
    dsimp only [m7]
    calc
      15306208223625 = 97491772125 * 157 := by decide
      _ ≤ m6 * p7 ^ e7 := Nat.mul_le_mul hm6_ge ((by omega : 157 ≤ p7).trans hp7_pow)
  have hM_ge : 2433687107556375 ≤ M := by
    dsimp only [M]
    calc
      2433687107556375 = 15306208223625 * 159 := by decide
      _ ≤ m7 * p8 ^ e8 := Nat.mul_le_mul hm7_ge ((by omega : 159 ≤ p8).trans hp8_pow)
  have hn_ge_M : M ≤ n := by rw [hn_M]; exact Nat.le_mul_of_pos_right M (pow_pos hp9_pr.pos e9)
  obtain ⟨hP_cov, hP_small, hP_ext⟩ := baseSeedH1
  have hext3 := extend_pow_proper h11_pr seed_le33
    (by show 10 * (46 + 11 * 33) ≤ 9 * baseNumberH1; decide) hP_ext (e3 - 2)
  have hm3_ext_eq : baseNumberH1 * 11 ^ (e3 - 2) = m3 := by
    dsimp only [baseNumberH1, m3]
    rw [mul_assoc, ← pow_add, show 2 + (e3 - 2) = e3 by omega]
  have hext_m3 : ExtendableProper seedSet m3 := hm3_ext_eq ▸ hext3
  have hext_m4 : ExtendableProper seedSet m4 :=
    extend_pow_proper hp4_pr seed_le33 (by omega) hext_m3 e4
  have hp5_le : p5 ≤ 753 := by
    by_contra hgt
    have h5 : 754 * 754 * 754 * 754 * 754 ≤ p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        ((by omega : 754 ≤ p5).trans hp5_pow) ((by omega : 754 ≤ p6).trans hp6_pow))
        ((by omega : 754 ≤ p7).trans hp7_pow)) ((by omega : 754 ≤ p8).trans hp8_pow))
        ((by omega : 754 ≤ p9).trans hp9_pow)
    have hmul : 4110975 * (754 * 754 * 754 * 754 * 754) ≤ n := by
      rw [hn_M]
      calc
        4110975 * (754 * 754 * 754 * 754 * 754)
            ≤ m4 * (p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := Nat.mul_le_mul hm4_ge h5
        _ = M * p9 ^ e9 := by dsimp only [M, m7, m6, m5]; ring
    have hL : LIMIT ≤ 4110975 * (754 * 754 * 754 * 754 * 754) := by decide
    omega
  have hext_m5 : ExtendableProper seedSet m5 :=
    extend_pow_proper hp5_pr seed_le33 (by omega) hext_m4 e5
  have hp6_le : p6 ≤ 1122 := by
    by_contra hgt
    have h4 : 1123 * 1123 * 1123 * 1123 ≤ p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        ((by omega : 1123 ≤ p6).trans hp6_pow) ((by omega : 1123 ≤ p7).trans hp7_pow))
        ((by omega : 1123 ≤ p8).trans hp8_pow)) ((by omega : 1123 ≤ p9).trans hp9_pow)
    have hmul : 628979175 * (1123 * 1123 * 1123 * 1123) ≤ n := by
      rw [hn_M]
      calc
        628979175 * (1123 * 1123 * 1123 * 1123)
            ≤ m5 * (p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := Nat.mul_le_mul hm5_ge h4
        _ = M * p9 ^ e9 := by dsimp only [M, m7, m6]; ring
    have hL : LIMIT ≤ 628979175 * (1123 * 1123 * 1123 * 1123) := by decide
    omega
  have hext_m6 : ExtendableProper seedSet m6 :=
    extend_pow_proper hp6_pr seed_le33 (by omega) hext_m5 e6
  have hp7_le : p7 ≤ 2172 := by
    by_contra hgt
    have h3 : 2173 * 2173 * 2173 ≤ p7 ^ e7 * p8 ^ e8 * p9 ^ e9 :=
      Nat.mul_le_mul (Nat.mul_le_mul ((by omega : 2173 ≤ p7).trans hp7_pow)
        ((by omega : 2173 ≤ p8).trans hp8_pow)) ((by omega : 2173 ≤ p9).trans hp9_pow)
    have hmul : 97491772125 * (2173 * 2173 * 2173) ≤ n := by
      rw [hn_M]
      calc
        97491772125 * (2173 * 2173 * 2173)
            ≤ m6 * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := Nat.mul_le_mul hm6_ge h3
        _ = M * p9 ^ e9 := by dsimp only [M, m7]; ring
    have hL : LIMIT ≤ 97491772125 * (2173 * 2173 * 2173) := by decide
    omega
  have hext_m7 : ExtendableProper seedSet m7 :=
    extend_pow_proper hp7_pr seed_le33 (by omega) hext_m6 e7
  have hp8_le : p8 ≤ 8082 := by
    by_contra hgt
    have h2 : 8083 * 8083 ≤ p8 ^ e8 * p9 ^ e9 :=
      Nat.mul_le_mul ((by omega : 8083 ≤ p8).trans hp8_pow) ((by omega : 8083 ≤ p9).trans hp9_pow)
    have hmul : 15306208223625 * (8083 * 8083) ≤ n := by
      rw [hn_M]
      calc
        15306208223625 * (8083 * 8083)
            ≤ m7 * (p8 ^ e8 * p9 ^ e9) := Nat.mul_le_mul hm7_ge h2
        _ = M * p9 ^ e9 := by dsimp only [M]; ring
    have hL : LIMIT ≤ 15306208223625 * (8083 * 8083) := by decide
    omega
  have hext_M : ExtendableProper seedSet M :=
    extend_pow_proper hp8_pr seed_le33 (by omega) hext_m7 e8
  have hp9_le : p9 ≤ 410899 := by
    by_contra hgt
    have hmul : 2433687107556375 * 410900 ≤ n := by
      rw [hn_M]
      exact Nat.mul_le_mul hM_ge ((by omega : 410900 ≤ p9).trans hp9_pow)
    have hL : LIMIT ≤ 2433687107556375 * 410900 := by decide
    omega
  have hext_n : ExtendableProper seedSet n :=
    hn_M.symm ▸ extend_pow_proper hp9_pr seed_le33 (by omega) hext_M e9
  -- Use n = 9 * w and deficiency of 3 * w to prove E < 23
  set w := 5 ^ 2 * 11 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9
  have hn_9w : n = 9 * w := by rw [hn_eq]; dsimp only [w]; ring
  have hw_pos : 0 < w := by omega
  have hcop_3w : ∀ a, Nat.Coprime (3 ^ a) w := by
    intro a
    dsimp only [w]
    exact (((((((coprime_pow_of_lt h3_pr h5_pr (by omega) a 2).mul_right
      (coprime_pow_of_lt h3_pr h11_pr (by omega) a e3)).mul_right
      (coprime_pow_of_lt h3_pr hp4_pr (by omega) a e4)).mul_right
      (coprime_pow_of_lt h3_pr hp5_pr (by omega) a e5)).mul_right
      (coprime_pow_of_lt h3_pr hp6_pr (by omega) a e6)).mul_right
      (coprime_pow_of_lt h3_pr hp7_pr (by omega) a e7)).mul_right
      (coprime_pow_of_lt h3_pr hp8_pr (by omega) a e8)).mul_right
      (coprime_pow_of_lt h3_pr hp9_pr (by omega) a e9)
  have hsig3 : sigma 1 (3 ^ 1) = 4 := by rw [← powSum_eq_sigma h3_pr 1]; decide
  have hsig9 : sigma 1 (3 ^ 2) = 13 := by rw [← powSum_eq_sigma h3_pr 2]; decide
  have hdef_3w : sigma 1 (3 * w) < 2 * (3 * w) :=
    sigma_deficient hprim ⟨3, by rw [hn_9w]; ring⟩ (by rw [hn_9w]; omega)
  have hsig_3w : sigma 1 (3 * w) = 4 * sigma 1 w := by
    rw [show 3 * w = 3 ^ 1 * w by ring,
      isMultiplicative_sigma.map_mul_of_coprime (hcop_3w 1), hsig3]
  have hsig_n_13w : sigma 1 n = 13 * sigma 1 w := by
    rw [show n = 3 ^ 2 * w by rw [hn_9w]; ring,
      isMultiplicative_sigma.map_mul_of_coprime (hcop_3w 2), hsig9]
  have hE_lt23 : sigma 1 n - 2 * n < 23 := by
    obtain ⟨_, hD_grow, _⟩ := hext_n
    have hcov_n : Covered n.properDivisors 23 ((∑ d ∈ n.properDivisors, d) - 23) :=
      hD_grow.covered hP_cov
    have hSn_eq : (∑ d ∈ n.properDivisors, d) + n = sigma 1 n := by
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    by_contra hge23
    have hE_hi : sigma 1 n - 2 * n ≤ (∑ d ∈ n.properDivisors, d) - 23 := by omega
    obtain ⟨t, ht, hsum⟩ := hcov_n (sigma 1 n - 2 * n) (by omega) hE_hi
    exact hnp (pseudoperfect_of_excess_subset hab ht hsum)
  have h2sig : 2 ∣ sigma 1 n :=
    two_dvd_sigma_n he3_ge hp4_ge151 hp4_pr hp4_odd he4_pos hp5_ge hp5_pr hp5_odd he5_pos
      hp6_ge hp6_pr hp6_odd he6_pos hp7_ge hp7_pr hp7_odd he7_pos hp8_ge hp8_pr hp8_odd he8_pos
      hp9_ge hp9_pr hp9_odd he9_pos hn_eq hlim
  have hE_ev : (sigma 1 n - 2 * n) % 2 = 0 := by
    rcases h2sig with ⟨k, hk⟩
    omega
  by_contra hnh
  have hnh_all : sigma 1 n - 2 * n ∉ HOLES_ALL := by
    simp only [HOLES, List.mem_cons, List.not_mem_nil, or_false] at hnh
    simp only [HOLES_ALL, List.mem_cons, List.not_mem_nil, or_false]
    omega
  obtain ⟨t, ht_seed, htsum⟩ := hP_small (sigma 1 n - 2 * n) (by omega) hE_lt23 hnh_all
  have hm0_dvd_n : baseNumberH1 ∣ n := by
    rw [hn_eq]
    dsimp only [baseNumberH1]
    have h11 : 11 ^ 2 ∣ 11 ^ e3 := pow_dvd_pow 11 he3_ge
    have h13 : 3 ^ 2 * 5 ^ 2 * 11 ^ 2 ∣ 3 ^ 2 * 5 ^ 2 * 11 ^ e3 :=
      mul_dvd_mul dvd_rfl h11
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h13 _) _) _) _) _) _
  have hm0_le_n : baseNumberH1 ≤ n := by show 27225 ≤ n; omega
  have hseed_sub_n : seedSet ⊆ n.properDivisors := by
    intro x hx
    obtain ⟨hd, hlt⟩ := Nat.mem_properDivisors.mp (seed_sub_base hx)
    exact Nat.mem_properDivisors.mpr ⟨hd.trans hm0_dvd_n, lt_of_lt_of_le hlt hm0_le_n⟩
  exact hnp (pseudoperfect_of_excess_subset hab (ht_seed.trans hseed_sub_n) htsum)

-- Soundness of search verifiers

private lemma checkP7Loop_sound {n m6 s6 E p7 e7 p8 e8 p9 e9 : ℕ}
    (hp7_pr : p7.Prime) (hp7_odd : Odd p7) (he7_pos : 0 < e7)
    (hp8_ge : p7 + 2 ≤ p8) (hp8_pr : p8.Prime) (hp8_odd : Odd p8) (he8_pos : 0 < e8)
    (hp9_ge : p8 + 2 ≤ p9) (hp9_pr : p9.Prime) (hp9_odd : Odd p9) (he9_pos : 0 < e9)
    (hn_m6 : n = m6 * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9)) (hm6_ge : 27225 * 151 * 153 * 155 ≤ m6)
    (hs6_eq : sigma 1 m6 = s6)
    (hcop_m6_p7 : Nat.Coprime m6 (p7 ^ e7)) (hcop_m6_p8 : Nat.Coprime m6 (p8 ^ e8))
    (hcop_m6_p9 : Nat.Coprime m6 (p9 ^ e9))
    (hlim : n < LIMIT) (hsig_gt : 2 * n < sigma 1 n) (hE_eq : sigma 1 n = 2 * n + E)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) :
    ∀ fuel c, 157 ≤ c → Odd c → c ≤ p7 → checkP7Loop m6 s6 E fuel c = true → False
  | 0, _, _, _, _, h => by simp [checkP7Loop] at h
  | fuel + 1, c, hc_ge, hc_odd, hc_le, h => by
    set R3 := p7 ^ e7 * p8 ^ e8 * p9 ^ e9
    have hcop_m6_R3 : Nat.Coprime m6 R3 := (hcop_m6_p7.mul_right hcop_m6_p8).mul_right hcop_m6_p9
    have hsig_m6 : sigma 1 n = s6 * sigma 1 R3 := by
      rw [hn_m6, isMultiplicative_sigma.map_mul_of_coprime hcop_m6_R3, hs6_eq]
    have hR3_pos : 0 < R3 :=
      Nat.mul_pos (Nat.mul_pos (pow_pos hp7_pr.pos e7) (pow_pos hp8_pr.pos e8)) (pow_pos hp9_pr.pos e9)
    have hp7_pow : p7 ≤ p7 ^ e7 := pow_ge_self he7_pos
    have hp8_pow : p8 ≤ p8 ^ e8 := pow_ge_self he8_pos
    have hp9_pow : p9 ≤ p9 ^ e9 := pow_ge_self he9_pos
    simp only [checkP7Loop, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (hlim_c | hab_c) | ⟨hcur, hnext⟩
    · have htail : oddProd c 3 ≤ R3 := by
        dsimp only [oddProd, R3]
        have h1 : c * ((c + 2) * ((c + 2 + 2) * 1)) ≤ p7 * p8 * p9 := by
          have := Nat.mul_le_mul (Nat.mul_le_mul hc_le (by omega : c + 2 ≤ p8)) (by omega : c + 4 ≤ p9)
          linarith only [this]
        exact h1.trans (Nat.mul_le_mul (Nat.mul_le_mul hp7_pow hp8_pow) hp9_pow)
      have hle : m6 * oddProd c 3 ≤ n := by rw [hn_m6]; exact Nat.mul_le_mul_left m6 htail
      exact absurd (hlim_c.trans hle) (not_le_of_gt hlim)
    · exact ab_contradiction hR3_pos (oddAbDen_pos c (by omega) 3)
        (by rw [← hn_m6, ← hsig_m6]; exact hsig_gt)
        (oddAb_bound3 (a1 := e7) (a2 := e8) (a3 := e9) (by omega) hp7_pr hp8_pr hp9_pr
          hc_le (by omega) (by omega) (by omega) (by omega))
        hab_c
    · by_cases heq : c = p7
      · subst c
        rw [not_hasSmallFactor_of_prime hp7_pr] at hcur
        simp only [Bool.false_eq_true, false_or] at hcur
        simp only [List.all_eq_true, List.mem_range] at hcur
        have htail2_ge : oddProd (p7 + 2) 2 ≤ p8 ^ e8 * p9 ^ e9 := by
          dsimp only [oddProd]
          have h1 : (p7 + 2) * ((p7 + 2 + 2) * 1) ≤ p8 * p9 := by
            have := Nat.mul_le_mul hp8_ge (by omega : p7 + 4 ≤ p9)
            linarith only [this]
          exact h1.trans (Nat.mul_le_mul hp8_pow hp9_pow)
        have he7_lt3 : e7 < 3 := by
          by_contra hge
          have h157_3 : 157 ^ 3 ≤ p7 ^ e7 :=
            (Nat.pow_le_pow_left hc_ge 3).trans (Nat.pow_le_pow_right hp7_pr.pos (by omega))
          have htail2_min : oddProd 159 2 ≤ p8 ^ e8 * p9 ^ e9 := by
            have h1 : oddProd 159 2 ≤ oddProd (p7 + 2) 2 := by
              dsimp only [oddProd]
              have := Nat.mul_le_mul (by omega : 159 ≤ p7 + 2) (by omega : 161 ≤ p7 + 4)
              linarith only [this]
            exact h1.trans htail2_ge
          have hmul : 27225 * 151 * 153 * 155 * 157 ^ 3 * oddProd 159 2 ≤ n := by
            rw [hn_m6]
            calc
              27225 * 151 * 153 * 155 * 157 ^ 3 * oddProd 159 2
                  = (27225 * 151 * 153 * 155) * (157 ^ 3 * oddProd 159 2) := by ring
              _ ≤ m6 * (p7 ^ e7 * (p8 ^ e8 * p9 ^ e9)) :=
                  Nat.mul_le_mul hm6_ge (Nat.mul_le_mul h157_3 htail2_min)
              _ = m6 * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by ring
          have hL : LIMIT ≤ 27225 * 151 * 153 * 155 * 157 ^ 3 * oddProd 159 2 := by decide
          omega
        set m7 := m6 * p7 ^ e7
        set R2 := p8 ^ e8 * p9 ^ e9
        set s7 := s6 * powSum p7 e7
        have hn_m7 : n = m7 * R2 := by rw [hn_m6]; dsimp only [m7, R2]; ring
        have hcop_m7_p8 : Nat.Coprime m7 (p8 ^ e8) :=
          hcop_m6_p8.mul_left (coprime_pow_of_lt hp7_pr hp8_pr (by omega) e7 e8)
        have hcop_m7_p9 : Nat.Coprime m7 (p9 ^ e9) :=
          hcop_m6_p9.mul_left (coprime_pow_of_lt hp7_pr hp9_pr (by omega) e7 e9)
        have hcop_m7_R2 : Nat.Coprime m7 R2 := hcop_m7_p8.mul_right hcop_m7_p9
        have hs7_eq : sigma 1 m7 = s7 := by
          dsimp only [m7, s7]
          rw [isMultiplicative_sigma.map_mul_of_coprime hcop_m6_p7, hs6_eq, powSum_eq_sigma hp7_pr]
        have hsig_m7 : sigma 1 n = s7 * sigma 1 R2 := by
          rw [hn_m7, isMultiplicative_sigma.map_mul_of_coprime hcop_m7_R2, hs7_eq]
        have hm7_ge : 27225 * 151 * 153 * 155 * 157 ≤ m7 := by
          dsimp only [m7]
          exact Nat.mul_le_mul hm6_ge (hc_ge.trans hp7_pow)
        have hs7_pos : 0 < s7 := by
          rw [← hs7_eq]; exact sigma_pos_of_ne_zero (by omega)
        have hR2_pos : 0 < R2 := Nat.mul_pos (pow_pos hp8_pr.pos e8) (pow_pos hp9_pr.pos e9)
        have hR2_odd : Odd R2 := hp8_odd.pow.mul hp9_odd.pow
        have hstep := hcur (e7 - 1) (by omega)
        rw [show e7 - 1 + 1 = e7 by omega] at hstep
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hstep
        rcases hstep with hlim7 | ((hdef7 | hab7) | hmod7)
        · have hle : m7 * oddProd (p7 + 2) 2 ≤ n := by
            rw [hn_m7]; exact Nat.mul_le_mul_left m7 htail2_ge
          exact absurd (hlim7.trans hle) (not_le_of_gt hlim)
        · have hR2_ge2 : 2 ≤ R2 := by
            dsimp only [R2]
            have : 2 ≤ p8 ^ e8 := hp8_pr.two_le.trans hp8_pow
            have : 1 ≤ p9 ^ e9 := pow_pos hp9_pr.pos e9
            nlinarith only [‹2 ≤ p8 ^ e8›, ‹1 ≤ p9 ^ e9›]
          have hdef := sigma_deficient hprim ⟨R2, hn_m7⟩
            (by rw [hn_m7]; nlinarith only [hm7_ge, hR2_ge2])
          rw [hs7_eq] at hdef
          omega
        · exact ab_contradiction hR2_pos (oddAbDen_pos (p7 + 2) (by omega) 2)
            (by rw [← hn_m7, ← hsig_m7]; exact hsig_gt)
            (oddAb_bound2 (a1 := e8) (a2 := e9) (by omega) hp8_pr hp9_pr hp8_ge (by omega) (by omega))
            hab7
        · exact modKillsOne_sound hs7_pos htail2_ge (by rwa [← hn_m7]) hR2_odd
            ⟨sigma 1 R2, by rw [← hsig_m7, hE_eq, hn_m7]; ring⟩ hmod7
      · have hnext_le : c + 2 ≤ p7 := by
          rcases hc_odd with ⟨tc, htc⟩
          rcases hp7_odd with ⟨tp, htp⟩
          omega
        have hnext_odd : Odd (c + 2) := by
          rcases hc_odd with ⟨tc, htc⟩
          exact ⟨tc + 1, by omega⟩
        exact checkP7Loop_sound hp7_pr hp7_odd he7_pos hp8_ge hp8_pr hp8_odd he8_pos
          hp9_ge hp9_pr hp9_odd he9_pos hn_m6 hm6_ge hs6_eq hcop_m6_p7 hcop_m6_p8 hcop_m6_p9
          hlim hsig_gt hE_eq hprim fuel (c + 2) (by omega) hnext_odd hnext_le hnext

private lemma checkP6Loop_sound {n m5 s5 E p6 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (hp6_pr : p6.Prime) (hp6_odd : Odd p6) (he6_pos : 0 < e6)
    (hp7_ge : p6 + 2 ≤ p7) (hp7_pr : p7.Prime) (hp7_odd : Odd p7) (he7_pos : 0 < e7)
    (hp8_ge : p7 + 2 ≤ p8) (hp8_pr : p8.Prime) (hp8_odd : Odd p8) (he8_pos : 0 < e8)
    (hp9_ge : p8 + 2 ≤ p9) (hp9_pr : p9.Prime) (hp9_odd : Odd p9) (he9_pos : 0 < e9)
    (hn_m5 : n = m5 * (p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)) (hm5_ge : 27225 * 151 * 153 ≤ m5)
    (hs5_eq : sigma 1 m5 = s5)
    (hcop_m5_p6 : Nat.Coprime m5 (p6 ^ e6)) (hcop_m5_p7 : Nat.Coprime m5 (p7 ^ e7))
    (hcop_m5_p8 : Nat.Coprime m5 (p8 ^ e8)) (hcop_m5_p9 : Nat.Coprime m5 (p9 ^ e9))
    (hlim : n < LIMIT) (hsig_gt : 2 * n < sigma 1 n) (hE_eq : sigma 1 n = 2 * n + E)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) :
    ∀ fuel c, 155 ≤ c → Odd c → c ≤ p6 → checkP6Loop m5 s5 E fuel c = true → False
  | 0, _, _, _, _, h => by simp [checkP6Loop] at h
  | fuel + 1, c, hc_ge, hc_odd, hc_le, h => by
    set R4 := p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9
    have hcop_m5_R4 : Nat.Coprime m5 R4 :=
      ((hcop_m5_p6.mul_right hcop_m5_p7).mul_right hcop_m5_p8).mul_right hcop_m5_p9
    have hsig_m5 : sigma 1 n = s5 * sigma 1 R4 := by
      rw [hn_m5, isMultiplicative_sigma.map_mul_of_coprime hcop_m5_R4, hs5_eq]
    have hR4_pos : 0 < R4 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos hp6_pr.pos e6) (pow_pos hp7_pr.pos e7))
        (pow_pos hp8_pr.pos e8)) (pow_pos hp9_pr.pos e9)
    have hp6_pow : p6 ≤ p6 ^ e6 := pow_ge_self he6_pos
    have hp7_pow : p7 ≤ p7 ^ e7 := pow_ge_self he7_pos
    have hp8_pow : p8 ≤ p8 ^ e8 := pow_ge_self he8_pos
    have hp9_pow : p9 ≤ p9 ^ e9 := pow_ge_self he9_pos
    simp only [checkP6Loop, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (hlim_c | hab_c) | ⟨hcur, hnext⟩
    · have htail : oddProd c 4 ≤ R4 := by
        dsimp only [oddProd, R4]
        have h1 : c * ((c + 2) * ((c + 2 + 2) * ((c + 2 + 2 + 2) * 1))) ≤ p6 * p7 * p8 * p9 := by
          have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hc_le (by omega : c + 2 ≤ p7))
            (by omega : c + 4 ≤ p8)) (by omega : c + 6 ≤ p9)
          linarith only [this]
        exact h1.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp6_pow hp7_pow) hp8_pow) hp9_pow)
      have hle : m5 * oddProd c 4 ≤ n := by rw [hn_m5]; exact Nat.mul_le_mul_left m5 htail
      exact absurd (hlim_c.trans hle) (not_le_of_gt hlim)
    · exact ab_contradiction hR4_pos (oddAbDen_pos c (by omega) 4)
        (by rw [← hn_m5, ← hsig_m5]; exact hsig_gt)
        (oddAb_bound4 (a1 := e6) (a2 := e7) (a3 := e8) (a4 := e9) (by omega)
          hp6_pr hp7_pr hp8_pr hp9_pr hc_le (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega))
        hab_c
    · by_cases heq : c = p6
      · subst c
        rw [not_hasSmallFactor_of_prime hp6_pr] at hcur
        simp only [Bool.false_eq_true, false_or] at hcur
        simp only [List.all_eq_true, List.mem_range] at hcur
        have htail3_ge : oddProd (p6 + 2) 3 ≤ p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by
          dsimp only [oddProd]
          have h1 : (p6 + 2) * ((p6 + 2 + 2) * ((p6 + 2 + 2 + 2) * 1)) ≤ p7 * p8 * p9 := by
            have := Nat.mul_le_mul (Nat.mul_le_mul hp7_ge (by omega : p6 + 4 ≤ p8)) (by omega : p6 + 6 ≤ p9)
            linarith only [this]
          exact h1.trans (Nat.mul_le_mul (Nat.mul_le_mul hp7_pow hp8_pow) hp9_pow)
        have he6_lt3 : e6 < 3 := by
          by_contra hge
          have h155_3 : 155 ^ 3 ≤ p6 ^ e6 :=
            (Nat.pow_le_pow_left hc_ge 3).trans (Nat.pow_le_pow_right hp6_pr.pos (by omega))
          have htail3_min : oddProd 157 3 ≤ p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by
            have h1 : oddProd 157 3 ≤ oddProd (p6 + 2) 3 := by
              dsimp only [oddProd]
              have := Nat.mul_le_mul (Nat.mul_le_mul (by omega : 157 ≤ p6 + 2) (by omega : 159 ≤ p6 + 4))
                (by omega : 161 ≤ p6 + 6)
              linarith only [this]
            exact h1.trans htail3_ge
          have hmul : 27225 * 151 * 153 * 155 ^ 3 * oddProd 157 3 ≤ n := by
            rw [hn_m5]
            calc
              27225 * 151 * 153 * 155 ^ 3 * oddProd 157 3
                  = (27225 * 151 * 153) * (155 ^ 3 * oddProd 157 3) := by ring
              _ ≤ m5 * (p6 ^ e6 * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9)) :=
                  Nat.mul_le_mul hm5_ge (Nat.mul_le_mul h155_3 htail3_min)
              _ = m5 * (p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by ring
          have hL : LIMIT ≤ 27225 * 151 * 153 * 155 ^ 3 * oddProd 157 3 := by decide
          omega
        set m6 := m5 * p6 ^ e6
        set R3 := p7 ^ e7 * p8 ^ e8 * p9 ^ e9
        set s6 := s5 * powSum p6 e6
        have hn_m6 : n = m6 * R3 := by rw [hn_m5]; dsimp only [m6, R3]; ring
        have hcop_m6_p7 : Nat.Coprime m6 (p7 ^ e7) :=
          hcop_m5_p7.mul_left (coprime_pow_of_lt hp6_pr hp7_pr (by omega) e6 e7)
        have hcop_m6_p8 : Nat.Coprime m6 (p8 ^ e8) :=
          hcop_m5_p8.mul_left (coprime_pow_of_lt hp6_pr hp8_pr (by omega) e6 e8)
        have hcop_m6_p9 : Nat.Coprime m6 (p9 ^ e9) :=
          hcop_m5_p9.mul_left (coprime_pow_of_lt hp6_pr hp9_pr (by omega) e6 e9)
        have hcop_m6_R3 : Nat.Coprime m6 R3 := (hcop_m6_p7.mul_right hcop_m6_p8).mul_right hcop_m6_p9
        have hs6_eq : sigma 1 m6 = s6 := by
          dsimp only [m6, s6]
          rw [isMultiplicative_sigma.map_mul_of_coprime hcop_m5_p6, hs5_eq, powSum_eq_sigma hp6_pr]
        have hsig_m6 : sigma 1 n = s6 * sigma 1 R3 := by
          rw [hn_m6, isMultiplicative_sigma.map_mul_of_coprime hcop_m6_R3, hs6_eq]
        have hm6_ge : 27225 * 151 * 153 * 155 ≤ m6 := by
          dsimp only [m6]
          exact Nat.mul_le_mul hm5_ge (hc_ge.trans hp6_pow)
        have hs6_pos : 0 < s6 := by
          rw [← hs6_eq]; exact sigma_pos_of_ne_zero (by omega)
        have hR3_pos : 0 < R3 :=
          Nat.mul_pos (Nat.mul_pos (pow_pos hp7_pr.pos e7) (pow_pos hp8_pr.pos e8)) (pow_pos hp9_pr.pos e9)
        have hR3_odd : Odd R3 := (hp7_odd.pow.mul hp8_odd.pow).mul hp9_odd.pow
        have hstep := hcur (e6 - 1) (by omega)
        rw [show e6 - 1 + 1 = e6 by omega] at hstep
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hstep
        rcases hstep with hlim6 | (((hdef6 | hab6) | hmod6) | hP7)
        · have hle : m6 * oddProd (p6 + 2) 3 ≤ n := by
            rw [hn_m6]; exact Nat.mul_le_mul_left m6 htail3_ge
          exact absurd (hlim6.trans hle) (not_le_of_gt hlim)
        · have hR3_ge2 : 2 ≤ R3 := by
            dsimp only [R3]
            have : 2 ≤ p7 ^ e7 := hp7_pr.two_le.trans hp7_pow
            have : 1 ≤ p8 ^ e8 * p9 ^ e9 := Nat.mul_pos (pow_pos hp8_pr.pos e8) (pow_pos hp9_pr.pos e9)
            nlinarith only [‹2 ≤ p7 ^ e7›, ‹1 ≤ p8 ^ e8 * p9 ^ e9›]
          have hdef := sigma_deficient hprim ⟨R3, hn_m6⟩
            (by rw [hn_m6]; nlinarith only [hm6_ge, hR3_ge2])
          rw [hs6_eq] at hdef
          omega
        · exact ab_contradiction hR3_pos (oddAbDen_pos (p6 + 2) (by omega) 3)
            (by rw [← hn_m6, ← hsig_m6]; exact hsig_gt)
            (oddAb_bound3 (a1 := e7) (a2 := e8) (a3 := e9) (by omega) hp7_pr hp8_pr hp9_pr
              hp7_ge (by omega) (by omega) (by omega) (by omega))
            hab6
        · exact modKillsOne_sound hs6_pos htail3_ge (by rwa [← hn_m6]) hR3_odd
            ⟨sigma 1 R3, by rw [← hsig_m6, hE_eq, hn_m6]; ring⟩ hmod6
        · have hp62_odd : Odd (p6 + 2) := by
            rcases hp6_odd with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
          exact checkP7Loop_sound hp7_pr hp7_odd he7_pos hp8_ge hp8_pr hp8_odd he8_pos
            hp9_ge hp9_pr hp9_odd he9_pos hn_m6 hm6_ge hs6_eq hcop_m6_p7 hcop_m6_p8 hcop_m6_p9
            hlim hsig_gt hE_eq hprim 700 (p6 + 2) (by omega) hp62_odd hp7_ge hP7
      · have hnext_le : c + 2 ≤ p6 := by
          rcases hc_odd with ⟨tc, htc⟩
          rcases hp6_odd with ⟨tp, htp⟩
          omega
        have hnext_odd : Odd (c + 2) := by
          rcases hc_odd with ⟨tc, htc⟩
          exact ⟨tc + 1, by omega⟩
        exact checkP6Loop_sound hp6_pr hp6_odd he6_pos hp7_ge hp7_pr hp7_odd he7_pos
          hp8_ge hp8_pr hp8_odd he8_pos hp9_ge hp9_pr hp9_odd he9_pos
          hn_m5 hm5_ge hs5_eq hcop_m5_p6 hcop_m5_p7 hcop_m5_p8 hcop_m5_p9
          hlim hsig_gt hE_eq hprim fuel (c + 2) (by omega) hnext_odd hnext_le hnext

private lemma eliminate_p5_one {n m4 s4 E p5 e5 p6 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (hp5_ge153 : 153 ≤ p5) (hp5_pr : p5.Prime) (hp5_odd : Odd p5) (he5_pos : 0 < e5)
    (hp6_ge : p5 + 2 ≤ p6) (hp6_pr : p6.Prime) (hp6_odd : Odd p6) (he6_pos : 0 < e6)
    (hp7_ge : p6 + 2 ≤ p7) (hp7_pr : p7.Prime) (hp7_odd : Odd p7) (he7_pos : 0 < e7)
    (hp8_ge : p7 + 2 ≤ p8) (hp8_pr : p8.Prime) (hp8_odd : Odd p8) (he8_pos : 0 < e8)
    (hp9_ge : p8 + 2 ≤ p9) (hp9_pr : p9.Prime) (hp9_odd : Odd p9) (he9_pos : 0 < e9)
    (hn_m4 : n = m4 * (p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9))
    (hm4_ge : 27225 * 151 ≤ m4) (hs4_eq : sigma 1 m4 = s4)
    (hcop_m4_p5 : Nat.Coprime m4 (p5 ^ e5)) (hcop_m4_p6 : Nat.Coprime m4 (p6 ^ e6))
    (hcop_m4_p7 : Nat.Coprime m4 (p7 ^ e7)) (hcop_m4_p8 : Nat.Coprime m4 (p8 ^ e8))
    (hcop_m4_p9 : Nat.Coprime m4 (p9 ^ e9))
    (hlim : n < LIMIT) (hsig_gt : 2 * n < sigma 1 n) (hE_eq : sigma 1 n = 2 * n + E)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hchk : checkP5One m4 s4 p5 E = true) : False := by
  have hp5_pow : p5 ≤ p5 ^ e5 := pow_ge_self he5_pos
  have hp6_pow : p6 ≤ p6 ^ e6 := pow_ge_self he6_pos
  have hp7_pow : p7 ≤ p7 ^ e7 := pow_ge_self he7_pos
  have hp8_pow : p8 ≤ p8 ^ e8 := pow_ge_self he8_pos
  have hp9_pow : p9 ≤ p9 ^ e9 := pow_ge_self he9_pos
  have htail4_ge : oddProd (p5 + 2) 4 ≤ p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by
    dsimp only [oddProd]
    have h1 : (p5 + 2) * ((p5 + 2 + 2) * ((p5 + 2 + 2 + 2) * ((p5 + 2 + 2 + 2 + 2) * 1))) ≤
        p6 * p7 * p8 * p9 := by
      have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp6_ge (by omega : p5 + 4 ≤ p7))
        (by omega : p5 + 6 ≤ p8)) (by omega : p5 + 8 ≤ p9)
      linarith only [this]
    exact h1.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp6_pow hp7_pow) hp8_pow) hp9_pow)
  have he5_lt3 : e5 < 3 := by
    by_contra hge
    have h153_3 : 153 ^ 3 ≤ p5 ^ e5 :=
      (Nat.pow_le_pow_left hp5_ge153 3).trans (Nat.pow_le_pow_right hp5_pr.pos (by omega))
    have htail4_min : oddProd 155 4 ≤ p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by
      have h1 : oddProd 155 4 ≤ oddProd (p5 + 2) 4 := by
        dsimp only [oddProd]
        have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 155 ≤ p5 + 2)
          (by omega : 157 ≤ p5 + 4)) (by omega : 159 ≤ p5 + 6)) (by omega : 161 ≤ p5 + 8)
        linarith only [this]
      exact h1.trans htail4_ge
    have hmul : 27225 * 151 * 153 ^ 3 * oddProd 155 4 ≤ n := by
      rw [hn_m4]
      calc
        27225 * 151 * 153 ^ 3 * oddProd 155 4
            = (27225 * 151) * (153 ^ 3 * oddProd 155 4) := by ring
        _ ≤ m4 * (p5 ^ e5 * (p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)) :=
            Nat.mul_le_mul hm4_ge (Nat.mul_le_mul h153_3 htail4_min)
        _ = m4 * (p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by ring
    have hL : LIMIT ≤ 27225 * 151 * 153 ^ 3 * oddProd 155 4 := by decide
    omega
  set m5 := m4 * p5 ^ e5
  set R4 := p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9
  set s5 := s4 * powSum p5 e5
  have hn_m5 : n = m5 * R4 := by rw [hn_m4]; dsimp only [m5, R4]; ring
  have hm5_ge : 27225 * 151 * 153 ≤ m5 := by
    dsimp only [m5]
    exact Nat.mul_le_mul hm4_ge (hp5_ge153.trans hp5_pow)
  have hcop_m5_p6 : Nat.Coprime m5 (p6 ^ e6) :=
    hcop_m4_p6.mul_left (coprime_pow_of_lt hp5_pr hp6_pr (by omega) e5 e6)
  have hcop_m5_p7 : Nat.Coprime m5 (p7 ^ e7) :=
    hcop_m4_p7.mul_left (coprime_pow_of_lt hp5_pr hp7_pr (by omega) e5 e7)
  have hcop_m5_p8 : Nat.Coprime m5 (p8 ^ e8) :=
    hcop_m4_p8.mul_left (coprime_pow_of_lt hp5_pr hp8_pr (by omega) e5 e8)
  have hcop_m5_p9 : Nat.Coprime m5 (p9 ^ e9) :=
    hcop_m4_p9.mul_left (coprime_pow_of_lt hp5_pr hp9_pr (by omega) e5 e9)
  have hcop_m5_R4 : Nat.Coprime m5 R4 :=
    ((hcop_m5_p6.mul_right hcop_m5_p7).mul_right hcop_m5_p8).mul_right hcop_m5_p9
  have hs5_eq : sigma 1 m5 = s5 := by
    dsimp only [m5, s5]
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop_m4_p5, hs4_eq, powSum_eq_sigma hp5_pr]
  have hsig_m5 : sigma 1 n = s5 * sigma 1 R4 := by
    rw [hn_m5, isMultiplicative_sigma.map_mul_of_coprime hcop_m5_R4, hs5_eq]
  have hs5_pos : 0 < s5 := by
    rw [← hs5_eq]; exact sigma_pos_of_ne_zero (by omega)
  have hR4_pos : 0 < R4 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos hp6_pr.pos e6) (pow_pos hp7_pr.pos e7))
      (pow_pos hp8_pr.pos e8)) (pow_pos hp9_pr.pos e9)
  have hR4_odd : Odd R4 := ((hp6_odd.pow.mul hp7_odd.pow).mul hp8_odd.pow).mul hp9_odd.pow
  simp only [checkP5One, List.all_eq_true, List.mem_range] at hchk
  have hstep5 := hchk (e5 - 1) (by omega)
  rw [show e5 - 1 + 1 = e5 by omega] at hstep5
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hstep5
  rcases hstep5 with hlim5 | (((hdef5 | hab5) | hmod5) | hP6)
  · have hle : m5 * oddProd (p5 + 2) 4 ≤ n := by rw [hn_m5]; exact Nat.mul_le_mul_left m5 htail4_ge
    exact absurd (hlim5.trans hle) (not_le_of_gt hlim)
  · have hR4_ge2 : 2 ≤ R4 := by
      dsimp only [R4]
      have : 2 ≤ p6 ^ e6 := hp6_pr.two_le.trans hp6_pow
      have : 1 ≤ p7 ^ e7 * p8 ^ e8 * p9 ^ e9 :=
        Nat.mul_pos (Nat.mul_pos (pow_pos hp7_pr.pos e7) (pow_pos hp8_pr.pos e8)) (pow_pos hp9_pr.pos e9)
      nlinarith only [‹2 ≤ p6 ^ e6›, ‹1 ≤ p7 ^ e7 * p8 ^ e8 * p9 ^ e9›]
    have hdef := sigma_deficient hprim ⟨R4, hn_m5⟩
      (by rw [hn_m5]; nlinarith only [hm5_ge, hR4_ge2])
    rw [hs5_eq] at hdef
    omega
  · exact ab_contradiction hR4_pos (oddAbDen_pos (p5 + 2) (by omega) 4)
      (by rw [← hn_m5, ← hsig_m5]; exact hsig_gt)
      (oddAb_bound4 (a1 := e6) (a2 := e7) (a3 := e8) (a4 := e9) (by omega)
        hp6_pr hp7_pr hp8_pr hp9_pr hp6_ge (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega))
      hab5
  · exact modKillsOne_sound hs5_pos htail4_ge (by rwa [← hn_m5]) hR4_odd
      ⟨sigma 1 R4, by rw [← hsig_m5, hE_eq, hn_m5]; ring⟩ hmod5
  · have hp52_odd : Odd (p5 + 2) := by
      rcases hp5_odd with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
    exact checkP6Loop_sound hp6_pr hp6_odd he6_pos hp7_ge hp7_pr hp7_odd he7_pos
      hp8_ge hp8_pr hp8_odd he8_pos hp9_ge hp9_pr hp9_odd he9_pos
      hn_m5 hm5_ge hs5_eq hcop_m5_p6 hcop_m5_p7 hcop_m5_p8 hcop_m5_p9
      hlim hsig_gt hE_eq hprim 500 (p5 + 2) (by omega) hp52_odd hp6_ge hP6

private lemma checkP5Loop_sound {n m4 s4 E p5 e5 p6 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (hp5_pr : p5.Prime) (hp5_odd : Odd p5) (he5_pos : 0 < e5)
    (hp6_ge : p5 + 2 ≤ p6) (hp6_pr : p6.Prime) (hp6_odd : Odd p6) (he6_pos : 0 < e6)
    (hp7_ge : p6 + 2 ≤ p7) (hp7_pr : p7.Prime) (hp7_odd : Odd p7) (he7_pos : 0 < e7)
    (hp8_ge : p7 + 2 ≤ p8) (hp8_pr : p8.Prime) (hp8_odd : Odd p8) (he8_pos : 0 < e8)
    (hp9_ge : p8 + 2 ≤ p9) (hp9_pr : p9.Prime) (hp9_odd : Odd p9) (he9_pos : 0 < e9)
    (hn_m4 : n = m4 * (p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9))
    (hm4_ge : 27225 * 151 ≤ m4) (hs4_eq : sigma 1 m4 = s4)
    (hcop_m4_p5 : Nat.Coprime m4 (p5 ^ e5)) (hcop_m4_p6 : Nat.Coprime m4 (p6 ^ e6))
    (hcop_m4_p7 : Nat.Coprime m4 (p7 ^ e7)) (hcop_m4_p8 : Nat.Coprime m4 (p8 ^ e8))
    (hcop_m4_p9 : Nat.Coprime m4 (p9 ^ e9))
    (hlim : n < LIMIT) (hsig_gt : 2 * n < sigma 1 n) (hE_eq : sigma 1 n = 2 * n + E)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) :
    ∀ fuel c, 153 ≤ c → Odd c → c ≤ p5 → checkP5Loop m4 s4 E fuel c = true → False
  | 0, _, _, _, _, h => by simp [checkP5Loop] at h
  | fuel + 1, c, hc_ge, hc_odd, hc_le, h => by
    set R5 := p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9
    have hcop_m4_R5 : Nat.Coprime m4 R5 :=
      (((hcop_m4_p5.mul_right hcop_m4_p6).mul_right hcop_m4_p7).mul_right hcop_m4_p8).mul_right hcop_m4_p9
    have hsig_m4 : sigma 1 n = s4 * sigma 1 R5 := by
      rw [hn_m4, isMultiplicative_sigma.map_mul_of_coprime hcop_m4_R5, hs4_eq]
    have hR5_pos : 0 < R5 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos hp5_pr.pos e5)
        (pow_pos hp6_pr.pos e6)) (pow_pos hp7_pr.pos e7)) (pow_pos hp8_pr.pos e8))
        (pow_pos hp9_pr.pos e9)
    have hp5_pow : p5 ≤ p5 ^ e5 := pow_ge_self he5_pos
    have hp6_pow : p6 ≤ p6 ^ e6 := pow_ge_self he6_pos
    have hp7_pow : p7 ≤ p7 ^ e7 := pow_ge_self he7_pos
    have hp8_pow : p8 ≤ p8 ^ e8 := pow_ge_self he8_pos
    have hp9_pow : p9 ≤ p9 ^ e9 := pow_ge_self he9_pos
    simp only [checkP5Loop, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (hlim_c | hab_c) | ⟨hcur, hnext⟩
    · have htail : oddProd c 5 ≤ R5 := by
        dsimp only [oddProd, R5]
        have h1 : c * ((c + 2) * ((c + 2 + 2) * ((c + 2 + 2 + 2) * ((c + 2 + 2 + 2 + 2) * 1)))) ≤
            p5 * p6 * p7 * p8 * p9 := by
          have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hc_le
            (by omega : c + 2 ≤ p6)) (by omega : c + 4 ≤ p7)) (by omega : c + 6 ≤ p8))
            (by omega : c + 8 ≤ p9)
          linarith only [this]
        exact h1.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          hp5_pow hp6_pow) hp7_pow) hp8_pow) hp9_pow)
      have hle : m4 * oddProd c 5 ≤ n := by rw [hn_m4]; exact Nat.mul_le_mul_left m4 htail
      exact absurd (hlim_c.trans hle) (not_le_of_gt hlim)
    · exact ab_contradiction hR5_pos (oddAbDen_pos c (by omega) 5)
        (by rw [← hn_m4, ← hsig_m4]; exact hsig_gt)
        (oddAb_bound5 (a1 := e5) (a2 := e6) (a3 := e7) (a4 := e8) (a5 := e9) (by omega)
          hp5_pr hp6_pr hp7_pr hp8_pr hp9_pr hc_le (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega))
        hab_c
    · by_cases heq : c = p5
      · subst c
        rw [not_hasSmallFactor_of_prime hp5_pr] at hcur
        simp only [Bool.false_eq_true, false_or] at hcur
        exact eliminate_p5_one hc_ge hp5_pr hp5_odd he5_pos hp6_ge hp6_pr hp6_odd he6_pos
          hp7_ge hp7_pr hp7_odd he7_pos hp8_ge hp8_pr hp8_odd he8_pos hp9_ge hp9_pr hp9_odd he9_pos
          hn_m4 hm4_ge hs4_eq hcop_m4_p5 hcop_m4_p6 hcop_m4_p7 hcop_m4_p8 hcop_m4_p9
          hlim hsig_gt hE_eq hprim hcur
      · have hnext_le : c + 2 ≤ p5 := by
          rcases hc_odd with ⟨tc, htc⟩
          rcases hp5_odd with ⟨tp, htp⟩
          omega
        have hnext_odd : Odd (c + 2) := by
          rcases hc_odd with ⟨tc, htc⟩
          exact ⟨tc + 1, by omega⟩
        exact checkP5Loop_sound hp5_pr hp5_odd he5_pos hp6_ge hp6_pr hp6_odd he6_pos
          hp7_ge hp7_pr hp7_odd he7_pos hp8_ge hp8_pr hp8_odd he8_pos hp9_ge hp9_pr hp9_odd he9_pos
          hn_m4 hm4_ge hs4_eq hcop_m4_p5 hcop_m4_p6 hcop_m4_p7 hcop_m4_p8 hcop_m4_p9
          hlim hsig_gt hE_eq hprim fuel (c + 2) (by omega) hnext_odd hnext_le hnext

private lemma eliminate_via_search {n e3 p4 e4 p5 e5 p6 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (he3_ge : 2 ≤ e3)
    (hp4_mem : p4 ∈ P4LIST) (hp4_pr : p4.Prime) (hp4_odd : Odd p4) (he4_pos : 0 < e4)
    (hp5_ge : p4 + 2 ≤ p5) (hp5_pr : p5.Prime) (hp5_odd : Odd p5) (he5_pos : 0 < e5)
    (hp5_151 : p4 = 151 → p5 ∈ P5_151)
    (hp5_157 : p4 = 157 → p5 ∈ P5_157)
    (hp5_181 : p4 = 181 → p5 ∈ P5_181)
    (hp6_ge : p5 + 2 ≤ p6) (hp6_pr : p6.Prime) (hp6_odd : Odd p6) (he6_pos : 0 < e6)
    (hp7_ge : p6 + 2 ≤ p7) (hp7_pr : p7.Prime) (hp7_odd : Odd p7) (he7_pos : 0 < e7)
    (hp8_ge : p7 + 2 ≤ p8) (hp8_pr : p8.Prime) (hp8_odd : Odd p8) (he8_pos : 0 < e8)
    (hp9_ge : p8 + 2 ≤ p9) (hp9_pr : p9.Prime) (hp9_odd : Odd p9) (he9_pos : 0 < e9)
    (hn_eq : n = 3 ^ 2 * 5 ^ 2 * 11 ^ e3 * p4 ^ e4 * p5 ^ e5 *
      p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)
    (hlim : n < LIMIT) (hab : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hE_in_HOLES : sigma 1 n - 2 * n ∈ HOLES) : False := by
  have h3_pr : Nat.Prime 3 := by decide
  have h5_pr : Nat.Prime 5 := by decide
  have h11_pr : Nat.Prime 11 := by decide
  have hp4_ge151 : 151 ≤ p4 := by
    simp only [P4LIST, List.mem_cons, List.not_mem_nil, or_false] at hp4_mem
    omega
  have hsig_gt : 2 * n < sigma 1 n := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp hab
  set E := sigma 1 n - 2 * n
  have hsig_eq_E : sigma 1 n = 2 * n + E := by omega
  have hp4_pow : p4 ≤ p4 ^ e4 := pow_ge_self he4_pos
  have hp5_pow : p5 ≤ p5 ^ e5 := pow_ge_self he5_pos
  have hp6_pow : p6 ≤ p6 ^ e6 := pow_ge_self he6_pos
  have hp7_pow : p7 ≤ p7 ^ e7 := pow_ge_self he7_pos
  have hp8_pow : p8 ≤ p8 ^ e8 := pow_ge_self he8_pos
  have hp9_pow : p9 ≤ p9 ^ e9 := pow_ge_self he9_pos
  have htail6_ge : oddProd 151 6 ≤ p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by
    dsimp only [oddProd]
    have h1 : 151 * (153 * (155 * (157 * (159 * (161 * 1))))) ≤ p4 * p5 * p6 * p7 * p8 * p9 := by
      have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        hp4_ge151 (by omega : 153 ≤ p5)) (by omega : 155 ≤ p6)) (by omega : 157 ≤ p7))
        (by omega : 159 ≤ p8)) (by omega : 161 ≤ p9)
      linarith only [this]
    exact h1.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      hp4_pow hp5_pow) hp6_pow) hp7_pow) hp8_pow) hp9_pow)
  have he3_lt6 : e3 < 6 := by
    by_contra hge
    have h11_6 : 11 ^ 6 ≤ 11 ^ e3 := Nat.pow_le_pow_right (by omega) (by omega)
    have hmul : 3 ^ 2 * 5 ^ 2 * 11 ^ 6 * oddProd 151 6 ≤ n := by
      rw [hn_eq]
      calc
        3 ^ 2 * 5 ^ 2 * 11 ^ 6 * oddProd 151 6
            ≤ (3 ^ 2 * 5 ^ 2 * 11 ^ e3) * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h11_6) htail6_ge
        _ = 3 ^ 2 * 5 ^ 2 * 11 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by ring
    have hL : LIMIT ≤ 3 ^ 2 * 5 ^ 2 * 11 ^ 6 * oddProd 151 6 := by decide
    omega
  set m3 := 225 * 11 ^ e3
  set R6 := p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9
  set s3 := 403 * powSum 11 e3
  have hn_m3 : n = m3 * R6 := by rw [hn_eq]; dsimp only [m3, R6]; ring
  have hcop_m3_each : ∀ {q a}, q.Prime → 11 < q → Nat.Coprime m3 (q ^ a) := by
    intro q a hq hlt
    have hm3' : m3 = 3 ^ 2 * 5 ^ 2 * 11 ^ e3 := by dsimp only [m3]; ring
    rw [hm3']
    exact ((coprime_pow_of_lt h3_pr hq (by omega) 2 a).mul_left
      (coprime_pow_of_lt h5_pr hq (by omega) 2 a)).mul_left
      (coprime_pow_of_lt h11_pr hq hlt e3 a)
  have hcop_m3_p4 : Nat.Coprime m3 (p4 ^ e4) := hcop_m3_each hp4_pr (by omega)
  have hcop_m3_p5 : Nat.Coprime m3 (p5 ^ e5) := hcop_m3_each hp5_pr (by omega)
  have hcop_m3_p6 : Nat.Coprime m3 (p6 ^ e6) := hcop_m3_each hp6_pr (by omega)
  have hcop_m3_p7 : Nat.Coprime m3 (p7 ^ e7) := hcop_m3_each hp7_pr (by omega)
  have hcop_m3_p8 : Nat.Coprime m3 (p8 ^ e8) := hcop_m3_each hp8_pr (by omega)
  have hcop_m3_p9 : Nat.Coprime m3 (p9 ^ e9) := hcop_m3_each hp9_pr (by omega)
  have hcop_m3_R6 : Nat.Coprime m3 R6 :=
    ((((hcop_m3_p4.mul_right hcop_m3_p5).mul_right hcop_m3_p6).mul_right hcop_m3_p7).mul_right
      hcop_m3_p8).mul_right hcop_m3_p9
  have hs3_eq : sigma 1 m3 = s3 := by
    have hm3' : m3 = 3 ^ 2 * 5 ^ 2 * 11 ^ e3 := by dsimp only [m3]; ring
    rw [hm3']
    have hc11 : Nat.Coprime (3 ^ 2 * 5 ^ 2) (11 ^ e3) :=
      (coprime_pow_of_lt h3_pr h11_pr (by omega) 2 e3).mul_left
        (coprime_pow_of_lt h5_pr h11_pr (by omega) 2 e3)
    have hc5 : Nat.Coprime (3 ^ 2) (5 ^ 2) := coprime_pow_of_lt h3_pr h5_pr (by omega) 2 2
    rw [isMultiplicative_sigma.map_mul_of_coprime hc11,
      isMultiplicative_sigma.map_mul_of_coprime hc5,
      ← powSum_eq_sigma h3_pr 2, ← powSum_eq_sigma h5_pr 2, ← powSum_eq_sigma h11_pr e3]
    have h403 : powSum 3 2 * powSum 5 2 = 403 := by decide
    dsimp only [s3]
    rw [h403]
  have hsig_m3 : sigma 1 n = s3 * sigma 1 R6 := by
    rw [hn_m3, isMultiplicative_sigma.map_mul_of_coprime hcop_m3_R6, hs3_eq]
  have hs3_pos : 0 < s3 := by rw [← hs3_eq]; exact sigma_pos_of_ne_zero (by dsimp only [m3]; positivity)
  have hR6_odd : Odd R6 :=
    ((((hp4_odd.pow.mul hp5_odd.pow).mul hp6_odd.pow).mul hp7_odd.pow).mul hp8_odd.pow).mul hp9_odd.pow
  by_cases he3_eq2 : e3 = 2
  · subst he3_eq2
    have hm3_val : m3 = 27225 := by dsimp only [m3]; decide
    have hs3_val : s3 = 53599 := by dsimp only [s3]; decide
    have htail5_ge : oddProd (p4 + 2) 5 ≤ p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by
      dsimp only [oddProd]
      have h1 : (p4 + 2) * ((p4 + 2 + 2) * ((p4 + 2 + 2 + 2) * ((p4 + 2 + 2 + 2 + 2) *
          ((p4 + 2 + 2 + 2 + 2 + 2) * 1)))) ≤ p5 * p6 * p7 * p8 * p9 := by
        have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp5_ge
          (by omega : p4 + 4 ≤ p6)) (by omega : p4 + 6 ≤ p7)) (by omega : p4 + 8 ≤ p8))
          (by omega : p4 + 10 ≤ p9)
        linarith only [this]
      exact h1.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        hp5_pow hp6_pow) hp7_pow) hp8_pow) hp9_pow)
    have he4_lt3 : e4 < 3 := by
      by_contra hge
      have h151_3 : 151 ^ 3 ≤ p4 ^ e4 :=
        (Nat.pow_le_pow_left hp4_ge151 3).trans (Nat.pow_le_pow_right hp4_pr.pos (by omega))
      have htail5_min : oddProd 153 5 ≤ p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by
        have h1 : oddProd 153 5 ≤ oddProd (p4 + 2) 5 := by
          dsimp only [oddProd]
          have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (by omega : 153 ≤ p4 + 2) (by omega : 155 ≤ p4 + 4)) (by omega : 157 ≤ p4 + 6))
            (by omega : 159 ≤ p4 + 8)) (by omega : 161 ≤ p4 + 10)
          linarith only [this]
        exact h1.trans htail5_ge
      have hmul : 27225 * 151 ^ 3 * oddProd 153 5 ≤ n := by
        rw [hn_m3, hm3_val]
        calc
          27225 * 151 ^ 3 * oddProd 153 5 = 27225 * (151 ^ 3 * oddProd 153 5) := by ring
          _ ≤ 27225 * (p4 ^ e4 * (p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)) :=
              Nat.mul_le_mul_left 27225 (Nat.mul_le_mul h151_3 htail5_min)
          _ = 27225 * R6 := by dsimp only [R6]; ring
      have hL : LIMIT ≤ 27225 * 151 ^ 3 * oddProd 153 5 := by decide
      omega
    set m4 := 27225 * p4 ^ e4
    set R5 := p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9
    set s4 := 53599 * powSum p4 e4
    have hn_m4 : n = m4 * R5 := by rw [hn_m3, hm3_val]; dsimp only [m4, R5, R6]; ring
    have hm4_ge : 27225 * 151 ≤ m4 := Nat.mul_le_mul_left 27225 (hp4_ge151.trans hp4_pow)
    have hcop_m4_p5 : Nat.Coprime m4 (p5 ^ e5) :=
      (hm3_val ▸ hcop_m3_p5).mul_left (coprime_pow_of_lt hp4_pr hp5_pr (by omega) e4 e5)
    have hcop_m4_p6 : Nat.Coprime m4 (p6 ^ e6) :=
      (hm3_val ▸ hcop_m3_p6).mul_left (coprime_pow_of_lt hp4_pr hp6_pr (by omega) e4 e6)
    have hcop_m4_p7 : Nat.Coprime m4 (p7 ^ e7) :=
      (hm3_val ▸ hcop_m3_p7).mul_left (coprime_pow_of_lt hp4_pr hp7_pr (by omega) e4 e7)
    have hcop_m4_p8 : Nat.Coprime m4 (p8 ^ e8) :=
      (hm3_val ▸ hcop_m3_p8).mul_left (coprime_pow_of_lt hp4_pr hp8_pr (by omega) e4 e8)
    have hcop_m4_p9 : Nat.Coprime m4 (p9 ^ e9) :=
      (hm3_val ▸ hcop_m3_p9).mul_left (coprime_pow_of_lt hp4_pr hp9_pr (by omega) e4 e9)
    have hcop_m4_R5 : Nat.Coprime m4 R5 :=
      (((hcop_m4_p5.mul_right hcop_m4_p6).mul_right hcop_m4_p7).mul_right hcop_m4_p8).mul_right hcop_m4_p9
    have hs4_eq : sigma 1 m4 = s4 := by
      dsimp only [m4, s4]
      rw [isMultiplicative_sigma.map_mul_of_coprime (hm3_val ▸ hcop_m3_p4),
        ← hm3_val, hs3_eq, hs3_val, powSum_eq_sigma hp4_pr]
    have hsig_m4 : sigma 1 n = s4 * sigma 1 R5 := by
      rw [hn_m4, isMultiplicative_sigma.map_mul_of_coprime hcop_m4_R5, hs4_eq]
    have hs4_pos : 0 < s4 := by rw [← hs4_eq]; exact sigma_pos_of_ne_zero (by omega)
    have hR5_pos : 0 < R5 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos hp5_pr.pos e5)
        (pow_pos hp6_pr.pos e6)) (pow_pos hp7_pr.pos e7)) (pow_pos hp8_pr.pos e8))
        (pow_pos hp9_pr.pos e9)
    have hR5_odd : Odd R5 :=
      (((hp5_odd.pow.mul hp6_odd.pow).mul hp7_odd.pow).mul hp8_odd.pow).mul hp9_odd.pow
    have hchkE : checkP4ForE E = true := by
      simp only [HOLES, List.mem_cons, List.not_mem_nil, or_false] at hE_in_HOLES
      rcases hE_in_HOLES with hE | hE
      · exact hE.symm ▸ all_E2_killed
      · exact hE.symm ▸ all_E22_killed
    simp only [checkP4ForE, List.all_eq_true, List.mem_range] at hchkE
    have hstep4 := hchkE p4 hp4_mem (e4 - 1) (by omega)
    rw [show e4 - 1 + 1 = e4 by omega] at hstep4
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hstep4
    rcases hstep4 with hlim4 | (((hdef4 | hab4) | hmod4) | hP5)
    · have hle : m4 * oddProd (p4 + 2) 5 ≤ n := by rw [hn_m4]; exact Nat.mul_le_mul_left m4 htail5_ge
      exact absurd (hlim4.trans hle) (not_le_of_gt hlim)
    · have hR5_ge2 : 2 ≤ R5 := by
        dsimp only [R5]
        have : 2 ≤ p5 ^ e5 := hp5_pr.two_le.trans hp5_pow
        have : 1 ≤ p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos hp6_pr.pos e6) (pow_pos hp7_pr.pos e7))
            (pow_pos hp8_pr.pos e8)) (pow_pos hp9_pr.pos e9)
        nlinarith only [‹2 ≤ p5 ^ e5›, ‹1 ≤ p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9›]
      have hdef := sigma_deficient hprim ⟨R5, hn_m4⟩
        (by rw [hn_m4]; nlinarith only [hm4_ge, hR5_ge2])
      rw [hs4_eq] at hdef
      omega
    · exact ab_contradiction hR5_pos (oddAbDen_pos (p4 + 2) (by omega) 5)
        (by rw [← hn_m4, ← hsig_m4]; exact hsig_gt)
        (oddAb_bound5 (a1 := e5) (a2 := e6) (a3 := e7) (a4 := e8) (a5 := e9) (by omega)
          hp5_pr hp6_pr hp7_pr hp8_pr hp9_pr hp5_ge (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega))
        hab4
    · exact modKillsOne_sound hs4_pos htail5_ge (by rwa [← hn_m4]) hR5_odd
        ⟨sigma 1 R5, by rw [← hsig_m4, hsig_eq_E, hn_m4]; ring⟩ hmod4
    · split_ifs at hP5 with h151 h157 h181
      · exact eliminate_p5_one (by omega) hp5_pr hp5_odd he5_pos hp6_ge hp6_pr hp6_odd he6_pos
          hp7_ge hp7_pr hp7_odd he7_pos hp8_ge hp8_pr hp8_odd he8_pos hp9_ge hp9_pr hp9_odd he9_pos
          hn_m4 hm4_ge hs4_eq hcop_m4_p5 hcop_m4_p6 hcop_m4_p7 hcop_m4_p8 hcop_m4_p9
          hlim hsig_gt hsig_eq_E hprim (List.all_eq_true.mp hP5 p5 (hp5_151 h151))
      · exact eliminate_p5_one (by omega) hp5_pr hp5_odd he5_pos hp6_ge hp6_pr hp6_odd he6_pos
          hp7_ge hp7_pr hp7_odd he7_pos hp8_ge hp8_pr hp8_odd he8_pos hp9_ge hp9_pr hp9_odd he9_pos
          hn_m4 hm4_ge hs4_eq hcop_m4_p5 hcop_m4_p6 hcop_m4_p7 hcop_m4_p8 hcop_m4_p9
          hlim hsig_gt hsig_eq_E hprim (List.all_eq_true.mp hP5 p5 (hp5_157 h157))
      · exact eliminate_p5_one (by omega) hp5_pr hp5_odd he5_pos hp6_ge hp6_pr hp6_odd he6_pos
          hp7_ge hp7_pr hp7_odd he7_pos hp8_ge hp8_pr hp8_odd he8_pos hp9_ge hp9_pr hp9_odd he9_pos
          hn_m4 hm4_ge hs4_eq hcop_m4_p5 hcop_m4_p6 hcop_m4_p7 hcop_m4_p8 hcop_m4_p9
          hlim hsig_gt hsig_eq_E hprim (List.all_eq_true.mp hP5 p5 (hp5_181 h181))
      · have hp42_odd : Odd (p4 + 2) := by rcases hp4_odd with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
        exact checkP5Loop_sound hp5_pr hp5_odd he5_pos hp6_ge hp6_pr hp6_odd he6_pos
          hp7_ge hp7_pr hp7_odd he7_pos hp8_ge hp8_pr hp8_odd he8_pos hp9_ge hp9_pr hp9_odd he9_pos
          hn_m4 hm4_ge hs4_eq hcop_m4_p5 hcop_m4_p6 hcop_m4_p7 hcop_m4_p8 hcop_m4_p9
          hlim hsig_gt hsig_eq_E hprim 150 (p4 + 2) (by omega) hp42_odd hp5_ge hP5
  · have he3_mem : e3 ∈ ([3, 4, 5] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    have hchk3 := e3_ge3_killed
    simp only [checkE3Ge3, List.all_eq_true] at hchk3
    exact modKillsOne_sound hs3_pos htail6_ge (by rwa [← hn_m3]) hR6_odd
      ⟨sigma 1 R6, by rw [← hsig_m3, hsig_eq_E, hn_m3]; ring⟩ (hchk3 e3 he3_mem E hE_in_HOLES)

private lemma solve :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H4_R1_H2_R1_H4_R1.H1 := by
  intro ⟨h163, h193, h213, h181, h157, h151⟩ xs ys ⟨hslots, hys_fold, hys_len⟩ hpw n hlim hweird hprim
  rcases xs with _ | ⟨⟨p1, e1⟩, xs1⟩; · cases hslots
  rcases xs1 with _ | ⟨⟨p2, e2⟩, xs2⟩; · cases hslots; cases ‹List.Forall₂ _ _ []›
  rcases xs2 with _ | ⟨⟨p3, e3⟩, xs3⟩
  · cases hslots; cases ‹List.Forall₂ _ _ _›; cases ‹List.Forall₂ _ _ []›
  rcases xs3 with _ | ⟨_, _⟩
  · cases hslots with
    | cons hs1 hslots1 =>
      cases hslots1 with
      | cons hs2 hslots2 =>
        cases hslots2 with
        | cons hs3 _ =>
          obtain ⟨_, hp1_eq, _, he1_eq⟩ := hs1
          obtain ⟨_, hp2_eq, _, he2_eq⟩ := hs2
          obtain ⟨_, hp3_eq, he3_ge, _⟩ := hs3
          dsimp only at hp1_eq he1_eq hp2_eq he2_eq hp3_eq he3_ge
          have he1_val : e1 = 2 := (he1_eq rfl).symm
          have he2_val : e2 = 2 := (he2_eq rfl).symm
          subst hp1_eq he1_val hp2_eq he2_val hp3_eq
          rcases ys with _ | ⟨⟨p4, e4⟩, ys1⟩; · simp at hys_len
          rcases ys1 with _ | ⟨⟨p5, e5⟩, ys2⟩; · simp at hys_len
          rcases ys2 with _ | ⟨⟨p6, e6⟩, ys3⟩; · simp at hys_len
          rcases ys3 with _ | ⟨⟨p7, e7⟩, ys4⟩; · simp at hys_len
          rcases ys4 with _ | ⟨⟨p8, e8⟩, ys5⟩; · simp at hys_len
          rcases ys5 with _ | ⟨⟨p9, e9⟩, ys6⟩; · simp at hys_len
          have hys6_nil : ys6 = [] := List.eq_nil_of_length_eq_zero (by
            simp only [List.length_cons] at hys_len
            omega)
          subst hys6_nil
          simp only [List.foldr_cons, List.foldr_nil] at hys_fold
          obtain ⟨hp4_ge, _, hp4_pr, hp4_odd, he4_pos,
            hp5_ge, _, hp5_pr, hp5_odd, he5_pos,
            hp6_ge, _, hp6_pr, hp6_odd, he6_pos,
            hp7_ge, _, hp7_pr, hp7_odd, he7_pos,
            hp8_ge, _, hp8_pr, hp8_odd, he8_pos,
            hp9_ge, _, hp9_pr, hp9_odd, he9_pos, _⟩ := hys_fold
          by_cases hp4_eq163 : p4 = 163
          · subst hp4_eq163
            refine h163 [(3, 2), (5, 2), (11, e3), (163, e4)]
              [(p5, e5), (p6, e6), (p7, e7), (p8, e8), (p9, e9)] ⟨?_, ?_, rfl⟩ hpw hlim hweird hprim
            · exact .cons ⟨(by decide : Nat.Prime 3), rfl, le_rfl, fun _ => rfl⟩
                (.cons ⟨(by decide : Nat.Prime 5), rfl, le_rfl, fun _ => rfl⟩
                  (.cons ⟨(by decide : Nat.Prime 11), rfl, he3_ge, fun h => by cases h⟩
                    (.cons ⟨hp4_pr, rfl, he4_pos, fun h => by cases h⟩ .nil)))
            · simp only [List.foldr_cons, List.foldr_nil]
              exact ⟨hp5_ge, by omega, hp5_pr, hp5_odd, he5_pos,
                hp6_ge, by omega, hp6_pr, hp6_odd, he6_pos,
                hp7_ge, by omega, hp7_pr, hp7_odd, he7_pos,
                hp8_ge, by omega, hp8_pr, hp8_odd, he8_pos,
                hp9_ge, by omega, hp9_pr, hp9_odd, he9_pos, trivial⟩
          · by_cases hp4_eq193 : p4 = 193
            · subst hp4_eq193
              refine h193 [(3, 2), (5, 2), (11, e3), (193, e4)]
                [(p5, e5), (p6, e6), (p7, e7), (p8, e8), (p9, e9)] ⟨?_, ?_, rfl⟩ hpw hlim hweird hprim
              · exact .cons ⟨(by decide : Nat.Prime 3), rfl, le_rfl, fun _ => rfl⟩
                  (.cons ⟨(by decide : Nat.Prime 5), rfl, le_rfl, fun _ => rfl⟩
                    (.cons ⟨(by decide : Nat.Prime 11), rfl, he3_ge, fun h => by cases h⟩
                      (.cons ⟨hp4_pr, rfl, he4_pos, fun h => by cases h⟩ .nil)))
              · simp only [List.foldr_cons, List.foldr_nil]
                exact ⟨hp5_ge, by omega, hp5_pr, hp5_odd, he5_pos,
                  hp6_ge, by omega, hp6_pr, hp6_odd, he6_pos,
                  hp7_ge, by omega, hp7_pr, hp7_odd, he7_pos,
                  hp8_ge, by omega, hp8_pr, hp8_odd, he8_pos,
                  hp9_ge, by omega, hp9_pr, hp9_odd, he9_pos, trivial⟩
            · by_cases hp4_ge213 : 213 ≤ p4
              · refine h213 [(3, 2), (5, 2), (11, e3)]
                  [(p4, e4), (p5, e5), (p6, e6), (p7, e7), (p8, e8), (p9, e9)] ⟨?_, ?_, rfl⟩ hpw hlim hweird hprim
                · exact .cons ⟨(by decide : Nat.Prime 3), rfl, le_rfl, fun _ => rfl⟩
                    (.cons ⟨(by decide : Nat.Prime 5), rfl, le_rfl, fun _ => rfl⟩
                      (.cons ⟨(by decide : Nat.Prime 11), rfl, he3_ge, fun h => by cases h⟩ .nil))
                · simp only [List.foldr_cons, List.foldr_nil]
                  exact ⟨hp4_ge213, by omega, hp4_pr, hp4_odd, he4_pos,
                    hp5_ge, by omega, hp5_pr, hp5_odd, he5_pos,
                    hp6_ge, by omega, hp6_pr, hp6_odd, he6_pos,
                    hp7_ge, by omega, hp7_pr, hp7_odd, he7_pos,
                    hp8_ge, by omega, hp8_pr, hp8_odd, he8_pos,
                    hp9_ge, by omega, hp9_pr, hp9_odd, he9_pos, trivial⟩
              · by_cases h181_big : p4 = 181 ∧ 195 ≤ p5
                · obtain ⟨rfl, hp5_195⟩ := h181_big
                  refine h181 [(3, 2), (5, 2), (11, e3), (181, e4)]
                    [(p5, e5), (p6, e6), (p7, e7), (p8, e8), (p9, e9)] ⟨?_, ?_, rfl⟩ hpw hlim hweird hprim
                  · exact .cons ⟨(by decide : Nat.Prime 3), rfl, le_rfl, fun _ => rfl⟩
                      (.cons ⟨(by decide : Nat.Prime 5), rfl, le_rfl, fun _ => rfl⟩
                        (.cons ⟨(by decide : Nat.Prime 11), rfl, he3_ge, fun h => by cases h⟩
                          (.cons ⟨hp4_pr, rfl, he4_pos, fun h => by cases h⟩ .nil)))
                  · simp only [List.foldr_cons, List.foldr_nil]
                    exact ⟨hp5_195, by omega, hp5_pr, hp5_odd, he5_pos,
                      hp6_ge, by omega, hp6_pr, hp6_odd, he6_pos,
                      hp7_ge, by omega, hp7_pr, hp7_odd, he7_pos,
                      hp8_ge, by omega, hp8_pr, hp8_odd, he8_pos,
                      hp9_ge, by omega, hp9_pr, hp9_odd, he9_pos, trivial⟩
                · by_cases h157_big : p4 = 157 ∧ 165 ≤ p5
                  · obtain ⟨rfl, hp5_165⟩ := h157_big
                    refine h157 [(3, 2), (5, 2), (11, e3), (157, e4)]
                      [(p5, e5), (p6, e6), (p7, e7), (p8, e8), (p9, e9)] ⟨?_, ?_, rfl⟩ hpw hlim hweird hprim
                    · exact .cons ⟨(by decide : Nat.Prime 3), rfl, le_rfl, fun _ => rfl⟩
                        (.cons ⟨(by decide : Nat.Prime 5), rfl, le_rfl, fun _ => rfl⟩
                          (.cons ⟨(by decide : Nat.Prime 11), rfl, he3_ge, fun h => by cases h⟩
                            (.cons ⟨hp4_pr, rfl, he4_pos, fun h => by cases h⟩ .nil)))
                    · simp only [List.foldr_cons, List.foldr_nil]
                      exact ⟨hp5_165, by omega, hp5_pr, hp5_odd, he5_pos,
                        hp6_ge, by omega, hp6_pr, hp6_odd, he6_pos,
                        hp7_ge, by omega, hp7_pr, hp7_odd, he7_pos,
                        hp8_ge, by omega, hp8_pr, hp8_odd, he8_pos,
                        hp9_ge, by omega, hp9_pr, hp9_odd, he9_pos, trivial⟩
                  · by_cases h151_big : p4 = 151 ∧ 183 ≤ p5
                    · obtain ⟨rfl, hp5_183⟩ := h151_big
                      refine h151 [(3, 2), (5, 2), (11, e3), (151, e4)]
                        [(p5, e5), (p6, e6), (p7, e7), (p8, e8), (p9, e9)] ⟨?_, ?_, rfl⟩ hpw hlim hweird hprim
                      · exact .cons ⟨(by decide : Nat.Prime 3), rfl, le_rfl, fun _ => rfl⟩
                          (.cons ⟨(by decide : Nat.Prime 5), rfl, le_rfl, fun _ => rfl⟩
                            (.cons ⟨(by decide : Nat.Prime 11), rfl, he3_ge, fun h => by cases h⟩
                              (.cons ⟨hp4_pr, rfl, he4_pos, fun h => by cases h⟩ .nil)))
                      · simp only [List.foldr_cons, List.foldr_nil]
                        exact ⟨hp5_183, by omega, hp5_pr, hp5_odd, he5_pos,
                          hp6_ge, by omega, hp6_pr, hp6_odd, he6_pos,
                          hp7_ge, by omega, hp7_pr, hp7_odd, he7_pos,
                          hp8_ge, by omega, hp8_pr, hp8_odd, he8_pos,
                          hp9_ge, by omega, hp9_pr, hp9_odd, he9_pos, trivial⟩
                    · have hnd_p : ∀ {p : ℕ}, p.Prime → ∀ d, 2 ≤ d → d < p → p % d ≠ 0 := by
                        intro p hp d hd hlt hmod
                        rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | hself <;> omega
                      have hp4_mem : p4 ∈ P4LIST := by
                        have hchk : ∀ d ∈ List.range 62, 151 + d ≠ 163 → 151 + d ≠ 193 →
                            (151 + d) % 2 = 1 → (151 + d) % 3 ≠ 0 → (151 + d) % 5 ≠ 0 →
                            (151 + d) % 7 ≠ 0 → (151 + d) % 11 ≠ 0 → (151 + d) % 13 ≠ 0 →
                            151 + d ∈ P4LIST := by decide
                        have hsub : 151 + (p4 - 151) = p4 := by omega
                        have hres := hchk (p4 - 151) (List.mem_range.mpr (by omega))
                          (by rw [hsub]; exact hp4_eq163) (by rw [hsub]; exact hp4_eq193)
                          (by rw [hsub]; exact Nat.odd_iff.mp hp4_odd)
                          (by rw [hsub]; exact hnd_p hp4_pr 3 (by omega) (by omega))
                          (by rw [hsub]; exact hnd_p hp4_pr 5 (by omega) (by omega))
                          (by rw [hsub]; exact hnd_p hp4_pr 7 (by omega) (by omega))
                          (by rw [hsub]; exact hnd_p hp4_pr 11 (by omega) (by omega))
                          (by rw [hsub]; exact hnd_p hp4_pr 13 (by omega) (by omega))
                        rwa [hsub] at hres
                      have hp5_151 : p4 = 151 → p5 ∈ P5_151 := by
                        intro h151
                        have hlt : p5 < 183 := by omega
                        have hchk : ∀ d ∈ List.range 30, (153 + d) % 2 = 1 → (153 + d) % 3 ≠ 0 →
                            (153 + d) % 5 ≠ 0 → (153 + d) % 7 ≠ 0 → (153 + d) % 11 ≠ 0 →
                            (153 + d) % 13 ≠ 0 → 153 + d ∈ P5_151 := by decide
                        have hsub : 153 + (p5 - 153) = p5 := by omega
                        have hres := hchk (p5 - 153) (List.mem_range.mpr (by omega))
                          (by rw [hsub]; exact Nat.odd_iff.mp hp5_odd)
                          (by rw [hsub]; exact hnd_p hp5_pr 3 (by omega) (by omega))
                          (by rw [hsub]; exact hnd_p hp5_pr 5 (by omega) (by omega))
                          (by rw [hsub]; exact hnd_p hp5_pr 7 (by omega) (by omega))
                          (by rw [hsub]; exact hnd_p hp5_pr 11 (by omega) (by omega))
                          (by rw [hsub]; exact hnd_p hp5_pr 13 (by omega) (by omega))
                        rwa [hsub] at hres
                      have hp5_157 : p4 = 157 → p5 ∈ P5_157 := by
                        intro h157
                        have hlt : p5 < 165 := by omega
                        have hchk : ∀ d ∈ List.range 6, (159 + d) % 2 = 1 → (159 + d) % 3 ≠ 0 →
                            (159 + d) % 5 ≠ 0 → (159 + d) % 7 ≠ 0 → (159 + d) % 11 ≠ 0 →
                            (159 + d) % 13 ≠ 0 → 159 + d ∈ P5_157 := by decide
                        have hsub : 159 + (p5 - 159) = p5 := by omega
                        have hres := hchk (p5 - 159) (List.mem_range.mpr (by omega))
                          (by rw [hsub]; exact Nat.odd_iff.mp hp5_odd)
                          (by rw [hsub]; exact hnd_p hp5_pr 3 (by omega) (by omega))
                          (by rw [hsub]; exact hnd_p hp5_pr 5 (by omega) (by omega))
                          (by rw [hsub]; exact hnd_p hp5_pr 7 (by omega) (by omega))
                          (by rw [hsub]; exact hnd_p hp5_pr 11 (by omega) (by omega))
                          (by rw [hsub]; exact hnd_p hp5_pr 13 (by omega) (by omega))
                        rwa [hsub] at hres
                      have hp5_181 : p4 = 181 → p5 ∈ P5_181 := by
                        intro h181
                        have hlt : p5 < 195 := by omega
                        have hchk : ∀ d ∈ List.range 12, (183 + d) % 2 = 1 → (183 + d) % 3 ≠ 0 →
                            (183 + d) % 5 ≠ 0 → (183 + d) % 7 ≠ 0 → (183 + d) % 11 ≠ 0 →
                            (183 + d) % 13 ≠ 0 → 183 + d ∈ P5_181 := by decide
                        have hsub : 183 + (p5 - 183) = p5 := by omega
                        have hres := hchk (p5 - 183) (List.mem_range.mpr (by omega))
                          (by rw [hsub]; exact Nat.odd_iff.mp hp5_odd)
                          (by rw [hsub]; exact hnd_p hp5_pr 3 (by omega) (by omega))
                          (by rw [hsub]; exact hnd_p hp5_pr 5 (by omega) (by omega))
                          (by rw [hsub]; exact hnd_p hp5_pr 7 (by omega) (by omega))
                          (by rw [hsub]; exact hnd_p hp5_pr 11 (by omega) (by omega))
                          (by rw [hsub]; exact hnd_p hp5_pr 13 (by omega) (by omega))
                        rwa [hsub] at hres
                      have hn_eq : n = 3 ^ 2 * 5 ^ 2 * 11 ^ e3 * p4 ^ e4 * p5 ^ e5 *
                          p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by
                        show ([(3, 2), (5, 2), (11, e3), (p4, e4), (p5, e5), (p6, e6), (p7, e7),
                          (p8, e8), (p9, e9)].map fun (p, e) => p ^ e).prod = _
                        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
                        ring
                      obtain ⟨hab, hnp⟩ := hweird
                      have hE_holes := excess_in_holes he3_ge
                        hp4_mem hp4_pr hp4_odd he4_pos hp5_ge hp5_pr hp5_odd he5_pos
                        hp6_ge hp6_pr hp6_odd he6_pos hp7_ge hp7_pr hp7_odd he7_pos
                        hp8_ge hp8_pr hp8_odd he8_pos hp9_ge hp9_pr hp9_odd he9_pos
                        hn_eq hlim hab hnp hprim
                      exact eliminate_via_search he3_ge
                        hp4_mem hp4_pr hp4_odd he4_pos hp5_ge hp5_pr hp5_odd he5_pos
                        hp5_151 hp5_157 hp5_181 hp6_ge hp6_pr hp6_odd he6_pos
                        hp7_ge hp7_pr hp7_odd he7_pos hp8_ge hp8_pr hp8_odd he8_pos
                        hp9_ge hp9_pr hp9_odd he9_pos hn_eq hlim hab hprim hE_holes
  · cases hslots
    cases ‹List.Forall₂ _ _ _›
    cases ‹List.Forall₂ _ _ _›
    cases ‹List.Forall₂ _ _ (_ :: _)›

end OMA.OddWeird3252112H1

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H4_R1_H2_R1_H4_R1.H1 :=
  OMA.OddWeird3252112H1.solve
