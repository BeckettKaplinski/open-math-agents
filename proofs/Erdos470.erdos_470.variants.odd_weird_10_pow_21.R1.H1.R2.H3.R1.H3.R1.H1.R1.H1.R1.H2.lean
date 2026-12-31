import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R1.H1.R1.H1.R1
-- Credit: @ordinarybob

/-!
Every primitively abundant odd number n < 10^21 with eight prime factors 3, 5, r, p₁, ..., p₅,
v₃(n) = 2, 2 ≤ v₅(n) ≤ 14, 43 ≤ r ≤ 47, and (v₅(n) = 2 → r = 43) is pseudoperfect.

Abundancy forces p₁ < 67 and p₅ < 220. The proper divisors of 3^2 * 5^2 * 43 (when r = 43)
and 3^2 * 5^3 * 47 (when r = 47, forcing v₅(n) ≥ 3) generate a greedy-extendable subset-sum
interval [37, S - 37] with 5 * S ≥ 4 * m and cover every positive integer below 37 outside
{2, 7, 11, 22, 36}. Extending across 5, r, and p₁, ..., p₅ lifts this interval to n, while
deficiency of n / 3 gives σ(n) - 2n < n / 6 ≤ S - 37. Finally, a verified search over the
33 primes in [47, 211] with gcd(2m, σ(m)) pruning confirms that no primitively abundant
number n < 10^21 in this branch has excess in {2, 7, 11, 22, 36}.
-/

namespace OMA.OddWeirdEight43H2

open Finset ArithmeticFunction
open scoped BigOperators

private def LIMIT : ℕ := 10 ^ 21

private def holesH2 : List ℕ := [2, 7, 11, 22, 36]

private def smallPrimes : List ℕ :=
  [47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127,
   131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211]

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

private lemma odd_prime_step {p q : ℕ} (hp : Odd p) (hq : Odd q) (hlt : p < q) :
    p + 2 ≤ q := by
  rcases hp with ⟨a, rfl⟩
  rcases hq with ⟨b, rfl⟩
  omega

-- Subset-sum interval coverage and greedy extension for C = 37 (2C = 74)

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
      74 + d ≤ (∑ x ∈ D, x) + 1 → Grow P (insert d D)

private lemma Grow.subset {P D : Finset ℕ} (h : Grow P D) : P ⊆ D := by
  induction h with
  | start => exact Finset.Subset.refl P
  | insert _ _ _ ih => exact ih.trans (Finset.subset_insert _ _)

private lemma Grow.covered {P D : Finset ℕ} (h : Grow P D)
    (hP : Covered P 37 ((∑ x ∈ P, x) - 37)) :
    Covered D 37 ((∑ x ∈ D, x) - 37) := by
  induction h with
  | start => exact hP
  | @insert D d _ hd hb ih =>
    rw [Finset.sum_insert hd, show d + (∑ x ∈ D, x) - 37 = (∑ x ∈ D, x) - 37 + d by omega]
    exact subsetSumIntervalInsert hd ih (by omega)

private lemma checkGreedy_grow {P : Finset ℕ} :
    ∀ {rest : List ℕ} {D : Finset ℕ},
      checkGreedy 37 (∑ x ∈ D, x) rest = true →
      rest.Nodup → (∀ d ∈ rest, d ∉ D) → Grow P D → Grow P (D ∪ rest.toFinset)
  | [], _, _, _, _, h => by simpa using h
  | d :: rest, D, hchk, hnd, hdisj, h => by
    simp only [checkGreedy, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hd : d ∉ D := hdisj d (by simp)
    have hnext : checkGreedy 37 (∑ x ∈ insert d D, x) rest = true := by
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
    (hsmall : ∀ d ∈ E, 74 + d ≤ (∑ x ∈ D, x) + 1) :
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
    (hE : Grow P E) (hsmall : ∀ d ∈ P, 74 + p * d ≤ (∑ x ∈ D, x) + 1) :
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

private def Extendable (P : Finset ℕ) (loS m : ℕ) : Prop :=
  ∃ D : Finset ℕ, D ⊆ m.properDivisors ∧ Grow P D ∧
    loS ≤ ∑ d ∈ D, d ∧ 4 * m ≤ 5 * ∑ d ∈ D, d

private lemma extendable_mono {P : Finset ℕ} {lo1 lo2 m : ℕ} (hle : lo1 ≤ lo2)
    (h : Extendable P lo2 m) : Extendable P lo1 m := by
  obtain ⟨D, hD, hg, hS, hm⟩ := h
  exact ⟨D, hD, hg, hle.trans hS, hm⟩

private lemma extend_once {P : Finset ℕ} {loS m p : ℕ} (hp : 2 ≤ p)
    (hP : ∀ d ∈ P, d ≤ 75) (hstep : 74 + p * 75 ≤ loS + 1) (hm : Extendable P loS m) :
    Extendable P (p * loS) (m * p) := by
  obtain ⟨D, hD, hg, hS, hmass⟩ := hm
  have hp_pos : 0 < p := by omega
  have hs : ∀ d ∈ P, 74 + p * d ≤ (∑ x ∈ D, x) + 1 := by
    intro d hd
    have hpd := Nat.mul_le_mul_left p (hP d hd)
    omega
  let E := D ∪ D.image (p * ·)
  have hSE := Finset.sum_le_sum_of_subset (f := id)
    (show D.image (p * ·) ⊆ E from Finset.subset_union_right)
  change (∑ x ∈ D.image (p * ·), x) ≤ ∑ x ∈ E, x at hSE
  rw [scale_sum hp_pos] at hSE
  refine ⟨E, ?_, grow_union_image hp_pos hg hg hs, ?_, ?_⟩
  · intro d hd
    rcases Finset.mem_union.mp hd with hd | hd
    · obtain ⟨h1, h2⟩ := Nat.mem_properDivisors.mp (hD hd)
      refine Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left h1 p, ?_⟩
      exact lt_of_lt_of_le h2 (Nat.le_mul_of_pos_right m hp_pos)
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨h1, h2⟩ := Nat.mem_properDivisors.mp (hD hx)
      refine Nat.mem_properDivisors.mpr ⟨?_, ?_⟩
      · rw [mul_comm]
        exact mul_dvd_mul h1 dvd_rfl
      · rw [mul_comm]
        exact Nat.mul_lt_mul_of_pos_right h2 hp_pos
  · exact le_trans (Nat.mul_le_mul_left p hS) hSE
  · calc
      4 * (m * p) = p * (4 * m) := by ring
      _ ≤ p * (5 * ∑ x ∈ D, x) := Nat.mul_le_mul_left p hmass
      _ = 5 * (p * ∑ x ∈ D, x) := by ring
      _ ≤ 5 * ∑ x ∈ E, x := Nat.mul_le_mul_left 5 hSE

private lemma extend_pow {P : Finset ℕ} {loS m p : ℕ} (hp : 2 ≤ p)
    (hP : ∀ d ∈ P, d ≤ 75) (hstep : 74 + p * 75 ≤ loS + 1) (hm : Extendable P loS m) (e : ℕ) :
    Extendable P loS (m * p ^ e) := by
  induction e with
  | zero => simpa using hm
  | succ e ih =>
    rw [pow_succ, ← mul_assoc]
    have h1 := extend_once hp hP hstep ih
    exact extendable_mono (Nat.le_mul_of_pos_left loS (by omega)) h1

private lemma extend_pow_pos {P : Finset ℕ} {loS m p e : ℕ} (hp : 2 ≤ p) (he : 1 ≤ e)
    (hP : ∀ d ∈ P, d ≤ 75) (hstep : 74 + p * 75 ≤ loS + 1) (hm : Extendable P loS m) :
    Extendable P (p * loS) (m * p ^ e) := by
  have heq : e = (e - 1) + 1 := by omega
  rw [heq, pow_succ, ← mul_assoc]
  exact extend_once hp hP hstep (extend_pow hp hP hstep hm (e - 1))

private def baseNumberH2 (b r : ℕ) : ℕ := 9 * 5 ^ b * r

private def baseDivsH2 (b r : ℕ) : List ℕ :=
  let s3 := [1, 3, 9]
  let s5 := (List.range (b + 1)).map (5 ^ ·)
  let ds := s3.flatMap (fun a => s5.flatMap (fun c => [a * c, a * c * r]))
  insSort (ds.filter (· < baseNumberH2 b r))

private def checkBaseH2 (b r k : ℕ) : Bool :=
  let m := baseNumberH2 b r
  let ds := baseDivsH2 b r
  let pref := ds.take k
  let S := ds.sum
  let bits := subsetMask pref
  strictlyInc ds &&
  ds.all (fun d => m % d == 0 && decide (d < m)) &&
  pref.all (fun d => decide (d ≤ 75)) &&
  decide (8057 ≤ S) &&
  decide (4 * m ≤ 5 * S) &&
  decide (74 ≤ pref.sum) &&
  checkBitsRange bits 37 (pref.sum - 37) &&
  (List.range 37).all (fun x => decide (x = 0) || (x ∈ holesH2) || bits.testBit x) &&
  checkGreedy 37 pref.sum (ds.drop k)

private lemma baseSeedH2 {b r k : ℕ} (hchk : checkBaseH2 b r k = true) :
    ∃ P : Finset ℕ, (∀ d ∈ P, d ≤ 75) ∧
      Covered P 37 ((∑ d ∈ P, d) - 37) ∧
      (∀ x, 0 < x → x < 37 → x ∉ holesH2 → ∃ t ⊆ P, ∑ d ∈ t, d = x) ∧
      Extendable P 8057 (baseNumberH2 b r) := by
  set m := baseNumberH2 b r with hm_def
  set ds := baseDivsH2 b r with hds_def
  set pref := ds.take k with hpref_def
  set rest := ds.drop k with hrest_def
  simp only [checkBaseH2, ← hm_def, ← hds_def, ← hpref_def, ← hrest_def,
    Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hinc, hdvd⟩, hsmall⟩, hsum⟩, hratio⟩, _⟩, hbits⟩, hlow⟩, hgreedy⟩ := hchk
  have hnd : ds.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = ds := List.take_append_drop k ds
  have hnd_split : (pref ++ rest).Nodup := hsplit.symm ▸ hnd
  have hpnd := (List.nodup_append.mp hnd_split).1
  have hrnd := (List.nodup_append.mp hnd_split).2.1
  have hdisj : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hm
    exact (List.nodup_append.mp hnd_split).2.2 d (List.mem_toFinset.mp hm) d hd rfl
  have hsumP : ∑ d ∈ pref.toFinset, d = pref.sum := list_toFinset_sum hpnd
  have hsumD : ∑ d ∈ ds.toFinset, d = ds.sum := list_toFinset_sum hnd
  refine ⟨pref.toFinset, fun d hd => hsmall d (List.mem_toFinset.mp hd), ?_, ?_, ds.toFinset,
    ?_, ?_, hsumD.symm ▸ hsum, hsumD.symm ▸ hratio⟩
  · rw [hsumP]
    intro x hlo hhi
    exact subsetSum_of_testBit hpnd (testBit_of_checkBitsRange hbits hlo hhi)
  · intro x hxpos hxlt hxnot
    have hmem : x ∈ List.range 37 := List.mem_range.mpr hxlt
    have hxok := hlow x hmem
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hxok
    have htb : (subsetMask pref).testBit x = true := by
      rcases hxok with (h0 | hhole) | htb
      · omega
      · exact absurd hhole hxnot
      · exact htb
    exact subsetSum_of_testBit hpnd htb
  · intro d hd
    have h := hdvd d (List.mem_toFinset.mp hd)
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩
  · rw [← hsplit, List.toFinset_append]
    exact checkGreedy_grow (by rwa [hsumP]) hrnd hdisj .start

private lemma base_43 : checkBaseH2 2 43 9 = true := by decide +kernel
private lemma base_47 : checkBaseH2 3 47 8 = true := by decide +kernel

-- Prime-list search ruling out excess in {2, 7, 11, 22, 36}

private lemma smallPrimes_sorted : smallPrimes.Pairwise (· < ·) := by decide
private lemma smallPrimes_ge_two : ∀ q ∈ smallPrimes, 2 ≤ q := by decide
private lemma smallPrimes_check :
    ∀ p ∈ List.range 220, 47 ≤ p →
      (∀ d ∈ List.range 16, 2 ≤ d → d < p → p % d ≠ 0) → p ∈ smallPrimes := by
  decide +kernel

private lemma smallPrimes_complete {p : ℕ} (hlo : 47 ≤ p) (hhi : p < 220) (hp : p.Prime) :
    p ∈ smallPrimes := by
  refine smallPrimes_check p (List.mem_range.mpr hhi) hlo ?_
  intro d _ hd2 hdp hmod
  have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
  rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega

private lemma sublist_of_sorted_subset : ∀ {l1 l2 : List ℕ},
    l1.Pairwise (· < ·) → l2.Pairwise (· < ·) → (∀ x ∈ l1, x ∈ l2) → l1.Sublist l2
  | [], l2, _, _, _ => List.nil_sublist l2
  | b :: _, [], _, _, hsub => nomatch hsub b (by simp)
  | b :: s, a :: t, hp1, hp2, hsub => by
    obtain ⟨hb_lt, hs_pw⟩ := List.pairwise_cons.mp hp1
    obtain ⟨ha_lt, ht_pw⟩ := List.pairwise_cons.mp hp2
    have hb_mem := hsub b (by simp)
    rcases List.mem_cons.mp hb_mem with rfl | hb_t
    · refine List.Sublist.cons_cons b (sublist_of_sorted_subset hs_pw ht_pw ?_)
      intro x hx
      have hmem := hsub x (List.mem_cons_of_mem b hx)
      rcases List.mem_cons.mp hmem with rfl | hxt
      · exact absurd (hb_lt x hx) (Nat.lt_irrefl _)
      · exact hxt
    · refine List.Sublist.cons a (sublist_of_sorted_subset hp1 ht_pw ?_)
      have hab : a < b := ha_lt b hb_t
      intro x hx
      have hmem := hsub x hx
      rcases List.mem_cons.mp hmem with hxa | hxt
      · subst hxa
        rcases List.mem_cons.mp hx with hba | hxs
        · omega
        · have := hb_lt x hxs
          omega
      · exact hxt

private def listNum : ℕ → List ℕ → ℕ
  | 0, _ => 1
  | k + 1, p :: rest => p * listNum k rest
  | _ + 1, [] => 1

private def listDen : ℕ → List ℕ → ℕ
  | 0, _ => 1
  | k + 1, p :: rest => (p - 1) * listDen k rest
  | _ + 1, [] => 1

private lemma listNum_pos : ∀ (k : ℕ) (l : List ℕ), (∀ q ∈ l, 2 ≤ q) → 0 < listNum k l
  | 0, _, _ => by simp [listNum]
  | _ + 1, [], _ => by simp [listNum]
  | k + 1, p :: rest, hge => by
    simp only [listNum]
    have hp : 2 ≤ p := hge p (by simp)
    have hr := listNum_pos k rest (fun q hq => hge q (List.mem_cons_of_mem p hq))
    exact Nat.mul_pos (by omega) hr

private lemma listDen_pos : ∀ (k : ℕ) (l : List ℕ), (∀ q ∈ l, 2 ≤ q) → 0 < listDen k l
  | 0, _, _ => by simp [listDen]
  | _ + 1, [], _ => by simp [listDen]
  | k + 1, p :: rest, hge => by
    simp only [listDen]
    have hp : 2 ≤ p := hge p (by simp)
    have hr := listDen_pos k rest (fun q hq => hge q (List.mem_cons_of_mem p hq))
    exact Nat.mul_pos (by omega) hr

private lemma listNum_cons_le : ∀ (k a : ℕ) (t : List ℕ),
    k ≤ t.length → (a :: t).Pairwise (· < ·) → listNum k (a :: t) ≤ listNum k t
  | 0, _, _, _, _ => le_rfl
  | _ + 1, _, [], hlen, _ => by simp at hlen
  | k + 1, a, b :: rest, hlen, hpw => by
    simp only [listNum]
    obtain ⟨ha, hbt⟩ := List.pairwise_cons.mp hpw
    have hab : a < b := ha b (by simp)
    have hih := listNum_cons_le k b rest (by simp at hlen; omega) hbt
    exact Nat.mul_le_mul (le_of_lt hab) hih

private lemma listNum_le_prod_sublist : ∀ {ps plist : List ℕ},
    ps.Sublist plist → plist.Pairwise (· < ·) → listNum ps.length plist ≤ ps.prod
  | _, _, .slnil, _ => by simp [listNum]
  | ps, a :: t, .cons _ hsub, hpw => by
    have ht_pw := (List.pairwise_cons.mp hpw).2
    exact le_trans (listNum_cons_le ps.length a t hsub.length_le hpw)
      (listNum_le_prod_sublist hsub ht_pw)
  | a :: ps', _ :: t, .cons_cons _ hsub, hpw => by
    have ht_pw := (List.pairwise_cons.mp hpw).2
    simp only [List.length_cons, listNum, List.prod_cons]
    exact Nat.mul_le_mul_left a (listNum_le_prod_sublist hsub ht_pw)

private lemma listRatio_cons_le : ∀ (k a : ℕ) (t : List ℕ),
    k ≤ t.length → (a :: t).Pairwise (· < ·) → (∀ q ∈ a :: t, 2 ≤ q) →
    listNum k t * listDen k (a :: t) ≤ listNum k (a :: t) * listDen k t
  | 0, _, _, _, _, _ => by simp [listNum, listDen]
  | _ + 1, _, [], hlen, _, _ => by simp at hlen
  | k + 1, a, b :: rest, hlen, hpw, hge => by
    simp only [listNum, listDen]
    obtain ⟨ha, hbt⟩ := List.pairwise_cons.mp hpw
    have hab : a < b := ha b (by simp)
    have ha2 : 2 ≤ a := hge a (by simp)
    have hpair : b * (a - 1) ≤ a * (b - 1) := by
      have h1 : a * (b - 1) = a * b - a := by rw [Nat.mul_sub_left_distrib, mul_one]
      have h2 : b * (a - 1) = a * b - b := by rw [Nat.mul_sub_left_distrib, mul_one, mul_comm]
      rw [h1, h2]
      exact Nat.sub_le_sub_left (le_of_lt hab) (a * b)
    have hih := listRatio_cons_le k b rest (by simp at hlen; omega) hbt
      (fun q hq => hge q (List.mem_cons_of_mem a hq))
    calc
      b * listNum k rest * ((a - 1) * listDen k (b :: rest))
          = (b * (a - 1)) * (listNum k rest * listDen k (b :: rest)) := by ring
      _ ≤ (a * (b - 1)) * (listNum k (b :: rest) * listDen k rest) := Nat.mul_le_mul hpair hih
      _ = a * listNum k (b :: rest) * ((b - 1) * listDen k rest) := by ring

private lemma sigma_prod_bound_sublist (f : ℕ → ℕ) : ∀ {ps plist : List ℕ},
    ps.Sublist plist → plist.Pairwise (· < ·) → (∀ q ∈ plist, 2 ≤ q) →
    (∀ p ∈ ps, p.Prime) →
    (ps.map (fun p => sigma 1 (p ^ f p))).prod * listDen ps.length plist ≤
      (ps.map (fun p => p ^ f p)).prod * listNum ps.length plist
  | _, _, .slnil, _, _, _ => by simp [listNum, listDen]
  | ps, a :: t, .cons _ hsub, hpw, hge, hpr => by
    have ht_pw := (List.pairwise_cons.mp hpw).2
    have ht_ge : ∀ q ∈ t, 2 ≤ q := fun q hq => hge q (List.mem_cons_of_mem a hq)
    have hih := sigma_prod_bound_sublist f hsub ht_pw ht_ge hpr
    have hrat := listRatio_cons_le ps.length a t hsub.length_le hpw hge
    have hnum_pos : 0 < listNum ps.length t := listNum_pos ps.length t ht_ge
    have hden_pos : 0 < listDen ps.length t := listDen_pos ps.length t ht_ge
    have hmul :
        (ps.map (fun p => sigma 1 (p ^ f p))).prod * listDen ps.length (a :: t) *
          (listNum ps.length t * listDen ps.length t) ≤
        (ps.map (fun p => p ^ f p)).prod * listNum ps.length (a :: t) *
          (listNum ps.length t * listDen ps.length t) := by
      calc
        (ps.map (fun p => sigma 1 (p ^ f p))).prod * listDen ps.length (a :: t) *
            (listNum ps.length t * listDen ps.length t)
            = ((ps.map (fun p => sigma 1 (p ^ f p))).prod * listDen ps.length t) *
              (listNum ps.length t * listDen ps.length (a :: t)) := by ring
        _ ≤ ((ps.map (fun p => p ^ f p)).prod * listNum ps.length t) *
              (listNum ps.length (a :: t) * listDen ps.length t) := Nat.mul_le_mul hih hrat
        _ = (ps.map (fun p => p ^ f p)).prod * listNum ps.length (a :: t) *
              (listNum ps.length t * listDen ps.length t) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos hnum_pos hden_pos)
  | a :: ps', _ :: t, .cons_cons _ hsub, hpw, hge, hpr => by
    have ht_pw := (List.pairwise_cons.mp hpw).2
    have ht_ge : ∀ q ∈ t, 2 ≤ q := fun q hq => hge q (List.mem_cons_of_mem a hq)
    have ha_pr : a.Prime := hpr a (by simp)
    have hih := sigma_prod_bound_sublist f hsub ht_pw ht_ge
      (fun p hp => hpr p (List.mem_cons_of_mem a hp))
    have ha_bd : sigma 1 (a ^ f a) * (a - 1) ≤ a ^ f a * a :=
      le_of_lt (sigma_prime_pow_mul_pred_lt ha_pr (f a))
    simp only [List.length_cons, List.map_cons, List.prod_cons, listNum, listDen]
    calc
      sigma 1 (a ^ f a) * (ps'.map (fun p => sigma 1 (p ^ f p))).prod *
          ((a - 1) * listDen ps'.length t)
          = (sigma 1 (a ^ f a) * (a - 1)) *
            ((ps'.map (fun p => sigma 1 (p ^ f p))).prod * listDen ps'.length t) := by ring
      _ ≤ (a ^ f a * a) * ((ps'.map (fun p => p ^ f p)).prod * listNum ps'.length t) :=
            Nat.mul_le_mul ha_bd hih
      _ = a ^ f a * (ps'.map (fun p => p ^ f p)).prod * (a * listNum ps'.length t) := by ring

private lemma list_prod_le_pow_prod (f : ℕ → ℕ) : ∀ {ps : List ℕ},
    (∀ p ∈ ps, 0 < f p) → ps.prod ≤ (ps.map (fun p => p ^ f p)).prod
  | [], _ => le_rfl
  | p :: ps, hpos => by
    simp only [List.prod_cons, List.map_cons]
    have hp : p ≤ p ^ f p := Nat.le_self_pow (ne_of_gt (hpos p (by simp))) p
    exact Nat.mul_le_mul hp (list_prod_le_pow_prod f (fun q hq => hpos q (List.mem_cons_of_mem p hq)))

private def deadList (k : ℕ) (plist : List ℕ) (m T : ℕ) : Bool :=
  decide (plist.length < k) ||
  let N := listNum k plist
  decide (LIMIT ≤ m * N) || decide (T * N ≤ 2 * m * listDen k plist)

private def skipHoles (m T : ℕ) : Bool :=
  let g := (2 * m).gcd T
  holesH2.all (fun e => decide (e % g ≠ 0))

private def scanPowH2 (cont : ℕ → ℕ → Bool) (p m T reserve : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, P, S =>
    let M := m * P
    let R := T * S
    if LIMIT ≤ M * reserve then true
    else if 2 * M ≤ R then true
    else cont M R && scanPowH2 cont p m T reserve fuel (P * p) (S * p + 1)

private def scanPowLastH2 (p m T : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, P, S =>
    let M := m * P
    let R := T * S
    if LIMIT ≤ M then true
    else if 2 * M < R then !(R - 2 * M ∈ holesH2)
    else scanPowLastH2 p m T fuel (P * p) (S * p + 1)

private def searchH2 : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, m, T => decide (T ≤ 2 * m) || !(T - 2 * m ∈ holesH2)
  | _ + 1, [], _, _ => true
  | k + 1, p :: rest, m, T =>
    if 2 * m ≤ T || deadList (k + 1) (p :: rest) m T || skipHoles m T then true
    else
      let res := listNum k rest
      let okHere :=
        if k = 0 then scanPowLastH2 p m T 10 p (p + 1)
        else scanPowH2 (searchH2 k rest) p m T res 10 p (p + 1)
      okHere && searchH2 (k + 1) rest m T

private def checkCaseH2 (b r : ℕ) : Bool :=
  let m0 := 9 * 5 ^ b
  let T0 := 13 * powSum 5 b
  let pl := smallPrimes.filter (r < ·)
  let res := listNum 5 pl
  scanPowH2 (searchH2 5 pl) r m0 T0 res 10 r (r + 1)

private lemma checked_H2_43 :
    (List.range' 2 13).all (fun b => checkCaseH2 b 43) = true := by
  decide +kernel

private lemma checked_H2_47 :
    (List.range' 3 12).all (fun b => checkCaseH2 b 47) = true := by
  decide +kernel

-- Soundness of the search

private lemma skipHoles_sound {n m : ℕ} (hdvd : m ∣ n) (hcop : Nat.Coprime m (n / m))
    (hskip : skipHoles m (sigma 1 m) = true) :
    sigma 1 n - 2 * n ∉ holesH2 := by
  intro hmem
  have hne : n = m * (n / m) := (Nat.mul_div_cancel' hdvd).symm
  have hsig_dvd : sigma 1 m ∣ sigma 1 n := by
    rw [hne, isMultiplicative_sigma.map_mul_of_coprime hcop]
    exact dvd_mul_right _ _
  have h2m_dvd : 2 * m ∣ 2 * n := Nat.mul_dvd_mul_left 2 hdvd
  set g := (2 * m).gcd (sigma 1 m)
  have hg_2n : g ∣ 2 * n := dvd_trans (Nat.gcd_dvd_left _ _) h2m_dvd
  have hg_sig : g ∣ sigma 1 n := dvd_trans (Nat.gcd_dvd_right _ _) hsig_dvd
  have hg_E : g ∣ (sigma 1 n - 2 * n) := Nat.dvd_sub hg_sig hg_2n
  have hmod : (sigma 1 n - 2 * n) % g = 0 := Nat.mod_eq_zero_of_dvd hg_E
  simp only [skipHoles, List.all_eq_true, decide_eq_true_eq] at hskip
  exact hskip (sigma 1 n - 2 * n) hmem hmod

private lemma deadList_false {n m : ℕ} {ps plist : List ℕ}
    (hn : n < LIMIT) (ha : n.Abundant)
    (hsub : ps.Sublist plist) (hpw : plist.Pairwise (· < ·)) (hge : ∀ q ∈ plist, 2 ≤ q)
    (hpr : ∀ p ∈ ps, p.Prime) (hpos : ∀ p ∈ ps, 0 < n.factorization p)
    (hm_eq : n = m * (ps.map (fun p => p ^ n.factorization p)).prod)
    (hsig_eq : sigma 1 n = sigma 1 m * (ps.map (fun p => sigma 1 (p ^ n.factorization p))).prod) :
    deadList ps.length plist m (sigma 1 m) = false := by
  set k := ps.length
  set P := (ps.map (fun p => p ^ n.factorization p)).prod
  set S := (ps.map (fun p => sigma 1 (p ^ n.factorization p))).prod
  have hlen : ¬ (plist.length < k) := not_lt.mpr hsub.length_le
  have hN_le : listNum k plist ≤ P :=
    le_trans (listNum_le_prod_sublist hsub hpw) (list_prod_le_pow_prod n.factorization hpos)
  have hlim : ¬ (LIMIT ≤ m * listNum k plist) := by
    have : m * listNum k plist ≤ n := by
      rw [hm_eq]
      exact Nat.mul_le_mul_left m hN_le
    omega
  have hab : 2 * n < sigma 1 n := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp ha
  have hrat : S * listDen k plist ≤ P * listNum k plist :=
    sigma_prod_bound_sublist n.factorization hsub hpw hge hpr
  have hden_pos : 0 < listDen k plist := listDen_pos k plist hge
  have hab_not : ¬ (sigma 1 m * listNum k plist ≤ 2 * m * listDen k plist) := by
    intro hle
    have h1 : (2 * m * P) * listDen k plist < (sigma 1 m * S) * listDen k plist := by
      have hab' : 2 * m * P < sigma 1 m * S := by
        rw [hsig_eq, hm_eq] at hab
        linarith
      exact Nat.mul_lt_mul_of_pos_right hab' hden_pos
    have h2 : (sigma 1 m * S) * listDen k plist ≤ (2 * m * P) * listDen k plist := by
      calc
        (sigma 1 m * S) * listDen k plist
            = sigma 1 m * (S * listDen k plist) := by ring
        _ ≤ sigma 1 m * (P * listNum k plist) := Nat.mul_le_mul_left _ hrat
        _ = (sigma 1 m * listNum k plist) * P := by ring
        _ ≤ (2 * m * listDen k plist) * P := Nat.mul_le_mul_right P hle
        _ = (2 * m * P) * listDen k plist := by ring
    omega
  simp only [deadList, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  exact ⟨hlen, hlim, hab_not⟩

private lemma scanPowH2_sound {cont : ℕ → ℕ → Bool} {p m T reserve e : ℕ}
    (hp : p.Prime) : ∀ (fuel j : ℕ),
    scanPowH2 cont p m T reserve fuel (p ^ j) (powSum p j) = true →
    j ≤ e →
    m * p ^ e * reserve < LIMIT →
    (∀ i, j ≤ i → i ≤ e → T * powSum p i < 2 * (m * p ^ i)) →
    cont (m * p ^ e) (T * powSum p e) = true
  | 0, _, h, _, _, _ => by simp [scanPowH2] at h
  | fuel + 1, j, h, hje, hlim, hdef => by
    have hpow_le : p ^ j ≤ p ^ e := Nat.pow_le_pow_right hp.pos hje
    have hlim_j : ¬ (LIMIT ≤ m * p ^ j * reserve) := by
      have : m * p ^ j * reserve ≤ m * p ^ e * reserve :=
        Nat.mul_le_mul_right reserve (Nat.mul_le_mul_left m hpow_le)
      omega
    have hdef_j : ¬ (2 * (m * p ^ j) ≤ T * powSum p j) := by
      have := hdef j le_rfl hje
      omega
    simp only [scanPowH2, hlim_j, ↓reduceIte, hdef_j, Bool.and_eq_true] at h
    by_cases hEq : j = e
    · subst hEq
      exact h.1
    · have hsucc : p ^ j * p = p ^ (j + 1) := (pow_succ p j).symm
      have hps : powSum p j * p + 1 = powSum p (j + 1) := rfl
      rw [hsucc, hps] at h
      exact scanPowH2_sound hp fuel (j + 1) h.2 (by omega) hlim
        (fun i hi1 hi2 => hdef i (by omega) hi2)

private lemma scanPowLastH2_sound {p m T e : ℕ} (hp : p.Prime) : ∀ (fuel j : ℕ),
    scanPowLastH2 p m T fuel (p ^ j) (powSum p j) = true →
    j ≤ e →
    m * p ^ e < LIMIT →
    (∀ i, j ≤ i → i < e → T * powSum p i < 2 * (m * p ^ i)) →
    2 * (m * p ^ e) < T * powSum p e →
    T * powSum p e - 2 * (m * p ^ e) ∉ holesH2
  | 0, _, h, _, _, _, _ => by simp [scanPowLastH2] at h
  | fuel + 1, j, h, hje, hlim, hdef, hab => by
    have hpow_le : p ^ j ≤ p ^ e := Nat.pow_le_pow_right hp.pos hje
    have hlim_j : ¬ (LIMIT ≤ m * p ^ j) := by
      have : m * p ^ j ≤ m * p ^ e := Nat.mul_le_mul_left m hpow_le
      omega
    simp only [scanPowLastH2, hlim_j, ↓reduceIte] at h
    by_cases hEq : j = e
    · subst hEq
      simp only [hab, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not] at h
      exact h
    · have hlt : j < e := by omega
      have hnot_ab : ¬ (2 * (m * p ^ j) < T * powSum p j) := by
        have := hdef j le_rfl hlt
        omega
      simp only [hnot_ab, ↓reduceIte] at h
      have hsucc : p ^ j * p = p ^ (j + 1) := (pow_succ p j).symm
      have hps : powSum p j * p + 1 = powSum p (j + 1) := rfl
      rw [hsucc, hps] at h
      exact scanPowLastH2_sound hp fuel (j + 1) h (by omega) hlim
        (fun i hi1 hi2 => hdef i (by omega) hi2) hab

private lemma prod_tail_pos {f : ℕ → ℕ} : ∀ {ps : List ℕ},
    (∀ p ∈ ps, p.Prime) → 0 < (ps.map (fun p => p ^ f p)).prod
  | [], _ => by simp
  | p :: ps, hpr => by
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_pos (pow_pos (hpr p (by simp)).pos _)
      (prod_tail_pos (fun q hq => hpr q (List.mem_cons_of_mem p hq)))

private lemma prod_tail_gt_one {f : ℕ → ℕ} {p : ℕ} {ps : List ℕ}
    (hp : p.Prime) (hpos : 0 < f p) (hpr : ∀ q ∈ ps, q.Prime) :
    1 < ((p :: ps).map (fun q => q ^ f q)).prod := by
  simp only [List.map_cons, List.prod_cons]
  have h1 : 1 < p ^ f p := by
    have := Nat.le_self_pow (ne_of_gt hpos) p
    have := hp.two_le
    omega
  have h2 : 1 ≤ (ps.map (fun q => q ^ f q)).prod := prod_tail_pos hpr
  nlinarith

private lemma coprime_of_dvd_mul_list {m : ℕ} {ps : List ℕ} {f : ℕ → ℕ}
    (hcop : ∀ p ∈ ps, Nat.Coprime m p) :
    Nat.Coprime m (ps.map (fun p => p ^ f p)).prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.Coprime.mul_right ((hcop p (by simp)).pow_right (f p))
      (ih (fun q hq => hcop q (List.mem_cons_of_mem p hq)))

private lemma searchH2_sound (n : ℕ) (hn : n < LIMIT) (ha : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) :
    ∀ (k : ℕ) (plist : List ℕ) (m : ℕ) (ps : List ℕ),
      ps.length = k →
      ps.Sublist plist →
      plist.Pairwise (· < ·) →
      (∀ q ∈ plist, 2 ≤ q) →
      (∀ p ∈ ps, p.Prime ∧ 0 < n.factorization p) →
      (∀ p ∈ ps, Nat.Coprime m p) →
      0 < m →
      n = m * (ps.map (fun p => p ^ n.factorization p)).prod →
      sigma 1 n = sigma 1 m * (ps.map (fun p => sigma 1 (p ^ n.factorization p))).prod →
      searchH2 k plist m (sigma 1 m) = true →
      sigma 1 n - 2 * n ∉ holesH2 := by
  intro k
  induction k with
  | zero =>
    intro plist m ps hlen _ _ _ _ _ _ hm_eq hsig_eq hchk
    cases ps with
    | nil =>
      simp only [List.map_nil, List.prod_nil, mul_one] at hm_eq hsig_eq
      rw [← hm_eq] at hchk
      have hab : 2 * n < sigma 1 n := by
        rw [sigma_one_apply]
        exact Nat.abundant_iff_sum_divisors.mp ha
      simp only [searchH2, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not] at hchk
      rcases hchk with hle | hnot
      · omega
      · exact hnot
    | cons _ _ => simp at hlen
  | succ k ih_k =>
    intro plist
    induction plist with
    | nil =>
      intro m ps hlen hsub
      have hle : ps.length ≤ ([] : List ℕ).length := hsub.length_le
      rw [hlen] at hle
      simp at hle
    | cons p rest ih_pl =>
      intro m ps hlen hsub hpw hge hpr_pos hcop_m hm_pos hm_eq hsig_eq hchk
      have hpr : ∀ q ∈ ps, q.Prime := fun q hq => (hpr_pos q hq).1
      have hpos : ∀ q ∈ ps, 0 < n.factorization q := fun q hq => (hpr_pos q hq).2
      have hm_lt_n : m < n := by
        cases ps with
        | nil => simp at hlen
        | cons q qs =>
          have hgt := prod_tail_gt_one (hpr q (by simp)) (hpos q (by simp))
            (fun x hx => hpr x (List.mem_cons_of_mem q hx))
          rw [hm_eq]
          exact lt_mul_of_one_lt_right hm_pos hgt
      have hm_def : sigma 1 m < 2 * m :=
        sigma_deficient hprim ⟨_, hm_eq⟩ hm_lt_n
      have hnot_nondef : ¬ (2 * m ≤ sigma 1 m) := by omega
      have hdead : deadList (k + 1) (p :: rest) m (sigma 1 m) = false := by
        rw [← hlen]
        exact deadList_false hn ha hsub hpw hge hpr hpos hm_eq hsig_eq
      by_cases hskip : skipHoles m (sigma 1 m) = true
      · have hcop_div : Nat.Coprime m (n / m) := by
          have hdiv : n / m = (ps.map (fun q => q ^ n.factorization q)).prod := by
            conv_lhs => rw [hm_eq]
            exact Nat.mul_div_cancel_left _ hm_pos
          rw [hdiv]
          exact coprime_of_dvd_mul_list hcop_m
        exact skipHoles_sound ⟨_, hm_eq⟩ hcop_div hskip
      · have hskip_f : skipHoles m (sigma 1 m) = false := Bool.eq_false_iff.mpr hskip
        simp only [searchH2, hdead, hskip_f, Bool.or_false,
          show (decide (2 * m ≤ sigma 1 m)) = false from decide_eq_false hnot_nondef,
          Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
        have hrest_pw : rest.Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
        have hrest_ge : ∀ q ∈ rest, 2 ≤ q := fun q hq => hge q (List.mem_cons_of_mem p hq)
        cases hsub with
        | cons _ hsub' =>
          exact ih_pl m ps hlen hsub' hrest_pw hrest_ge hpr_pos hcop_m hm_pos hm_eq hsig_eq hchk.2
        | @cons_cons ps' _ _ hsub' =>
          simp only [List.length_cons] at hlen
          have hlen' : ps'.length = k := by omega
          have hp_pr : p.Prime := hpr p (by simp)
          have hp_pos : 0 < n.factorization p := hpos p (by simp)
          have hcop_mp : Nat.Coprime m p := hcop_m p (by simp)
          have hps'_pr : ∀ q ∈ ps', q.Prime ∧ 0 < n.factorization q :=
            fun q hq => hpr_pos q (List.mem_cons_of_mem p hq)
          have hps'_gt_p : ∀ q ∈ ps', p < q := by
            intro q hq
            exact (List.pairwise_cons.mp hpw).1 q (hsub'.subset hq)
          have hcop_mp_ps' : ∀ q ∈ ps', Nat.Coprime (m * p ^ n.factorization p) q := by
            intro q hq
            have hqp := (hps'_pr q hq).1
            have hne : p ≠ q := ne_of_lt (hps'_gt_p q hq)
            exact Nat.Coprime.mul_left (hcop_m q (List.mem_cons_of_mem p hq))
              (((Nat.coprime_primes hp_pr hqp).mpr hne).pow_left _)
          have hsig_mp :
              sigma 1 (m * p ^ n.factorization p) =
                sigma 1 m * powSum p (n.factorization p) := by
            rw [isMultiplicative_sigma.map_mul_of_coprime (hcop_mp.pow_right _),
              powSum_eq_sigma hp_pr]
          have hm_eq' :
              n = (m * p ^ n.factorization p) *
                (ps'.map (fun q => q ^ n.factorization q)).prod := by
            conv_lhs => rw [hm_eq]
            rw [List.map_cons, List.prod_cons, mul_assoc]
          have hsig_eq' :
              sigma 1 n = sigma 1 (m * p ^ n.factorization p) *
                (ps'.map (fun q => sigma 1 (q ^ n.factorization q))).prod := by
            rw [hsig_eq, List.map_cons, List.prod_cons, ← mul_assoc,
              isMultiplicative_sigma.map_mul_of_coprime (hcop_mp.pow_right _)]
          cases k with
          | zero =>
            cases ps' with
            | cons _ _ => simp at hlen'
            | nil =>
              simp only [List.map_nil, List.prod_nil, mul_one] at hm_eq' hsig_eq'
              simp only [↓reduceIte] at hchk
              have hdef_i : ∀ i, 1 ≤ i → i < n.factorization p →
                  sigma 1 m * powSum p i < 2 * (m * p ^ i) := by
                intro i _ hilt
                rw [powSum_eq_sigma hp_pr,
                  ← isMultiplicative_sigma.map_mul_of_coprime (hcop_mp.pow_right i)]
                have hdvd_i : m * p ^ i ∣ n := by
                  rw [hm_eq']
                  exact Nat.mul_dvd_mul_left m (Nat.pow_dvd_pow p (le_of_lt hilt))
                have hlt_i : m * p ^ i < n := by
                  rw [hm_eq']
                  exact Nat.mul_lt_mul_of_pos_left
                    (Nat.pow_lt_pow_right hp_pr.one_lt hilt) hm_pos
                exact sigma_deficient hprim hdvd_i hlt_i
              have hab_e : 2 * (m * p ^ n.factorization p) <
                  sigma 1 m * powSum p (n.factorization p) := by
                rw [← hsig_mp, ← hsig_eq', ← hm_eq', sigma_one_apply]
                exact Nat.abundant_iff_sum_divisors.mp ha
              have hres := scanPowLastH2_sound hp_pr 10 1 (by simpa [powSum] using hchk.1)
                hp_pos (hm_eq' ▸ hn) hdef_i hab_e
              rwa [← hsig_mp, ← hsig_eq', ← hm_eq'] at hres
          | succ k' =>
            simp only [Nat.succ_ne_zero, ↓reduceIte] at hchk
            have hres_le : listNum (k' + 1) rest ≤
                (ps'.map (fun q => q ^ n.factorization q)).prod := by
              rw [← hlen']
              exact le_trans (listNum_le_prod_sublist hsub' hrest_pw)
                (list_prod_le_pow_prod n.factorization (fun q hq => (hps'_pr q hq).2))
            have hlim' : m * p ^ n.factorization p * listNum (k' + 1) rest < LIMIT := by
              calc
                m * p ^ n.factorization p * listNum (k' + 1) rest
                    ≤ m * p ^ n.factorization p *
                        (ps'.map (fun q => q ^ n.factorization q)).prod :=
                      Nat.mul_le_mul_left _ hres_le
                _ = n := hm_eq'.symm
                _ < LIMIT := hn
            have hdef_i : ∀ i, 1 ≤ i → i ≤ n.factorization p →
                sigma 1 m * powSum p i < 2 * (m * p ^ i) := by
              intro i _ hile
              rw [powSum_eq_sigma hp_pr,
                ← isMultiplicative_sigma.map_mul_of_coprime (hcop_mp.pow_right i)]
              have hdvd_i : m * p ^ i ∣ n := by
                rw [hm_eq']
                exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left m (Nat.pow_dvd_pow p hile)) _
              have hlt_i : m * p ^ i < n := by
                cases ps' with
                | nil => simp at hlen'
                | cons q qs =>
                  have hgt := prod_tail_gt_one (hps'_pr q (by simp)).1 (hps'_pr q (by simp)).2
                    (fun x hx => (hps'_pr x (List.mem_cons_of_mem q hx)).1)
                  have hle_mp : m * p ^ i ≤ m * p ^ n.factorization p :=
                    Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp_pr.pos hile)
                  have hpos_mp : 0 < m * p ^ n.factorization p :=
                    Nat.mul_pos hm_pos (pow_pos hp_pr.pos _)
                  rw [hm_eq']
                  exact lt_of_le_of_lt hle_mp (lt_mul_of_one_lt_right hpos_mp hgt)
              exact sigma_deficient hprim hdvd_i hlt_i
            have hnext :
                searchH2 (k' + 1) rest (m * p ^ n.factorization p)
                  (sigma 1 (m * p ^ n.factorization p)) = true := by
              rw [hsig_mp]
              exact scanPowH2_sound hp_pr 10 1 (by simpa [powSum] using hchk.1)
                hp_pos hlim' hdef_i
            exact ih_k rest (m * p ^ n.factorization p) ps' hlen' hsub' hrest_pw hrest_ge
              hps'_pr hcop_mp_ps' (Nat.mul_pos hm_pos (pow_pos hp_pr.pos _))
              hm_eq' hsig_eq' hnext

theorem solve :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro n r ps hn _ho ha hprim hsort hlen hr43 hr47 ha2 hb2 hb14 hb2r _hbudget
  rcases ps with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | _⟩⟩⟩⟩⟩ <;>
    (simp only [List.length_nil, List.length_cons] at hlen; try omega)
  have hmem : ∀ q ∈ [3, 5, r, p1, p2, p3, p4, p5], q ∈ n.primeFactors := by
    intro q hq
    rw [← hsort] at hq
    exact (Finset.mem_sort _).mp hq
  have hn0 : n ≠ 0 := (Nat.mem_primeFactors.mp (hmem 3 (by simp))).2.2
  have hprime_mem : ∀ q ∈ [3, 5, r, p1, p2, p3, p4, p5], q.Prime ∧ 0 < n.factorization q := by
    intro q hq
    obtain ⟨hp, hdvd, _⟩ := Nat.mem_primeFactors.mp (hmem q hq)
    exact ⟨hp, hp.factorization_pos_of_dvd hn0 hdvd⟩
  obtain ⟨hpr, he0_pos⟩ := hprime_mem r (by simp)
  obtain ⟨hp1, he1_pos⟩ := hprime_mem p1 (by simp)
  obtain ⟨hp2, he2_pos⟩ := hprime_mem p2 (by simp)
  obtain ⟨hp3, he3_pos⟩ := hprime_mem p3 (by simp)
  obtain ⟨hp4, he4_pos⟩ := hprime_mem p4 (by simp)
  obtain ⟨hp5, he5_pos⟩ := hprime_mem p5 (by simp)
  have hr_cases : r = 43 ∨ r = 47 := by
    interval_cases r <;>
      first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hpr (by decide)
  have hord := n.primeFactors.sortedLT_sort.pairwise
  rw [hsort] at hord
  rcases List.pairwise_cons.mp hord with ⟨_, hord1⟩
  rcases List.pairwise_cons.mp hord1 with ⟨_, hord2⟩
  rcases List.pairwise_cons.mp hord2 with ⟨hr_all, hord3⟩
  rcases List.pairwise_cons.mp hord3 with ⟨hp1_all, hord4⟩
  rcases List.pairwise_cons.mp hord4 with ⟨hp2_all, hord5⟩
  rcases List.pairwise_cons.mp hord5 with ⟨hp3_all, hord6⟩
  rcases List.pairwise_cons.mp hord6 with ⟨hp4_all, _⟩
  have hr_lt_p1 : r < p1 := hr_all p1 (by simp)
  have hp1_lt_p2 : p1 < p2 := hp1_all p2 (by simp)
  have hp2_lt_p3 : p2 < p3 := hp2_all p3 (by simp)
  have hp3_lt_p4 : p3 < p4 := hp3_all p4 (by simp)
  have hp4_lt_p5 : p4 < p5 := hp4_all p5 (by simp)
  have hp1_ge : 47 ≤ p1 := by
    by_contra h
    have : 43 < p1 := by omega
    interval_cases p1 <;> norm_num at hp1
  have hp2_ge : 53 ≤ p2 := by
    by_contra h
    have : 47 < p2 := by omega
    interval_cases p2 <;> norm_num at hp2
  have hp3_ge : 59 ≤ p3 := by
    by_contra h
    have : 53 < p3 := by omega
    interval_cases p3 <;> norm_num at hp3
  have hp4_ge : 61 ≤ p4 := by
    by_contra h
    have : 59 < p4 := by omega
    interval_cases p4; norm_num at hp4
  set b := n.factorization 5
  set e0 := n.factorization r
  set e1 := n.factorization p1
  set e2 := n.factorization p2
  set e3 := n.factorization p3
  set e4 := n.factorization p4
  set e5 := n.factorization p5
  have hn_prod :
      9 * 5 ^ b * r ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 = n := by
    have ht := Nat.prod_factorization_pow_eq_self hn0
    change (n.primeFactors.val.map (fun x => x ^ n.factorization x)).prod = n at ht
    rw [← Finset.sort_eq n.primeFactors (· ≤ ·), hsort, Multiset.map_coe, Multiset.prod_coe] at ht
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ha2] at ht
    have h32 : (3 : ℕ) ^ 2 = 9 := by norm_num
    rw [h32] at ht
    linarith
  have h5_pr : Nat.Prime 5 := by decide
  have h3_pr : Nat.Prime 3 := Nat.prime_three
  have hcop_pair : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → ∀ i j : ℕ,
      Nat.Coprime (p ^ i) (q ^ j) :=
    fun _ _ hp hq hne i j => ((Nat.coprime_primes hp hq).mpr hne).pow i j
  have hsig9 : sigma 1 9 = 13 := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num, sigma_one_apply_prime_pow h3_pr]
    norm_num
  set m0 := 9 * 5 ^ b
  set mr := m0 * r ^ e0
  set tail := [p1, p2, p3, p4, p5]
  have hcop_9_5b : Nat.Coprime 9 (5 ^ b) := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num]
    exact hcop_pair 3 5 h3_pr h5_pr (by omega) 2 b
  have hcop_m0_r : Nat.Coprime m0 r := by
    have hm0_eq : m0 = 3 ^ 2 * 5 ^ b := by dsimp only [m0]; norm_num
    rw [hm0_eq]
    exact Nat.Coprime.mul_left
      (((Nat.coprime_primes h3_pr hpr).mpr (by omega)).pow_left 2)
      (((Nat.coprime_primes h5_pr hpr).mpr (by omega)).pow_left b)
  have hcop_mr_tail : ∀ q ∈ tail, Nat.Coprime mr q := by
    intro q hq
    have hq_pr : q.Prime := by
      simp only [tail, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hq_gt : r < q := by
      simp only [tail, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> omega
    refine Nat.Coprime.mul_left ?_ (((Nat.coprime_primes hpr hq_pr).mpr (by omega)).pow_left e0)
    have hm0_eq : m0 = 3 ^ 2 * 5 ^ b := by dsimp only [m0]; norm_num
    rw [hm0_eq]
    exact Nat.Coprime.mul_left
      (((Nat.coprime_primes h3_pr hq_pr).mpr (by omega)).pow_left 2)
      (((Nat.coprime_primes h5_pr hq_pr).mpr (by omega)).pow_left b)
  have hsig_m0 : sigma 1 m0 = 13 * sigma 1 (5 ^ b) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop_9_5b, hsig9]
  have hsig_mr : sigma 1 mr = 13 * sigma 1 (5 ^ b) * sigma 1 (r ^ e0) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (hcop_m0_r.pow_right e0), hsig_m0]
  have hsig_tail :
      sigma 1 (p1 ^ e1 * (p2 ^ e2 * (p3 ^ e3 * (p4 ^ e4 * (p5 ^ e5 * 1))))) =
        sigma 1 (p1 ^ e1) * (sigma 1 (p2 ^ e2) * (sigma 1 (p3 ^ e3) *
          (sigma 1 (p4 ^ e4) * (sigma 1 (p5 ^ e5) * 1)))) := by
    have c45 : Nat.Coprime (p4 ^ e4) (p5 ^ e5 * 1) := by
      simpa using hcop_pair p4 p5 hp4 hp5 (by omega) e4 e5
    have c345 : Nat.Coprime (p3 ^ e3) (p4 ^ e4 * (p5 ^ e5 * 1)) :=
      Nat.Coprime.mul_right (hcop_pair p3 p4 hp3 hp4 (by omega) e3 e4)
        (by simpa using hcop_pair p3 p5 hp3 hp5 (by omega) e3 e5)
    have c2345 : Nat.Coprime (p2 ^ e2) (p3 ^ e3 * (p4 ^ e4 * (p5 ^ e5 * 1))) :=
      Nat.Coprime.mul_right (hcop_pair p2 p3 hp2 hp3 (by omega) e2 e3)
        (Nat.Coprime.mul_right (hcop_pair p2 p4 hp2 hp4 (by omega) e2 e4)
          (by simpa using hcop_pair p2 p5 hp2 hp5 (by omega) e2 e5))
    have c12345 : Nat.Coprime (p1 ^ e1) (p2 ^ e2 * (p3 ^ e3 * (p4 ^ e4 * (p5 ^ e5 * 1)))) :=
      Nat.Coprime.mul_right (hcop_pair p1 p2 hp1 hp2 (by omega) e1 e2)
        (Nat.Coprime.mul_right (hcop_pair p1 p3 hp1 hp3 (by omega) e1 e3)
          (Nat.Coprime.mul_right (hcop_pair p1 p4 hp1 hp4 (by omega) e1 e4)
            (by simpa using hcop_pair p1 p5 hp1 hp5 (by omega) e1 e5)))
    rw [isMultiplicative_sigma.map_mul_of_coprime c12345,
      isMultiplicative_sigma.map_mul_of_coprime c2345,
      isMultiplicative_sigma.map_mul_of_coprime c345,
      isMultiplicative_sigma.map_mul_of_coprime c45]
    simp
  have hn_mr_tail : n = mr * (tail.map (fun q => q ^ n.factorization q)).prod := by
    simp only [tail, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    conv_lhs => rw [← hn_prod]
    dsimp only [mr, m0, e0, e1, e2, e3, e4, e5]
    ring
  have hsig_mr_tail :
      sigma 1 n = sigma 1 mr * (tail.map (fun q => sigma 1 (q ^ n.factorization q))).prod := by
    conv_lhs => rw [hn_mr_tail]
    rw [isMultiplicative_sigma.map_mul_of_coprime (coprime_of_dvd_mul_list hcop_mr_tail)]
    simp only [tail, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    dsimp only [e1, e2, e3, e4, e5] at hsig_tail
    rw [hsig_tail]
  have hsig_n_full :
      sigma 1 n = 13 * sigma 1 (5 ^ b) * sigma 1 (r ^ e0) * sigma 1 (p1 ^ e1) *
        sigma 1 (p2 ^ e2) * sigma 1 (p3 ^ e3) * sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5) := by
    rw [hsig_mr_tail, hsig_mr]
    simp only [tail, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    ring
  -- Abundancy bounds: p5 < 220 and p1 < 67
  have hsig_gt : 2 * n < sigma 1 n := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp ha
  have hp5_lt : p5 < 220 := by
    by_contra hge
    push Not at hge
    have hb5 : sigma 1 (5 ^ b) * 4 < 5 ^ b * 5 := sigma_prime_pow_mul_pred_lt h5_pr b
    have hbr : sigma 1 (r ^ e0) * 42 < r ^ e0 * 43 :=
      sigma_prime_pow_bound_ge hpr (by omega) hr43 e0
    have hb1' : sigma 1 (p1 ^ e1) * 46 < p1 ^ e1 * 47 :=
      sigma_prime_pow_bound_ge hp1 (by omega) hp1_ge e1
    have hb2' : sigma 1 (p2 ^ e2) * 52 < p2 ^ e2 * 53 :=
      sigma_prime_pow_bound_ge hp2 (by omega) hp2_ge e2
    have hb3' : sigma 1 (p3 ^ e3) * 58 < p3 ^ e3 * 59 :=
      sigma_prime_pow_bound_ge hp3 (by omega) hp3_ge e3
    have hb4' : sigma 1 (p4 ^ e4) * 60 < p4 ^ e4 * 61 :=
      sigma_prime_pow_bound_ge hp4 (by omega) hp4_ge e4
    have hb5' : sigma 1 (p5 ^ e5) * 219 < p5 ^ e5 * 220 :=
      sigma_prime_pow_bound_ge hp5 (by omega) hge e5
    have h1 :
        (13 * 9) * (sigma 1 (5 ^ b) * 4) * (sigma 1 (r ^ e0) * 42) *
          (sigma 1 (p1 ^ e1) * 46) * (sigma 1 (p2 ^ e2) * 52) *
          (sigma 1 (p3 ^ e3) * 58) * (sigma 1 (p4 ^ e4) * 60) *
          (sigma 1 (p5 ^ e5) * 219) <
        (9 * 13) * (5 ^ b * 5) * (r ^ e0 * 43) *
          (p1 ^ e1 * 47) * (p2 ^ e2 * 53) *
          (p3 ^ e3 * 59) * (p4 ^ e4 * 61) *
          (p5 ^ e5 * 220) := by
      have m1 := Nat.mul_lt_mul_of_pos_left hb5 (by decide : 0 < 13 * 9)
      have m2 := Nat.mul_lt_mul_of_lt_of_le' m1 (le_of_lt hbr)
        (Nat.mul_pos (sigma_pos_of_ne_zero (pow_ne_zero e0 hpr.ne_zero)) (by decide))
      have m3 := Nat.mul_lt_mul_of_lt_of_le' m2 (le_of_lt hb1')
        (Nat.mul_pos (sigma_pos_of_ne_zero (pow_ne_zero e1 hp1.ne_zero)) (by decide))
      have m4 := Nat.mul_lt_mul_of_lt_of_le' m3 (le_of_lt hb2')
        (Nat.mul_pos (sigma_pos_of_ne_zero (pow_ne_zero e2 hp2.ne_zero)) (by decide))
      have m5 := Nat.mul_lt_mul_of_lt_of_le' m4 (le_of_lt hb3')
        (Nat.mul_pos (sigma_pos_of_ne_zero (pow_ne_zero e3 hp3.ne_zero)) (by decide))
      have m6 := Nat.mul_lt_mul_of_lt_of_le' m5 (le_of_lt hb4')
        (Nat.mul_pos (sigma_pos_of_ne_zero (pow_ne_zero e4 hp4.ne_zero)) (by decide))
      have m7 := Nat.mul_lt_mul_of_lt_of_le' m6 (le_of_lt hb5')
        (Nat.mul_pos (sigma_pos_of_ne_zero (pow_ne_zero e5 hp5.ne_zero)) (by decide))
      simpa [mul_comm (13 : ℕ) 9] using m7
    have hlhs :
        sigma 1 n * (9 * 4 * 42 * 46 * 52 * 58 * 60 * 219) =
        (13 * 9) * (sigma 1 (5 ^ b) * 4) * (sigma 1 (r ^ e0) * 42) *
          (sigma 1 (p1 ^ e1) * 46) * (sigma 1 (p2 ^ e2) * 52) *
          (sigma 1 (p3 ^ e3) * 58) * (sigma 1 (p4 ^ e4) * 60) *
          (sigma 1 (p5 ^ e5) * 219) := by
      rw [hsig_n_full]
      ring
    have hrhs :
        n * (13 * 5 * 43 * 47 * 53 * 59 * 61 * 220) =
        (9 * 13) * (5 ^ b * 5) * (r ^ e0 * 43) *
          (p1 ^ e1 * 47) * (p2 ^ e2 * 53) *
          (p3 ^ e3 * 59) * (p4 ^ e4 * 61) *
          (p5 ^ e5 * 220) := by
      rw [← hn_prod]
      ring
    have hconst : 13 * 5 * 43 * 47 * 53 * 59 * 61 * 220 ≤
        2 * (9 * 4 * 42 * 46 * 52 * 58 * 60 * 219) := by norm_num
    have hlt2 : sigma 1 n * (9 * 4 * 42 * 46 * 52 * 58 * 60 * 219) <
        (2 * n) * (9 * 4 * 42 * 46 * 52 * 58 * 60 * 219) := by
      calc
        sigma 1 n * (9 * 4 * 42 * 46 * 52 * 58 * 60 * 219)
            < n * (13 * 5 * 43 * 47 * 53 * 59 * 61 * 220) := by rw [hlhs, hrhs]; exact h1
        _ ≤ n * (2 * (9 * 4 * 42 * 46 * 52 * 58 * 60 * 219)) := Nat.mul_le_mul_left n hconst
        _ = (2 * n) * (9 * 4 * 42 * 46 * 52 * 58 * 60 * 219) := by ring
    have hsig_lt := Nat.lt_of_mul_lt_mul_right hlt2
    omega
  have hp1_lt : p1 < 67 := by
    by_contra hge
    push Not at hge
    have hop1 : Odd p1 := hp1.odd_of_ne_two (by omega)
    have hop2 : Odd p2 := hp2.odd_of_ne_two (by omega)
    have hop3 : Odd p3 := hp3.odd_of_ne_two (by omega)
    have hop4 : Odd p4 := hp4.odd_of_ne_two (by omega)
    have hop5 : Odd p5 := hp5.odd_of_ne_two (by omega)
    have hq2 : 69 ≤ p2 := le_trans (by omega) (odd_prime_step hop1 hop2 hp1_lt_p2)
    have hq3 : 71 ≤ p3 := le_trans (by omega) (odd_prime_step hop2 hop3 hp2_lt_p3)
    have hq4 : 73 ≤ p4 := le_trans (by omega) (odd_prime_step hop3 hop4 hp3_lt_p4)
    have hq5 : 75 ≤ p5 := le_trans (by omega) (odd_prime_step hop4 hop5 hp4_lt_p5)
    have hb5 : sigma 1 (5 ^ b) * 4 < 5 ^ b * 5 := sigma_prime_pow_mul_pred_lt h5_pr b
    have hbr : sigma 1 (r ^ e0) * 42 < r ^ e0 * 43 :=
      sigma_prime_pow_bound_ge hpr (by omega) hr43 e0
    have hb1' : sigma 1 (p1 ^ e1) * 66 < p1 ^ e1 * 67 :=
      sigma_prime_pow_bound_ge hp1 (by omega) hge e1
    have hb2' : sigma 1 (p2 ^ e2) * 68 < p2 ^ e2 * 69 :=
      sigma_prime_pow_bound_ge hp2 (by omega) hq2 e2
    have hb3' : sigma 1 (p3 ^ e3) * 70 < p3 ^ e3 * 71 :=
      sigma_prime_pow_bound_ge hp3 (by omega) hq3 e3
    have hb4' : sigma 1 (p4 ^ e4) * 72 < p4 ^ e4 * 73 :=
      sigma_prime_pow_bound_ge hp4 (by omega) hq4 e4
    have hb5' : sigma 1 (p5 ^ e5) * 74 < p5 ^ e5 * 75 :=
      sigma_prime_pow_bound_ge hp5 (by omega) hq5 e5
    have h1 :
        (13 * 9) * (sigma 1 (5 ^ b) * 4) * (sigma 1 (r ^ e0) * 42) *
          (sigma 1 (p1 ^ e1) * 66) * (sigma 1 (p2 ^ e2) * 68) *
          (sigma 1 (p3 ^ e3) * 70) * (sigma 1 (p4 ^ e4) * 72) *
          (sigma 1 (p5 ^ e5) * 74) <
        (9 * 13) * (5 ^ b * 5) * (r ^ e0 * 43) *
          (p1 ^ e1 * 67) * (p2 ^ e2 * 69) *
          (p3 ^ e3 * 71) * (p4 ^ e4 * 73) *
          (p5 ^ e5 * 75) := by
      have m1 := Nat.mul_lt_mul_of_pos_left hb5 (by decide : 0 < 13 * 9)
      have m2 := Nat.mul_lt_mul_of_lt_of_le' m1 (le_of_lt hbr)
        (Nat.mul_pos (sigma_pos_of_ne_zero (pow_ne_zero e0 hpr.ne_zero)) (by decide))
      have m3 := Nat.mul_lt_mul_of_lt_of_le' m2 (le_of_lt hb1')
        (Nat.mul_pos (sigma_pos_of_ne_zero (pow_ne_zero e1 hp1.ne_zero)) (by decide))
      have m4 := Nat.mul_lt_mul_of_lt_of_le' m3 (le_of_lt hb2')
        (Nat.mul_pos (sigma_pos_of_ne_zero (pow_ne_zero e2 hp2.ne_zero)) (by decide))
      have m5 := Nat.mul_lt_mul_of_lt_of_le' m4 (le_of_lt hb3')
        (Nat.mul_pos (sigma_pos_of_ne_zero (pow_ne_zero e3 hp3.ne_zero)) (by decide))
      have m6 := Nat.mul_lt_mul_of_lt_of_le' m5 (le_of_lt hb4')
        (Nat.mul_pos (sigma_pos_of_ne_zero (pow_ne_zero e4 hp4.ne_zero)) (by decide))
      have m7 := Nat.mul_lt_mul_of_lt_of_le' m6 (le_of_lt hb5')
        (Nat.mul_pos (sigma_pos_of_ne_zero (pow_ne_zero e5 hp5.ne_zero)) (by decide))
      simpa [mul_comm (13 : ℕ) 9] using m7
    have hlhs :
        sigma 1 n * (9 * 4 * 42 * 66 * 68 * 70 * 72 * 74) =
        (13 * 9) * (sigma 1 (5 ^ b) * 4) * (sigma 1 (r ^ e0) * 42) *
          (sigma 1 (p1 ^ e1) * 66) * (sigma 1 (p2 ^ e2) * 68) *
          (sigma 1 (p3 ^ e3) * 70) * (sigma 1 (p4 ^ e4) * 72) *
          (sigma 1 (p5 ^ e5) * 74) := by
      rw [hsig_n_full]
      ring
    have hrhs :
        n * (13 * 5 * 43 * 67 * 69 * 71 * 73 * 75) =
        (9 * 13) * (5 ^ b * 5) * (r ^ e0 * 43) *
          (p1 ^ e1 * 67) * (p2 ^ e2 * 69) *
          (p3 ^ e3 * 71) * (p4 ^ e4 * 73) *
          (p5 ^ e5 * 75) := by
      rw [← hn_prod]
      ring
    have hconst : 13 * 5 * 43 * 67 * 69 * 71 * 73 * 75 ≤
        2 * (9 * 4 * 42 * 66 * 68 * 70 * 72 * 74) := by norm_num
    have hlt2 : sigma 1 n * (9 * 4 * 42 * 66 * 68 * 70 * 72 * 74) <
        (2 * n) * (9 * 4 * 42 * 66 * 68 * 70 * 72 * 74) := by
      calc
        sigma 1 n * (9 * 4 * 42 * 66 * 68 * 70 * 72 * 74)
            < n * (13 * 5 * 43 * 67 * 69 * 71 * 73 * 75) := by rw [hlhs, hrhs]; exact h1
        _ ≤ n * (2 * (9 * 4 * 42 * 66 * 68 * 70 * 72 * 74)) := Nat.mul_le_mul_left n hconst
        _ = (2 * n) * (9 * 4 * 42 * 66 * 68 * 70 * 72 * 74) := by ring
    have hsig_lt := Nat.lt_of_mul_lt_mul_right hlt2
    omega
  -- Excess upper bound from deficiency of n / 3
  set u := 5 ^ b * r ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5
  have hn_9u : n = 9 * u := by
    rw [← hn_prod]
    dsimp only [u]
    ring
  have hcop_3_u : Nat.Coprime 3 u := by
    refine Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right ?_ ?_) ?_) ?_) ?_) ?_) ?_
    · exact ((Nat.coprime_primes h3_pr h5_pr).mpr (by omega)).pow_right b
    · exact ((Nat.coprime_primes h3_pr hpr).mpr (by omega)).pow_right e0
    · exact ((Nat.coprime_primes h3_pr hp1).mpr (by omega)).pow_right e1
    · exact ((Nat.coprime_primes h3_pr hp2).mpr (by omega)).pow_right e2
    · exact ((Nat.coprime_primes h3_pr hp3).mpr (by omega)).pow_right e3
    · exact ((Nat.coprime_primes h3_pr hp4).mpr (by omega)).pow_right e4
    · exact ((Nat.coprime_primes h3_pr hp5).mpr (by omega)).pow_right e5
  have hsig_9u : sigma 1 n = 13 * sigma 1 u := by
    rw [hn_9u, show (9 : ℕ) = 3 ^ 2 by norm_num,
      isMultiplicative_sigma.map_mul_of_coprime (hcop_3_u.pow_left 2),
      show (3 : ℕ) ^ 2 = 9 by norm_num, hsig9]
  have hsig_3u : sigma 1 (3 * u) = 4 * sigma 1 u := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop_3_u]
    have hsig3 : sigma 1 3 = 4 := by
      rw [show (3 : ℕ) = 3 ^ 1 by norm_num, sigma_one_apply_prime_pow h3_pr]
      norm_num
    rw [hsig3]
  have hu_pos : 0 < u := by
    by_contra h0
    have : u = 0 := by omega
    rw [this, mul_zero] at hn_9u
    exact hn0 hn_9u
  have h3u_def : sigma 1 (3 * u) < 2 * (3 * u) :=
    sigma_deficient hprim ⟨3, by linarith⟩ (by omega)
  have hE_upper : 6 * (sigma 1 n - 2 * n) < n := by
    rw [hsig_3u] at h3u_def
    omega
  -- Verify E ∉ holesH2 via the prime-list search
  have hcase : checkCaseH2 b r = true := by
    rcases hr_cases with rfl | rfl
    · have hm : b ∈ List.range' 2 13 := by simp only [List.mem_range'_1]; omega
      exact (List.all_eq_true.mp checked_H2_43) b hm
    · have hb3 : 3 ≤ b := by
        by_contra h
        have hb_eq : b = 2 := by omega
        have := hb2r hb_eq
        omega
      have hm : b ∈ List.range' 3 12 := by simp only [List.mem_range'_1]; omega
      exact (List.all_eq_true.mp checked_H2_47) b hm
  have hE_not_hole : sigma 1 n - 2 * n ∉ holesH2 := by
    set pl := smallPrimes.filter (r < ·)
    have hpl_pw : pl.Pairwise (· < ·) := smallPrimes_sorted.filter _
    have hpl_ge : ∀ q ∈ pl, 2 ≤ q := fun q hq =>
      smallPrimes_ge_two q (List.mem_of_mem_filter hq)
    have htail_pw : tail.Pairwise (· < ·) := hord3
    have htail_in_pl : ∀ q ∈ tail, q ∈ pl := by
      intro q hq
      rw [List.mem_filter]
      simp only [tail, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact ⟨smallPrimes_complete hp1_ge (by omega) hp1, decide_eq_true hr_lt_p1⟩
      · exact ⟨smallPrimes_complete (by omega) (by omega) hp2, decide_eq_true (by omega)⟩
      · exact ⟨smallPrimes_complete (by omega) (by omega) hp3, decide_eq_true (by omega)⟩
      · exact ⟨smallPrimes_complete (by omega) (by omega) hp4, decide_eq_true (by omega)⟩
      · exact ⟨smallPrimes_complete (by omega) hp5_lt hp5, decide_eq_true (by omega)⟩
    have htail_sub : tail.Sublist pl := sublist_of_sorted_subset htail_pw hpl_pw htail_in_pl
    have htail_pr_pos : ∀ q ∈ tail, q.Prime ∧ 0 < n.factorization q := by
      intro q hq
      simp only [tail, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact ⟨hp1, he1_pos⟩
      · exact ⟨hp2, he2_pos⟩
      · exact ⟨hp3, he3_pos⟩
      · exact ⟨hp4, he4_pos⟩
      · exact ⟨hp5, he5_pos⟩
    have hres_le : listNum 5 pl ≤ (tail.map (fun q => q ^ n.factorization q)).prod := by
      have hlen5 : tail.length = 5 := rfl
      rw [← hlen5]
      exact le_trans (listNum_le_prod_sublist htail_sub hpl_pw)
        (list_prod_le_pow_prod n.factorization (fun q hq => (htail_pr_pos q hq).2))
    have hlim_r : m0 * r ^ e0 * listNum 5 pl < LIMIT := by
      calc
        m0 * r ^ e0 * listNum 5 pl
            ≤ mr * (tail.map (fun q => q ^ n.factorization q)).prod :=
          Nat.mul_le_mul_left mr hres_le
        _ = n := hn_mr_tail.symm
        _ < LIMIT := hn
    have hm0_pos : 0 < m0 := Nat.mul_pos (by decide) (pow_pos (by decide) b)
    have hdef_r : ∀ i, 1 ≤ i → i ≤ e0 →
        (13 * powSum 5 b) * powSum r i < 2 * (m0 * r ^ i) := by
      intro i _ hile
      rw [powSum_eq_sigma h5_pr, powSum_eq_sigma hpr, ← hsig_m0,
        ← isMultiplicative_sigma.map_mul_of_coprime (hcop_m0_r.pow_right i)]
      have hdvd_i : m0 * r ^ i ∣ n := by
        rw [hn_mr_tail]
        exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left m0 (Nat.pow_dvd_pow r hile)) _
      have hgt : 1 < (tail.map (fun q => q ^ n.factorization q)).prod :=
        prod_tail_gt_one hp1 he1_pos (fun x hx => (htail_pr_pos x (List.mem_cons_of_mem p1 hx)).1)
      have hlt_i : m0 * r ^ i < n := by
        have hle_mr : m0 * r ^ i ≤ mr :=
          Nat.mul_le_mul_left m0 (Nat.pow_le_pow_right hpr.pos hile)
        have hpos_mr : 0 < mr := Nat.mul_pos hm0_pos (pow_pos hpr.pos e0)
        rw [hn_mr_tail]
        exact lt_of_le_of_lt hle_mr (lt_mul_of_one_lt_right hpos_mr hgt)
      exact sigma_deficient hprim hdvd_i hlt_i
    have hsearch : searchH2 5 pl mr (sigma 1 mr) = true := by
      have hT : sigma 1 mr = (13 * powSum 5 b) * powSum r e0 := by
        rw [hsig_mr, powSum_eq_sigma h5_pr, powSum_eq_sigma hpr]
      rw [hT]
      exact scanPowH2_sound hpr 10 1 (by simpa [checkCaseH2, powSum, m0, pl] using hcase)
        he0_pos hlim_r hdef_r
    exact searchH2_sound n hn ha hprim 5 pl mr tail rfl htail_sub hpl_pw hpl_ge
      htail_pr_pos hcop_mr_tail (Nat.mul_pos hm0_pos (pow_pos hpr.pos e0))
      hn_mr_tail hsig_mr_tail hsearch
  -- Extend base divisor-coverage interval from m_base up to n
  have hbase_ext :
      ∃ P : Finset ℕ, (∀ d ∈ P, d ≤ 75) ∧
        Covered P 37 ((∑ d ∈ P, d) - 37) ∧
        (∀ x, 0 < x → x < 37 → x ∉ holesH2 → ∃ t ⊆ P, ∑ d ∈ t, d = x) ∧
        Extendable P 8057 mr := by
    rcases hr_cases with rfl | rfl
    · obtain ⟨P, hP_le, hP_cov, hP_low, hP_ext⟩ := baseSeedH2 base_43
      have hmr_eq : mr = baseNumberH2 2 43 * 5 ^ (b - 2) * 43 ^ (e0 - 1) := by
        dsimp only [mr, m0, baseNumberH2]
        have hb_eq : 5 ^ 2 * 5 ^ (b - 2) = 5 ^ b := by
          rw [← pow_add, show 2 + (b - 2) = b by omega]
        have he_eq : 43 * 43 ^ (e0 - 1) = 43 ^ e0 := by
          rw [← pow_succ', show e0 - 1 + 1 = e0 by omega]
        calc
          9 * 5 ^ b * 43 ^ e0 = 9 * (5 ^ 2 * 5 ^ (b - 2)) * (43 * 43 ^ (e0 - 1)) := by
            rw [hb_eq, he_eq]
          _ = 9 * 5 ^ 2 * 43 * 5 ^ (b - 2) * 43 ^ (e0 - 1) := by ring
      have hext1 := extend_pow (by decide : 2 ≤ 5) hP_le (by decide) hP_ext (b - 2)
      have hext2 := extend_pow (by decide : 2 ≤ 43) hP_le (by decide) hext1 (e0 - 1)
      exact ⟨P, hP_le, hP_cov, hP_low, hmr_eq ▸ hext2⟩
    · have hb3 : 3 ≤ b := by
        by_contra h
        have hb_eq : b = 2 := by omega
        have := hb2r hb_eq
        omega
      obtain ⟨P, hP_le, hP_cov, hP_low, hP_ext⟩ := baseSeedH2 base_47
      have hmr_eq : mr = baseNumberH2 3 47 * 5 ^ (b - 3) * 47 ^ (e0 - 1) := by
        dsimp only [mr, m0, baseNumberH2]
        have hb_eq : 5 ^ 3 * 5 ^ (b - 3) = 5 ^ b := by
          rw [← pow_add, show 3 + (b - 3) = b by omega]
        have he_eq : 47 * 47 ^ (e0 - 1) = 47 ^ e0 := by
          rw [← pow_succ', show e0 - 1 + 1 = e0 by omega]
        calc
          9 * 5 ^ b * 47 ^ e0 = 9 * (5 ^ 3 * 5 ^ (b - 3)) * (47 * 47 ^ (e0 - 1)) := by
            rw [hb_eq, he_eq]
          _ = 9 * 5 ^ 3 * 47 * 5 ^ (b - 3) * 47 ^ (e0 - 1) := by ring
      have hext1 := extend_pow (by decide : 2 ≤ 5) hP_le (by decide) hP_ext (b - 3)
      have hext2 := extend_pow (by decide : 2 ≤ 47) hP_le (by decide) hext1 (e0 - 1)
      exact ⟨P, hP_le, hP_cov, hP_low, hmr_eq ▸ hext2⟩
  obtain ⟨P, hP_le, hP_cov, hP_low, hmr_ext⟩ := hbase_ext
  have hext_p1 : Extendable P (p1 * 8057) (mr * p1 ^ e1) :=
    extend_pow_pos hp1.two_le he1_pos hP_le (by omega) hmr_ext
  have hext_p1' : Extendable P 378679 (mr * p1 ^ e1) :=
    extendable_mono (by omega : 378679 ≤ p1 * 8057) hext_p1
  have hext_p2 := extend_pow hp2.two_le hP_le (by omega) hext_p1' e2
  have hext_p3 := extend_pow hp3.two_le hP_le (by omega) hext_p2 e3
  have hext_p4 := extend_pow hp4.two_le hP_le (by omega) hext_p3 e4
  have hext_p5 := extend_pow hp5.two_le hP_le (by omega) hext_p4 e5
  have hext_n : Extendable P 378679 n := by
    rwa [show mr * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 = n from hn_prod] at hext_p5
  obtain ⟨D, hD_sub, hD_grow, hD_sum_ge, hD_mass⟩ := hext_n
  set E := sigma 1 n - 2 * n
  have hE_pos : 0 < E := by omega
  by_cases hE_lo : E < 37
  · obtain ⟨t, htP, htsum⟩ := hP_low E hE_pos hE_lo hE_not_hole
    exact pseudoperfect_of_excess_subset ha ((htP.trans hD_grow.subset).trans hD_sub) htsum
  · have hcovD : Covered D 37 ((∑ d ∈ D, d) - 37) := hD_grow.covered hP_cov
    have hE_hi : E ≤ (∑ d ∈ D, d) - 37 := by omega
    obtain ⟨t, htD, htsum⟩ := hcovD E (by omega) hE_hi
    exact pseudoperfect_of_excess_subset ha (htD.trans hD_sub) htsum

end OMA.OddWeirdEight43H2

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
  exact OMA.OddWeirdEight43H2.solve
