import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.IntervalCases

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R1.H1.R1.H1.R1.H4
-- Credit: @ordinarybob
-- Ordered factorisation and divisor-coverage engine adapted from the merged Erdos470 R1.H3.R1.H3 proof by @zianyan233.

/-!
# Eight-Prime Odd Weird Exclusion for `v₃(n) ≥ 3`, `v₅(n) ≥ 3` (`H4`)

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1_H1_R1_H1_R1.H4`:
every primitively abundant odd integer `n < 10 ^ 21` whose prime factors in increasing order are
`3, 5, r, p₁, p₂, p₃, p₄, p₅` with `43 ≤ r ≤ 79`, `3 ≤ v₃(n) ≤ 22`, `3 ≤ v₅(n) ≤ 14`,
`v₃(n) = 3 → r ≤ 67`, and `v₃(n) = 4 → r ≤ 73` is pseudoperfect.

For each prime `r ∈ {43, 47, 53, 59, 61, 67, 71, 73, 79}`, the proper divisors of `675 * r` grow greedily
from the common seed `[1, 3, 5, 9, 15, 25, 27, 45]` with coverage threshold `C = 23`, hole list
`[2, 7, 11, 22]`, and extension cap `79`, lifting to `Dense 23 (3 ^ a * 5 ^ b * r ^ e₀)`.
A compact certified branch-and-bound tail check (`decide +kernel`, split by `a` and `r` with
default heartbeat limits) then establishes both `Dense 23 n` and excess admissibility for every
remaining five-prime tail, yielding pseudoperfectness either via `Dense.toPseudo` (for excess
`≥ 23`) or directly from proper divisors of `675` (for admissible excess `< 23`).
-/

namespace OMA.P_Erdos470_R1_H1_R2_H3_R1_H3_R1_H1_R1_H1_R1_H4

open Finset ArithmeticFunction
open scoped BigOperators

private def LIMIT : ℕ := 10 ^ 21

private lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ (e + 1)) = sigma 1 (p ^ e) * p + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ', pow_zero, Finset.sum_mul]
  simp_rw [pow_succ]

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

private lemma sigma_prod_coprime {s : Finset ℕ} {f : ℕ → ℕ}
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (f a) (f b)) :
    sigma 1 (∏ a ∈ s, f a) = ∏ a ∈ s, sigma 1 (f a) := by
  classical
  revert hcop
  induction s using Finset.induction_on with
  | empty => intro _; simp [isMultiplicative_sigma.map_one]
  | @insert a s ha ih =>
    intro hcop
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hc : Nat.Coprime (f a) (∏ b ∈ s, f b) := by
      apply Nat.Coprime.prod_right
      intro b hb
      exact hcop a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
        (fun h => ha (h ▸ hb))
    rw [isMultiplicative_sigma.map_mul_of_coprime hc, ih]
    intro x hx y hy hxy
    exact hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy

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

private def powSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powSum p e * p + 1

private lemma powSum_eq_sigma {p : ℕ} (hp : p.Prime) (e : ℕ) : powSum p e = sigma 1 (p ^ e) := by
  induction e with
  | zero => simp [powSum]
  | succ e ih => rw [powSum, ih, sigma_prime_pow_succ hp]

private lemma sigma_deficient {n d : ℕ} (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hd : d ∣ n) (hlt : d < n) : sigma 1 d < 2 * d := by
  have hdef := hprim d (Nat.mem_properDivisors.mpr ⟨hd, hlt⟩)
  unfold Nat.Deficient at hdef
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma excess_lt_sigma_ordCompl3 {n : ℕ} (hn0 : n ≠ 0) (hk : 1 ≤ n.factorization 3)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) :
    sigma 1 n - 2 * n < sigma 1 (ordCompl[3] n) := by
  set k := n.factorization 3
  set u := ordCompl[3] n
  have h3 : Nat.Prime 3 := Nat.prime_three
  have hn_eq : n = 3 ^ k * u := (Nat.ordProj_mul_ordCompl_eq_self n 3).symm
  have hu0 : u ≠ 0 := by intro h; rw [h, mul_zero] at hn_eq; exact hn0 hn_eq
  have hcop : Nat.Coprime (3 ^ k) u := (Nat.coprime_ordCompl h3 hn0).pow_left k
  have hcop1 : Nat.Coprime (3 ^ (k - 1)) u := (Nat.coprime_ordCompl h3 hn0).pow_left (k - 1)
  set m := 3 ^ (k - 1) * u
  have hm_mul : 3 * m = n := by
    rw [hn_eq]
    have hpow : 3 * 3 ^ (k - 1) = 3 ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
    calc 3 * (3 ^ (k - 1) * u) = (3 * 3 ^ (k - 1)) * u := by ring
      _ = 3 ^ k * u := by rw [hpow]
  have hm_pdiv : m ∈ n.properDivisors := by
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    exact Nat.mem_properDivisors.mpr ⟨⟨3, by omega⟩, by omega⟩
  have hm_def : sigma 1 m < 2 * m := by
    have hd := hprim m hm_pdiv
    unfold Nat.Deficient at hd
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hsig3 : sigma 1 (3 ^ k) = 1 + 3 * sigma 1 (3 ^ (k - 1)) := by
    have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    conv_lhs => rw [hk1]
    rw [sigma_prime_pow_succ h3]
    ring
  have hsn : sigma 1 n = sigma 1 (3 ^ k) * sigma 1 u := by
    rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop]
  have hsm : sigma 1 m = sigma 1 (3 ^ (k - 1)) * sigma 1 u :=
    isMultiplicative_sigma.map_mul_of_coprime hcop1
  have hsplit : sigma 1 n = sigma 1 u + 3 * sigma 1 m := by
    rw [hsn, hsm, hsig3]
    ring
  have hsu : 1 ≤ sigma 1 u := by
    rw [sigma_one_apply]
    exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
      (Nat.one_mem_divisors.mpr hu0)
  omega

-- Subset-sum coverage parameterized by C.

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

private lemma covered_mul_add {D E : Finset ℕ} {p C S T : ℕ}
    (hp : 2 ≤ p) (hC : 1 ≤ C)
    (hdisj : Disjoint D (E.image (p * ·)))
    (hS : ∑ d ∈ D, d = S) (hT : ∑ d ∈ E, d = T)
    (hcovD : Covered D C (S - C))
    (hcovE : Covered E C (T - C))
    (hstep : (p + 2) * C ≤ S + 1)
    (hT_ge : 2 * C ≤ T) :
    Covered (D ∪ E.image (p * ·)) C (S + p * T - C) := by
  have hp_pos : 0 < p := by omega
  have hstep' : p * C + 2 * C ≤ S + 1 := by linarith
  have hS_ge : 2 * C ≤ S := by nlinarith
  have hmul_inj : Function.Injective (p * ·) := fun a b h => Nat.eq_of_mul_eq_mul_left hp_pos h
  have hsum_img : ∀ t : Finset ℕ, ∑ d ∈ t.image (p * ·), d = p * ∑ d ∈ t, d := fun t => by
    rw [Finset.sum_image (fun a _ b _ h => hmul_inj h), Finset.mul_sum]
  intro x hxlo hxhi
  by_cases h1 : x ≤ S - C
  · obtain ⟨t, ht, hts⟩ := hcovD x hxlo h1
    exact ⟨t, ht.trans Finset.subset_union_left, hts⟩
  by_cases h2 : p * T + C ≤ x
  · obtain ⟨t, ht, hts⟩ := hcovD (x - p * T) (by omega) (by omega)
    have hdisj' : Disjoint t (E.image (p * ·)) := Disjoint.mono_left ht hdisj
    refine ⟨t ∪ E.image (p * ·), Finset.union_subset_union_left ht, ?_⟩
    rw [Finset.sum_union hdisj', hts, hsum_img, hT]
    omega
  · have hx_ge : p * C + C ≤ x := by omega
    have hx_le : x ≤ p * (T - C) + (S - C) := by
      have h1' : p * T + C ≤ p * (T - C) + (S - C) + 1 := by
        zify [show C ≤ T by omega, show C ≤ S by omega]
        nlinarith
      omega
    set y := min (T - C) ((x - C) / p)
    have hy_lo : C ≤ y := by
      apply le_min (by omega)
      have hcp : C * p ≤ x - C := by rw [mul_comm]; omega
      exact (Nat.le_div_iff_mul_le hp_pos).mpr hcp
    have hy_hi : y ≤ T - C := min_le_left _ _
    have hpy_le : p * y ≤ x - C :=
      (Nat.mul_le_mul_left p (min_le_right _ _)).trans (Nat.mul_div_le (x - C) p)
    set z := x - p * y
    have hz_hi : z ≤ S - C := by
      by_cases hmin : (x - C) / p ≤ T - C
      · have hy_eq : y = (x - C) / p := min_eq_right hmin
        have hmod : (x - C) - p * ((x - C) / p) < p := by
          have := Nat.div_add_mod (x - C) p
          have := Nat.mod_lt (x - C) hp_pos
          omega
        have hp_le : p ≤ S - 2 * C + 1 := by
          have : p ≤ p * C := Nat.le_mul_of_pos_right p hC
          omega
        change x - p * y ≤ S - C
        rw [hy_eq]
        omega
      · have hy_eq : y = T - C := min_eq_left (by omega)
        change x - p * y ≤ S - C
        rw [hy_eq]
        omega
    obtain ⟨t1, ht1, hts1⟩ := hcovD z (by omega) hz_hi
    obtain ⟨t2, ht2, hts2⟩ := hcovE y hy_lo hy_hi
    have hdisj' : Disjoint t1 (t2.image (p * ·)) :=
      Disjoint.mono ht1 (Finset.image_subset_image ht2) hdisj
    refine ⟨t1 ∪ t2.image (p * ·),
      Finset.union_subset_union ht1 (Finset.image_subset_image ht2), ?_⟩
    rw [Finset.sum_union hdisj', hts1, hsum_img, hts2]
    omega

private lemma covered_mul_extend {D A : Finset ℕ} {m p C S SA : ℕ}
    (hp : p.Prime) (hC : 1 ≤ C)
    (hD_dvd : ∀ d ∈ D, d ∣ m ∧ d < m) (hS : ∑ d ∈ D, d = S)
    (hcovD : Covered D C (S - C)) (hS_ge : 2 * C ≤ S)
    (hA_dvd : ∀ a ∈ A, a ∣ m ∧ a < m ∧ ¬ p ∣ a) (hSA : ∑ a ∈ A, a = SA)
    (hcovA : Covered A C (SA - C)) (hstepA : (p + 2) * C ≤ SA + 1) :
    ∀ k : ℕ, ∃ E : Finset ℕ, ∃ SE : ℕ,
      (∀ d ∈ E, d ∣ m * p ^ k ∧ d < m * p ^ k) ∧
      ∑ d ∈ E, d = SE ∧
      p ^ k * S ≤ SE ∧
      Covered E C (SE - C) := by
  intro k
  induction k with
  | zero => exact ⟨D, S, by simpa using hD_dvd, hS, by simp, hcovD⟩
  | succ k ih =>
    obtain ⟨E, SE, hE_dvd, hSE, hSE_ge, hcovE⟩ := ih
    have hdisj : Disjoint A (E.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx hxi
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hxi
      exact (hA_dvd _ hx).2.2 (dvd_mul_right p d)
    have hmul_inj : Function.Injective (p * ·) :=
      fun a b h => Nat.eq_of_mul_eq_mul_left hp.pos h
    have hsum : ∑ d ∈ A ∪ E.image (p * ·), d = SA + p * SE := by
      rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => hmul_inj h),
        ← Finset.mul_sum, hSA, hSE]
    have hSE_ge2C : 2 * C ≤ SE := by
      have hp1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
      nlinarith
    refine ⟨A ∪ E.image (p * ·), SA + p * SE, ?_, hsum, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨hd1, hd2, _⟩ := hA_dvd x hx
        exact ⟨dvd_mul_of_dvd_left hd1 _,
          lt_of_lt_of_le hd2 (Nat.le_mul_of_pos_right m (pow_pos hp.pos _))⟩
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hd1, hd2⟩ := hE_dvd d hd
        rw [pow_succ, ← mul_assoc, mul_comm p d]
        exact ⟨mul_dvd_mul hd1 dvd_rfl, Nat.mul_lt_mul_of_pos_right hd2 hp.pos⟩
    · rw [pow_succ']
      calc p * p ^ k * S = p * (p ^ k * S) := by ring
        _ ≤ p * SE := Nat.mul_le_mul_left p hSE_ge
        _ ≤ SA + p * SE := Nat.le_add_left _ _
    · exact covered_mul_add hp.two_le hC hdisj hSA hSE hcovA hcovE hstepA hSE_ge2C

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
      · rw [List.toFinset_cons]; exact Finset.insert_subset_insert d ht
      · rw [Finset.sum_insert hdt, hts]; omega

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

private inductive Grow (C : ℕ) (P : Finset ℕ) : Finset ℕ → Prop
  | start : Grow C P P
  | step {D : Finset ℕ} {d : ℕ} : Grow C P D → d ∉ D →
      2 * C + d ≤ (∑ x ∈ D, x) + 1 → Grow C P (insert d D)

private lemma Grow.covered {C : ℕ} {P D : Finset ℕ} (h : Grow C P D)
    (hP : Covered P C ((∑ x ∈ P, x) - C)) (hCP : C ≤ ∑ x ∈ P, x) :
    Covered D C ((∑ x ∈ D, x) - C) ∧ C ≤ ∑ x ∈ D, x := by
  induction h with
  | start => exact ⟨hP, hCP⟩
  | @step D d hD hd hb ih =>
    have hge : C ≤ ∑ x ∈ insert d D, x := by rw [Finset.sum_insert hd]; omega
    refine ⟨?_, hge⟩
    rw [Finset.sum_insert hd, show d + (∑ x ∈ D, x) - C = (∑ x ∈ D, x) - C + d by omega]
    exact subsetSumIntervalInsert hd ih.1 (by omega)

private lemma checkGreedy_grow {C : ℕ} {P : Finset ℕ} :
    ∀ {rest : List ℕ} {D : Finset ℕ},
      checkGreedy C (∑ x ∈ D, x) rest = true →
      rest.Nodup → (∀ d ∈ rest, d ∉ D) → Grow C P D → Grow C P (D ∪ rest.toFinset)
  | [], _, _, _, _, h => by simpa using h
  | d :: rest, D, hchk, hnd, hdisj, h => by
    simp only [checkGreedy, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hd : d ∉ D := hdisj d (by simp)
    have hnext : checkGreedy C (∑ x ∈ insert d D, x) rest = true := by
      simpa [Finset.sum_insert hd, Nat.add_comm] using hchk.2
    have hdisj' : ∀ x ∈ rest, x ∉ insert d D := by
      intro x hx hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hnot hx
      · exact hdisj x (by simp [hx]) hm
    have hg := checkGreedy_grow hnext hnd' hdisj' (h.step hd hchk.1)
    have heq : insert d D ∪ rest.toFinset = D ∪ (d :: rest).toFinset := by
      ext x; simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]; tauto
    rwa [heq] at hg

private def Extendable (C pmax : ℕ) (P : Finset ℕ) (m : ℕ) : Prop :=
  ∃ D : Finset ℕ, D ⊆ m.properDivisors ∧ Grow C P D ∧
    (∀ d ∈ P, 2 * C + pmax * d ≤ (∑ x ∈ D, x) + 1) ∧
    2 * m + 3 * C ≤ 3 * ∑ d ∈ D, d

private lemma scale_sum {D : Finset ℕ} {p : ℕ} (hp : 0 < p) :
    ∑ d ∈ D.image (p * ·), d = p * ∑ d ∈ D, d := by
  rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp h), Finset.mul_sum]

private lemma grow_union_of_small {C : ℕ} {P D E : Finset ℕ} (hD : Grow C P D)
    (hsmall : ∀ d ∈ E, 2 * C + d ≤ (∑ x ∈ D, x) + 1) :
    Grow C P (D ∪ E) := by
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
    · exact hg.step hm (by omega)

private lemma grow_union_image {C : ℕ} {P D E : Finset ℕ} {p : ℕ} (hC : 1 ≤ C) (hp : 0 < p)
    (hD : Grow C P D) (hE : Grow C P E)
    (hsmall : ∀ d ∈ P, 2 * C + p * d ≤ (∑ x ∈ D, x) + 1) :
    Grow C P (D ∪ E.image (p * ·)) := by
  induction hE with
  | start =>
    apply grow_union_of_small hD
    intro d hd
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
    exact hsmall x hx
  | @step E d _ _ hstep ih =>
    rw [Finset.image_insert, Finset.union_insert]
    by_cases hd : p * d ∈ D ∪ E.image (p * ·)
    · simpa [Finset.insert_eq_of_mem hd] using ih
    · apply ih.step hd
      have hsum := Finset.sum_le_sum_of_subset (f := id)
        (Finset.subset_union_right (s₁ := D) (s₂ := E.image (p * ·)))
      change (∑ x ∈ E.image (p * ·), x) ≤ ∑ x ∈ D ∪ E.image (p * ·), x at hsum
      rw [scale_sum hp] at hsum
      have hb := Nat.mul_le_mul_left p hstep
      nlinarith only [hb, hsum, hp, hC]

private lemma extend_once {C pmax : ℕ} {P : Finset ℕ} {m p : ℕ} (hC : 1 ≤ C) (hp : 0 < p)
    (hple : p ≤ pmax) (hm : Extendable C pmax P m) : Extendable C pmax P (m * p) := by
  obtain ⟨D, hD, hg, hsmall, hmass⟩ := hm
  have hs : ∀ d ∈ P, 2 * C + p * d ≤ (∑ x ∈ D, x) + 1 := by
    intro d hd
    have h1 := hsmall d hd
    have h2 := Nat.mul_le_mul_right d hple
    omega
  let E := D ∪ D.image (p * ·)
  have hSE0 := Finset.sum_le_sum_of_subset (f := id) (show D ⊆ E from Finset.subset_union_left)
  have hSE := Finset.sum_le_sum_of_subset (f := id)
    (show D.image (p * ·) ⊆ E from Finset.subset_union_right)
  change (∑ x ∈ D, x) ≤ ∑ x ∈ E, x at hSE0
  change (∑ x ∈ D.image (p * ·), x) ≤ ∑ x ∈ E, x at hSE
  rw [scale_sum hp] at hSE
  refine ⟨E, ?_, grow_union_image hC hp hg hg hs, ?_, ?_⟩
  · intro d hd
    rcases Finset.mem_union.mp hd with hd | hd
    · obtain ⟨h1, h2⟩ := Nat.mem_properDivisors.mp (hD hd)
      exact Nat.mem_properDivisors.mpr
        ⟨dvd_mul_of_dvd_left h1 _, h2.trans_le (Nat.le_mul_of_pos_right m hp)⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨h1, h2⟩ := Nat.mem_properDivisors.mp (hD hx)
      rw [mul_comm p x]
      exact Nat.mem_properDivisors.mpr
        ⟨mul_dvd_mul h1 dvd_rfl, Nat.mul_lt_mul_of_pos_right h2 hp⟩
  · intro d hd
    have := hsmall d hd
    omega
  · have hpm := Nat.mul_le_mul_left p hmass
    nlinarith only [hpm, hSE, hp]

private lemma extend_pow {C pmax : ℕ} {P : Finset ℕ} {m p : ℕ} (hC : 1 ≤ C) (hp : 0 < p)
    (hple : p ≤ pmax) (hm : Extendable C pmax P m) (k : ℕ) :
    Extendable C pmax P (m * p ^ k) := by
  induction k with
  | zero => simpa using hm
  | succ k ih =>
    rw [pow_succ, ← mul_assoc]
    exact extend_once hC hp hple ih

private structure TailData (n m s a : ℕ) : Prop where
  prime : s.Prime
  exp : 1 ≤ a
  free : ¬ s ∣ m
  eq_mul : n = m * s ^ a
  abundant : n.Abundant
  primitive : ∀ d ∈ n.properDivisors, d.Deficient

private lemma TailData.m_pos {n m s a : ℕ} (h : TailData n m s a) : 0 < m := by
  have hp := h.abundant.pos
  rw [h.eq_mul] at hp
  exact Nat.pos_of_mul_pos_right hp

private lemma TailData.sigma_mul {n m s a d b : ℕ} (h : TailData n m s a) (hd : d ∣ m) :
    sigma 1 (d * s ^ b) = sigma 1 d * powSum s b := by
  have hc := h.prime.coprime_iff_not_dvd.mpr (fun hs => h.free (hs.trans hd))
  rw [isMultiplicative_sigma.map_mul_of_coprime (hc.symm.pow_right b), powSum_eq_sigma h.prime]

private lemma TailData.sigma_eq {n m s a : ℕ} (h : TailData n m s a) :
    sigma 1 n = sigma 1 m * powSum s a := by
  conv_lhs => rw [h.eq_mul]
  exact h.sigma_mul dvd_rfl

private lemma TailData.eq_of_nondef {n m s a d : ℕ} (h : TailData n m s a)
    (hd : d ∣ n) (hnd : 2 * d ≤ sigma 1 d) : d = n := by
  have hle := Nat.le_of_dvd h.abundant.pos hd
  by_contra hne
  exact (not_le_of_gt (sigma_deficient h.primitive hd (lt_of_le_of_ne hle hne))) hnd

private lemma TailData.prefix_deficient {n m s a d : ℕ} (h : TailData n m s a)
    (hd : d ∣ m) : sigma 1 d < 2 * d := by
  have hpow : s ≤ s ^ a := by simpa using Nat.pow_le_pow_right h.prime.pos h.exp
  have hp := h.prime.two_le
  have hlt : m < n := by
    rw [h.eq_mul]
    have := Nat.mul_lt_mul_of_pos_left (show 1 < s ^ a by omega) h.m_pos
    simpa using this
  exact sigma_deficient h.primitive ((dvd_mul_of_dvd_left hd _).trans h.eq_mul.symm.dvd)
    ((Nat.le_of_dvd h.m_pos hd).trans_lt hlt)

private lemma TailData.tail_ratio {n m s a : ℕ} (h : TailData n m s a) :
    2 * m * (s - 1) < sigma 1 m * s := by
  have hab := Nat.abundant_iff_sum_divisors.mp h.abundant
  rw [← sigma_one_apply, h.sigma_eq] at hab
  rw [h.eq_mul] at hab
  have hpos : 0 < s - 1 := by have := h.prime.two_le; omega
  have hx := Nat.mul_lt_mul_of_pos_right hab hpos
  have hy := Nat.mul_le_mul_left (sigma 1 m) (sigma_prime_pow_mul_pred_lt h.prime a).le
  rw [← powSum_eq_sigma h.prime] at hy
  apply Nat.lt_of_mul_lt_mul_right (a := s ^ a)
  linarith only [hx, hy]

private lemma TailData.tail_gap_lt {n m s a : ℕ} (h : TailData n m s a) :
    s * (2 * m - sigma 1 m) < 2 * m := by
  have hm := h.prefix_deficient (d := m) dvd_rfl
  have hs := h.prime.two_le
  have hh := h.tail_ratio
  zify [hm.le, show 1 ≤ s by omega] at hh ⊢
  linarith only [hh]

private lemma sigma_list_prod {ps : List ℕ} (hnd : ps.Nodup) (hpr : ∀ p ∈ ps, Nat.Prime p)
    (f : ℕ → ℕ) :
    sigma 1 ((ps.map fun p => p ^ f p).prod) = (ps.map fun p => sigma 1 (p ^ f p)).prod := by
  rw [← List.prod_toFinset _ hnd, ← List.prod_toFinset _ hnd]
  apply sigma_prod_coprime
  intro p hp q hq hne
  exact ((Nat.coprime_primes (hpr p (List.mem_toFinset.mp hp))
    (hpr q (List.mem_toFinset.mp hq))).mpr hne).pow _ _

-- Primality test and tail search engine.

private def oddAtLeast (p : ℕ) : ℕ := if p % 2 = 0 then p + 1 else p

private def trial (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if p < d * d then true
    else if p % d = 0 then false
    else trial p fuel (d + 2)

private def sieveProduct : ℕ :=
  749417494676758388331264226535081599786496989276363517363454269937199368732678212673604332988336116135490825788665595769374375572699465130

private def isPrimeB (p : ℕ) : Bool :=
  if p < 2 then false
  else if p = 2 then true
  else if p % 2 = 0 then false
  else if p < 349 then trial p 10 3
  else if p.gcd sieveProduct ≠ 1 then false
  else if p < 349 * 349 then true
  else trial p 10000 349

private def sieveFactors : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
    197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
    311, 313, 317, 331, 337, 347]

private lemma sieveProduct_eq : sieveProduct = sieveFactors.prod := by decide +kernel

private lemma sieveFactors_small : ∀ x ∈ sieveFactors, 0 < x ∧ x < 349 := by
  have h : sieveFactors.all (fun x => decide (0 < x ∧ x < 349)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

private lemma prime_not_dvd_prod_of_lt {p : ℕ} (hp : p.Prime) (ps : List ℕ)
    (hsmall : ∀ x ∈ ps, 0 < x ∧ x < p) : ¬ p ∣ ps.prod := by
  induction ps with
  | nil => simpa using hp.not_dvd_one
  | cons q qs ih =>
    intro h
    rw [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with hd | hd
    · exact (not_le_of_gt (hsmall q (by simp)).2) (Nat.le_of_dvd (hsmall q (by simp)).1 hd)
    · exact ih (fun x hx => hsmall x (by simp [hx])) hd

private lemma trial_of_prime {p : ℕ} (hp : p.Prime) (fuel d : ℕ) (hd : 2 ≤ d) :
    trial p fuel d = true := by
  induction fuel generalizing d with
  | zero => rfl
  | succ k ih =>
    rw [trial]
    split
    · rfl
    · rename_i h
      rw [if_neg]
      · exact ih (d + 2) (by omega)
      · intro hmod
        rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | h1
        · omega
        · subst d; have := hp.two_le; nlinarith

private lemma isPrimeB_of_prime {p : ℕ} (hp : p.Prime) : isPrimeB p = true := by
  unfold isPrimeB
  have hp2 : 2 ≤ p := hp.two_le
  rw [if_neg (by omega)]
  by_cases h2 : p = 2
  · rw [if_pos h2]
  · rw [if_neg h2]
    have hodd : p % 2 ≠ 0 := by
      intro hmod
      exact h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero hmod)).symm
    rw [if_neg hodd]
    split
    · exact trial_of_prime hp _ _ (by decide)
    · rename_i hlo
      have hnd : ¬ p ∣ sieveProduct := by
        rw [sieveProduct_eq]
        exact prime_not_dvd_prod_of_lt hp _ (fun x hx =>
          ⟨(sieveFactors_small x hx).1, (sieveFactors_small x hx).2.trans_le (by omega)⟩)
      rw [if_neg (not_not.mpr (hp.coprime_iff_not_dvd.mpr hnd))]
      split
      · rfl
      · exact trial_of_prime hp _ _ (by decide)

private lemma oddGap {p q : ℕ} (hp : Odd p) (hq : Odd q) (hlt : p < q) : p + 2 ≤ q := by
  obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq; omega

private lemma oddAtLeast_ge (x : ℕ) : x ≤ oddAtLeast x := by unfold oddAtLeast; split <;> omega
private lemma oddAtLeast_le {x p : ℕ} (hle : x ≤ p) (hp : Odd p) : oddAtLeast x ≤ p := by
  obtain ⟨a, ha⟩ := hp; unfold oddAtLeast; split <;> omega
private lemma oddAtLeast_odd (x : ℕ) : Odd (oddAtLeast x) := by
  refine ⟨x / 2, ?_⟩; unfold oddAtLeast; split <;> omega

private def oddNum : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, p => p * oddNum k (p + 2)

private def oddDen : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, p => (p - 1) * oddDen k (p + 2)

private def dead (k lo m T : ℕ) : Bool :=
  let N := oddNum k lo
  decide (LIMIT ≤ m * N) || decide (T * N ≤ 2 * m * oddDen k lo)

private def modCoeff (hmax Q T : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | fuel + 1, a, b, u, v =>
    if b = 0 || hmax * v ≥ T then 0
    else if b * Q + hmax * v < T then v
    else
      let q := a / b
      let r := a % b
      if r = 0 then 0
      else modCoeff hmax Q T fuel r (b % r) (u + q * v) (v + (b / r) * (u + q * v))

private def skipExcess (holes : List ℕ) (hmax m T : ℕ) : Bool :=
  let g := (2 * m).gcd T
  if hmax < g || holes.all (fun e => decide (e % g ≠ 0)) then true
  else if 1000000000 ≤ m then
    let Q := (LIMIT - 1) / m
    let v := modCoeff hmax Q T 40 T (2 * m - T) 0 1
    decide (0 < v) && decide ((v * (2 * m) % T) * Q + hmax * v < T)
  else false

private def checkPowers (holes : List ℕ) (hmax m T p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, e =>
    let N := m * p ^ e
    let S := T * powSum p e
    if LIMIT ≤ N then true
    else if 2 * N ≤ S then
      let ex := S - 2 * N
      decide (hmax < ex) || holes.all (· != ex)
    else checkPowers holes hmax m T p fuel (e + 1)

private def checkLast (C : ℕ) (holes : List ℕ) (hmax : ℕ) (done : Bool) (lo m T : ℕ) : Bool :=
  let g := 2 * m - T
  let hi := min ((2 * m - 1) / g) ((LIMIT - 1) / m)
  if hi < lo then true
  else decide ((hi + 1) * (3 * C) ≤ 2 * m) &&
    (if done then true else
      let p := (T - 1) / g
      let q := T / g + 1
      decide (hmax < g) &&
      (if p < lo || LIMIT ≤ m * p || hmax < T - p * g || holes.all (· != (T - p * g)) then true
        else !isPrimeB p) &&
      (if q < lo || 2 * m ≤ q * g || LIMIT ≤ m * q * q then true
        else if !isPrimeB q then true else checkPowers holes hmax m T q 20 2))

private def scanPow (test : ℕ → ℕ → Bool) (p m T reserve : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k + 1, P, S =>
    let M := m * P
    let R := T * S
    if LIMIT ≤ M * reserve || 2 * M ≤ R then true
    else test M R && scanPow test p m T reserve k (P * p) (S * p + 1)

private def walkOdd (prune test : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | cnt + 1, lo =>
    if test lo then walkOdd prune test cnt (lo + 2) else prune lo

private def scanOdd (prune test : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, lo, cnt =>
    if prune lo then true
    else if cnt ≤ 24 then walkOdd prune test cnt lo
    else
      let mid := cnt / 2
      scanOdd prune test fuel lo mid && scanOdd prune test fuel (lo + 2 * mid) (cnt - mid)

private def sizeCovered (C : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, lo, m =>
    let b := (2 * m) / (3 * C)
    decide (2 ≤ b) && decide (LIMIT ≤ m * oddNum (k + 1) b) &&
      sizeCovered C k (lo + 2) (m * lo)

private def coverAhead (C k lo m T : ℕ) : Bool :=
  let b := (2 * m) / (3 * C)
  decide (2 ≤ b) && dead k b m T && sizeCovered C (k - 1) (lo + 2) (m * lo)

private def scanCap (k m T : ℕ) : ℕ :=
  let b := 2 * m * k / (2 * m - T) + 2
  if dead k b m T then b else (LIMIT - 1) / m

private def checkTail (C bigM : ℕ) (holes : List ℕ) (hmax : ℕ) :
    ℕ → Bool → ℕ → ℕ → ℕ → Bool
  | 0, done, _, _, _ => done
  | 1, done, lo, m, T =>
    if 2 * m ≤ T || dead 1 lo m T then true
    else if done && (decide (bigM ≤ m) ||
      (decide (3 * C + 1 ≤ 2 * m - T) && decide ((3 * C) * (3 * C) ≤ 2 * m))) then true
    else checkLast C holes hmax done lo m T
  | k + 2, done, lo, m, T =>
    if 2 * m ≤ T then true
    else
      let first := oddAtLeast (max lo (T / (2 * m - T) + 1))
      if dead (k + 2) first m T then true
      else
        let enough := done || skipExcess holes hmax m T
        if enough && (decide (bigM ≤ m) || coverAhead C (k + 2) first m T) then true
        else
          let bDense := (2 * m) / (3 * C)
          let k2Short := decide (k = 0) && enough && decide (2 ≤ bDense) &&
            dead 2 bDense m T && decide ((3 * C) * (3 * C) ≤ 2 * m)
          if k2Short then
            let cut := (2 * m + 3 * C) / (2 * m - T)
            if cut < first then true
            else
              scanOdd (fun p => dead 2 p m T)
                (fun p => if !isPrimeB p then true else
                  decide ((p + 1) * (3 * C) ≤ 2 * m) &&
                  scanPow (checkTail C bigM holes hmax 1 enough (p + 2)) p m T
                    (oddNum 1 (p + 2)) 20 p (p + 1))
                64 first ((cut - first) / 2 + 1)
          else
            let upper := scanCap (k + 2) m T
            scanOdd (fun p => dead (k + 2) p m T)
              (fun p => if !isPrimeB p then true else
                decide ((p + 1) * (3 * C) ≤ 2 * m) &&
                scanPow (checkTail C bigM holes hmax (k + 1) enough (p + 2)) p m T
                  (oddNum (k + 1) (p + 2)) 20 p (p + 1))
              64 first ((upper - first) / 2 + 1)

-- Soundness proofs.

private def Dense (C m : ℕ) : Prop :=
  ∃ D : Finset ℕ, D ⊆ m.properDivisors ∧
    2 * m + 3 * C ≤ 3 * ∑ d ∈ D, d ∧
    Covered D C ((∑ d ∈ D, d) - C)

private lemma Extendable.dense {C pmax : ℕ} {P : Finset ℕ} {m : ℕ} (h : Extendable C pmax P m)
    (hCP : C ≤ ∑ d ∈ P, d) (hP : Covered P C ((∑ d ∈ P, d) - C)) : Dense C m := by
  obtain ⟨D, hD, hGrow, _, hmass⟩ := h
  exact ⟨D, hD, hmass, (hGrow.covered hP hCP).1⟩

private lemma dense_arith {C m p S : ℕ} (hstep : (p + 1) * (3 * C) ≤ 2 * m)
    (hmass : 2 * m + 3 * C ≤ 3 * S) :
    (p + 2) * C ≤ S + 1 ∧ 2 * C ≤ S := by
  have h : 3 * ((p + 2) * C) ≤ 3 * S := calc
    3 * ((p + 2) * C) = (p + 1) * (3 * C) + 3 * C := by ring
    _ ≤ 2 * m + 3 * C := Nat.add_le_add_right hstep _
    _ ≤ _ := hmass
  have hS := Nat.le_of_mul_le_mul_left h (by decide : 0 < 3)
  exact ⟨hS.trans (Nat.le_succ _), (Nat.mul_le_mul_right C (Nat.le_add_left 2 p)).trans hS⟩

private lemma Dense.liftPow {C m p e : ℕ} (hC : 1 ≤ C) (hm : Dense C m) (hp : p.Prime)
    (hfree : ¬ p ∣ m) (hstep : (p + 1) * (3 * C) ≤ 2 * m) : Dense C (m * p ^ e) := by
  obtain ⟨D, hD, hmass, hcov⟩ := hm
  let S := ∑ d ∈ D, d
  change 2 * m + 3 * C ≤ 3 * S at hmass
  obtain ⟨hstep', hS⟩ := dense_arith hstep hmass
  have hdvd : ∀ d ∈ D, d ∣ m ∧ d < m := fun _ hd => Nat.mem_properDivisors.mp (hD hd)
  have haux : ∀ d ∈ D, d ∣ m ∧ d < m ∧ ¬ p ∣ d := by
    intro d hd; obtain ⟨h1, h2⟩ := hdvd d hd
    exact ⟨h1, h2, fun hh => hfree (hh.trans h1)⟩
  obtain ⟨E, T, hE, hsum, hT, hcover⟩ := covered_mul_extend
    (D := D) (A := D) (S := S) (SA := S) hp hC
    hdvd rfl hcov hS haux rfl hcov hstep' e
  refine ⟨E, fun d hd => Nat.mem_properDivisors.mpr (hE d hd), ?_, by rwa [hsum]⟩
  rw [hsum]
  have hmul := Nat.mul_le_mul_left (p ^ e) (show 2 * m + 3 * C ≤ 3 * S from hmass)
  have hpos := Nat.one_le_pow e p hp.pos
  nlinarith only [hmul, hT, hpos]

private structure Problem (n : ℕ) : Prop where
  size : n < LIMIT
  abundant : n.Abundant
  primitive : ∀ d ∈ n.properDivisors, d.Deficient

private lemma Problem.abund {n : ℕ} (h : Problem n) : 2 * n < sigma 1 n := by
  rw [sigma_one_apply]
  exact Nat.abundant_iff_sum_divisors.mp h.abundant

private lemma Dense.toPseudo {C n : ℕ} (hd : Dense C n) (h : Problem n) (h3 : 1 ≤ n.factorization 3)
    (hex : C ≤ sigma 1 n - 2 * n) : n.Pseudoperfect := by
  obtain ⟨D, hD, hmass, hcov⟩ := hd
  let u := ordCompl[3] n
  have heq : n = 3 ^ n.factorization 3 * u := (Nat.ordProj_mul_ordCompl_eq_self n 3).symm
  have hu : 0 < u := by
    have hn := h.abundant.pos; rw [heq] at hn; exact Nat.pos_of_mul_pos_left hn
  have hup : 3 ≤ 3 ^ n.factorization 3 := Nat.le_self_pow (by omega) 3
  have hge : 3 * u ≤ n := heq ▸ Nat.mul_le_mul_right u hup
  have hdef := sigma_deficient h.primitive
    (heq ▸ dvd_mul_left u (3 ^ n.factorization 3)) (show u < n by omega)
  have hlt := excess_lt_sigma_ordCompl3 h.abundant.pos.ne' h3 h.primitive
  change sigma 1 n - 2 * n < sigma 1 u at hlt
  obtain ⟨E, hE, hsum⟩ := hcov _ hex (by omega)
  exact pseudoperfect_of_excess_subset h.abundant (hE.trans hD) hsum

private abbrev numProd (n : ℕ) (ps : List ℕ) : ℕ := (ps.map fun p => p ^ n.factorization p).prod
private abbrev sigProd (n : ℕ) (ps : List ℕ) : ℕ := (ps.map fun p => sigma 1 (p ^ n.factorization p)).prod

private structure Rest (n m : ℕ) (ps : List ℕ) : Prop where
  sorted : ps.Pairwise (· < ·)
  prime : ∀ p ∈ ps, p.Prime
  odd : ∀ p ∈ ps, Odd p
  exp : ∀ p ∈ ps, 1 ≤ n.factorization p
  free : ∀ p ∈ ps, ¬ p ∣ m
  eq_mul : n = m * numProd n ps

private lemma numProd_pos {n : ℕ} {ps : List ℕ} (hprime : ∀ p ∈ ps, Nat.Prime p) :
    0 < numProd n ps := by
  induction ps with
  | nil => simp [numProd]
  | cons p ps ih =>
    simp only [numProd, List.map_cons, List.prod_cons]
    exact Nat.mul_pos (pow_pos (hprime p (by simp)).pos _)
      (ih fun q hq => hprime q (by simp [hq]))

private lemma Rest.m_pos {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) (P : Problem n) : 0 < m := by
  have hh := P.abundant.pos; rw [h.eq_mul] at hh; exact Nat.pos_of_mul_pos_right hh

private lemma Rest.m_dvd {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) : m ∣ n :=
  h.eq_mul ▸ dvd_mul_right m (numProd n ps)

private lemma Rest.m_lt {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) (P : Problem n)
    (hne : ps ≠ []) : m < n := by
  cases ps with
  | nil => exact (hne rfl).elim
  | cons p ps =>
    have hp := h.prime p (by simp)
    have he := h.exp p (by simp)
    have hpos : 0 < numProd n ps := numProd_pos (fun q hq => h.prime q (by simp [hq]))
    have htwo : 2 ≤ p ^ n.factorization p * numProd n ps :=
      (hp.two_le.trans (Nat.le_self_pow (by omega) p)).trans (Nat.le_mul_of_pos_right _ hpos)
    calc m < m * (p ^ n.factorization p * numProd n ps) := by
           simpa using Nat.mul_lt_mul_of_pos_left (show 1 < _ by omega) (h.m_pos P)
         _ = n := h.eq_mul.symm

private lemma Rest.deficient {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) (P : Problem n)
    (hne : ps ≠ []) : sigma 1 m < 2 * m :=
  sigma_deficient P.primitive h.m_dvd (h.m_lt P hne)

private lemma Rest.sigma_mul_head {n m p : ℕ} {ps : List ℕ} (h : Rest n m (p :: ps)) (e : ℕ) :
    sigma 1 (m * p ^ e) = sigma 1 m * powSum p e := by
  have hp := h.prime p (by simp)
  have hcop := (hp.coprime_iff_not_dvd.mpr (h.free p (by simp))).symm.pow_right e
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, powSum_eq_sigma hp]

private lemma Rest.push {n m p : ℕ} {ps : List ℕ} (h : Rest n m (p :: ps)) :
    Rest n (m * p ^ n.factorization p) ps := by
  have hpair := List.pairwise_cons.mp h.sorted
  refine ⟨hpair.2, fun q hq => h.prime q (by simp [hq]), fun q hq => h.odd q (by simp [hq]),
    fun q hq => h.exp q (by simp [hq]), ?_, ?_⟩
  · intro q hq hd
    have hqP := h.prime q (by simp [hq])
    rcases hqP.dvd_mul.mp hd with hqm | hqp
    · exact h.free q (by simp [hq]) hqm
    · have he := (Nat.prime_dvd_prime_iff_eq hqP (h.prime p (by simp))).mp
        (hqP.dvd_of_dvd_pow hqp)
      exact (hpair.1 q hq).ne he.symm
  · simpa only [numProd, List.map_cons, List.prod_cons, mul_assoc] using h.eq_mul

private lemma Rest.sigma_eq {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) :
    sigma 1 n = sigma 1 m * sigProd n ps := by
  have hnd := h.sorted.imp Nat.ne_of_lt
  have hc : m.Coprime (numProd n ps) := by
    change m.Coprime ((ps.map fun p => p ^ n.factorization p).prod)
    rw [← List.prod_toFinset _ hnd]
    apply Nat.Coprime.prod_right
    intro p hp
    have hmem := List.mem_toFinset.mp hp
    exact (((h.prime p hmem).coprime_iff_not_dvd.mpr (h.free p hmem)).symm).pow_right _
  conv_lhs => rw [h.eq_mul]
  rw [isMultiplicative_sigma.map_mul_of_coprime hc]
  exact congrArg (sigma 1 m * ·) (sigma_list_prod hnd h.prime _)

private lemma Rest.lower_next {n m p lo : ℕ} {ps : List ℕ}
    (h : Rest n m (p :: ps)) (hlo : lo ≤ p) : ∀ q ∈ ps, lo + 2 ≤ q := by
  intro q hq
  have hpq := (List.pairwise_cons.mp h.sorted).1 q hq
  exact (Nat.add_le_add_right hlo _).trans (oddGap (h.odd p (by simp)) (h.odd q (by simp [hq])) hpq)

private lemma Rest.tailOddNum {n m lo : ℕ} {ps : List ℕ} (h : Rest n m ps)
    (hlo : ∀ p ∈ ps, lo ≤ p) : oddNum ps.length lo ≤ numProd n ps := by
  induction ps generalizing lo m with
  | nil => simp [oddNum, numProd]
  | cons p ps ih =>
    have hp := h.prime p (by simp)
    have hle : lo ≤ p := hlo p (by simp)
    have hpow := Nat.le_self_pow (show n.factorization p ≠ 0 by have := h.exp p (by simp); omega) p
    exact Nat.mul_le_mul (hle.trans hpow) (ih h.push (h.lower_next hle))

private lemma Rest.tailOddBounds {n m lo : ℕ} {ps : List ℕ} (h : Rest n m ps)
    (hlo0 : 1 ≤ lo) (hlo : ∀ p ∈ ps, lo ≤ p) :
    oddNum ps.length lo ≤ numProd n ps ∧
      sigProd n ps * oddDen ps.length lo ≤ numProd n ps * oddNum ps.length lo := by
  induction ps generalizing lo m with
  | nil => simp [oddNum, oddDen, numProd, sigProd]
  | cons p ps ih =>
    have hp := h.prime p (by simp)
    have hle : lo ≤ p := hlo p (by simp)
    obtain ⟨hN, hR⟩ := ih h.push (by omega : 1 ≤ lo + 2) (h.lower_next hle)
    have hpow := Nat.le_self_pow (show n.factorization p ≠ 0 by have := h.exp p (by simp); omega) p
    have hratio := (sigma_prime_pow_mul_pred_lt hp (n.factorization p)).le
    have hpos : 0 < p - 1 := by have := hp.two_le; omega
    have hcross : p * (lo - 1) ≤ lo * (p - 1) := by
      zify [hlo0, show 1 ≤ p by omega]
      nlinarith only [show (lo : ℤ) ≤ p by exact_mod_cast hle]
    have hs : sigma 1 (p ^ n.factorization p) * (lo - 1) ≤ p ^ n.factorization p * lo := by
      apply Nat.le_of_mul_le_mul_right _ hpos
      calc sigma 1 (p ^ n.factorization p) * (lo - 1) * (p - 1) =
          (sigma 1 (p ^ n.factorization p) * (p - 1)) * (lo - 1) := by ring
        _ ≤ (p ^ n.factorization p * p) * (lo - 1) := Nat.mul_le_mul_right _ hratio
        _ ≤ p ^ n.factorization p * lo * (p - 1) := by
          simpa only [mul_assoc] using Nat.mul_le_mul_left (p ^ n.factorization p) hcross
    refine ⟨Nat.mul_le_mul (hle.trans hpow) hN, ?_⟩
    simp only [List.length_cons, oddNum, oddDen]
    change sigma 1 (p ^ n.factorization p) * sigProd n ps * ((lo - 1) * oddDen ps.length (lo + 2)) ≤
      p ^ n.factorization p * numProd n ps * (lo * oddNum ps.length (lo + 2))
    calc sigma 1 (p ^ n.factorization p) * sigProd n ps * ((lo - 1) * oddDen ps.length (lo + 2)) =
        (sigma 1 (p ^ n.factorization p) * (lo - 1)) * (sigProd n ps * oddDen ps.length (lo + 2)) := by ring
      _ ≤ (p ^ n.factorization p * lo) * (numProd n ps * oddNum ps.length (lo + 2)) :=
        Nat.mul_le_mul hs hR
      _ = p ^ n.factorization p * numProd n ps * (lo * oddNum ps.length (lo + 2)) := by ring

private lemma oddDen_pos (k : ℕ) {lo : ℕ} (hlo : 2 ≤ lo) : 0 < oddDen k lo := by
  induction k generalizing lo with
  | zero => simp [oddDen]
  | succ k ih =>
    simp only [oddDen]
    exact Nat.mul_pos (by omega) (ih (by omega : 2 ≤ lo + 2))

private lemma dead_sound {n m lo : ℕ} {ps : List ℕ} (P : Problem n) (h : Rest n m ps)
    (hlo0 : 2 ≤ lo) (hlo : ∀ p ∈ ps, lo ≤ p)
    (htest : dead ps.length lo m (sigma 1 m) = true) : False := by
  obtain ⟨hn, hr⟩ := h.tailOddBounds (by omega) hlo
  simp only [dead, Bool.or_eq_true, decide_eq_true_eq] at htest
  rcases htest with hsz | hratio
  · have hl := hsz.trans (Nat.mul_le_mul_left m hn)
    exact (not_le_of_gt P.size) (h.eq_mul ▸ hl)
  · have hab := P.abund
    rw [h.sigma_eq] at hab
    nth_rw 1 [h.eq_mul] at hab
    have hx := Nat.mul_lt_mul_of_pos_right hab (oddDen_pos ps.length hlo0)
    have hy := Nat.mul_le_mul_left (sigma 1 m) hr
    have hz := Nat.mul_le_mul_right (numProd n ps) hratio
    linarith only [hx, hy, hz]

private lemma Rest.cut_le {n m p : ℕ} {ps : List ℕ} (P : Problem n)
    (h : Rest n m (p :: ps)) (hne : ps ≠ []) :
    sigma 1 m / (2 * m - sigma 1 m) + 1 ≤ p := by
  have hdef := h.deficient P (by simp)
  have hd : m * p ∣ m * p ^ n.factorization p := by
    simpa using mul_dvd_mul_left m (pow_dvd_pow p (h.exp p (by simp)))
  have hdef' := sigma_deficient P.primitive (hd.trans h.push.m_dvd)
    ((Nat.le_of_dvd (h.push.m_pos P) hd).trans_lt (h.push.m_lt P hne))
  have hsig : sigma 1 (m * p) = sigma 1 m * (p + 1) := by
    simpa [powSum] using h.sigma_mul_head 1
  rw [hsig] at hdef'
  have h := congrArg (p * ·) (Nat.sub_add_cancel hdef.le)
  have hlt : sigma 1 m < p * (2 * m - sigma 1 m) := by linarith only [h, hdef']
  exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt

private lemma Rest.head_mul_le {n m p : ℕ} {ps : List ℕ}
    (P : Problem n) (h : Rest n m (p :: ps)) : m * p ≤ n := by
  have hd : m * p ∣ m * p ^ n.factorization p := by
    simpa using mul_dvd_mul_left m (pow_dvd_pow p (h.exp p (by simp)))
  exact Nat.le_of_dvd P.abundant.pos (hd.trans h.push.m_dvd)

private lemma Rest.head_upper {n m p : ℕ} {ps : List ℕ}
    (P : Problem n) (h : Rest n m (p :: ps)) :
    p ≤ scanCap (p :: ps).length m (sigma 1 m) := by
  unfold scanCap; dsimp only
  split
  · rename_i ht
    by_contra hh
    push Not at hh
    apply dead_sound P h (Nat.le_add_left 2 _) _ ht
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hh.le
    · exact hh.le.trans ((List.pairwise_cons.mp h.sorted).1 q hq).le
  · apply (Nat.le_div_iff_mul_le (h.m_pos P)).mpr
    rw [mul_comm]
    exact (h.head_mul_le P).trans (Nat.le_sub_one_of_lt P.size)

private lemma Rest.dense_of_large {C bigM n m : ℕ} {ps : List ℕ} (hC : 1 ≤ C)
    (hbigOk : LIMIT * (3 * C) + bigM * (3 * C) ≤ 2 * bigM * bigM)
    (h : Rest n m ps) (P : Problem n) (hm : Dense C m) (hbig : bigM ≤ m) : Dense C n := by
  induction ps generalizing m with
  | nil =>
    have he : n = m := by simpa [numProd] using h.eq_mul
    exact he ▸ hm
  | cons p ps ih =>
    have hp := h.prime p (by simp)
    have hle := h.head_mul_le P
    have hmp : m * p < LIMIT := hle.trans_lt P.size
    have hstep : (p + 1) * (3 * C) ≤ 2 * m := by
      have hm_pos : 0 < m := h.m_pos P
      have h1 : m * ((p + 1) * (3 * C)) ≤ (LIMIT + m) * (3 * C) := by
        have : m * (p + 1) ≤ LIMIT + m := by nlinarith only [hmp]
        nlinarith only [this]
      have h2 : (LIMIT + m) * (3 * C) ≤ m * (2 * m) := by
        have hlim : 0 < LIMIT := by decide
        have hbm_pos : 0 < bigM := by nlinarith only [hbigOk, hC, hlim]
        have h3C : 3 * C ≤ 2 * bigM := by nlinarith only [hbigOk, hbm_pos]
        nlinarith only [hbigOk, hbig, h3C]
      exact Nat.le_of_mul_le_mul_left (h1.trans h2) hm_pos
    exact ih h.push (hm.liftPow hC hp (h.free _ (by simp)) hstep)
      (hbig.trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)))

private def ExcessAdmissible (C : ℕ) (holes : List ℕ) (n : ℕ) : Prop :=
  C ≤ sigma 1 n - 2 * n ∨ sigma 1 n - 2 * n ∉ holes

private lemma excess_of_gt_hmax {C hmax n : ℕ} {holes : List ℕ}
    (hhm : ∀ e ∈ holes, e ≤ hmax) (hgt : hmax < sigma 1 n - 2 * n) :
    ExcessAdmissible C holes n :=
  Or.inr (fun hm => by have := hhm _ hm; omega)

private lemma checkPowers_sound {C hmax n m s a b fuel : ℕ} {holes : List ℕ}
    (hhm : ∀ e ∈ holes, e ≤ hmax) (h : TailData n m s a)
    (hn : n < LIMIT) (hba : b ≤ a) (hc : checkPowers holes hmax m (sigma 1 m) s fuel b = true) :
    ExcessAdmissible C holes n := by
  induction fuel generalizing b with
  | zero => simp [checkPowers] at hc
  | succ fuel ih =>
    have hdiv : m * s ^ b ∣ n := by rw [h.eq_mul]; exact mul_dvd_mul_left _ (pow_dvd_pow s hba)
    have hN := Nat.le_of_dvd h.abundant.pos hdiv
    have hS : sigma 1 (m * s ^ b) = sigma 1 m * powSum s b := h.sigma_mul dvd_rfl
    rw [checkPowers, if_neg (show ¬ LIMIT ≤ m * s ^ b by omega)] at hc
    by_cases hnd : 2 * (m * s ^ b) ≤ sigma 1 m * powSum s b
    · rw [if_pos hnd] at hc
      have hsame := h.eq_of_nondef hdiv (by rwa [hS])
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at hc
      rw [← hsame]
      rcases hc with hgt | hnot
      · exact excess_of_gt_hmax hhm (by rwa [hS])
      · exact Or.inr (fun hmem => hnot _ hmem (by rw [hS]))
    · rw [if_neg hnd] at hc
      apply ih _ hc
      by_contra hlt
      push Not at hlt
      have he : b = a := by omega
      subst b
      have hab := Nat.abundant_iff_sum_divisors.mp h.abundant
      rw [← sigma_one_apply, h.sigma_eq, h.eq_mul] at hab
      omega

private lemma skipExcess_sound {C hmax : ℕ} {holes : List ℕ} {n m : ℕ} {ps : List ℕ}
    (hhm : ∀ e ∈ holes, e ≤ hmax) (P : Problem n) (h : Rest n m ps)
    (ht : skipExcess holes hmax m (sigma 1 m) = true) : ExcessAdmissible C holes n := by
  let T := sigma 1 m
  let E := sigma 1 n - 2 * n
  let Q := numProd n ps
  have he : 0 < E := by have := P.abund; omega
  have hEQ : E + (2 * m) * Q = T * sigProd n ps := by
    have hsum := Nat.sub_add_cancel P.abund.le
    change E + 2 * n = sigma 1 n at hsum
    rw [h.sigma_eq] at hsum
    convert hsum using 1
    rw [h.eq_mul, mul_assoc]
  change skipExcess holes hmax m T = true at ht
  unfold skipExcess at ht; dsimp only at ht
  split at ht
  · rename_i hg
    set g := (2 * m).gcd T with hg'
    have h1 : g ∣ (2 * m) * Q := (Nat.gcd_dvd_left _ _).trans (dvd_mul_right _ _)
    have h2 : g ∣ T * sigProd n ps := (Nat.gcd_dvd_right _ _).trans (dvd_mul_right _ _)
    have hE : g ∣ E := by
      have hh := Nat.dvd_sub h2 h1
      rwa [← hEQ, Nat.add_sub_cancel] at hh
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hg
    rcases hg with hh | hh
    · exact excess_of_gt_hmax hhm (hh.trans_le (Nat.le_of_dvd he hE))
    · right; intro hmem
      have hneq := List.all_eq_true.mp hh E hmem
      simp [Nat.mod_eq_zero_of_dvd hE] at hneq
  · split at ht
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      let v := modCoeff hmax ((LIMIT - 1) / m) T 40 T (2 * m - T) 0 1
      change 0 < v ∧ (v * (2 * m) % T) * ((LIMIT - 1) / m) + hmax * v < T at ht
      have hQ : Q ≤ (LIMIT - 1) / m := by
        apply (Nat.le_div_iff_mul_le (h.m_pos P)).mpr
        rw [Nat.mul_comm, ← h.eq_mul]
        exact Nat.le_sub_one_of_lt P.size
      apply excess_of_gt_hmax hhm
      by_contra hE
      push Not at hE
      have hh : v * E + (v * (2 * m) % T) * Q < T := calc
        _ ≤ hmax * v + (v * (2 * m) % T) * ((LIMIT - 1) / m) := by
          rw [mul_comm hmax v]
          exact Nat.add_le_add (Nat.mul_le_mul_left _ hE) (Nat.mul_le_mul_left _ hQ)
        _ < T := by simpa [add_comm] using ht.2
      let A := v * (2 * m)
      have hmod : (v * E + A % T * Q) % T = 0 := by
        have hsum : v * E + A * Q = T * (v * sigProd n ps) := by
          have h := congrArg (v * ·) hEQ
          simp only [Nat.mul_add, A] at h ⊢
          linarith only [h]
        have h0 : (v * E + A * Q) % T = 0 := by rw [hsum, Nat.mul_mod_right]
        have hcong : A % T ≡ A [MOD T] := by simp [Nat.ModEq]
        have h0' : v * E + A * Q ≡ 0 [MOD T] := by simpa [Nat.ModEq] using h0
        simpa [Nat.ModEq] using ((Nat.ModEq.refl (v * E)).add (hcong.mul_right Q)).trans h0'
      have hpos := Nat.mul_pos ht.1 he
      change (v * E + (v * (2 * m) % T) * Q) % T = 0 at hmod
      rw [Nat.mod_eq_of_lt hh] at hmod
      omega
    · simp at ht

private lemma Rest.all_ge_head {n m p b : ℕ} {ps : List ℕ}
    (h : Rest n m (p :: ps)) (hb : b ≤ p) : ∀ q ∈ p :: ps, b ≤ q := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact hb
  · exact hb.trans ((List.pairwise_cons.mp h.sorted).1 q hq).le

private lemma Rest.floor_push {n m m₀ p lo : ℕ} {ps : List ℕ} (h : Rest n m (p :: ps))
    (hm : m₀ ≤ m) (hlo : lo ≤ p) : m₀ * lo ≤ m * p ^ n.factorization p := by
  have hpow := Nat.le_self_pow (show n.factorization p ≠ 0 by
    have := h.exp p (by simp); omega) p
  exact Nat.mul_le_mul hm (hlo.trans hpow)

private lemma cap_lift {C b m p : ℕ} (hb : b = 2 * m / (3 * C)) (hp : p < b) :
    (p + 1) * (3 * C) ≤ 2 * m := by
  have hdiv := Nat.mul_div_le (2 * m) (3 * C)
  have hp1 : p + 1 ≤ b := hp
  have hmul := Nat.mul_le_mul_right (3 * C) hp1
  rw [hb] at hmul
  rw [Nat.mul_comm] at hdiv
  exact hmul.trans hdiv

private lemma sizeCovered_sound {C n m m₀ lo : ℕ} {ps : List ℕ} (hC : 1 ≤ C) (P : Problem n)
    (h : Rest n m ps) (hm : Dense C m) (hm₀ : m₀ ≤ m) (hlo : ∀ p ∈ ps, lo ≤ p)
    (hc : sizeCovered C ps.length lo m₀ = true) : Dense C n := by
  induction ps generalizing m m₀ lo with
  | nil =>
    have he : n = m := by simpa [numProd] using h.eq_mul
    rwa [he]
  | cons p ps ih =>
    simp only [List.length_cons, sizeCovered, Bool.and_eq_true, decide_eq_true_eq] at hc
    set b := 2 * m₀ / (3 * C) with hb
    have hplo := hlo p (by simp)
    have hpb : p < b := by
      by_contra hle
      push Not at hle
      have hN := h.tailOddNum (h.all_ge_head hle)
      exact (not_le_of_gt P.size) (hc.1.2.trans (h.eq_mul ▸ Nat.mul_le_mul hm₀ hN))
    have hstep := (cap_lift hb hpb).trans (Nat.mul_le_mul_left 2 hm₀)
    exact ih h.push (hm.liftPow hC (h.prime p (by simp)) (h.free p (by simp)) hstep)
      (h.floor_push hm₀ hplo) (h.lower_next hplo) hc.2

private lemma coverAhead_sound {C n m p lo : ℕ} {ps : List ℕ} (hC : 1 ≤ C) (P : Problem n)
    (h : Rest n m (p :: ps)) (hm : Dense C m) (hlo : lo ≤ p)
    (hc : coverAhead C (p :: ps).length lo m (sigma 1 m) = true) : Dense C n := by
  simp only [coverAhead, Bool.and_eq_true, decide_eq_true_eq, List.length_cons,
    Nat.add_sub_cancel] at hc
  let b := 2 * m / (3 * C)
  have hpb : p < b := by
    by_contra hle
    push Not at hle
    exact dead_sound P h hc.1.1 (h.all_ge_head hle) hc.1.2
  have hstep := cap_lift (rfl : b = 2 * m / (3 * C)) hpb
  exact sizeCovered_sound hC P h.push (hm.liftPow hC (h.prime p (by simp)) (h.free p (by simp)) hstep)
    (h.floor_push le_rfl hlo) (h.lower_next hlo) hc.2

private lemma scanPow_sound {n m p : ℕ} {ps : List ℕ} (P : Problem n) (h : Rest n m (p :: ps))
    (hne : ps ≠ []) {reserve : ℕ} (hres : reserve ≤ numProd n ps)
    {test : ℕ → ℕ → Bool} {fuel e : ℕ} (he : e ≤ n.factorization p)
    (hc : scanPow test p m (sigma 1 m) reserve fuel (p ^ e) (powSum p e) = true) :
    test (m * p ^ n.factorization p) (sigma 1 (m * p ^ n.factorization p)) = true := by
  induction fuel generalizing e with
  | zero => simp [scanPow] at hc
  | succ fuel ih =>
    have hp := h.prime p (by simp)
    have hdiv := mul_dvd_mul_left m (pow_dvd_pow p he)
    have hlt := (Nat.le_of_dvd (h.push.m_pos P) hdiv).trans_lt (h.push.m_lt P hne)
    have hdef := sigma_deficient P.primitive (hdiv.trans h.push.m_dvd) hlt
    rw [h.sigma_mul_head e] at hdef
    have hpm := Nat.pow_le_pow_right hp.pos he
    have hsize : m * p ^ e * reserve < LIMIT :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left m hpm) hres).trans_lt (h.push.eq_mul ▸ P.size)
    simp only [scanPow, not_le.mpr hsize, not_le.mpr hdef, decide_false, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc
    by_cases hh : e = n.factorization p
    · rw [← hh, h.sigma_mul_head e]; exact hc.1
    · apply ih (e := e + 1) (by omega)
      simpa only [pow_succ, powSum] using hc.2

private lemma walkOdd_sound {prune test : ℕ → Bool} {lo i cnt : ℕ} (hi : i < cnt)
    (hp : ∀ q, lo ≤ q → q ≤ lo + 2 * i → prune q = true → False)
    (hc : walkOdd prune test cnt lo = true) : test (lo + 2 * i) = true := by
  induction cnt generalizing lo i with
  | zero => omega
  | succ cnt ih =>
    rw [walkOdd] at hc
    by_cases hh : test lo = true
    · rw [if_pos hh] at hc
      cases i with
      | zero => simpa using hh
      | succ i =>
        rw [show lo + 2 * (i + 1) = lo + 2 + 2 * i by omega] at hp ⊢
        exact ih (by omega) (fun z hz => hp z (by omega)) hc
    · rw [if_neg hh] at hc
      exact (hp lo le_rfl (by omega) hc).elim

private lemma scanOdd_sound {prune test : ℕ → Bool} {fuel lo i cnt : ℕ} (hi : i < cnt)
    (hp : ∀ q, lo ≤ q → q ≤ lo + 2 * i → prune q = true → False)
    (hc : scanOdd prune test fuel lo cnt = true) : test (lo + 2 * i) = true := by
  induction fuel generalizing lo i cnt with
  | zero => simp [scanOdd] at hc
  | succ fuel ih =>
    rw [scanOdd, if_neg (fun h => hp lo le_rfl (by omega) h)] at hc
    split at hc
    · exact walkOdd_sound hi hp hc
    · simp only [Bool.and_eq_true] at hc
      by_cases hleft : i < cnt / 2
      · exact ih hleft hp hc.1
      · have heq : lo + 2 * i = (lo + 2 * (cnt / 2)) + 2 * (i - cnt / 2) := by omega
        rw [heq] at hp ⊢
        exact ih (by omega) (fun z hz => hp z (by omega)) hc.2

private lemma Rest.tailData_one {n m p : ℕ} (P : Problem n) (h : Rest n m [p]) :
    TailData n m p (n.factorization p) :=
  ⟨h.prime p (by simp), h.exp p (by simp), h.free p (by simp),
    by simpa [numProd] using h.eq_mul, P.abundant, P.primitive⟩

private lemma dense_k1_fast {C n m q : ℕ} (hC : 1 ≤ C) (P : Problem n) (h : Rest n m [q])
    (hm : Dense C m) (hgap : 3 * C + 1 ≤ 2 * m - sigma 1 m)
    (h2m : (3 * C) * (3 * C) ≤ 2 * m) : Dense C n := by
  have ht := h.tailData_one P
  have htail : q * (2 * m - sigma 1 m) < 2 * m := ht.tail_gap_lt
  have hq : q * (3 * C + 1) < 2 * m := (Nat.mul_le_mul_left q hgap).trans_lt htail
  have hstep : (q + 1) * (3 * C) ≤ 2 * m := by
    by_cases h3 : 3 * C ≤ q
    · nlinarith only [hq, h3]
    · nlinarith only [h2m, h3]
  exact ht.eq_mul ▸ hm.liftPow hC ht.prime ht.free hstep

private lemma dense_k2_fast {C n m p q : ℕ} (hC : 1 ≤ C) (P : Problem n) (h : Rest n m [p, q])
    (hm : Dense C m) (hstep : (p + 1) * (3 * C) ≤ 2 * m)
    (hcut : 2 * m + (3 * C + 1) ≤ p * (2 * m - sigma 1 m))
    (h2m : (3 * C) * (3 * C) ≤ 2 * m) : Dense C n := by
  have hp := h.prime p (by simp)
  have ha : 1 ≤ n.factorization p := h.exp p (by simp)
  set M := m * p ^ n.factorization p
  set R := sigma 1 M
  have hM : Dense C M := hm.liftPow hC hp (h.free p (by simp)) hstep
  have h2M : (3 * C) * (3 * C) ≤ 2 * M :=
    h2m.trans (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right m (pow_pos hp.pos _)))
  have hdef : sigma 1 m < 2 * m := h.deficient P (by simp)
  have hR_eq : R = sigma 1 m * sigma 1 (p ^ n.factorization p) := by
    rw [show R = sigma 1 (m * p ^ n.factorization p) from rfl, h.sigma_mul_head, powSum_eq_sigma hp]
  have hratio : sigma 1 (p ^ n.factorization p) * (p - 1) ≤ p ^ n.factorization p * p :=
    (sigma_prime_pow_mul_pred_lt hp (n.factorization p)).le
  have hRmul : R * (p - 1) ≤ sigma 1 m * p ^ n.factorization p * p := by
    rw [hR_eq, mul_assoc]
    calc sigma 1 m * (sigma 1 (p ^ n.factorization p) * (p - 1))
        ≤ sigma 1 m * (p ^ n.factorization p * p) := Nat.mul_le_mul_left _ hratio
      _ = sigma 1 m * p ^ n.factorization p * p := by ring
  have hpa : p ≤ p ^ n.factorization p := Nat.le_self_pow (by omega) p
  have hp2 : 2 ≤ p := hp.two_le
  have hgap : 3 * C + 1 ≤ 2 * M - R := by
    have hMdef : R < 2 * M := h.push.deficient P (by simp)
    have hmul : (3 * C + 1) * (p - 1) < (2 * M - R) * (p - 1) := by
      have h1 : (p : ℤ) * (3 * C + 1) ≤ (p ^ n.factorization p : ℤ) * (3 * C + 1) := by
        exact_mod_cast Nat.mul_le_mul_right _ hpa
      have h2 : (p ^ n.factorization p : ℤ) * (2 * m + (3 * C + 1)) ≤
          (p ^ n.factorization p : ℤ) * (p * (2 * m - sigma 1 m)) := by
        have := Nat.mul_le_mul_left (p ^ n.factorization p) hcut
        zify [hdef.le] at this
        exact this
      have hR' : (R : ℤ) * (p - 1) ≤ (sigma 1 m : ℤ) * p ^ n.factorization p * p := by
        zify [show 1 ≤ p by omega] at hRmul
        exact hRmul
      have hM_eq : (M : ℤ) = (m : ℤ) * (p ^ n.factorization p : ℤ) := by push_cast [M]; rfl
      zify [hMdef.le, show 1 ≤ p by omega]
      rw [hM_eq]
      nlinarith only [h1, h2, hR']
    have hpos : 0 < p - 1 := by omega
    exact le_of_lt (Nat.lt_of_mul_lt_mul_right hmul)
  exact dense_k1_fast hC P h.push hM hgap h2M

private lemma checkLast_sound {C hmax : ℕ} {holes : List ℕ} {n m p lo : ℕ} {done : Bool}
    (hC : 1 ≤ C) (hhm : ∀ e ∈ holes, e ≤ hmax) (P : Problem n)
    (h : Rest n m [p]) (hlo : lo ≤ p) (hm : Dense C m)
    (hdone : done = true → ExcessAdmissible C holes n)
    (hc : checkLast C holes hmax done lo m (sigma 1 m) = true) :
    Dense C n ∧ ExcessAdmissible C holes n := by
  let a := n.factorization p
  have ht : TailData n m p a := h.tailData_one P
  let T := sigma 1 m
  let g := 2 * m - T
  have hdef : T < 2 * m := h.deficient P (by simp)
  have hg : 0 < g := by omega
  have hge : g + T = 2 * m := by omega
  have htail : p * g < 2 * m := ht.tail_gap_lt
  have hmul := h.head_mul_le P
  set hi := min ((2 * m - 1) / g) ((LIMIT - 1) / m) with hhi
  have hpHi : p ≤ hi := by
    apply le_min
    · exact (Nat.le_div_iff_mul_le hg).mpr (by omega)
    · exact (Nat.le_div_iff_mul_le (h.m_pos P)).mpr (by
        rw [mul_comm]; exact hmul.trans (Nat.le_sub_one_of_lt P.size))
  change (if hi < lo then true else _) = true at hc
  rw [if_neg (not_lt.mpr (hlo.trans hpHi))] at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have hstep := (Nat.mul_le_mul_right (3 * C) (Nat.add_le_add_right hpHi 1)).trans hc.1
  have hd : Dense C n := ht.eq_mul ▸ hm.liftPow hC ht.prime ht.free (by simpa using hstep)
  refine ⟨hd, ?_⟩
  cases done with
  | true => exact hdone rfl
  | false =>
    have hh := hc.2
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hh
    have hgap : hmax < g := hh.1.1
    by_cases ha : a = 1
    · have hn : n = m * p := by rw [ht.eq_mul, ha, pow_one]
      have hs : sigma 1 n = T * (p + 1) := by
        have := ht.sigma_eq; rwa [ha, powSum, powSum, one_mul] at this
      have hab := P.abund; rw [hs, hn] at hab
      have heq := congrArg (p * ·) hge
      have hsg : p * g < T := by linarith only [hab, heq]
      have he : sigma 1 n - 2 * n = T - p * g := by
        have hident : T * (p + 1) = 2 * (m * p) + (T - p * g) := by
          linarith only [heq, Nat.sub_add_cancel hsg.le]
        rw [hs, hn, hident, Nat.add_sub_cancel_left]
      by_cases hgt : hmax < sigma 1 n - 2 * n
      · exact excess_of_gt_hmax hhm hgt
      · right; intro hmem
        have hpEq : (T - 1) / g = p := by
          apply le_antisymm
          · apply Nat.lt_succ_iff.mp
            apply (Nat.div_lt_iff_lt_mul hg).mpr
            change T - 1 < (p + 1) * g
            rw [add_mul, one_mul]; omega
          · exact (Nat.le_div_iff_mul_le hg).mpr (by omega)
        have hsz : m * p < LIMIT := hmul.trans_lt P.size
        have hlin := hh.1.2
        change (if ((T - 1) / g < lo || LIMIT ≤ m * ((T - 1) / g) ||
            hmax < T - ((T - 1) / g) * g || holes.all (· != (T - ((T - 1) / g) * g))) then true
          else !isPrimeB ((T - 1) / g)) = true at hlin
        rw [hpEq, ← he] at hlin
        have hall : holes.all (· != (sigma 1 n - 2 * n)) = false := by
          rw [Bool.eq_false_iff]
          intro h; exact absurd rfl (bne_iff_ne.mp (List.all_eq_true.mp h _ hmem))
        simp [not_lt.mpr hlo, not_le.mpr hsz, hgt, hall, isPrimeB_of_prime ht.prime] at hlin
    · have h2 : 2 ≤ a := by have := ht.exp; omega
      have hp2 : p ^ 2 ≤ p ^ a := Nat.pow_le_pow_right ht.prime.pos h2
      have hp_lt : p < p ^ a := by
        calc p = p * 1 := by simp
          _ < p * p := Nat.mul_lt_mul_of_pos_left ht.prime.one_lt ht.prime.pos
          _ = p ^ 2 := (pow_two p).symm
          _ ≤ p ^ a := hp2
      have hdvd : m * p ∣ n := by
        rw [ht.eq_mul]; simpa using mul_dvd_mul_left m (pow_dvd_pow p ht.exp)
      have hdef' := sigma_deficient P.primitive hdvd (by
        rw [ht.eq_mul]; exact Nat.mul_lt_mul_of_pos_left hp_lt (h.m_pos P))
      have hs : sigma 1 (m * p) = T * (p + 1) := by simpa [powSum] using h.sigma_mul_head 1
      rw [hs] at hdef'
      have heq := congrArg (p * ·) hge
      have hsg : T < p * g := by linarith only [hdef', heq]
      have hpEq : T / g + 1 = p := by
        apply le_antisymm ((Nat.div_lt_iff_lt_mul hg).mpr hsg)
        have hh : (p - 1) * g ≤ T := by
          have : (p - 1) * g + g = p * g := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel ht.prime.pos]
          omega
        have := (Nat.le_div_iff_mul_le hg).mpr hh; omega
      have hsz : m * p * p < LIMIT := by
        have hle : m * p ^ 2 ≤ n := ht.eq_mul ▸ Nat.mul_le_mul_left _ hp2
        simpa [pow_two, mul_assoc] using hle.trans_lt P.size
      have hpow := hh.2
      change (if (T / g + 1 < lo || 2 * m ≤ (T / g + 1) * g ||
          LIMIT ≤ m * (T / g + 1) * (T / g + 1)) then true
        else if !isPrimeB (T / g + 1) then true
        else checkPowers holes hmax m T (T / g + 1) 20 2) = true at hpow
      rw [hpEq] at hpow
      simp [not_lt.mpr hlo, not_le.mpr htail, not_le.mpr hsz, isPrimeB_of_prime ht.prime] at hpow
      exact checkPowers_sound hhm ht P.size h2 hpow

private lemma checkTail_sound {C bigM hmax : ℕ} {holes : List ℕ} {n : ℕ}
    (hC : 1 ≤ C) (hbigOk : LIMIT * (3 * C) + bigM * (3 * C) ≤ 2 * bigM * bigM)
    (hhm : ∀ e ∈ holes, e ≤ hmax) (P : Problem n) :
    ∀ {ps m lo done}, Rest n m ps → 2 ≤ lo → (∀ p ∈ ps, lo ≤ p) → Dense C m →
      (done = true → ExcessAdmissible C holes n) →
      checkTail C bigM holes hmax ps.length done lo m (sigma 1 m) = true →
      Dense C n ∧ ExcessAdmissible C holes n
  | [], m, _, done, h, _, _, hm, hd, hc => by
    have he : n = m := by simpa [numProd] using h.eq_mul
    simp only [List.length_nil, checkTail] at hc
    exact ⟨he ▸ hm, hd hc⟩
  | [p], m, lo, done, h, hlo0, hlo, hm, hd, hc => by
    have hdef := h.deficient P (by simp)
    have hdead : ¬ dead 1 lo m (sigma 1 m) = true := fun hh => dead_sound P h hlo0 hlo hh
    rw [List.length_cons, List.length_nil, checkTail] at hc
    have hb : ¬ (decide (2 * m ≤ sigma 1 m) || dead 1 lo m (sigma 1 m)) = true := by
      simp [not_le.mpr hdef, hdead]
    rw [if_neg hb] at hc
    by_cases hw : done = true ∧
        (bigM ≤ m ∨ (3 * C + 1 ≤ 2 * m - sigma 1 m ∧ (3 * C) * (3 * C) ≤ 2 * m))
    · rcases hw with ⟨hd1, hbig | ⟨hgap, h2m⟩⟩
      · exact ⟨h.dense_of_large hC hbigOk P hm hbig, hd hd1⟩
      · exact ⟨dense_k1_fast hC P h hm hgap h2m, hd hd1⟩
    · have hwf : (done && (decide (bigM ≤ m) ||
          (decide (3 * C + 1 ≤ 2 * m - sigma 1 m) && decide ((3 * C) * (3 * C) ≤ 2 * m)))) =
          false := by
        cases done <;> simp_all
      simp only [hwf, Bool.false_eq_true, ↓reduceIte] at hc
      exact checkLast_sound hC hhm P h (hlo p (by simp)) hm hd hc
  | p :: q :: ps, m, lo, done, h, hlo0, hlo, hm, hd, hc => by
    let k := (p :: q :: ps).length
    let T := sigma 1 m
    let first := oddAtLeast (max lo (T / (2 * m - T) + 1))
    have hl₁ : lo ≤ first := (le_max_left _ _).trans (oddAtLeast_ge _)
    have hl₂ : first ≤ p := oddAtLeast_le
      (max_le (hlo p (by simp)) (h.cut_le P (by simp))) (h.odd p (by simp))
    have hdef := h.deficient P (by simp)
    have hdead : ¬ dead k first m T = true :=
      fun hh => dead_sound P h (hlo0.trans hl₁) (h.all_ge_head hl₂) hh
    let enough := done || skipExcess holes hmax m T
    have hEnough : enough = true → ExcessAdmissible C holes n := by
      intro he; simp only [enough, Bool.or_eq_true] at he
      rcases he with h1 | h2
      · exact hd h1
      · exact skipExcess_sound hhm P h h2
    rw [List.length_cons, List.length_cons, checkTail, if_neg (not_le.mpr hdef)] at hc
    change (if dead k first m T then true else _) = true at hc
    rw [if_neg hdead] at hc
    change (if enough && (decide (bigM ≤ m) || coverAhead C k first m T) then true else _) = true at hc
    split at hc
    · rename_i htest
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at htest
      obtain ⟨he, hw | hw⟩ := htest
      · exact ⟨h.dense_of_large hC hbigOk P hm hw, hEnough he⟩
      · exact ⟨coverAhead_sound hC P h hm hl₂ hw, hEnough he⟩
    · dsimp only at hc
      split at hc
      · rename_i hk2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hk2
        obtain ⟨⟨⟨⟨hps0, hen⟩, hb2⟩, hdead2⟩, h2m⟩ := hk2
        have hpsnil : ps = [] := List.eq_nil_of_length_eq_zero hps0
        subst hpsnil
        let bDense := 2 * m / (3 * C)
        have hpb : p < bDense := by
          by_contra hle
          push Not at hle
          exact dead_sound P h hb2 (h.all_ge_head hle) hdead2
        have hstepP : (p + 1) * (3 * C) ≤ 2 * m := cap_lift (rfl : bDense = 2 * m / (3 * C)) hpb
        let cut := (2 * m + 3 * C) / (2 * m - T)
        by_cases hpcut : cut < p
        · have hcutIneq : 2 * m + (3 * C + 1) ≤ p * (2 * m - T) := by
            have := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * m - T)).mp hpcut
            omega
          exact ⟨dense_k2_fast hC P h hm hstepP hcutIneq h2m, hEnough hen⟩
        · have hp_le_cut : p ≤ cut := not_lt.mp hpcut
          have hcut_ge_first : ¬ cut < first := not_lt.mpr (hl₂.trans hp_le_cut)
          change (if cut < first then true else _) = true at hc
          rw [if_neg hcut_ge_first] at hc
          have hpI : ∃ i, p = first + 2 * i := by
            obtain ⟨a, ha⟩ := h.odd p (by simp)
            obtain ⟨b, hb⟩ := oddAtLeast_odd (max lo (T / (2 * m - T) + 1))
            exact ⟨a - b, by change first = 2 * b + 1 at hb; omega⟩
          obtain ⟨i, hi⟩ := hpI
          have hi' : i < (cut - first) / 2 + 1 := by omega
          have hpDead (z : ℕ) (hz₀ : first ≤ z) (hz : z ≤ first + 2 * i)
              (ht : dead 2 z m T = true) : False :=
            dead_sound P h ((hlo0.trans hl₁).trans hz₀) (h.all_ge_head (hi ▸ hz)) ht
          have ht := scanOdd_sound hi' hpDead hc
          rw [← hi] at ht
          have hp := h.prime p (by simp)
          simp only [isPrimeB_of_prime hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Bool.and_eq_true, decide_eq_true_eq] at ht
          have hnext := h.lower_next (lo := p) le_rfl
          have hres := h.push.tailOddNum hnext
          have hpw := scanPow_sound P h (by simp) hres (e := 1) (h.exp p (by simp))
            (by simpa [powSum] using ht.2)
          exact checkTail_sound hC hbigOk hhm P h.push (by omega) hnext
            (hm.liftPow hC hp (h.free p (by simp)) ht.1) hEnough hpw
      · let test := fun z =>
          if !isPrimeB z then true else
            decide ((z + 1) * (3 * C) ≤ 2 * m) &&
              scanPow (checkTail C bigM holes hmax (q :: ps).length enough (z + 2)) z m T
                (oddNum (q :: ps).length (z + 2)) 20 z (z + 1)
        change scanOdd (fun z => dead k z m T) test 64 first ((scanCap k m T - first) / 2 + 1) = true at hc
        have hpI : ∃ i, p = first + 2 * i := by
          obtain ⟨a, ha⟩ := h.odd p (by simp)
          obtain ⟨b, hb⟩ := oddAtLeast_odd (max lo (T / (2 * m - T) + 1))
          exact ⟨a - b, by change first = 2 * b + 1 at hb; omega⟩
        obtain ⟨i, hi⟩ := hpI
        have hupper := h.head_upper P
        have hi' : i < (scanCap k m T - first) / 2 + 1 := by
          change p ≤ scanCap k m T at hupper; omega
        have hpDead (z : ℕ) (hz₀ : first ≤ z) (hz : z ≤ first + 2 * i)
            (ht : dead k z m T = true) : False :=
          dead_sound P h ((hlo0.trans hl₁).trans hz₀) (h.all_ge_head (hi ▸ hz)) ht
        have ht := scanOdd_sound hi' hpDead hc
        rw [← hi] at ht
        have hp := h.prime p (by simp)
        simp only [test, isPrimeB_of_prime hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true, decide_eq_true_eq] at ht
        have hnext := h.lower_next (lo := p) le_rfl
        have hres := h.push.tailOddNum hnext
        have hpw := scanPow_sound P h (by simp) hres (e := 1) (h.exp p (by simp))
          (by simpa [powSum] using ht.2)
        exact checkTail_sound hC hbigOk hhm P h.push (by omega) hnext
          (hm.liftPow hC hp (h.free p (by simp)) ht.1) hEnough hpw

-- Unified base seed for `675 * r` (`r ∈ {43, 47, 53, 59, 61, 67, 71}`) and small-excess certificate.

private def seedP : List ℕ := [1, 3, 5, 9, 15, 25, 27, 45]
private def smallDivs675 : List ℕ := [1, 3, 5, 9, 15]
private def holes675 : List ℕ := [2, 7, 11, 22]
private def bigM23 : ℕ := 186000000000

private lemma bigM23_ok : LIMIT * (3 * 23) + bigM23 * (3 * 23) ≤ 2 * bigM23 * bigM23 := by
  decide +kernel

private def baseDivsR (r : ℕ) : List ℕ :=
  let ds := [1, 3, 9, 27].flatMap fun a =>
    [1, 5, 25].flatMap fun b =>
      [1, r].map fun c => a * b * c
  insSort (ds.filter (· < 675 * r))

private def checkBaseR (r : ℕ) : Bool :=
  let M := 675 * r
  let ds := baseDivsR r
  let rest := ds.filter (fun d => !seedP.contains d)
  let S := ds.sum
  strictlyInc seedP &&
  strictlyInc rest &&
  ds.all (fun d => M % d == 0 && decide (d < M)) &&
  seedP.all (fun d => ds.contains d && decide (2 * 23 + 79 * d ≤ S + 1)) &&
  decide (2 * M + 3 * 23 ≤ 3 * S) &&
  decide (2 * 23 ≤ seedP.sum) &&
  checkBitsRange (subsetMask seedP) 23 (seedP.sum - 23) &&
  checkGreedy 23 seedP.sum rest &&
  decide (seedP.sum + rest.sum = S)

private lemma baseSeedAux {P : List ℕ} {r : ℕ}
    (hchk :
      let M := 675 * r
      let ds := baseDivsR r
      let rest := ds.filter (fun d => !P.contains d)
      let S := ds.sum
      (strictlyInc P &&
      strictlyInc rest &&
      ds.all (fun d => M % d == 0 && decide (d < M)) &&
      P.all (fun d => ds.contains d && decide (2 * 23 + 79 * d ≤ S + 1)) &&
      decide (2 * M + 3 * 23 ≤ 3 * S) &&
      decide (2 * 23 ≤ P.sum) &&
      checkBitsRange (subsetMask P) 23 (P.sum - 23) &&
      checkGreedy 23 P.sum rest &&
      decide (P.sum + rest.sum = S)) = true) :
    23 ≤ ∑ d ∈ P.toFinset, d ∧
    Covered P.toFinset 23 ((∑ d ∈ P.toFinset, d) - 23) ∧
    Extendable 23 79 P.toFinset (675 * r) := by
  dsimp only at hchk
  set M := 675 * r with hM
  set ds := baseDivsR r with hds
  set rest := ds.filter (fun d => !P.contains d) with hrest
  set S := ds.sum with hS
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hincP, hincR⟩, hdvd⟩, hPmem⟩, hmass⟩, h2C⟩, hbits⟩, hgreedy⟩, hsumEq⟩ := hchk
  have hpnd : P.Nodup := strictlyInc_nodup hincP
  have hrnd : rest.Nodup := strictlyInc_nodup hincR
  have hdisj : ∀ d ∈ rest, d ∉ P.toFinset := by
    intro d hd hm
    have hfilt := (List.mem_filter.mp (hrest ▸ hd)).2
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hfilt
    exact hfilt (List.mem_toFinset.mp hm)
  have hsumP : ∑ d ∈ P.toFinset, d = P.sum := by simpa using List.sum_toFinset id hpnd
  have hsumR : ∑ d ∈ rest.toFinset, d = rest.sum := by simpa using List.sum_toFinset id hrnd
  have hdisjFin : Disjoint P.toFinset rest.toFinset := by
    rw [Finset.disjoint_right]
    intro d hd
    exact hdisj d (List.mem_toFinset.mp hd)
  have hsumU : ∑ d ∈ P.toFinset ∪ rest.toFinset, d = S := by
    rw [Finset.sum_union hdisjFin, hsumP, hsumR, hsumEq]
  refine ⟨by omega, ?_, P.toFinset ∪ rest.toFinset, ?_, ?_, ?_, hsumU.symm ▸ hmass⟩
  · rw [hsumP]
    intro x hlo hhi
    exact subsetSum_of_testBit hpnd (testBit_of_checkBitsRange hbits hlo hhi)
  · intro d hd
    have hds_mem : d ∈ ds := by
      rcases Finset.mem_union.mp hd with hP | hR
      · exact List.mem_of_elem_eq_true (hPmem d (List.mem_toFinset.mp hP)).1
      · exact (List.mem_filter.mp (hrest ▸ List.mem_toFinset.mp hR)).1
    have h := hdvd d hds_mem
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩
  · rw [← hsumP] at hgreedy
    exact checkGreedy_grow hgreedy hrnd hdisj .start
  · intro d hd
    rw [hsumU]
    exact (hPmem d (List.mem_toFinset.mp hd)).2

private lemma baseSeedR {r : ℕ} (hchk : checkBaseR r = true) :
    23 ≤ ∑ d ∈ seedP.toFinset, d ∧
    Covered seedP.toFinset 23 ((∑ d ∈ seedP.toFinset, d) - 23) ∧
    Extendable 23 79 seedP.toFinset (675 * r) :=
  baseSeedAux hchk

private def checkHoles675 : Bool :=
  strictlyInc smallDivs675 &&
    smallDivs675.all (fun x => 675 % x == 0 && decide (x < 675)) &&
    holes675.all (fun e => decide (e ≤ 22)) &&
    (List.range' 1 22).all (fun x => decide (x ∈ holes675) || (subsetMask smallDivs675).testBit x)

private lemma checkHoles675_ok : checkHoles675 = true := by decide +kernel

private lemma holes675_hmax : ∀ e ∈ holes675, e ≤ 22 := by
  have hc := checkHoles675_ok
  simp only [checkHoles675, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  exact hc.1.2

private lemma smallPseudo675 {n : ℕ} (P : Problem n) (hd : 675 ∣ n)
    (he : sigma 1 n - 2 * n < 23) (hmem : sigma 1 n - 2 * n ∉ holes675) : n.Pseudoperfect := by
  have hc := checkHoles675_ok
  let e := sigma 1 n - 2 * n
  have he₀ : 1 ≤ e := by have := P.abund; omega
  have her : e ∈ List.range' 1 22 := List.mem_range'_1.mpr ⟨he₀, by omega⟩
  simp only [checkHoles675, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq] at hc
  have hbits := (hc.2 e her).resolve_left hmem
  obtain ⟨A, hA, hsum⟩ := subsetSum_of_testBit (strictlyInc_nodup hc.1.1.1) hbits
  refine pseudoperfect_of_excess_subset P.abundant (t := A) ?_ hsum
  intro x hx
  have hxx := hc.1.1.2 x (List.mem_toFinset.mp (hA hx))
  exact Nat.mem_properDivisors.mpr ⟨(Nat.dvd_of_mod_eq_zero hxx.1).trans hd,
    hxx.2.trans_le (Nat.le_of_dvd P.abundant.pos hd)⟩

-- Certified base checks and split tail checks for H4.

private def primesR4 : List ℕ := [43, 47, 53, 59, 61, 67, 71, 73, 79]
private def primesR4a3 : List ℕ := [43, 47, 53, 59, 61, 67]
private def primesR4a4 : List ℕ := [43, 47, 53, 59, 61, 67, 71, 73]

private def primesForA (a : ℕ) : List ℕ :=
  if a = 3 then primesR4a3 else if a = 4 then primesR4a4 else primesR4

private lemma baseR4_ok : primesR4.all checkBaseR = true := by decide +kernel

private def checkABR4 (a b r : ℕ) : Bool :=
  let m0 := 3 ^ a * 5 ^ b
  let T0 := powSum 3 a * powSum 5 b
  scanPow (checkTail 23 bigM23 holes675 22 5 false (r + 2)) r m0 T0 (oddNum 5 (r + 2)) 20 r (r + 1)

private lemma cert_b3 :
    (List.range' 3 20).all (fun a => (primesForA a).all (checkABR4 a 3)) = true := by decide +kernel
private lemma cert_b4_a34 :
    (primesR4a3.all (checkABR4 3 4) && primesR4a4.all (checkABR4 4 4)) = true := by decide +kernel
private lemma cert_b4_a5 : primesR4.all (checkABR4 5 4) = true := by decide +kernel
private lemma cert_b4_a6 : primesR4.all (checkABR4 6 4) = true := by decide +kernel
private lemma cert_b4_a7_22 :
    (List.range' 7 16).all (fun a => primesR4.all (checkABR4 a 4)) = true := by decide +kernel
private lemma cert_b5 :
    (List.range' 3 20).all (fun a => (primesForA a).all (checkABR4 a 5)) = true := by decide +kernel
private lemma cert_b6 :
    (List.range' 3 20).all (fun a => (primesForA a).all (checkABR4 a 6)) = true := by decide +kernel
private lemma cert_b7_14 :
    (List.range' 7 8).all (fun b =>
      (List.range' 3 20).all (fun a => (primesForA a).all (checkABR4 a b))) = true := by
  decide +kernel

private lemma mem_primesR4 {r : ℕ} (hp : r.Prime) (hlo : 43 ≤ r) (hhi : r ≤ 79) :
    r ∈ primesR4 := by
  interval_cases r <;> (try norm_num at hp) <;> decide

private lemma mem_primesForA {a r : ℕ} (hr : r ∈ primesR4)
    (h3 : a = 3 → r ≤ 67) (h4 : a = 4 → r ≤ 73) : r ∈ primesForA a := by
  unfold primesForA
  split_ifs with ha3 ha4
  · have hle := h3 ha3
    simp only [primesR4, primesR4a3, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    omega
  · have hle := h4 ha4
    simp only [primesR4, primesR4a4, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    omega
  · exact hr

private lemma checkABR4_ok {a b r : ℕ} (hr : r ∈ primesR4) (ha3 : 3 ≤ a) (ha22 : a ≤ 22)
    (hb3 : 3 ≤ b) (hb14 : b ≤ 14) (h3 : a = 3 → r ≤ 67) (h4 : a = 4 → r ≤ 73) :
    checkABR4 a b r = true := by
  have ha_mem : a ∈ List.range' 3 20 := List.mem_range'.mpr ⟨a - 3, by omega, by omega⟩
  have hrA : r ∈ primesForA a := mem_primesForA hr h3 h4
  by_cases h_b3 : b = 3
  · subst h_b3
    exact List.all_eq_true.mp (List.all_eq_true.mp cert_b3 a ha_mem) r hrA
  by_cases h_b4 : b = 4
  · subst h_b4
    by_cases h_a3 : a = 3
    · subst h_a3
      have h1 := (Bool.and_eq_true _ _).mp cert_b4_a34 |>.1
      exact List.all_eq_true.mp h1 r (by simpa [primesForA] using hrA)
    by_cases h_a4 : a = 4
    · subst h_a4
      have h2 := (Bool.and_eq_true _ _).mp cert_b4_a34 |>.2
      exact List.all_eq_true.mp h2 r (by simpa [primesForA] using hrA)
    by_cases h_a5 : a = 5
    · subst h_a5
      exact List.all_eq_true.mp cert_b4_a5 r hr
    by_cases h_a6 : a = 6
    · subst h_a6
      exact List.all_eq_true.mp cert_b4_a6 r hr
    · have ha7 : a ∈ List.range' 7 16 := List.mem_range'.mpr ⟨a - 7, by omega, by omega⟩
      exact List.all_eq_true.mp (List.all_eq_true.mp cert_b4_a7_22 a ha7) r hr
  by_cases h_b5 : b = 5
  · subst h_b5
    exact List.all_eq_true.mp (List.all_eq_true.mp cert_b5 a ha_mem) r hrA
  by_cases h_b6 : b = 6
  · subst h_b6
    exact List.all_eq_true.mp (List.all_eq_true.mp cert_b6 a ha_mem) r hrA
  · have hb7 : b ∈ List.range' 7 8 := List.mem_range'.mpr ⟨b - 7, by omega, by omega⟩
    exact List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp cert_b7_14 b hb7) a ha_mem) r hrA

theorem main :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1_H1_R1_H1_R1.H4 := by
  intro n r ps hn _hodd hab hprim hsort hlen hr43 hr79 ha3 ha22 hb3 hb14 hcap3 hcap4 _hbudget
  have hmem_all : ∀ q ∈ 3 :: 5 :: r :: ps, q ∈ n.primeFactors := by
    intro q hq
    rw [← hsort] at hq
    exact (Finset.mem_sort _).mp hq
  have hn0 : n ≠ 0 := (Nat.mem_primeFactors.mp (hmem_all 3 (by simp))).2.2
  have hpr_exp : ∀ q ∈ 3 :: 5 :: r :: ps, q.Prime ∧ 1 ≤ n.factorization q := by
    intro q hq
    obtain ⟨hp, hdvd, _⟩ := Nat.mem_primeFactors.mp (hmem_all q hq)
    exact ⟨hp, hp.factorization_pos_of_dvd hn0 hdvd⟩
  obtain ⟨hr_prime, hr_exp⟩ := hpr_exp r (by simp)
  have hr_mem : r ∈ primesR4 := mem_primesR4 hr_prime hr43 hr79
  have hord := n.primeFactors.sortedLT_sort.pairwise
  rw [hsort] at hord
  rcases List.pairwise_cons.mp hord with ⟨_, hord1⟩
  rcases List.pairwise_cons.mp hord1 with ⟨_, hord2⟩
  rcases List.pairwise_cons.mp hord2 with ⟨hr_lt_ps, hps_sorted⟩
  set a := n.factorization 3
  set b := n.factorization 5
  set e0 := n.factorization r
  have hn_eq : n = 3 ^ a * 5 ^ b * numProd n (r :: ps) := by
    have ht := Nat.prod_factorization_pow_eq_self hn0
    change (n.primeFactors.val.map (fun x => x ^ n.factorization x)).prod = n at ht
    rw [← Finset.sort_eq n.primeFactors (· ≤ ·), hsort, Multiset.map_coe, Multiset.prod_coe] at ht
    have ht' : 3 ^ a * 5 ^ b * numProd n (r :: ps) = n := by
      simpa only [numProd, List.map_cons, List.prod_cons, mul_assoc] using ht
    exact ht'.symm
  have hrest_rps : Rest n (3 ^ a * 5 ^ b) (r :: ps) := by
    refine ⟨List.pairwise_cons.mpr ⟨hr_lt_ps, hps_sorted⟩,
      fun q hq => (hpr_exp q (by simp [hq])).1, ?_,
      fun q hq => (hpr_exp q (by simp [hq])).2, ?_, hn_eq⟩
    · intro q hq
      have hqp := (hpr_exp q (by simp [hq])).1
      have hqgt : 2 < q := by
        rcases List.mem_cons.mp hq with rfl | hqp'
        · omega
        · have := hr_lt_ps q hqp'; omega
      exact hqp.odd_of_ne_two (by omega)
    · intro q hq hdvd
      have hqp := (hpr_exp q (by simp [hq])).1
      have hqgt : 5 < q := by
        rcases List.mem_cons.mp hq with rfl | hqp'
        · omega
        · have := hr_lt_ps q hqp'; omega
      rcases hqp.dvd_mul.mp hdvd with h3 | h5
      · have hq3 := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_three).mp (hqp.dvd_of_dvd_pow h3)
        omega
      · have hq5 := (Nat.prime_dvd_prime_iff_eq hqp (by decide : Nat.Prime 5)).mp
          (hqp.dvd_of_dvd_pow h5)
        omega
  have hrest_ps : Rest n (3 ^ a * 5 ^ b * r ^ e0) ps := hrest_rps.push
  have hps_ne : ps ≠ [] := by
    intro h; rw [h] at hlen; simp at hlen
  have hps_lo : ∀ p ∈ ps, r + 2 ≤ p := hrest_rps.lower_next le_rfl
  have hres : oddNum 5 (r + 2) ≤ numProd n ps := by
    rw [← hlen]
    exact hrest_ps.tailOddNum hps_lo
  have hP : Problem n := ⟨hn, hab, hprim⟩
  have hsig_m0 : sigma 1 (3 ^ a * 5 ^ b) = powSum 3 a * powSum 5 b := by
    have hcop : Nat.Coprime (3 ^ a) (5 ^ b) :=
      ((show Nat.Coprime 3 5 by decide).pow_left a).pow_right b
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, ← powSum_eq_sigma Nat.prime_three,
      ← powSum_eq_sigma (by decide : Nat.Prime 5)]
  have hcert : checkABR4 a b r = true := checkABR4_ok hr_mem ha3 ha22 hb3 hb14 hcap3 hcap4
  have hscan :
      checkTail 23 bigM23 holes675 22 5 false (r + 2)
        (3 ^ a * 5 ^ b * r ^ e0) (sigma 1 (3 ^ a * 5 ^ b * r ^ e0)) = true := by
    have hc : scanPow (checkTail 23 bigM23 holes675 22 5 false (r + 2)) r
        (3 ^ a * 5 ^ b) (sigma 1 (3 ^ a * 5 ^ b)) (oddNum 5 (r + 2)) 20 (r ^ 1) (powSum r 1) = true := by
      rw [hsig_m0]
      simpa [checkABR4, powSum] using hcert
    exact scanPow_sound hP hrest_rps hps_ne hres (e := 1) hr_exp hc
  have hbase_chk : checkBaseR r = true := List.all_eq_true.mp baseR4_ok r hr_mem
  obtain ⟨hCP, hcovP, hext0⟩ := baseSeedR hbase_chk
  have hext1 : Extendable 23 79 seedP.toFinset (675 * r * 3 ^ (a - 3)) :=
    extend_pow (by omega) (by decide) (by decide) hext0 (a - 3)
  have hext2 : Extendable 23 79 seedP.toFinset (675 * r * 3 ^ (a - 3) * 5 ^ (b - 2)) :=
    extend_pow (by omega) (by decide) (by decide) hext1 (b - 2)
  have hext3 : Extendable 23 79 seedP.toFinset (675 * r * 3 ^ (a - 3) * 5 ^ (b - 2) * r ^ (e0 - 1)) :=
    extend_pow (by omega) hr_prime.pos (by omega) hext2 (e0 - 1)
  have hm_eq : 675 * r * 3 ^ (a - 3) * 5 ^ (b - 2) * r ^ (e0 - 1) = 3 ^ a * 5 ^ b * r ^ e0 := by
    have h3a : 3 ^ 3 * 3 ^ (a - 3) = 3 ^ a := by
      rw [← pow_add, Nat.add_sub_of_le ha3]
    have h5b : 5 ^ 2 * 5 ^ (b - 2) = 5 ^ b := by
      rw [← pow_add, Nat.add_sub_of_le (by omega : 2 ≤ b)]
    have hre : r * r ^ (e0 - 1) = r ^ e0 := by
      rw [← pow_succ', Nat.sub_add_cancel hr_exp]
    calc 675 * r * 3 ^ (a - 3) * 5 ^ (b - 2) * r ^ (e0 - 1)
        = (3 ^ 3 * 3 ^ (a - 3)) * (5 ^ 2 * 5 ^ (b - 2)) * (r * r ^ (e0 - 1)) := by ring
      _ = 3 ^ a * 5 ^ b * r ^ e0 := by rw [h3a, h5b, hre]
  have hdense_m : Dense 23 (3 ^ a * 5 ^ b * r ^ e0) :=
    (hm_eq ▸ hext3).dense hCP hcovP
  have htail_res :=
    checkTail_sound (C := 23) (bigM := bigM23) (hmax := 22) (holes := holes675) (done := false)
      (by omega) bigM23_ok holes675_hmax hP hrest_ps (by omega) hps_lo hdense_m
      (fun h => (Bool.false_ne_true h).elim) (by rwa [hlen])
  obtain ⟨hdense_n, hadm⟩ := htail_res
  by_cases hge23 : 23 ≤ sigma 1 n - 2 * n
  · exact hdense_n.toPseudo hP (by omega) hge23
  · have hnot : sigma 1 n - 2 * n ∉ holes675 := hadm.resolve_left hge23
    have h675_dvd : 675 ∣ n := by
      have h1 : 675 ∣ 3 ^ a * 5 ^ b := by
        have h33 : 27 ∣ 3 ^ a := by simpa using Nat.pow_dvd_pow 3 ha3
        have h52 : 25 ∣ 5 ^ b := by simpa using Nat.pow_dvd_pow 5 (show 2 ≤ b by omega)
        exact mul_dvd_mul h33 h52
      exact h1.trans (hrest_rps.m_dvd)
    exact smallPseudo675 hP h675_dvd (by omega) hnot

end OMA.P_Erdos470_R1_H1_R2_H3_R1_H3_R1_H1_R1_H1_R1_H4

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1_H1_R1_H1_R1.H4 :=
  OMA.P_Erdos470_R1_H1_R2_H3_R1_H3_R1_H1_R1_H1_R1_H4.main
