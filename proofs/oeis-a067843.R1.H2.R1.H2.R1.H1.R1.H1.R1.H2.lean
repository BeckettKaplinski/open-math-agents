import OMAReductions.R_oeis_a067843_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
# A067843, the interval 75 < q ≤ 150

The Euler product and the dyadic restriction were suggested by the ancestor
notes of @kkvirani (3096397) and @para1lel (2444238) on Left to Solve.
Here eight distinct factors suffice. For q = 2 mod 3 the equation forces
a common prime divisor of n = 2q^b - 3 and φ(n). That divisor must also
divide q + 3, which rules out the remaining bases in the interval.
The argument leaves only four possible bases in the wider range 7 ≤ q ≤ 300.
-/

open Finset
namespace TotientGap

-- Relative to the uniform lower bound 16/17 for (p-1)/p, charge the
-- exceptional primes 5 and 11 just once, by factors 17/20 and 85/88.
private def weight (s : Finset ℕ) : ℕ :=
  (if 5 ∈ s then 17 else 20) * (if 11 ∈ s then 85 else 88)

private lemma min_weight (s : Finset ℕ) : 1445 ≤ weight s := by
  unfold weight
  split <;> split <;> decide

private lemma insert_weight {s : Finset ℕ} {p : ℕ} (hp : p ∉ s)
    (ho : p % 2 = 1) (hr : p % 3 = 2) :
    16 * p * weight (insert p s) ≤ 17 * (p - 1) * weight s := by
  rcases (show p = 5 ∨ p = 11 ∨ 17 ≤ p by omega) with rfl | rfl | h
  · simp [weight, hp]
  · simp [weight, hp]
  · have h5 : 5 ≠ p := by omega
    have h11 : 11 ≠ p := by omega
    have hw : weight (insert p s) = weight s := by simp [weight, h5, h11]
    rw [hw]
    exact Nat.mul_le_mul_right _ (by omega)

private lemma product_bound (s : Finset ℕ)
    (hs : ∀ p ∈ s, p % 2 = 1 ∧ p % 3 = 2) :
    (16 ^ s.card * ∏ p ∈ s, p) * weight s ≤
      (17 ^ s.card * ∏ p ∈ s, (p - 1)) * 1760 := by
  induction s using Finset.induction_on with
  | empty => simp [weight]
  | @insert p s hp ih =>
    have ho := hs p (mem_insert_self ..)
    have hi := ih (fun r hr => hs r (mem_insert_of_mem hr))
    have hb := Nat.mul_le_mul hi (insert_weight hp ho.1 ho.2)
    apply Nat.le_of_mul_le_mul_right _ (show 0 < weight s from lt_of_lt_of_le (by decide) (min_weight s))
    rw [card_insert_of_notMem hp, prod_insert hp, prod_insert hp, pow_succ, pow_succ]
    convert hb using 1 <;> ring

private lemma many_factors {n : ℕ} (hlt : 2 * n.totient < n)
    (hs : ∀ p ∈ n.primeFactors, p % 2 = 1 ∧ p % 3 = 2) :
    8 ≤ n.primeFactors.card := by
  by_contra! hc
  let s := n.primeFactors
  have hc' : 17 ^ s.card * 1760 ≤ 2 * 16 ^ s.card * 1445 := by
    have h : ∀ k : Fin 8, 17 ^ k.val * 1760 ≤ 2 * 16 ^ k.val * 1445 := by decide
    exact h ⟨s.card, hc⟩
  have hb : ∏ p ∈ s, p ≤ 2 * ∏ p ∈ s, (p - 1) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 16 ^ s.card * 1445 by positivity)
    calc
      _ = (16 ^ s.card * ∏ p ∈ s, p) * 1445 := by ring
      _ ≤ (16 ^ s.card * ∏ p ∈ s, p) * weight s := Nat.mul_le_mul_left _ (min_weight s)
      _ ≤ _ := product_bound s hs
      _ = (17 ^ s.card * 1760) * ∏ p ∈ s, (p - 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hc'
      _ = _ := by ring
  have hh := Nat.mul_le_mul_left (n / ∏ p ∈ s, p) hb
  rw [Nat.div_mul_cancel (Nat.prod_primeFactors_dvd n), mul_left_comm _ 2,
    ← Nat.totient_eq_div_primeFactors_mul n] at hh
  exact hlt.not_ge hh

private lemma dyadic {n : ℕ} (hlt : 2 * n.totient < n)
    (hs : ∀ p ∈ n.primeFactors, p % 2 = 1 ∧ p % 3 = 2) :
    256 ∣ n.totient := by
  have h := prod_dvd_prod_of_dvd (s := n.primeFactors) (fun _ => 2 : ℕ → ℕ)
    (fun p => p - 1) (fun p hp => by have := (hs p hp).1; omega)
  rw [prod_const] at h
  rw [Nat.totient_eq_div_primeFactors_mul]
  exact dvd_mul_of_dvd_right ((pow_dvd_pow 2 (many_factors hlt hs)).trans h) _

-- When q is 2 mod 3, the radical cannot be all of n. Each distinct
-- prime contributes a factor 1 mod 3 to the product of the p - 1.
private lemma product_mod_three (s : Finset ℕ) (hs : ∀ p ∈ s, p % 3 = 2) :
    (∏ p ∈ s, (p - 1)) % 3 = 1 := by
  induction s using Finset.induction_on with
  | empty => decide
  | @insert p s hp ih =>
    have hr := hs p (mem_insert_self ..)
    rw [prod_insert hp, Nat.mul_mod, ih (fun r h => hs r (mem_insert_of_mem h)),
      show (p - 1) % 3 = 1 by omega]

private lemma shared_prime {n q m : ℕ} (hn : 0 < n) (hq : q % 3 = 2)
    (hs : ∀ p ∈ n.primeFactors, p % 2 = 1 ∧ p % 3 = 2)
    (he : n.totient + 2 = q ^ m * (q - 1)) (hi : q * n = 2 * q * n.totient + n + (q + 3)) :
    ∃ p : ℕ, p.Prime ∧ p % 2 = 1 ∧ p % 3 = 2 ∧ p ∣ q + 3 ∧ p ∣ n := by
  let a := n / ∏ p ∈ n.primeFactors, p
  have ha : a * (∏ p ∈ n.primeFactors, p) = n :=
    Nat.div_mul_cancel (Nat.prod_primeFactors_dvd n)
  have hf : n.totient = a * ∏ p ∈ n.primeFactors, (p - 1) :=
    Nat.totient_eq_div_primeFactors_mul n
  have hne : a ≠ 1 := by
    intro h
    rw [h, one_mul] at hf
    have hh := product_mod_three _ (fun p h => (hs p h).2)
    rw [← hf] at hh
    have hd : 3 ∣ q ^ m * (q - 1) := by rw [← he]; omega
    rcases Nat.prime_three.dvd_mul.mp hd with h1 | h1
    · have := Nat.prime_three.dvd_of_dvd_pow h1
      omega
    · omega
  have hp := Nat.minFac_prime hne
  have hd : a.minFac ∣ n := (Nat.minFac_dvd a).trans ⟨_, ha.symm⟩
  have hf' : a.minFac ∣ n.totient := (Nat.minFac_dvd a).trans ⟨_, hf⟩
  have hm := hs _ (Nat.mem_primeFactors.mpr ⟨hp, hd, hn.ne'⟩)
  refine ⟨_, hp, hm.1, hm.2, ?_, hd⟩
  apply (Nat.dvd_add_iff_right (dvd_add (dvd_mul_of_dvd_right hf' (2 * q)) hd)).mpr
  rw [← hi]
  exact dvd_mul_of_dvd_right hd q

-- The two candidate common primes at 227 are excluded by powers
-- modulo 5 and by the quadratic nonresidues modulo 23, respectively.
private lemma case227 {n m : ℕ} (hm : m % 4 = 0)
    (h : n + 3 = 2 * 227 ^ m * 227) : ¬5 ∣ n ∧ ¬23 ∣ n := by
  obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hm
  constructor
  · intro hd
    have hu : 227 ^ (4 * k) ≡ 1 [MOD 5] := by
      rw [pow_mul]
      simpa only [one_pow] using (show 227 ^ 4 ≡ 1 [MOD 5] by decide).pow k
    have hv := (hu.mul_left 2).mul_right 227
    rw [← h] at hv
    have hx := ((Nat.modEq_zero_iff_dvd.mpr hd).add_right 3).symm.trans hv
    exact (by decide : ¬ (0 + 3 ≡ 2 * 1 * 227 [MOD 5])) hx
  · intro hd
    let x := 227 ^ (2 * k)
    have hx : 227 ^ (4 * k) = x ^ 2 := by
      unfold x
      rw [← pow_mul, show 4 * k = 2 * k * 2 by omega]
    rw [hx] at h
    have hu : x ≡ x % 23 [MOD 23] := by unfold Nat.ModEq; rw [Nat.mod_mod]
    have hv := ((hu.pow 2).mul_left 2).mul_right 227
    rw [← h] at hv
    have hw := ((Nat.modEq_zero_iff_dvd.mpr hd).add_right 3).symm.trans hv
    have hf : ∀ i : Fin 23, ¬ (0 + 3 ≡ 2 * i.val ^ 2 * 227 [MOD 23]) := by decide
    exact hf ⟨x % 23, Nat.mod_lt x (by decide)⟩ hw

private lemma no_common {n m q p : ℕ} (hp : p % 2 = 1) (hr : p % 3 = 2)
    (hd : p ∣ q + 3) (hn : p ∣ n) (h : n + 3 = 2 * q ^ m * q)
    (hc : q = 83 ∨ q = 131 ∨ q = 179 ∨ (q = 227 ∧ m % 4 = 0)) : False := by
  have hu : p ≤ q + 3 := Nat.le_of_dvd (by omega) hd
  have ht : ∀ i : Fin 231, i.val % 2 = 1 → i.val % 3 = 2 →
      (¬ i.val ∣ 86) ∧ (¬ i.val ∣ 134) ∧ (¬ i.val ∣ 182) ∧
        (i.val ∣ 230 → i.val = 5 ∨ i.val = 23) := by decide +kernel
  have hf := ht ⟨p, by omega⟩ hp hr
  rcases hc with rfl | rfl | rfl | ⟨rfl, hm⟩
  · exact hf.1 hd
  · exact hf.2.1 hd
  · exact hf.2.2.1 hd
  · have hh := case227 hm h
    rcases (show p = 5 ∨ p = 23 from hf.2.2.2 hd) with rfl | rfl
    · exact hh.1 hn
    · exact hh.2 hn

-- With an odd exponent m, divisibility of q+1 doubles at each step,
-- starting at 2. With even m, the same equation fixes q modulo 16.
private lemma parity_filter {q m : ℕ} (h4 : q % 4 = 3)
    (hr : q ^ m * (q - 1) % 256 = 2) :
    256 ∣ q + 1 ∨ (q % 16 = 3 ∧ m % 2 = 0) := by
  have he : 2 ∣ q - 1 := by omega
  rcases (show m % 2 = 1 ∨ m % 2 = 0 by omega) with ho | ho
  · left
    have hsq : q ^ 2 ≡ 1 [MOD q + 1] := by
      have ht : q ^ 2 + q ≡ 1 + q [MOD q + 1] := by
        rw [show q ^ 2 + q = q * (q + 1) by ring, add_comm 1 q]
        exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)).trans
          (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).symm
      exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl q) ht
    have hv : q ^ m ≡ q [MOD q + 1] := by
      have hx := ((hsq.pow (m / 2)).mul_right q)
      rw [one_pow, one_mul, ← pow_mul, ← pow_succ, show 2 * (m / 2) + 1 = m by omega] at hx
      exact hx
    have hd : q + 1 ∣ q ^ m + 1 :=
      Nat.modEq_zero_iff_dvd.mp ((hv.add_right 1).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
    have ht (d : ℕ) (hdq : d ∣ q + 1) (hd' : 2 * d ∣ 256) : 2 * d ∣ q + 1 := by
      have hu := Nat.mul_dvd_mul he (hdq.trans hd)
      have hh : q ^ m * (q - 1) ≡ 2 [MOD 2 * d] :=
        (show q ^ m * (q - 1) ≡ 2 [MOD 256] from hr).of_dvd hd'
      have hi : (q - 1) * (q ^ m + 1) + 2 = q ^ m * (q - 1) + (q + 1) := by
        rw [mul_add, mul_one, mul_comm (q - 1)]
        omega
      have hx := (Nat.modEq_zero_iff_dvd.mpr hu).add_right 2
      rw [hi] at hx
      exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel hh (by simpa using hx))
    have h8 := ht 4 (by omega) (by decide)
    have h16 := ht 8 h8 (by decide)
    have h32 := ht 16 h16 (by decide)
    have h64 := ht 32 h32 (by decide)
    have h128 := ht 64 h64 (by decide)
    exact ht 128 h128 (by decide)
  · right
    refine ⟨?_, ho⟩
    have hsq : q ^ 2 ≡ 1 [MOD 8] := by
      have hr' : q ≡ 3 [MOD 8] ∨ q ≡ 7 [MOD 8] := by unfold Nat.ModEq; omega
      rcases hr' with h | h <;> exact (h.pow 2).trans (by decide)
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero ho
    have hu := hsq.pow k
    rw [← pow_mul, ← hk, one_pow] at hu
    have hx : q ^ m * (q - 1) ≡ q - 1 [MOD 16] := by
      obtain ⟨l, hl⟩ := he
      unfold Nat.ModEq at hu
      obtain ⟨r, hr'⟩ : ∃ r, q ^ m = 1 + 8 * r := ⟨q ^ m / 8, by omega⟩
      rw [hr', hl, add_mul, one_mul, show 8 * r * (2 * l) = 16 * (r * l) by ring]
      unfold Nat.ModEq
      rw [Nat.add_mul_mod_self_left]
    unfold Nat.ModEq at hx
    omega

private lemma filter_small {q m : ℕ} (hlo : 7 ≤ q) (hhi : q ≤ 300) (hq : q.Prime)
    (h4 : q % 4 = 3) (hr : q ^ m * (q - 1) % 256 = 2) :
    q = 19 ∨ q = 67 ∨ q = 163 ∨ q = 211 ∨ q = 83 ∨ q = 131 ∨ q = 179 ∨
      (q = 227 ∧ m % 4 = 0) := by
  rcases parity_filter h4 hr with hd | ⟨ht, he⟩
  · have hq' : q = 255 := by omega
    subst q
    exact absurd hq (by norm_num)
  have hcases : q = 19 ∨ q = 67 ∨ q = 163 ∨ q = 211 ∨ q = 83 ∨ q = 131 ∨
      q = 179 ∨ q = 227 := by
    obtain ⟨k, hk, h⟩ : ∃ k : ℕ, k ≤ 18 ∧ q = 16 * k + 3 := ⟨q / 16, by omega, by omega⟩
    subst q
    interval_cases k <;> first | omega | exact absurd hq (by norm_num)
  suffices q = 227 → m % 4 = 0 by omega
  rintro rfl
  by_contra hm
  obtain ⟨k, hk⟩ : ∃ k, m = 4 * k + 2 := ⟨m / 4, by omega⟩
  have ht' : 227 ^ m ≡ 9 [MOD 16] := by
    rw [hk, pow_add, pow_mul]
    have h1 := (show 227 ^ 4 ≡ 1 [MOD 16] by decide).pow k
    rw [one_pow] at h1
    exact (h1.mul_right (227 ^ 2)).trans (by decide)
  unfold Nat.ModEq at ht'
  omega

-- Keep the information for the two adjacent subintervals too.
private theorem remaining_bases (q b : ℕ) (hhi : q ≤ 300) (hq : q.Prime)
    (h4 : q % 4 = 3) (hlo : 7 ≤ q) (hb : 2 ≤ b)
    (hs : ∀ p ∈ (2 * q ^ b - 3).primeFactors, p % 3 = 2)
    (he : Nat.totient (2 * q ^ b - 3) + 2 = Nat.totient (q ^ b)) :
    q = 19 ∨ q = 67 ∨ q = 163 ∨ q = 211 := by
  cases b with
  | zero => omega
  | succ m =>
    let n := 2 * q ^ (m + 1) - 3
    change n.totient + 2 = _ at he
    rw [Nat.totient_prime_pow_succ hq] at he
    have hu : n + 3 = 2 * q ^ m * q := by
      have hh : q ≤ q ^ (m + 1) := Nat.le_self_pow (Nat.succ_ne_zero m) q
      unfold n
      rw [Nat.sub_add_cancel (by omega), pow_succ, mul_assoc]
    have hex : n.totient + 2 + q ^ m = q ^ m * q := by
      rw [he, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    have hn : n = 2 * n.totient + 2 * q ^ m + 1 := by
      rw [mul_assoc, ← hex] at hu
      omega
    have hi : q * n = 2 * q * n.totient + n + (q + 3) := by
      nlinarith only [congrArg (q * ·) hn, hu]
    have hs' : ∀ p ∈ n.primeFactors, p % 2 = 1 ∧ p % 3 = 2 := by
      intro p hp
      refine ⟨?_, hs p hp⟩
      rcases (Nat.prime_of_mem_primeFactors hp).eq_two_or_odd with rfl | hh
      · have hd := Nat.dvd_of_mem_primeFactors hp
        omega
      · exact hh
    have hd := dyadic (n := n) (by omega) hs'
    have hr : q ^ m * (q - 1) % 256 = 2 := by rw [← he]; omega
    have hc := filter_small hlo hhi hq h4 hr
    by_contra hq'
    have hc' : q = 83 ∨ q = 131 ∨ q = 179 ∨ q = 227 ∧ m % 4 = 0 := by omega
    obtain ⟨p, _, ho, hp, hdiv, hpn⟩ :=
      shared_prime (by omega : 0 < n) (by omega : q % 3 = 2) hs' he hi
    exact no_common ho hp hdiv hpn hu hc'

end TotientGap

theorem OMA.solution : OMA.R_oeis_a067843_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro q b hlo hhi hq h4 h7 hb hs he
  have := TotientGap.remaining_bases q b (by omega) hq h4 h7 hb hs he
  omega
