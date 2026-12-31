import OMAReductions.R_arxiv_2604_14639_R3_H4_R1
import Mathlib

-- Credit: @PythonProgrammer77
-- Credit: @Qwert-ly
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1d192999b3e9305dbb948ae89732aa9a00023a60/reductions/arxiv-2604.14639.R3.H4.R1.lean
/-!
# A 53-bit cutoff for the transition range

The fifth power of the divisor count is bounded by a linear function
with only eleven local corrections. The tenth power comparison then
eliminates every m at least 2^53. Below that cutoff Lucas reduces the
gcd to a product over short complete rows. Only sufficiently frequent
vanishings need testing. Split at the parity of m since for odd primes
above m-n the short row then has respectively even or odd last index.
An odd last index permits automatic cancellation when a^l is minus one
modulo p. The geometry, Lucas lemmas and gcd identity are from Qwert-ly.
-/
namespace OMA.R_arxiv_2604_14639_R3_H4_R1_H2_R1

open Finset

set_option maxHeartbeats 2000000 in
private lemma local_bound (p : ℕ) (hp : p.Prime) (e : ℕ) :
  let weight := fun p : ℕ =>
    if p = 2 then 263 else if p = 3 then 39 else if p = 5 then 10 else
    if p = 7 then 5 else if p = 11 ∨ p = 13 then 3 else
    if p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 then 2 else 1
  (e+1)^5 ≤ weight p * p^e := by
  let weight := fun p : ℕ =>
    if p = 2 then 263 else if p = 3 then 39 else if p = 5 then 10 else
    if p = 7 then 5 else if p = 11 ∨ p = 13 then 3 else
    if p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 then 2 else 1
  change (e+1)^5 ≤ weight p * p^e
  by_cases h : 32 ≤ p
  · have h1 : e+1 ≤ 2^e := e.lt_two_pow_self
    refine (Nat.pow_le_pow_left h1 5).trans ?_
    rw [← pow_mul, mul_comm e, pow_mul]
    have hw : weight p = 1 := by simp [weight, show p ≠ 2 by omega, show p ≠ 3 by omega,
      show p ≠ 5 by omega, show p ≠ 7 by omega, show p ≠ 11 by omega, show p ≠ 13 by omega,
      show p ≠ 17 by omega, show p ≠ 19 by omega, show p ≠ 23 by omega, show p ≠ 29 by omega,
      show p ≠ 31 by omega]
    rw [hw, one_mul]
    exact Nat.pow_le_pow_left h e
  have hb : ∀ a : Fin 32, Nat.Prime a.val → ∀ b : Fin 9,
      (b.val+1)^5 ≤ weight a.val * a.val^b.val := by decide +kernel
  by_cases he : e < 9
  · exact hb ⟨p, by omega⟩ hp ⟨e,he⟩
  have h8 : 8 ≤ e := by omega
  clear he
  induction e, h8 using Nat.le_induction with
  | base => exact hb ⟨p, by omega⟩ hp ⟨8, by decide⟩
  | succ e he ih =>
    have h1 := Nat.pow_le_pow_left (by omega : 9*(e+1+1) ≤ 10*(e+1)) 5
    rw [mul_pow, mul_pow] at h1
    apply Nat.le_of_mul_le_mul_left (c := 9^5) _ (by decide)
    have h2 : 10^5 ≤ 9^5*p := by have := hp.two_le; omega
    calc
      _ ≤ 10^5*(e+1)^5 := h1
      _ ≤ (9^5*p)*(weight p*p^e) := Nat.mul_le_mul h2 ih
      _ = _ := by ring

private lemma divisor_bound {u : ℕ} (hu : u ≠ 0) :
    u.divisors.card ^ 5 ≤ 147700800*u := by
  let weight := fun p : ℕ =>
    if p = 2 then 263 else if p = 3 then 39 else if p = 5 then 10 else
    if p = 7 then 5 else if p = 11 ∨ p = 13 then 3 else
    if p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 then 2 else 1
  have hw : (∏ p ∈ u.primeFactors, weight p) ≤ 147700800 := by
    have heq : (∏ p ∈ u.primeFactors with p < 32, weight p) = ∏ p ∈ u.primeFactors, weight p :=
      prod_filter_of_ne fun p _ h => by
        by_contra hn
        apply h
        unfold weight
        split_ifs <;> omega
    rw [← heq]
    have ht : (∏ p ∈ range 32, weight p) = 147700800 := by decide +kernel
    rw [← ht]
    apply prod_le_prod_of_subset_of_one_le'
    · exact fun p h => mem_range.mpr (mem_filter.mp h).2
    · intro p _ _
      unfold weight
      split_ifs <;> decide
  rw [Nat.card_divisors hu, ← prod_pow]
  refine (prod_le_prod' (fun p hp => local_bound p (Nat.prime_of_mem_primeFactors hp)
    (u.factorization p))).trans ?_
  rw [prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hu]
  exact Nat.mul_le_mul_right _ hw

set_option maxHeartbeats 1600000 in
private lemma grow {b : ℕ} (hb : 53 ≤ b) :
    ((b+1)*25)^10 * 147700800^2 ≤ (2^b)^3 := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b hb ih =>
    have h1 := Nat.pow_le_pow_left (by omega : 10*((b+1+1)*25) ≤ 11*((b+1)*25)) 10
    rw [mul_pow 10, mul_pow 11] at h1
    apply Nat.le_of_mul_le_mul_left (c := 10^10) _ (by decide)
    calc
      _ = (10^10*((b+1+1)*25)^10)*147700800^2 := by rw [mul_assoc]
      _ ≤ (11^10*((b+1)*25)^10)*147700800^2 := Nat.mul_le_mul_right _ h1
      _ = 11^10 * (((b+1)*25)^10 * 147700800^2) := by rw [mul_assoc]
      _ ≤ (10^10*8) * (2^b)^3 := Nat.mul_le_mul (by decide) ih
      _ = _ := by rw [pow_succ (2 : ℕ), mul_pow]; ring

set_option maxHeartbeats 2200000 in
private lemma cutoff53 {m n u : ℕ} (h : 2^53 ≤ m) (hm : 13*m < 27*n)
    (hu : 0 < u) (hum : u ≤ m) :
    m^(12*(m.sqrt*u.divisors.card)) ≤ 2^n := by
  let b := Nat.log 2 m
  have hb : 53 ≤ b := Nat.le_log_of_pow_le (by decide) h
  have hw : ((b+1)*25)^10 * 147700800^2 ≤ m^3 :=
    (grow hb).trans (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) _)
  have ht := (divisor_bound hu.ne').trans (Nat.mul_le_mul_left _ hum)
  have hd : u.divisors.card^10 ≤ (147700800*m)^2 := by
    rw [show 10 = 5*2 by decide, pow_mul]
    exact Nat.pow_le_pow_left ht _
  have hs : m.sqrt^10 ≤ m^5 := by
    rw [show 10 = 2*5 by decide, pow_mul]
    exact Nat.pow_le_pow_left (Nat.sqrt_le' _) _
  have hx : ((b+1)*25)*(m.sqrt*u.divisors.card) ≤ m := by
    apply le_of_pow_le_pow_left₀ (by decide : (10 : ℕ) ≠ 0) (Nat.zero_le _)
    rw [mul_pow, mul_pow m.sqrt]
    calc
      _ ≤ ((b+1)*25)^10 * (m^5 * (147700800*m)^2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hs hd)
      _ = (((b+1)*25)^10 * 147700800^2) * m^7 := by ring
      _ ≤ m^3 * m^7 := Nat.mul_le_mul_right _ hw
      _ = m^10 := by ring
  refine (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le _).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  change (b+1)*(12*(m.sqrt*u.divisors.card)) ≤ n
  rw [show ((b+1)*25)*(m.sqrt*u.divisors.card) = 25*((b+1)*(m.sqrt*u.divisors.card)) by ring] at hx
  rw [show (b+1)*(12*(m.sqrt*u.divisors.card)) = 12*((b+1)*(m.sqrt*u.divisors.card)) by ring]
  omega

private lemma geometry {a n : ℕ} (ha : 13 ≤ a) (han : a < n) :
    2*n ≤ 2*n-1+n/a ∧ 13*(2*n-1+n/a) < 27*n := by
  have hq : 1 ≤ n/a := (Nat.le_div_iff_mul_le (by omega : 0 < a)).mpr (by omega)
  have hu := (Nat.mul_le_mul_left (n/a) ha).trans (Nat.div_mul_le_self n a)
  omega

private lemma low_digit {m p i : ℕ} (hp : p.Prime) (hi : i < p) :
    m.choose i ≡ (m%p).choose i [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := m) (k := i)
  simpa only [Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi, Nat.choose_zero_right, mul_one] using h

private lemma short_row {m n p a l : ℕ} (hl : 0 < l) (hp : p.Prime)
    (hn : n < p) (hs : m%p < n) :
    (∑ i ∈ range n, (m.choose i * a^i)^l) ≡
      (∑ i ∈ range (m%p+1), ((m%p).choose i * a^i)^l) [MOD p] := by
  have step : ∀ k ≤ n, (∑ i ∈ range k, (m.choose i * a^i)^l) ≡
      (∑ i ∈ range k, ((m%p).choose i * a^i)^l) [MOD p] := by
    intro k
    induction k with
    | zero => intro _; simp [Nat.ModEq]
    | succ k ih =>
      intro hk
      rw [sum_range_succ, sum_range_succ]
      exact (ih (by omega)).add (((low_digit (m := m) hp (show k < p by omega)).mul_right
        (a^k)).pow l)
  have cut : ∀ k : ℕ, m%p+1 ≤ k →
      (∑ i ∈ range k, ((m%p).choose i * a^i)^l) =
        ∑ i ∈ range (m%p+1), ((m%p).choose i * a^i)^l := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [sum_range_succ, ih, Nat.choose_eq_zero_of_lt (show m%p < k by omega),
        zero_mul, zero_pow hl.ne', add_zero]
  have h := step n le_rfl
  rw [cut n hs] at h
  exact h

private lemma divides_iff {m n p : ℕ} (hp : p.Prime) (hn : n < p) :
    p ∣ m.choose n ↔ m%p < n := by
  rw [(low_digit (m := m) hp hn).dvd_iff (dvd_refl p)]
  constructor
  · intro hd
    by_contra! h
    have hpos := hp.factorization_pos_of_dvd (Nat.choose_pos h).ne' hd
    rw [Nat.factorization_choose_eq_zero_of_lt (Nat.mod_lt m hp.pos)] at hpos
    exact (lt_irrefl _) hpos
  · intro h
    rw [Nat.choose_eq_zero_of_lt h]
    exact dvd_zero _

private lemma loss_eq {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) (N : ℕ) :
    Nat.gcd (∏ p ∈ S, p) N = ∏ p ∈ S with p ∣ N, p := by
  rw [← prod_filter_mul_prod_filter_not S (fun p => p ∣ N) (fun p => p), mul_comm]
  apply Nat.gcd_mul_of_coprime_of_dvd
  · apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    obtain ⟨h, hd⟩ := mem_filter.mp hp
    exact (hs p h).coprime_iff_not_dvd.mpr hd
  · exact prod_primes_dvd _ (fun p h => (hs p (mem_filter.mp h).1).prime)
      (fun _ h => (mem_filter.mp h).2)

def H1 : Prop := ∀ a n l : ℕ, 13 ≤ a → Odd a → a < n → 400 ≤ n →
    4 ≤ l → l < n → l < 16*a →
    let m := 2*n-1+n/a
    (m.Prime → m < 3^((n+a-1)/a)) →
    m < 2^53 → m % 2 = 1 →
    2^n < m^(12*(m.sqrt * (2*l).divisors.card)) →
    let S := (range (m+1)).filter fun p => p.Prime ∧ n < p ∧ m%p < n ∧
      p ∣ ∑ i ∈ range (m%p+1), ((m%p).choose i * a^i)^l
    n < Nat.clog 2 m * (S.card * 6) → (∏ p ∈ S, p)^6 ≤ 2^n

def H2 : Prop := ∀ a n l : ℕ, 13 ≤ a → Odd a → a < n → 400 ≤ n →
    4 ≤ l → l < n → l < 16*a →
    let m := 2*n-1+n/a
    (m.Prime → m < 3^((n+a-1)/a)) →
    m < 2^53 → m % 2 = 0 →
    2^n < m^(12*(m.sqrt * (2*l).divisors.card)) →
    let S := (range (m+1)).filter fun p => p.Prime ∧ n < p ∧ m%p < n ∧
      p ∣ ∑ i ∈ range (m%p+1), ((m%p).choose i * a^i)^l
    n < Nat.clog 2 m * (S.card * 6) → (∏ p ∈ S, p)^6 ≤ 2^n


theorem main : H1 → H2 → OMA.R_arxiv_2604_14639_R3_H4_R1.H2 := by
  intro oddCase evenCase a n l ha ho han hn hl hln hla
  intro m hprime _ hcost
  have hm : 2*n ≤ m ∧ 13*m < 27*n := geometry ha han
  have hsmall : m < 2^53 := by
    by_contra! h
    exact (not_lt_of_ge (cutoff53 (u := 2*l) h hm.2 (by omega) (by omega))) hcost
  let S := (range (m+1)).filter fun p => p.Prime ∧ n < p ∧ m%p < n ∧
      p ∣ ∑ i ∈ range (m%p+1), ((m%p).choose i * a^i)^l
  let B := (range (m+1)).filter fun p => p.Prime ∧ n < p ∧ p ∣ m.choose n
  let N := ∑ i ∈ range n, (m.choose i * a^i)^l
  change (Nat.gcd (∏ p ∈ B, p) N)^6 ≤ 2^n
  have hp : ∀ p ∈ B, Nat.Prime p := fun p h => (mem_filter.mp h).2.1
  have eq : (B.filter fun p => p ∣ N) = S := by
    ext p
    simp only [B, S, N, mem_filter]
    constructor
    · rintro ⟨⟨hr,hp',hnp,hd⟩,hv⟩
      have hs := (divides_iff hp' hnp).mp hd
      exact ⟨hr,hp',hnp,hs,((short_row (a := a) (l := l) (by omega) hp' hnp hs).dvd_iff
        (dvd_refl p)).mp hv⟩
    · rintro ⟨hr,hp',hnp,hs,hv⟩
      exact ⟨⟨hr,hp',hnp,(divides_iff hp' hnp).mpr hs⟩,
        ((short_row (a := a) (l := l) (by omega) hp' hnp hs).dvd_iff (dvd_refl p)).mpr hv⟩
  rw [loss_eq hp, eq]
  by_cases hc : n < Nat.clog 2 m * (S.card * 6)
  · rcases Nat.mod_two_eq_zero_or_one m with h|h
    · exact evenCase a n l ha ho han hn hl hln hla hprime hsmall h hcost hc
    · exact oddCase a n l ha ho han hn hl hln hla hprime hsmall h hcost hc
  have hprod : (∏ p ∈ S, p) ≤ m ^ S.card :=
    prod_le_pow_card S (fun p => p) m fun p h => by
      have ht := mem_range.mp (mem_filter.mp h).1
      exact Nat.lt_succ_iff.mp ht
  refine (Nat.pow_le_pow_left hprod 6).trans ?_
  rw [← pow_mul]
  refine (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) m) _).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (le_of_not_gt hc)

end OMA.R_arxiv_2604_14639_R3_H4_R1_H2_R1
