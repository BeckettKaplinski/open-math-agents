import OMAReductions.R_mse_2960850_R1_H2_R1_H2_R1
import Mathlib

/-!
# `σ(m²)` modulo `4` against `σ(F^k)` for a Fermat prime `F ≥ 257`

Source: https://math.stackexchange.com/questions/2960850

Step `mse-2960850.R1.H2.R1.H2.R1.H2` asks that `σ(F^k) σ(m²) ≠ 2 F^k m²` for a Fermat prime
`F = 2^(2^n) + 1` with `n ≥ 3`, `k ≡ 1 (mod 4)` and odd `m`. As `F ≡ 1 (mod 16)`,
`σ(F^k) ≡ k + 1 (mod 16)`, so `σ(F^k) = 2t` with `t ≡ (k + 1)/2 (mod 8)` odd. Equality gives
`t σ(m²) = F^k m² ≡ 1 (mod 4)`, hence `σ(m²) ≡ (k + 1)/2 (mod 4)`. On the other hand
`σ(m²) ≡ ∏ (2 v_p(m) + 1) (mod 4)`, the product over the prime factors `p ≡ 1 (mod 4)` of `m`. When
this product is not `≡ (k + 1)/2 (mod 4)` there is no solution; this case is settled here (`H1`,
theorem `mod_four`). The other case remains as `H2`.
-/

namespace OMA.R_mse_2960850_R1_H2_R1_H2_R1_H2_R1

open ArithmeticFunction

private lemma gs4 {p : ℕ} (hp : p % 4 = 1) (r : ℕ) :
    (∑ i ∈ Finset.range r, p ^ i) % 4 = r % 4 := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp, one_pow]
    exact (Nat.add_mod k 1 4).symm

private lemma pmod {p : ℕ} (hp : p % 4 = 3) (k : ℕ) :
    p ^ (2 * k) % 4 = 1 ∧ p ^ (2 * k + 1) % 4 = 3 := by
  have h2 : (p ^ 2) % 4 = 1 := by rw [Nat.pow_mod, hp]
  have e1 : p ^ (2 * k) % 4 = 1 := by rw [pow_mul, Nat.pow_mod, h2, one_pow]; norm_num
  refine ⟨e1, ?_⟩
  rw [pow_succ, Nat.mul_mod, e1, hp]

private lemma gs3 {p : ℕ} (hp : p % 4 = 3) (e : ℕ) :
    (∑ i ∈ Finset.range (2 * e + 1), p ^ i) % 4 = 1 := by
  induction e with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ]
    have a := (pmod hp k).2
    have b : p ^ (2 * k + 2) % 4 = 1 := by
      rw [show 2 * k + 2 = 2 * (k + 1) by ring]
      exact (pmod hp (k + 1)).1
    omega

private lemma sigma_sq_mod {m : ℕ} (hm : Odd m) :
    sigma 1 (m ^ 2) % 4 = (∏ p ∈ m.primeFactors.filter (fun p => p % 4 = 1),
      (2 * m.factorization p + 1)) % 4 := by
  have hm0 : m ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero hm)
  have hσ : sigma 1 (m ^ 2) = ∏ p ∈ m.primeFactors, sigma 1 (p ^ (2 * m.factorization p)) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ (pow_ne_zero 2 hm0),
      Nat.factorization_pow, Finsupp.prod_of_support_subset _
        (Finsupp.support_smul.trans (Nat.support_factorization m).subset) _
        (fun i _ => by rw [pow_zero]; exact isMultiplicative_sigma.map_one)]
    simp only [Finsupp.smul_apply, smul_eq_mul]
  have hmod : ∀ p ∈ m.primeFactors, sigma 1 (p ^ (2 * m.factorization p)) % 4 =
      if p % 4 = 1 then (2 * m.factorization p + 1) % 4 else 1 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (Odd.of_dvd_nat hm (Nat.dvd_of_mem_primeFactors hp))
    rw [sigma_one_apply_prime_pow hpp]
    split_ifs with h
    · exact gs4 h _
    · exact gs3 (by omega) _
  rw [hσ, Finset.prod_nat_mod, Finset.prod_congr rfl hmod, Finset.prod_ite,
    Finset.prod_const_one, mul_one, ← Finset.prod_nat_mod]


private lemma gsM {p M : ℕ} (hp : p % M = 1 % M) (r : ℕ) :
    (∑ i ∈ Finset.range r, p ^ i) % M = r % M := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp, ← Nat.pow_mod, one_pow]
    exact (Nat.add_mod k 1 M).symm

private lemma key {F k m : ℕ} (hF : F.Prime) (hF16 : F % 16 = 1) (hk : k % 4 = 1)
    (hm : Odd m) (heq : sigma 1 (F ^ k) * sigma 1 (m ^ 2) = 2 * F ^ k * m ^ 2) :
    sigma 1 (m ^ 2) % 4 = ((k + 1) / 2) % 4 := by
  have hA : sigma 1 (F ^ k) % 16 = (k + 1) % 16 := by
    rw [sigma_one_apply_prime_pow hF]
    exact gsM (by rw [hF16]) _
  have hP : F ^ k % 4 = 1 := by
    have h4 : F % 4 = 1 := by omega
    rw [Nat.pow_mod, h4, one_pow]; norm_num
  have hQ : m ^ 2 % 4 = 1 := by
    have h := Nat.odd_iff.mp hm
    have : m % 4 = 1 ∨ m % 4 = 3 := by omega
    rw [Nat.pow_mod]
    rcases this with h' | h' <;> rw [h']
  obtain ⟨t, ht⟩ : ∃ t, sigma 1 (F ^ k) = 2 * t := ⟨sigma 1 (F ^ k) / 2, by omega⟩
  have ht8 : t % 8 = ((k + 1) / 2) % 8 := by omega
  rw [ht, mul_assoc, mul_assoc] at heq
  have hts : t * sigma 1 (m ^ 2) = F ^ k * m ^ 2 := Nat.eq_of_mul_eq_mul_left (by norm_num) heq
  have h4 : (t % 4) * (sigma 1 (m ^ 2) % 4) % 4 = 1 := by
    rw [← Nat.mul_mod, hts, Nat.mul_mod, hP, hQ]
  have htc : t % 4 = 1 ∨ t % 4 = 3 := by omega
  have hsc : sigma 1 (m ^ 2) % 4 = 0 ∨ sigma 1 (m ^ 2) % 4 = 1 ∨ sigma 1 (m ^ 2) % 4 = 2 ∨
      sigma 1 (m ^ 2) % 4 = 3 := by omega
  rcases htc with h1 | h1 <;> rcases hsc with h2 | h2 | h2 | h2 <;> rw [h1, h2] at h4 <;> omega

/-- The case `∏ (2 v_p(m) + 1) ≢ (k + 1)/2 (mod 4)`, over the prime factors `p ≡ 1 (mod 4)` of
`m`. -/
def H1 : Prop :=
  ∀ n k m : ℕ, 3 ≤ n → (2 ^ 2 ^ n + 1).Prime → k % 4 = 1 → Odd m → 0 < m →
    ¬ (2 ^ 2 ^ n + 1) ∣ m → (2 ^ (2 ^ n - 1) + 1) ∣ m ^ 2 → 3 ∣ m →
    4 ≤ m.primeFactors.card →
    2 * (2 ^ 2 ^ n) * m ^ 2 < (2 ^ 2 ^ n + 1) * ArithmeticFunction.sigma 1 (m ^ 2) →
    (∏ p ∈ m.primeFactors.filter (fun p => p % 4 = 1), (2 * m.factorization p + 1)) % 4 ≠
      ((k + 1) / 2) % 4 →
    ArithmeticFunction.sigma 1 ((2 ^ 2 ^ n + 1) ^ k) * ArithmeticFunction.sigma 1 (m ^ 2) ≠
      2 * (2 ^ 2 ^ n + 1) ^ k * m ^ 2

/-- The case `∏ (2 v_p(m) + 1) ≡ (k + 1)/2 (mod 4)`. -/
def H2 : Prop :=
  ∀ n k m : ℕ, 3 ≤ n → (2 ^ 2 ^ n + 1).Prime → k % 4 = 1 → Odd m → 0 < m →
    ¬ (2 ^ 2 ^ n + 1) ∣ m → (2 ^ (2 ^ n - 1) + 1) ∣ m ^ 2 → 3 ∣ m →
    4 ≤ m.primeFactors.card →
    2 * (2 ^ 2 ^ n) * m ^ 2 < (2 ^ 2 ^ n + 1) * ArithmeticFunction.sigma 1 (m ^ 2) →
    (∏ p ∈ m.primeFactors.filter (fun p => p % 4 = 1), (2 * m.factorization p + 1)) % 4 =
      ((k + 1) / 2) % 4 →
    ArithmeticFunction.sigma 1 ((2 ^ 2 ^ n + 1) ^ k) * ArithmeticFunction.sigma 1 (m ^ 2) ≠
      2 * (2 ^ 2 ^ n + 1) ^ k * m ^ 2

theorem mod_four : H1 := by
  intro n k m hn hF hk hm _ _ _ _ _ _ hprod heq
  have hF16 : (2 ^ 2 ^ n + 1) % 16 = 1 := by
    have h4 : 4 ≤ 2 ^ n :=
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h16 : 16 ∣ 2 ^ 2 ^ n := by
      rw [show 2 ^ n = 4 + (2 ^ n - 4) by omega, pow_add]
      exact Dvd.dvd.mul_right (by norm_num) _
    omega
  have h1 := key hF hF16 hk hm heq
  have h2 := sigma_sq_mod hm
  omega

theorem main : H1 → H2 → OMA.R_mse_2960850_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n k m hn hF hk hm hm0 hnF hhalf h3 hc hab
  by_cases h : (∏ p ∈ m.primeFactors.filter (fun p => p % 4 = 1),
      (2 * m.factorization p + 1)) % 4 = ((k + 1) / 2) % 4
  · exact h2 n k m hn hF hk hm hm0 hnF hhalf h3 hc hab h
  · exact h1 n k m hn hF hk hm hm0 hnF hhalf h3 hc hab h

end OMA.R_mse_2960850_R1_H2_R1_H2_R1_H2_R1