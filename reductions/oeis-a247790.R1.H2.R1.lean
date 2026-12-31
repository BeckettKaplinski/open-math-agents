import OMAReductions.R_oeis_a247790_R1
import Mathlib

/-!
# `σ(n²)` modulo `4`

Source: https://oeis.org/A247790

Step `oeis-a247790.R1.H2` assumes `σ(n²) = r^e` with `r` odd and `e` even, so
`σ(n²) ≡ 1 (mod 4)`. On the other hand `σ(n²) = ∏ σ(q^(2 v_q(n)))` for odd `n`, and
`σ(q^(2k)) = 1 + q + ⋯ + q^(2k)` is `≡ 2k + 1 (mod 4)` for `q ≡ 1 (mod 4)` and `≡ 1 (mod 4)`
for `q ≡ 3 (mod 4)`. So `σ(n²) ≡ ∏ (2 v_q(n) + 1) (mod 4)`, the product over the prime factors
`q ≡ 1 (mod 4)` of `n`. When this product is `≡ 3 (mod 4)` the hypotheses are contradictory;
this case is settled here (`H1`, theorem `mod_four`). The other case remains as `H2`.
-/

namespace OMA.R_oeis_a247790_R1_H2_R1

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

private lemma sigma_sq_mod {n : ℕ} (hs : Odd n) :
    sigma 1 (n ^ 2) % 4 = (∏ p ∈ n.primeFactors.filter (fun p => p % 4 = 1),
      (2 * n.factorization p + 1)) % 4 := by
  have hs0 : n ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero hs)
  have hσ : sigma 1 (n ^ 2) = ∏ p ∈ n.primeFactors, sigma 1 (p ^ (2 * n.factorization p)) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ (pow_ne_zero 2 hs0),
      Nat.factorization_pow, Finsupp.prod_of_support_subset _
        (Finsupp.support_smul.trans (Nat.support_factorization n).subset) _
        (fun i _ => by rw [pow_zero]; exact isMultiplicative_sigma.map_one)]
    simp only [Finsupp.smul_apply, smul_eq_mul]
  have hmod : ∀ p ∈ n.primeFactors, sigma 1 (p ^ (2 * n.factorization p)) % 4 =
      if p % 4 = 1 then (2 * n.factorization p + 1) % 4 else 1 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (Odd.of_dvd_nat hs (Nat.dvd_of_mem_primeFactors hp))
    rw [sigma_one_apply_prime_pow hpp]
    split_ifs with h
    · exact gs4 h _
    · exact gs3 (by omega) _
  rw [hσ, Finset.prod_nat_mod, Finset.prod_congr rfl hmod, Finset.prod_ite,
    Finset.prod_const_one, mul_one, ← Finset.prod_nat_mod]

/-- The case `∏ (2 v_q(n) + 1) ≡ 3 (mod 4)`, over the prime factors `q ≡ 1 (mod 4)` of `n`. -/
def H1 : Prop :=
  ∀ p n r e : ℕ, p.Prime → Odd n → 1 < n → ¬ IsPrimePow n → r.Prime → Odd r →
    Even e → 2 * p - 1 = n ^ 2 → ArithmeticFunction.sigma 1 (n ^ 2) = r ^ e →
    (∏ q ∈ n.primeFactors.filter (fun q => q % 4 = 1), (2 * n.factorization q + 1)) % 4 = 3 →
    ¬ (ArithmeticFunction.sigma 1 (r ^ e)).Prime

/-- The case `∏ (2 v_q(n) + 1) ≢ 3 (mod 4)`. -/
def H2 : Prop :=
  ∀ p n r e : ℕ, p.Prime → Odd n → 1 < n → ¬ IsPrimePow n → r.Prime → Odd r →
    Even e → 2 * p - 1 = n ^ 2 → ArithmeticFunction.sigma 1 (n ^ 2) = r ^ e →
    (∏ q ∈ n.primeFactors.filter (fun q => q % 4 = 1), (2 * n.factorization q + 1)) % 4 ≠ 3 →
    ¬ (ArithmeticFunction.sigma 1 (r ^ e)).Prime

theorem mod_four : H1 := by
  intro p n r e _ hn _ _ _ hr he _ hσ hprod _
  have h4 := sigma_sq_mod hn
  rw [hprod, hσ] at h4
  have hr2 : r ^ 2 % 4 = 1 := by
    have h := Nat.odd_iff.mp hr
    have : r % 4 = 1 ∨ r % 4 = 3 := by omega
    rw [Nat.pow_mod]
    rcases this with h' | h' <;> rw [h']
  obtain ⟨k, rfl⟩ := he
  rw [← two_mul, pow_mul, Nat.pow_mod, hr2, one_pow] at h4
  omega

theorem main : H1 → H2 → OMA.R_oeis_a247790_R1.H2 := by
  intro h1 h2 p n r e hp hn hn1 hpp hr hro he h2p hσ
  by_cases h : (∏ q ∈ n.primeFactors.filter (fun q => q % 4 = 1), (2 * n.factorization q + 1)) % 4 = 3
  · exact h1 p n r e hp hn hn1 hpp hr hro he h2p hσ h
  · exact h2 p n r e hp hn hn1 hpp hr hro he h2p hσ h

end OMA.R_oeis_a247790_R1_H2_R1