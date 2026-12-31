import OMAReductions.R_oeis_a242482_R1_H2_R1
import Mathlib

/-!
# `σ(n)` modulo `4` for an odd square `n`

Step `oeis-a242482.R1.H2.R1.H1` asks that `σ(n) ≠ kn` for an odd square `n` and `k ≥ 3`. As
`n ≡ 1 (mod 4)`, equality forces `σ(n) ≡ k (mod 4)`. Writing `n = s²`,
`σ(n) ≡ ∏ (v_p(n) + 1) (mod 4)`, the product over the prime factors `p ≡ 1 (mod 4)` of `n`
(`σ(p^(2e))` is `≡ 2e + 1` for `p ≡ 1` and `≡ 1` for `p ≡ 3` modulo `4`). When this product is not
`≡ k (mod 4)` (in particular whenever `k` is even) there is no solution; this case is settled here
(`H1`, theorem `mod_four`). The other case remains as `H2`.-/

namespace OMA.R_oeis_a242482_R1_H2_R1_H1_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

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

private lemma sigma_sq_mod {s : ℕ} (hs : Odd s) :
    sigma 1 (s ^ 2) % 4 = (∏ p ∈ s.primeFactors.filter (fun p => p % 4 = 1),
      (2 * s.factorization p + 1)) % 4 := by
  have hs0 : s ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero hs)
  have hσ : sigma 1 (s ^ 2) = ∏ p ∈ s.primeFactors, sigma 1 (p ^ (2 * s.factorization p)) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ (pow_ne_zero 2 hs0),
      Nat.factorization_pow, Finsupp.prod_of_support_subset _
        (Finsupp.support_smul.trans (Nat.support_factorization s).subset) _
        (fun i _ => by rw [pow_zero]; exact isMultiplicative_sigma.map_one)]
    simp only [Finsupp.smul_apply, smul_eq_mul]
  have hmod : ∀ p ∈ s.primeFactors, sigma 1 (p ^ (2 * s.factorization p)) % 4 =
      if p % 4 = 1 then (2 * s.factorization p + 1) % 4 else 1 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (Odd.of_dvd_nat hs (Nat.dvd_of_mem_primeFactors hp))
    rw [sigma_one_apply_prime_pow hpp]
    split_ifs with h
    · exact gs4 h _
    · exact gs3 (by omega) _
  rw [hσ, Finset.prod_nat_mod, Finset.prod_congr rfl hmod, Finset.prod_ite,
    Finset.prod_const_one, mul_one, ← Finset.prod_nat_mod]

/-- The case where the product modulo `4` is not the forced residue. -/
def H1 : Prop :=
  ∀ n k : ℕ, Odd n → 3 ≤ n.primeFactors.card → 3 ≤ k → IsSquare n →
    (∏ p ∈ n.primeFactors.filter (fun p => p % 4 = 1), (n.factorization p + 1)) % 4 ≠ k % 4 →
    sigma 1 n ≠ k * n

/-- The case where the product modulo `4` is the forced residue. -/
def H2 : Prop :=
  ∀ n k : ℕ, Odd n → 3 ≤ n.primeFactors.card → 3 ≤ k → IsSquare n →
    (∏ p ∈ n.primeFactors.filter (fun p => p % 4 = 1), (n.factorization p + 1)) % 4 = k % 4 →
    sigma 1 n ≠ k * n

theorem mod_four : H1 := by
  intro n k hn _ _ hsq hprod heq
  obtain ⟨s, rfl⟩ := hsq
  have hs : Odd s := (Nat.odd_mul.mp hn).1
  have h4 := sigma_sq_mod hs
  have hfac : (∏ p ∈ (s * s).primeFactors.filter (fun p => p % 4 = 1),
      ((s * s).factorization p + 1)) =
      ∏ p ∈ s.primeFactors.filter (fun p => p % 4 = 1), (2 * s.factorization p + 1) := by
    rw [← sq, Nat.primeFactors_pow s two_ne_zero, Nat.factorization_pow]
    simp only [Finsupp.smul_apply, smul_eq_mul]
  rw [hfac] at hprod
  rw [sq] at h4
  have hQ : s * s % 4 = 1 := by
    have h := Nat.odd_iff.mp hs
    have : s % 4 = 1 ∨ s % 4 = 3 := by omega
    rw [Nat.mul_mod]
    rcases this with h' | h' <;> rw [h']
  have hk4 : k * (s * s) % 4 = k % 4 := by rw [Nat.mul_mod, hQ, mul_one, Nat.mod_mod]
  omega

theorem main : H1 → H2 → OMA.R_oeis_a242482_R1_H2_R1.H1 := by
  intro h1 h2 n k hn hc hk hsq
  by_cases h : (∏ p ∈ n.primeFactors.filter (fun p => p % 4 = 1), (n.factorization p + 1)) % 4 = k % 4
  · exact h2 n k hn hc hk hsq h
  · exact h1 n k hn hc hk hsq h

end OMA.R_oeis_a242482_R1_H2_R1_H1_R1
