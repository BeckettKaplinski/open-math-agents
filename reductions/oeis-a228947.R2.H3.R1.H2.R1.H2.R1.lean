import OMAReductions.R_oeis_a228947_R2_H3_R1_H2_R1
import Mathlib

/-!
# `σ(m²)` against `m² + φ(m²)` modulo `4`

Step `oeis-a228947.R2.H3.R1.H2.R1.H2` asks that `σ(m²) ≠ m² + φ(m²)` for odd `m` with several prime factors. Since `m`
has two distinct odd prime factors, `4 ∣ φ(m²)`, and `m² ≡ 1 (mod 8)`, so equality forces
`σ(m²) ≡ 1 (mod 4)`. On the other hand `σ(m²) = ∏ σ(p^(2 v_p(m)))`, and `σ(p^(2e))` is
`≡ 2e + 1 (mod 4)` for `p ≡ 1 (mod 4)` and `≡ 1 (mod 4)` for `p ≡ 3 (mod 4)`, so
`σ(m²) ≡ ∏ (2 v_p(m) + 1) (mod 4)`, the product over the prime factors `p ≡ 1 (mod 4)` of `m`.
When this product is not `≡ 1 (mod 4)` there is no solution; this case is settled here (`H1`,
theorem `mod_four`). The other case remains as `H2`.
-/

namespace OMA.R_oeis_a228947_R2_H3_R1_H2_R1_H2_R1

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


private lemma four_dvd_totient {u : ℕ} (hu : Odd u) (hc : 2 ≤ u.primeFactors.card) :
    4 ∣ u.totient := by
  have hu0 : u ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hu
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < u.primeFactors.card by omega)
  obtain ⟨q, hq, hqp⟩ := Finset.exists_mem_ne (show 1 < u.primeFactors.card by omega) p
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hqq := Nat.prime_of_mem_primeFactors hq
  have hp3 : 3 ≤ p := by
    have := hpp.two_le
    have := Nat.odd_iff.mp (hu.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
    omega
  have hq3 : 3 ≤ q := by
    have := hqq.two_le
    have := Nat.odd_iff.mp (hu.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq))
    omega
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self u p
  have hcop : (p ^ u.factorization p).Coprime (u / p ^ u.factorization p) :=
    (Nat.coprime_ordCompl hpp hu0).pow_left _
  have he : 0 < u.factorization p := hpp.factorization_pos_of_dvd hu0 (Nat.dvd_of_mem_primeFactors hp)
  have hA : 2 < p ^ u.factorization p := lt_of_lt_of_le (by omega) (Nat.le_self_pow he.ne' p)
  have hqw : q ∣ u / p ^ u.factorization p := by
    have hqu : q ∣ p ^ u.factorization p * (u / p ^ u.factorization p) :=
      hsplit.symm ▸ Nat.dvd_of_mem_primeFactors hq
    have hqc : q.Coprime (p ^ u.factorization p) :=
      ((Nat.coprime_primes hqq hpp).mpr hqp).pow_right _
    exact hqc.dvd_of_dvd_mul_left hqu
  have hw0 : 0 < u / p ^ u.factorization p := Nat.ordCompl_pos p hu0
  have hB : 2 < u / p ^ u.factorization p := lt_of_lt_of_le (by omega) (Nat.le_of_dvd hw0 hqw)
  rw [← hsplit, Nat.totient_mul hcop]
  obtain ⟨x, hx⟩ := Nat.totient_even hA
  obtain ⟨y, hy⟩ := Nat.totient_even hB
  rw [hx, hy]
  exact ⟨x * y, by ring⟩

/-- The case `∏ (2 v_p(m) + 1) ≢ 1 (mod 4)`, over the prime factors `p ≡ 1 (mod 4)` of `m`. -/
def H1 : Prop := ∀ m : ℕ, (∏ p ∈ m.primeFactors.filter (fun p => p % 4 = 1), (2 * m.factorization p + 1)) % 4 ≠ 1 →
  Odd m → 5 ≤ m.primeFactors.card →
    ¬ 3 ∣ m →
    m ∣ ArithmeticFunction.sigma 1 (m ^ 2) →
    m * Nat.totient m + Nat.totient m ^ 2 < m ^ 2 →
    ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

/-- The case `∏ (2 v_p(m) + 1) ≡ 1 (mod 4)`. -/
def H2 : Prop := ∀ m : ℕ, (∏ p ∈ m.primeFactors.filter (fun p => p % 4 = 1), (2 * m.factorization p + 1)) % 4 = 1 →
  Odd m → 5 ≤ m.primeFactors.card →
    ¬ 3 ∣ m →
    m ∣ ArithmeticFunction.sigma 1 (m ^ 2) →
    m * Nat.totient m + Nat.totient m ^ 2 < m ^ 2 →
    ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

theorem mod_four : H1 := by
  intro m hprod hm hc
  intros
  intro heq
  have hphi : 4 ∣ (m ^ 2).totient :=
    four_dvd_totient hm.pow (by rw [Nat.primeFactors_pow m two_ne_zero]; omega)
  have h4 := sigma_sq_mod hm
  have h8 : m ^ 2 % 8 = 1 := by
    have h := Nat.odd_iff.mp hm
    have : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 := by omega
    rw [Nat.pow_mod]
    rcases this with h' | h' | h' | h' <;> rw [h']
  omega

theorem main : H1 → H2 → OMA.R_oeis_a228947_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2 m
  by_cases h : (∏ p ∈ m.primeFactors.filter (fun p => p % 4 = 1), (2 * m.factorization p + 1)) % 4 = 1
  · exact h2 m h
  · exact h1 m h

end OMA.R_oeis_a228947_R2_H3_R1_H2_R1_H2_R1