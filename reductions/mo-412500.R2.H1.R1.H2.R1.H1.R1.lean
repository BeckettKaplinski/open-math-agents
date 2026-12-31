import OMAReductions.R_mo_412500_R2_H1_R1_H2_R1
import Mathlib

/-!
# Splitting `y = 7` in `mo-412500.R2.H1.R1.H2.R1.H1` by `v_3(t)`

In `mo-412500.R2.H1.R1.H2.R1.H1`, we have odd `t` coprime to `7` and `97` with
`3 ∣ t`, `19 ∣ t`, `97 ∣ sigma (t ^ 2)`, `¬ (5 ∣ t)`, `¬ (11 ∣ t ∧ 13 ∣ t)`, and
`57 * sigma (t ^ 2) = 97 * t ^ 2`.

Unconditional Lean theorems proved in this file:
1. `exists_q_mod_97`: since `97 ∣ sigma (t ^ 2)` and the elements of odd order in
   `(ZMod 97)ˣ` satisfy `r ^ 3 ≡ 1 (mod 97)` (namely `1, 35, 61`), there exists
   `q ∈ t.primeFactors` with `q % 97 = 1 ∨ q % 97 = 35 ∨ q % 97 = 61`.
2. For `t.factorization 3 = 1` (`H1`):
   - `sigma (3 ^ 2) = 13 ∣ sigma (t ^ 2)` forces `13 ∣ t` and hence `¬ (11 ∣ t)`;
   - exact abundancy `I(3^2 * 13^2 * 19^2 * q^2) > 97/57` blocks `q ∈ {17, 23, 29, 31}`.
3. For `2 ≤ t.factorization 3` (`H2`):
   - exact abundancy `I(3^4 * 11^2 * 19^2) = 889/513 > 97/57` proves `¬ (11 ∣ t)`;
   - exact abundancy `I(3^4 * 13^2 * 19^2) = 937387/549081 > 97/57` proves `¬ (13 ∣ t)`;
   - `t.factorization 3 ≠ 2`, since `sigma (3 ^ 4) = 121 = 11 ^ 2` would force `11 ∣ t`.
-/

namespace OMA.R_mo_412500_R2_H1_R1_H2_R1_H1_R1

open OMA.S_mo_412500 (sigma)

/-- The `v_3(t) = 1` subcase of `y = 7`, forcing `13 ∣ t`, `11 ∤ t`,
`17, 23, 29, 31 ∤ t`, and a prime factor `q ≡ 1, 35, 61 (mod 97)`. -/
def H1 : Prop :=
  ∀ t : ℕ, Odd t → Nat.Coprime 7 t → Nat.Coprime 97 t →
    3 ∣ t → 19 ∣ t → 97 ∣ sigma (t ^ 2) → ¬ (5 ∣ t) → ¬ (11 ∣ t ∧ 13 ∣ t) →
    t.factorization 3 = 1 → 13 ∣ t → ¬ (11 ∣ t) →
    ¬ (17 ∣ t) ∧ ¬ (23 ∣ t) ∧ ¬ (29 ∣ t) ∧ ¬ (31 ∣ t) →
    (∃ q ∈ t.primeFactors, q % 97 = 1 ∨ q % 97 = 35 ∨ q % 97 = 61) →
    57 * sigma (t ^ 2) ≠ 97 * t ^ 2

/-- The `2 ≤ v_3(t)` subcase of `y = 7`, forcing `v_3(t) ≠ 2`, `11 ∤ t`, `13 ∤ t`,
and a prime factor `q ≡ 1, 35, 61 (mod 97)`. -/
def H2 : Prop :=
  ∀ t : ℕ, Odd t → Nat.Coprime 7 t → Nat.Coprime 97 t →
    3 ∣ t → 19 ∣ t → 97 ∣ sigma (t ^ 2) → ¬ (5 ∣ t) → ¬ (11 ∣ t ∧ 13 ∣ t) →
    2 ≤ t.factorization 3 → t.factorization 3 ≠ 2 → ¬ (11 ∣ t) → ¬ (13 ∣ t) →
    (∃ q ∈ t.primeFactors, q % 97 = 1 ∨ q % 97 = 35 ∨ q % 97 = 61) →
    57 * sigma (t ^ 2) ≠ 97 * t ^ 2

section Helpers

private lemma sigma_prime_pow (q k : ℕ) (hq : Nat.Prime q) :
    sigma (q ^ k) = ∑ i ∈ Finset.range (k + 1), q ^ i := by
  simp only [sigma, Nat.divisors_prime_pow hq, Finset.sum_map]
  rfl

private lemma sigma_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    sigma (a * b) = sigma a * sigma b :=
  h.sum_divisors_mul

private lemma le_sigma {n : ℕ} (hn : 0 < n) : n ≤ sigma n :=
  Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self n hn.ne')

private lemma q_mul_sigma_pow_le {q k : ℕ} (hq : q.Prime) :
    q * sigma (q ^ k) ≤ sigma (q ^ (k + 1)) := by
  rw [sigma_prime_pow q k hq, sigma_prime_pow q (k + 1) hq,
    Finset.sum_range_succ' (fun i => q ^ i) (k + 1), Finset.mul_sum]
  have hsum : ∑ i ∈ Finset.range (k + 1), q * q ^ i =
      ∑ i ∈ Finset.range (k + 1), q ^ (i + 1) :=
    Finset.sum_congr rfl fun i _ => by rw [pow_succ']
  rw [hsum]
  exact Nat.le_add_right _ _

private lemma abundancy_mono {q a b : ℕ} (hq : q.Prime) (hab : a ≤ b) :
    sigma (q ^ a) * q ^ b ≤ sigma (q ^ b) * q ^ a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    calc
      sigma (q ^ a) * q ^ (a + (d + 1))
          = q * (sigma (q ^ a) * q ^ (a + d)) := by rw [← Nat.add_assoc, pow_succ']; ring
      _ ≤ q * (sigma (q ^ (a + d)) * q ^ a) := Nat.mul_le_mul_left q (ih (Nat.le_add_right a d))
      _ = (q * sigma (q ^ (a + d))) * q ^ a := by ring
      _ ≤ sigma (q ^ (a + d + 1)) * q ^ a :=
          Nat.mul_le_mul_right (q ^ a) (q_mul_sigma_pow_le hq)

private lemma not_dvd_factor_pow_succ {q t u a : ℕ} (hq : q.Prime) (ht : t ≠ 0)
    (htu : t = a * q ^ t.factorization q * u) : ¬ q ∣ u := by
  intro ⟨v, hv⟩
  have h1 : q ^ (t.factorization q + 1) ∣ t := ⟨a * v, by
    calc t = a * q ^ t.factorization q * u := htu
         _ = a * q ^ t.factorization q * (q * v) := by rw [hv]
         _ = q ^ (t.factorization q + 1) * (a * v) := by rw [pow_succ]; ring⟩
  exact Nat.not_succ_le_self _ ((Nat.Prime.pow_dvd_iff_le_factorization hq ht).mp h1)

private lemma sigma_prime_pow_dvd_sigma_sq {p t : ℕ} (hp : p.Prime) (ht : t ≠ 0) :
    sigma (p ^ (2 * t.factorization p)) ∣ sigma (t ^ 2) := by
  set e := t.factorization p
  set u := t / p ^ e
  have htu : t = p ^ e * u := (Nat.mul_div_cancel' (Nat.ordProj_dvd t p)).symm
  have hnd : ¬ p ∣ u := not_dvd_factor_pow_succ hp ht (a := 1) (by
    calc t = p ^ e * u := htu
         _ = 1 * p ^ e * u := by ring)
  have hcop : Nat.Coprime (p ^ (2 * e)) (u ^ 2) :=
    ((hp.coprime_iff_not_dvd.mpr hnd).pow_left _).pow_right _
  have ht2 : t ^ 2 = p ^ (2 * e) * u ^ 2 := by
    calc t ^ 2 = (p ^ e * u) ^ 2 := by rw [htu]
         _ = p ^ (2 * e) * u ^ 2 := by rw [mul_pow, ← pow_mul, Nat.mul_comm e 2]
  rw [ht2, sigma_mul_coprime hcop]
  exact dvd_mul_right _ _

private lemma not_abundancy_3 {t p₁ p₂ p₃ a₁ a₂ a₃ : ℕ}
    (ht : t ≠ 0) (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (ha₁ : a₁ ≤ t.factorization p₁) (ha₂ : a₂ ≤ t.factorization p₂) (ha₃ : a₃ ≤ t.factorization p₃)
    (heq : 57 * sigma (t ^ 2) = 97 * t ^ 2)
    (hgt : 97 * (p₁ ^ (2 * a₁) * p₂ ^ (2 * a₂) * p₃ ^ (2 * a₃)) <
      57 * sigma (p₁ ^ (2 * a₁)) * sigma (p₂ ^ (2 * a₂)) * sigma (p₃ ^ (2 * a₃))) : False := by
  set e₁ := t.factorization p₁
  set e₂ := t.factorization p₂
  set e₃ := t.factorization p₃
  have hc12 : Nat.Coprime (p₁ ^ e₁) (p₂ ^ e₂) := ((Nat.coprime_primes hp₁ hp₂).mpr h12).pow _ _
  have hc13 : Nat.Coprime (p₁ ^ e₁) (p₃ ^ e₃) := ((Nat.coprime_primes hp₁ hp₃).mpr h13).pow _ _
  have hc23 : Nat.Coprime (p₂ ^ e₂) (p₃ ^ e₃) := ((Nat.coprime_primes hp₂ hp₃).mpr h23).pow _ _
  have hdvd : p₁ ^ e₁ * p₂ ^ e₂ * p₃ ^ e₃ ∣ t :=
    (hc13.mul_left hc23).mul_dvd_of_dvd_of_dvd
      (hc12.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd t p₁) (Nat.ordProj_dvd t p₂))
      (Nat.ordProj_dvd t p₃)
  set u := t / (p₁ ^ e₁ * p₂ ^ e₂ * p₃ ^ e₃)
  have htu : t = p₁ ^ e₁ * p₂ ^ e₂ * p₃ ^ e₃ * u := (Nat.mul_div_cancel' hdvd).symm
  have hu_pos : 0 < u := Nat.pos_of_ne_zero fun hu0 => ht (by rw [htu, hu0, mul_zero])
  have hnd1 : ¬ p₁ ∣ u := not_dvd_factor_pow_succ hp₁ ht (a := p₂ ^ e₂ * p₃ ^ e₃) (by
    calc t = p₁ ^ e₁ * p₂ ^ e₂ * p₃ ^ e₃ * u := htu
         _ = (p₂ ^ e₂ * p₃ ^ e₃) * p₁ ^ e₁ * u := by ring)
  have hnd2 : ¬ p₂ ∣ u := not_dvd_factor_pow_succ hp₂ ht (a := p₁ ^ e₁ * p₃ ^ e₃) (by
    calc t = p₁ ^ e₁ * p₂ ^ e₂ * p₃ ^ e₃ * u := htu
         _ = (p₁ ^ e₁ * p₃ ^ e₃) * p₂ ^ e₂ * u := by ring)
  have hnd3 : ¬ p₃ ∣ u := not_dvd_factor_pow_succ hp₃ ht (a := p₁ ^ e₁ * p₂ ^ e₂) (by
    calc t = p₁ ^ e₁ * p₂ ^ e₂ * p₃ ^ e₃ * u := htu
         _ = (p₁ ^ e₁ * p₂ ^ e₂) * p₃ ^ e₃ * u := by ring)
  have hc2_12 : Nat.Coprime (p₁ ^ (2 * e₁)) (p₂ ^ (2 * e₂)) :=
    ((Nat.coprime_primes hp₁ hp₂).mpr h12).pow _ _
  have hc2_13 : Nat.Coprime (p₁ ^ (2 * e₁)) (p₃ ^ (2 * e₃)) :=
    ((Nat.coprime_primes hp₁ hp₃).mpr h13).pow _ _
  have hc2_23 : Nat.Coprime (p₂ ^ (2 * e₂)) (p₃ ^ (2 * e₃)) :=
    ((Nat.coprime_primes hp₂ hp₃).mpr h23).pow _ _
  have hcu1 : Nat.Coprime (p₁ ^ (2 * e₁)) (u ^ 2) :=
    ((hp₁.coprime_iff_not_dvd.mpr hnd1).pow_left _).pow_right _
  have hcu2 : Nat.Coprime (p₂ ^ (2 * e₂)) (u ^ 2) :=
    ((hp₂.coprime_iff_not_dvd.mpr hnd2).pow_left _).pow_right _
  have hcu3 : Nat.Coprime (p₃ ^ (2 * e₃)) (u ^ 2) :=
    ((hp₃.coprime_iff_not_dvd.mpr hnd3).pow_left _).pow_right _
  have ht2 : t ^ 2 = (p₁ ^ (2 * e₁) * p₂ ^ (2 * e₂) * p₃ ^ (2 * e₃)) * u ^ 2 := by
    calc t ^ 2 = (p₁ ^ e₁ * p₂ ^ e₂ * p₃ ^ e₃ * u) ^ 2 := by rw [htu]
         _ = (p₁ ^ (2 * e₁) * p₂ ^ (2 * e₂) * p₃ ^ (2 * e₃)) * u ^ 2 := by
             rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
               Nat.mul_comm e₁ 2, Nat.mul_comm e₂ 2, Nat.mul_comm e₃ 2]
  have hsig_t2 : sigma (t ^ 2) =
      sigma (p₁ ^ (2 * e₁)) * sigma (p₂ ^ (2 * e₂)) * sigma (p₃ ^ (2 * e₃)) * sigma (u ^ 2) := by
    rw [ht2, sigma_mul_coprime ((hcu1.mul_left hcu2).mul_left hcu3),
      sigma_mul_coprime (hc2_13.mul_left hc2_23), sigma_mul_coprime hc2_12]
  have hm1 := abundancy_mono hp₁ (by omega : 2 * a₁ ≤ 2 * e₁)
  have hm2 := abundancy_mono hp₂ (by omega : 2 * a₂ ≤ 2 * e₂)
  have hm3 := abundancy_mono hp₃ (by omega : 2 * a₃ ≤ 2 * e₃)
  have hu_le : u ^ 2 ≤ sigma (u ^ 2) := le_sigma (pow_pos hu_pos 2)
  have hbound : sigma (p₁ ^ (2 * a₁)) * sigma (p₂ ^ (2 * a₂)) * sigma (p₃ ^ (2 * a₃)) * t ^ 2 ≤
      sigma (t ^ 2) * (p₁ ^ (2 * a₁) * p₂ ^ (2 * a₂) * p₃ ^ (2 * a₃)) := by
    calc
      sigma (p₁ ^ (2 * a₁)) * sigma (p₂ ^ (2 * a₂)) * sigma (p₃ ^ (2 * a₃)) * t ^ 2
          = (sigma (p₁ ^ (2 * a₁)) * p₁ ^ (2 * e₁)) * (sigma (p₂ ^ (2 * a₂)) * p₂ ^ (2 * e₂)) *
            (sigma (p₃ ^ (2 * a₃)) * p₃ ^ (2 * e₃)) * u ^ 2 := by rw [ht2]; ring
      _ ≤ (sigma (p₁ ^ (2 * e₁)) * p₁ ^ (2 * a₁)) * (sigma (p₂ ^ (2 * e₂)) * p₂ ^ (2 * a₂)) *
          (sigma (p₃ ^ (2 * e₃)) * p₃ ^ (2 * a₃)) * sigma (u ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm1 hm2) hm3) hu_le
      _ = sigma (t ^ 2) * (p₁ ^ (2 * a₁) * p₂ ^ (2 * a₂) * p₃ ^ (2 * a₃)) := by
          rw [hsig_t2]; ring
  have hmul :
      57 * sigma (p₁ ^ (2 * a₁)) * sigma (p₂ ^ (2 * a₂)) * sigma (p₃ ^ (2 * a₃)) * t ^ 2 ≤
      97 * (p₁ ^ (2 * a₁) * p₂ ^ (2 * a₂) * p₃ ^ (2 * a₃)) * t ^ 2 := by
    calc
      57 * sigma (p₁ ^ (2 * a₁)) * sigma (p₂ ^ (2 * a₂)) * sigma (p₃ ^ (2 * a₃)) * t ^ 2
          = 57 * (sigma (p₁ ^ (2 * a₁)) * sigma (p₂ ^ (2 * a₂)) *
              sigma (p₃ ^ (2 * a₃)) * t ^ 2) := by ring
      _ ≤ 57 * (sigma (t ^ 2) * (p₁ ^ (2 * a₁) * p₂ ^ (2 * a₂) * p₃ ^ (2 * a₃))) :=
          Nat.mul_le_mul_left 57 hbound
      _ = (57 * sigma (t ^ 2)) * (p₁ ^ (2 * a₁) * p₂ ^ (2 * a₂) * p₃ ^ (2 * a₃)) := by ring
      _ = (97 * t ^ 2) * (p₁ ^ (2 * a₁) * p₂ ^ (2 * a₂) * p₃ ^ (2 * a₃)) := by rw [heq]
      _ = 97 * (p₁ ^ (2 * a₁) * p₂ ^ (2 * a₂) * p₃ ^ (2 * a₃)) * t ^ 2 := by ring
  have hnum := Nat.le_of_mul_le_mul_right hmul (pow_pos (Nat.pos_of_ne_zero ht) 2)
  omega

private lemma not_abundancy_4 {t p₁ p₂ p₃ p₄ : ℕ}
    (ht : t ≠ 0) (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hp₄ : p₄.Prime)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h14 : p₁ ≠ p₄)
    (h23 : p₂ ≠ p₃) (h24 : p₂ ≠ p₄) (h34 : p₃ ≠ p₄)
    (hd1 : p₁ ∣ t) (hd2 : p₂ ∣ t) (hd3 : p₃ ∣ t) (hd4 : p₄ ∣ t)
    (heq : 57 * sigma (t ^ 2) = 97 * t ^ 2)
    (hgt : 97 * (p₁ ^ 2 * p₂ ^ 2 * p₃ ^ 2 * p₄ ^ 2) <
      57 * sigma (p₁ ^ 2) * sigma (p₂ ^ 2) * sigma (p₃ ^ 2) * sigma (p₄ ^ 2)) : False := by
  set e₁ := t.factorization p₁
  set e₂ := t.factorization p₂
  set e₃ := t.factorization p₃
  set e₄ := t.factorization p₄
  have he1 : 1 ≤ e₁ := hp₁.factorization_pos_of_dvd ht hd1
  have he2 : 1 ≤ e₂ := hp₂.factorization_pos_of_dvd ht hd2
  have he3 : 1 ≤ e₃ := hp₃.factorization_pos_of_dvd ht hd3
  have he4 : 1 ≤ e₄ := hp₄.factorization_pos_of_dvd ht hd4
  have hd12 : p₁ ^ e₁ * p₂ ^ e₂ ∣ t :=
    (((Nat.coprime_primes hp₁ hp₂).mpr h12).pow _ _).mul_dvd_of_dvd_of_dvd
      (Nat.ordProj_dvd t p₁) (Nat.ordProj_dvd t p₂)
  have hd123 : p₁ ^ e₁ * p₂ ^ e₂ * p₃ ^ e₃ ∣ t :=
    ((((Nat.coprime_primes hp₁ hp₃).mpr h13).pow _ _).mul_left
      (((Nat.coprime_primes hp₂ hp₃).mpr h23).pow _ _)).mul_dvd_of_dvd_of_dvd
      hd12 (Nat.ordProj_dvd t p₃)
  have hdvd : p₁ ^ e₁ * p₂ ^ e₂ * p₃ ^ e₃ * p₄ ^ e₄ ∣ t :=
    (((((Nat.coprime_primes hp₁ hp₄).mpr h14).pow _ _).mul_left
      (((Nat.coprime_primes hp₂ hp₄).mpr h24).pow _ _)).mul_left
      (((Nat.coprime_primes hp₃ hp₄).mpr h34).pow _ _)).mul_dvd_of_dvd_of_dvd
      hd123 (Nat.ordProj_dvd t p₄)
  set u := t / (p₁ ^ e₁ * p₂ ^ e₂ * p₃ ^ e₃ * p₄ ^ e₄)
  have htu : t = p₁ ^ e₁ * p₂ ^ e₂ * p₃ ^ e₃ * p₄ ^ e₄ * u := (Nat.mul_div_cancel' hdvd).symm
  have hu_pos : 0 < u := Nat.pos_of_ne_zero fun hu0 => ht (by rw [htu, hu0, mul_zero])
  have hnd1 : ¬ p₁ ∣ u := not_dvd_factor_pow_succ hp₁ ht (a := p₂ ^ e₂ * p₃ ^ e₃ * p₄ ^ e₄) (by
    calc t = p₁ ^ e₁ * p₂ ^ e₂ * p₃ ^ e₃ * p₄ ^ e₄ * u := htu
         _ = (p₂ ^ e₂ * p₃ ^ e₃ * p₄ ^ e₄) * p₁ ^ e₁ * u := by ring)
  have hnd2 : ¬ p₂ ∣ u := not_dvd_factor_pow_succ hp₂ ht (a := p₁ ^ e₁ * p₃ ^ e₃ * p₄ ^ e₄) (by
    calc t = p₁ ^ e₁ * p₂ ^ e₂ * p₃ ^ e₃ * p₄ ^ e₄ * u := htu
         _ = (p₁ ^ e₁ * p₃ ^ e₃ * p₄ ^ e₄) * p₂ ^ e₂ * u := by ring)
  have hnd3 : ¬ p₃ ∣ u := not_dvd_factor_pow_succ hp₃ ht (a := p₁ ^ e₁ * p₂ ^ e₂ * p₄ ^ e₄) (by
    calc t = p₁ ^ e₁ * p₂ ^ e₂ * p₃ ^ e₃ * p₄ ^ e₄ * u := htu
         _ = (p₁ ^ e₁ * p₂ ^ e₂ * p₄ ^ e₄) * p₃ ^ e₃ * u := by ring)
  have hnd4 : ¬ p₄ ∣ u := not_dvd_factor_pow_succ hp₄ ht (a := p₁ ^ e₁ * p₂ ^ e₂ * p₃ ^ e₃) (by
    calc t = p₁ ^ e₁ * p₂ ^ e₂ * p₃ ^ e₃ * p₄ ^ e₄ * u := htu
         _ = (p₁ ^ e₁ * p₂ ^ e₂ * p₃ ^ e₃) * p₄ ^ e₄ * u := by ring)
  have hc2_12 : Nat.Coprime (p₁ ^ (2 * e₁)) (p₂ ^ (2 * e₂)) :=
    ((Nat.coprime_primes hp₁ hp₂).mpr h12).pow _ _
  have hc2_13 : Nat.Coprime (p₁ ^ (2 * e₁)) (p₃ ^ (2 * e₃)) :=
    ((Nat.coprime_primes hp₁ hp₃).mpr h13).pow _ _
  have hc2_14 : Nat.Coprime (p₁ ^ (2 * e₁)) (p₄ ^ (2 * e₄)) :=
    ((Nat.coprime_primes hp₁ hp₄).mpr h14).pow _ _
  have hc2_23 : Nat.Coprime (p₂ ^ (2 * e₂)) (p₃ ^ (2 * e₃)) :=
    ((Nat.coprime_primes hp₂ hp₃).mpr h23).pow _ _
  have hc2_24 : Nat.Coprime (p₂ ^ (2 * e₂)) (p₄ ^ (2 * e₄)) :=
    ((Nat.coprime_primes hp₂ hp₄).mpr h24).pow _ _
  have hc2_34 : Nat.Coprime (p₃ ^ (2 * e₃)) (p₄ ^ (2 * e₄)) :=
    ((Nat.coprime_primes hp₃ hp₄).mpr h34).pow _ _
  have hcu1 : Nat.Coprime (p₁ ^ (2 * e₁)) (u ^ 2) :=
    ((hp₁.coprime_iff_not_dvd.mpr hnd1).pow_left _).pow_right _
  have hcu2 : Nat.Coprime (p₂ ^ (2 * e₂)) (u ^ 2) :=
    ((hp₂.coprime_iff_not_dvd.mpr hnd2).pow_left _).pow_right _
  have hcu3 : Nat.Coprime (p₃ ^ (2 * e₃)) (u ^ 2) :=
    ((hp₃.coprime_iff_not_dvd.mpr hnd3).pow_left _).pow_right _
  have hcu4 : Nat.Coprime (p₄ ^ (2 * e₄)) (u ^ 2) :=
    ((hp₄.coprime_iff_not_dvd.mpr hnd4).pow_left _).pow_right _
  have ht2 : t ^ 2 = (p₁ ^ (2 * e₁) * p₂ ^ (2 * e₂) * p₃ ^ (2 * e₃) * p₄ ^ (2 * e₄)) * u ^ 2 := by
    calc t ^ 2 = (p₁ ^ e₁ * p₂ ^ e₂ * p₃ ^ e₃ * p₄ ^ e₄ * u) ^ 2 := by rw [htu]
         _ = (p₁ ^ (2 * e₁) * p₂ ^ (2 * e₂) * p₃ ^ (2 * e₃) * p₄ ^ (2 * e₄)) * u ^ 2 := by
             rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
               Nat.mul_comm e₁ 2, Nat.mul_comm e₂ 2, Nat.mul_comm e₃ 2, Nat.mul_comm e₄ 2]
  have hsig_t2 : sigma (t ^ 2) =
      sigma (p₁ ^ (2 * e₁)) * sigma (p₂ ^ (2 * e₂)) * sigma (p₃ ^ (2 * e₃)) *
        sigma (p₄ ^ (2 * e₄)) * sigma (u ^ 2) := by
    rw [ht2, sigma_mul_coprime (((hcu1.mul_left hcu2).mul_left hcu3).mul_left hcu4),
      sigma_mul_coprime ((hc2_14.mul_left hc2_24).mul_left hc2_34),
      sigma_mul_coprime (hc2_13.mul_left hc2_23), sigma_mul_coprime hc2_12]
  have hm1 := abundancy_mono hp₁ (by omega : 2 ≤ 2 * e₁)
  have hm2 := abundancy_mono hp₂ (by omega : 2 ≤ 2 * e₂)
  have hm3 := abundancy_mono hp₃ (by omega : 2 ≤ 2 * e₃)
  have hm4 := abundancy_mono hp₄ (by omega : 2 ≤ 2 * e₄)
  have hu_le : u ^ 2 ≤ sigma (u ^ 2) := le_sigma (pow_pos hu_pos 2)
  have hbound : sigma (p₁ ^ 2) * sigma (p₂ ^ 2) * sigma (p₃ ^ 2) * sigma (p₄ ^ 2) * t ^ 2 ≤
      sigma (t ^ 2) * (p₁ ^ 2 * p₂ ^ 2 * p₃ ^ 2 * p₄ ^ 2) := by
    calc
      sigma (p₁ ^ 2) * sigma (p₂ ^ 2) * sigma (p₃ ^ 2) * sigma (p₄ ^ 2) * t ^ 2
          = (sigma (p₁ ^ 2) * p₁ ^ (2 * e₁)) * (sigma (p₂ ^ 2) * p₂ ^ (2 * e₂)) *
            (sigma (p₃ ^ 2) * p₃ ^ (2 * e₃)) * (sigma (p₄ ^ 2) * p₄ ^ (2 * e₄)) * u ^ 2 := by
            rw [ht2]; ring
      _ ≤ (sigma (p₁ ^ (2 * e₁)) * p₁ ^ 2) * (sigma (p₂ ^ (2 * e₂)) * p₂ ^ 2) *
          (sigma (p₃ ^ (2 * e₃)) * p₃ ^ 2) * (sigma (p₄ ^ (2 * e₄)) * p₄ ^ 2) * sigma (u ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm1 hm2) hm3) hm4) hu_le
      _ = sigma (t ^ 2) * (p₁ ^ 2 * p₂ ^ 2 * p₃ ^ 2 * p₄ ^ 2) := by rw [hsig_t2]; ring
  have hmul :
      57 * sigma (p₁ ^ 2) * sigma (p₂ ^ 2) * sigma (p₃ ^ 2) * sigma (p₄ ^ 2) * t ^ 2 ≤
      97 * (p₁ ^ 2 * p₂ ^ 2 * p₃ ^ 2 * p₄ ^ 2) * t ^ 2 := by
    calc
      57 * sigma (p₁ ^ 2) * sigma (p₂ ^ 2) * sigma (p₃ ^ 2) * sigma (p₄ ^ 2) * t ^ 2
          = 57 * (sigma (p₁ ^ 2) * sigma (p₂ ^ 2) * sigma (p₃ ^ 2) *
              sigma (p₄ ^ 2) * t ^ 2) := by ring
      _ ≤ 57 * (sigma (t ^ 2) * (p₁ ^ 2 * p₂ ^ 2 * p₃ ^ 2 * p₄ ^ 2)) :=
          Nat.mul_le_mul_left 57 hbound
      _ = (57 * sigma (t ^ 2)) * (p₁ ^ 2 * p₂ ^ 2 * p₃ ^ 2 * p₄ ^ 2) := by ring
      _ = (97 * t ^ 2) * (p₁ ^ 2 * p₂ ^ 2 * p₃ ^ 2 * p₄ ^ 2) := by rw [heq]
      _ = 97 * (p₁ ^ 2 * p₂ ^ 2 * p₃ ^ 2 * p₄ ^ 2) * t ^ 2 := by ring
  have hnum := Nat.le_of_mul_le_mul_right hmul (pow_pos (Nat.pos_of_ne_zero ht) 2)
  omega

private lemma sigma_prime_pow_mul_add_one (q m : ℕ) (hq : q.Prime) :
    (q - 1) * sigma (q ^ m) + 1 = q ^ (m + 1) := by
  induction m with
  | zero =>
    rw [sigma_prime_pow q 0 hq]
    simp [Nat.sub_add_cancel hq.pos]
  | succ m ih =>
    rw [sigma_prime_pow q (m + 1) hq, Finset.sum_range_succ, ← sigma_prime_pow q m hq,
      Nat.mul_add]
    have hstep : (q - 1) * q ^ (m + 1) + q ^ (m + 1) = q ^ (m + 2) := by
      calc (q - 1) * q ^ (m + 1) + q ^ (m + 1)
          = ((q - 1) + 1) * q ^ (m + 1) := by ring
        _ = q * q ^ (m + 1) := by rw [Nat.sub_add_cancel hq.pos]
        _ = q ^ (m + 2) := by rw [← pow_succ']
    calc (q - 1) * sigma (q ^ m) + (q - 1) * q ^ (m + 1) + 1
        = ((q - 1) * sigma (q ^ m) + 1) + (q - 1) * q ^ (m + 1) := by ring
      _ = q ^ (m + 1) + (q - 1) * q ^ (m + 1) := by rw [ih]
      _ = (q - 1) * q ^ (m + 1) + q ^ (m + 1) := by ring
      _ = q ^ (m + 2) := hstep

private lemma exists_prime_dvd_sigma_sq (t : ℕ) (ht : t ≠ 0) (h97 : 97 ∣ sigma (t ^ 2)) :
    ∃ q ∈ t.primeFactors, 97 ∣ sigma (q ^ (2 * t.factorization q)) := by
  have ht1 : t ≠ 1 := by
    intro h1
    rw [h1] at h97
    have hs1 : sigma (1 ^ 2) = 1 := by simp [sigma]
    rw [hs1] at h97
    norm_num at h97
  set p := t.minFac
  have hp : p.Prime := Nat.minFac_prime ht1
  have hpt : p ∣ t := Nat.minFac_dvd t
  set e := t.factorization p
  have he : 1 ≤ e := hp.factorization_pos_of_dvd ht hpt
  set u := t / p ^ e
  have htu : t = p ^ e * u := (Nat.mul_div_cancel' (Nat.ordProj_dvd t p)).symm
  have hu_ne : u ≠ 0 := fun hu0 => ht (by rw [htu, hu0, mul_zero])
  have hndp : ¬ p ∣ u := not_dvd_factor_pow_succ hp ht (a := 1) (by
    calc t = p ^ e * u := htu
         _ = 1 * p ^ e * u := by ring)
  have hcop : Nat.Coprime (p ^ (2 * e)) (u ^ 2) :=
    ((hp.coprime_iff_not_dvd.mpr hndp).pow_left _).pow_right _
  have ht2 : t ^ 2 = p ^ (2 * e) * u ^ 2 := by
    calc t ^ 2 = (p ^ e * u) ^ 2 := by rw [htu]
         _ = p ^ (2 * e) * u ^ 2 := by rw [mul_pow, ← pow_mul, Nat.mul_comm e 2]
  rw [ht2, sigma_mul_coprime hcop] at h97
  rcases (by decide : Nat.Prime 97).dvd_mul.mp h97 with hleft | hright
  · exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpt, ht⟩, hleft⟩
  · have hpe2 : 2 ≤ p ^ e := by
      calc 2 ≤ p := hp.two_le
           _ = p ^ 1 := (pow_one p).symm
           _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
    have hu_lt : u < t := by
      have hu_pos : 0 < u := Nat.pos_of_ne_zero hu_ne
      calc u = 1 * u := (one_mul u).symm
           _ < p ^ e * u := Nat.mul_lt_mul_of_pos_right (by omega) hu_pos
           _ = t := htu.symm
    obtain ⟨q, hqu, hqd⟩ := exists_prime_dvd_sigma_sq u hu_ne hright
    have hq_mem : q ∈ t.primeFactors :=
      Nat.primeFactors_mono (by rw [htu]; exact dvd_mul_left u (p ^ e)) ht hqu
    have hqp : q ≠ p := fun h => hndp (h ▸ (Nat.mem_primeFactors.mp hqu).2.1)
    have hfq : t.factorization q = u.factorization q := by
      calc t.factorization q = (p ^ e * u).factorization q := by rw [← htu]
           _ = u.factorization q := by
               rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hu_ne, Finsupp.add_apply,
                 hp.factorization_pow, Finsupp.single_eq_of_ne hqp, Nat.zero_add]
    exact ⟨q, hq_mem, by rwa [hfq]⟩
termination_by t

private lemma mod_97_of_dvd_sigma_pow {q k : ℕ} (hq : q.Prime)
    (h97 : 97 ∣ sigma (q ^ (2 * k))) :
    q % 97 = 1 ∨ q % 97 = 35 ∨ q % 97 = 61 := by
  have : Fact (Nat.Prime 97) := ⟨by decide⟩
  have hgeom := sigma_prime_pow_mul_add_one q (2 * k) hq
  have hcast : ((q : ZMod 97) ^ (2 * k + 1)) = 1 := by
    have hsig0 : (sigma (q ^ (2 * k)) : ZMod 97) = 0 :=
      (ZMod.natCast_eq_zero_iff _ 97).mpr h97
    have hc := congrArg (fun m : ℕ => (m : ZMod 97)) hgeom
    push_cast at hc
    rw [hsig0, mul_zero, zero_add] at hc
    exact hc.symm
  have hx_ne : (q : ZMod 97) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Nat.succ_ne_zero _)] at hcast
    exact zero_ne_one hcast
  have hflt : (q : ZMod 97) ^ 96 = 1 := ZMod.pow_card_sub_one_eq_one hx_ne
  have hord1 : orderOf (q : ZMod 97) ∣ 2 * k + 1 := orderOf_dvd_of_pow_eq_one hcast
  have hord2 : orderOf (q : ZMod 97) ∣ 96 := orderOf_dvd_of_pow_eq_one hflt
  have hord_odd : Odd (orderOf (q : ZMod 97)) := by
    rcases Nat.even_or_odd (orderOf (q : ZMod 97)) with hev | hodd
    · have h2dvd : 2 ∣ 2 * k + 1 := (even_iff_two_dvd.mp hev).trans hord1
      omega
    · exact hodd
  have hcop32 : Nat.Coprime (orderOf (q : ZMod 97)) 32 := by
    have hcop2 : Nat.Coprime (orderOf (q : ZMod 97)) 2 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 => by
        obtain ⟨m, hm⟩ := hord_odd; omega).symm
    simpa [show (2 : ℕ) ^ 5 = 32 by decide] using hcop2.pow_right 5
  have hord3 : orderOf (q : ZMod 97) ∣ 3 :=
    hcop32.dvd_of_dvd_mul_right (by simpa [show 3 * 32 = 96 by decide] using hord2)
  have hx3 : (q : ZMod 97) ^ 3 = 1 := orderOf_dvd_iff_pow_eq_one.mp hord3
  have hmod : q ^ 3 ≡ 1 [MOD 97] :=
    (ZMod.natCast_eq_natCast_iff (q ^ 3) 1 97).mp (by simpa [Nat.cast_pow] using hx3)
  have hr3 : (q % 97) ^ 3 % 97 = 1 := by
    rw [← Nat.pow_mod]
    simpa [Nat.ModEq] using hmod
  exact (by decide : ∀ r < 97, r ^ 3 % 97 = 1 → r = 1 ∨ r = 35 ∨ r = 61)
    (q % 97) (Nat.mod_lt q (by decide)) hr3

private lemma exists_q_mod_97 {t : ℕ} (ht : t ≠ 0) (h97 : 97 ∣ sigma (t ^ 2)) :
    ∃ q ∈ t.primeFactors, q % 97 = 1 ∨ q % 97 = 35 ∨ q % 97 = 61 := by
  obtain ⟨q, hqm, hqd⟩ := exists_prime_dvd_sigma_sq t ht h97
  exact ⟨q, hqm, mod_97_of_dvd_sigma_pow (Nat.mem_primeFactors.mp hqm).1 hqd⟩

end Helpers

theorem main : H1 → H2 → OMA.R_mo_412500_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 t ht_odd hcop7 hcop97 h3 h19 h97 hnd5 hnd11_13 heq
  have hp3 : Nat.Prime 3 := by decide
  have hp11 : Nat.Prime 11 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp19 : Nat.Prime 19 := by decide
  have ht_ne : t ≠ 0 := by obtain ⟨k, hk⟩ := ht_odd; omega
  have he3_pos : 1 ≤ t.factorization 3 := hp3.factorization_pos_of_dvd ht_ne h3
  have he19_pos : 1 ≤ t.factorization 19 := hp19.factorization_pos_of_dvd ht_ne h19
  have hq97 : ∃ q ∈ t.primeFactors, q % 97 = 1 ∨ q % 97 = 35 ∨ q % 97 = 61 :=
    exists_q_mod_97 ht_ne h97
  have hs3_2 : sigma (3 ^ 2) = 13 := by rw [sigma_prime_pow 3 2 hp3]; decide
  have hs3_4 : sigma (3 ^ 4) = 121 := by rw [sigma_prime_pow 3 4 hp3]; decide
  have hs11_2 : sigma (11 ^ 2) = 133 := by rw [sigma_prime_pow 11 2 hp11]; decide
  have hs13_2 : sigma (13 ^ 2) = 183 := by rw [sigma_prime_pow 13 2 hp13]; decide
  have hs19_2 : sigma (19 ^ 2) = 381 := by rw [sigma_prime_pow 19 2 hp19]; decide
  by_cases hv3 : t.factorization 3 = 1
  · have h13_dvd : 13 ∣ t := by
      have hsd : 13 ∣ sigma (t ^ 2) := by
        have h := sigma_prime_pow_dvd_sigma_sq hp3 ht_ne
        rw [hv3, Nat.mul_one, hs3_2] at h
        exact h
      have h13_mul : 13 ∣ 97 * t ^ 2 := by rw [← heq]; exact dvd_mul_of_dvd_right hsd 57
      have h13_sq : 13 ∣ t ^ 2 := (by decide : Nat.Coprime 13 97).dvd_of_dvd_mul_left h13_mul
      exact hp13.dvd_of_dvd_pow h13_sq
    have hnd11 : ¬ (11 ∣ t) := fun h11 => hnd11_13 ⟨h11, h13_dvd⟩
    have hnd17 : ¬ (17 ∣ t) := fun h17 => by
      have hs17_2 : sigma (17 ^ 2) = 307 := by rw [sigma_prime_pow 17 2 (by decide)]; decide
      exact not_abundancy_4 ht_ne hp3 hp13 hp19 (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        h3 h13_dvd h19 h17 heq (by rw [hs3_2, hs13_2, hs19_2, hs17_2]; norm_num)
    have hnd23 : ¬ (23 ∣ t) := fun h23 => by
      have hs23_2 : sigma (23 ^ 2) = 553 := by rw [sigma_prime_pow 23 2 (by decide)]; decide
      exact not_abundancy_4 ht_ne hp3 hp13 hp19 (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        h3 h13_dvd h19 h23 heq (by rw [hs3_2, hs13_2, hs19_2, hs23_2]; norm_num)
    have hnd29 : ¬ (29 ∣ t) := fun h29 => by
      have hs29_2 : sigma (29 ^ 2) = 871 := by rw [sigma_prime_pow 29 2 (by decide)]; decide
      exact not_abundancy_4 ht_ne hp3 hp13 hp19 (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        h3 h13_dvd h19 h29 heq (by rw [hs3_2, hs13_2, hs19_2, hs29_2]; norm_num)
    have hnd31 : ¬ (31 ∣ t) := fun h31 => by
      have hs31_2 : sigma (31 ^ 2) = 993 := by rw [sigma_prime_pow 31 2 (by decide)]; decide
      exact not_abundancy_4 ht_ne hp3 hp13 hp19 (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        h3 h13_dvd h19 h31 heq (by rw [hs3_2, hs13_2, hs19_2, hs31_2]; norm_num)
    exact h1 t ht_odd hcop7 hcop97 h3 h19 h97 hnd5 hnd11_13 hv3 h13_dvd hnd11
      ⟨hnd17, hnd23, hnd29, hnd31⟩ hq97 heq
  · have hv3_ge2 : 2 ≤ t.factorization 3 := by omega
    have hnd11 : ¬ (11 ∣ t) := fun h11 =>
      not_abundancy_3 ht_ne hp3 hp11 hp19 (by decide) (by decide) (by decide)
        hv3_ge2 (hp11.factorization_pos_of_dvd ht_ne h11) he19_pos heq
        (by rw [show 2 * 2 = 4 by decide, show 2 * 1 = 2 by decide, hs3_4, hs11_2, hs19_2]
            norm_num)
    have hnd13 : ¬ (13 ∣ t) := fun h13 =>
      not_abundancy_3 ht_ne hp3 hp13 hp19 (by decide) (by decide) (by decide)
        hv3_ge2 (hp13.factorization_pos_of_dvd ht_ne h13) he19_pos heq
        (by rw [show 2 * 2 = 4 by decide, show 2 * 1 = 2 by decide, hs3_4, hs13_2, hs19_2]
            norm_num)
    have hv3_ne2 : t.factorization 3 ≠ 2 := fun hv3_eq2 => by
      have h11_dvd : 11 ∣ t := by
        have hsd : 121 ∣ sigma (t ^ 2) := by
          have h := sigma_prime_pow_dvd_sigma_sq hp3 ht_ne
          rw [hv3_eq2, show 2 * 2 = 4 by decide, hs3_4] at h
          exact h
        have h11_mul : 11 ∣ 97 * t ^ 2 := by
          rw [← heq]
          exact dvd_mul_of_dvd_right ((by decide : 11 ∣ 121).trans hsd) 57
        have h11_sq : 11 ∣ t ^ 2 := (by decide : Nat.Coprime 11 97).dvd_of_dvd_mul_left h11_mul
        exact hp11.dvd_of_dvd_pow h11_sq
      exact hnd11 h11_dvd
    exact h2 t ht_odd hcop7 hcop97 h3 h19 h97 hnd5 hnd11_13 hv3_ge2 hv3_ne2 hnd11 hnd13 hq97 heq

end OMA.R_mo_412500_R2_H1_R1_H2_R1_H1_R1
