import OMAReductions.R_mo_412500_R2_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Splitting `y = 13` vs `15 ≤ y` in `mo-412500.R2.H1.R1.H2.R1.H2.R1.H2`

In `mo-412500.R2.H1.R1.H2.R1.H2.R1.H2`, we have odd `y ≥ 13` with `2 * y ^ 2 - 1` prime
and `sigma (y ^ 2) * sigma (t ^ 2) = (2 * y ^ 2 - 1) * t ^ 2`.

For `y = 13`, we have `sigma (13 ^ 2) = 183 = 3 * 61`, `2 * 13 ^ 2 - 1 = 337`, and
`gcd(183, 337) = 1`. Thus `3 ∣ t`, `61 ∣ t`, `337 ∣ sigma (t ^ 2)`, and:
- if `5 ∣ t`, exact abundancy `I(3^2 * 5^2 * 61^2 * 89^2) > 337/183` together with
  monotonicity of `I(q^2)` in `q` eliminates every prime `q ≤ 89` outside `{3, 5, 61}`
  (`{7, 11, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 67, 71, 73, 79, 83, 89}`);
- if `7 ∣ t`, exact abundancy `I(3^2 * 7^2 * 11^2 * 61^2) > 337/183` eliminates `11 ∣ t`.

This splits `mo-412500.R2.H1.R1.H2.R1.H2.R1.H2` into the sharpened `y = 13` case (`H1`)
and the `15 ≤ y` case (`H2`).
-/

namespace OMA.R_mo_412500_R2_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.S_mo_412500 (sigma)

/-- The sharpened `y = 13` case: `183 * sigma (t ^ 2) ≠ 337 * t ^ 2`, strengthened with
`3 ∣ t`, `61 ∣ t`, `337 ∣ sigma (t ^ 2)`, and abundancy exclusions under `5 ∣ t` and `7 ∣ t`. -/
def H1 : Prop :=
  ∀ t : ℕ, Odd t → Nat.Coprime 13 t → Nat.Coprime 337 t →
    3 ∣ t → 61 ∣ t → 337 ∣ sigma (t ^ 2) →
    (5 ∣ t → ∀ q ∈ ({7, 11, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 67, 71, 73, 79, 83, 89} :
      Finset ℕ), ¬ (q ∣ t)) →
    (7 ∣ t → ¬ (11 ∣ t)) →
    183 * sigma (t ^ 2) ≠ 337 * t ^ 2

/-- The `15 ≤ y` case (with `y = 13` split off). -/
def H2 : Prop :=
  ∀ y t : ℕ, 15 ≤ y → Odd y → Odd t → Nat.Coprime y t →
    Nat.Prime (2 * y ^ 2 - 1) → Nat.Coprime (2 * y ^ 2 - 1) t →
    (2 * y ^ 2 - 1) / Nat.gcd (sigma (y ^ 2)) (2 * y ^ 2 - 1) ∣ sigma (t ^ 2) →
    sigma (y ^ 2) / Nat.gcd (sigma (y ^ 2)) (2 * y ^ 2 - 1) ∣ t ^ 2 →
    sigma (y ^ 2) * sigma (t ^ 2) ≠ (2 * y ^ 2 - 1) * t ^ 2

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

private lemma abundancy_sq_anti {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) :
    sigma (r ^ 2) * q ^ 2 ≤ sigma (q ^ 2) * r ^ 2 := by
  rw [sigma_prime_pow r 2 hr, sigma_prime_pow q 2 hq]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one]
  zify
  have h1 : (q : ℤ) ≤ r := Nat.cast_le.mpr hqr
  have h2 : (0 : ℤ) ≤ q := Nat.cast_nonneg q
  have h3 : (1 + (q : ℤ) + q ^ 2) * r ^ 2 - (1 + r + r ^ 2) * q ^ 2 =
      (r - q) * (r + q + r * q) := by ring
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (by positivity : (0 : ℤ) ≤ r + q + r * q)]

private lemma not_dvd_factor_pow_succ {q t u a : ℕ} (hq : q.Prime) (ht : t ≠ 0)
    (htu : t = a * q ^ t.factorization q * u) : ¬ q ∣ u := by
  intro ⟨v, hv⟩
  have h1 : q ^ (t.factorization q + 1) ∣ t := ⟨a * v, by
    calc t = a * q ^ t.factorization q * u := htu
         _ = a * q ^ t.factorization q * (q * v) := by rw [hv]
         _ = q ^ (t.factorization q + 1) * (a * v) := by rw [pow_succ]; ring⟩
  exact Nat.not_succ_le_self _ ((Nat.Prime.pow_dvd_iff_le_factorization hq ht).mp h1)

private lemma not_abundancy_4_y13 {t p₁ p₂ p₃ p₄ : ℕ}
    (ht : t ≠ 0) (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hp₄ : p₄.Prime)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h14 : p₁ ≠ p₄)
    (h23 : p₂ ≠ p₃) (h24 : p₂ ≠ p₄) (h34 : p₃ ≠ p₄)
    (hd1 : p₁ ∣ t) (hd2 : p₂ ∣ t) (hd3 : p₃ ∣ t) (hd4 : p₄ ∣ t)
    (heq : 183 * sigma (t ^ 2) = 337 * t ^ 2)
    (hgt : 337 * (p₁ ^ 2 * p₂ ^ 2 * p₃ ^ 2 * p₄ ^ 2) <
      183 * sigma (p₁ ^ 2) * sigma (p₂ ^ 2) * sigma (p₃ ^ 2) * sigma (p₄ ^ 2)) : False := by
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
      183 * sigma (p₁ ^ 2) * sigma (p₂ ^ 2) * sigma (p₃ ^ 2) * sigma (p₄ ^ 2) * t ^ 2 ≤
      337 * (p₁ ^ 2 * p₂ ^ 2 * p₃ ^ 2 * p₄ ^ 2) * t ^ 2 := by
    calc
      183 * sigma (p₁ ^ 2) * sigma (p₂ ^ 2) * sigma (p₃ ^ 2) * sigma (p₄ ^ 2) * t ^ 2
          = 183 * (sigma (p₁ ^ 2) * sigma (p₂ ^ 2) * sigma (p₃ ^ 2) *
              sigma (p₄ ^ 2) * t ^ 2) := by ring
      _ ≤ 183 * (sigma (t ^ 2) * (p₁ ^ 2 * p₂ ^ 2 * p₃ ^ 2 * p₄ ^ 2)) :=
          Nat.mul_le_mul_left 183 hbound
      _ = (183 * sigma (t ^ 2)) * (p₁ ^ 2 * p₂ ^ 2 * p₃ ^ 2 * p₄ ^ 2) := by ring
      _ = (337 * t ^ 2) * (p₁ ^ 2 * p₂ ^ 2 * p₃ ^ 2 * p₄ ^ 2) := by rw [heq]
      _ = 337 * (p₁ ^ 2 * p₂ ^ 2 * p₃ ^ 2 * p₄ ^ 2) * t ^ 2 := by ring
  have hnum := Nat.le_of_mul_le_mul_right hmul (pow_pos (Nat.pos_of_ne_zero ht) 2)
  omega

end Helpers

theorem main : H1 → H2 → OMA.R_mo_412500_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 y t hy13 hy_odd ht_odd hcop_yt hp hcop_pt hp_dvd hdiv_dvd heq
  by_cases hy_eq : y = 13
  · subst hy_eq
    have hp3 : Nat.Prime 3 := by decide
    have hp5 : Nat.Prime 5 := by decide
    have hp7 : Nat.Prime 7 := by decide
    have hp11 : Nat.Prime 11 := by decide
    have hp61 : Nat.Prime 61 := by decide
    have hp89 : Nat.Prime 89 := by decide
    have hs169 : sigma (13 ^ 2) = 183 := by rw [sigma_prime_pow 13 2 (by decide)]; decide
    have hp337 : 2 * 13 ^ 2 - 1 = 337 := by decide
    have hg1 : Nat.gcd 183 337 = 1 := by decide
    rw [hs169, hp337] at heq hp_dvd hdiv_dvd
    rw [hg1, Nat.div_one] at hp_dvd hdiv_dvd
    rw [hp337] at hcop_pt
    have h3 : 3 ∣ t := hp3.dvd_of_dvd_pow ((by decide : 3 ∣ 183).trans hdiv_dvd)
    have h61 : 61 ∣ t := hp61.dvd_of_dvd_pow ((by decide : 61 ∣ 183).trans hdiv_dvd)
    have ht_ne : t ≠ 0 := by obtain ⟨k, hk⟩ := ht_odd; omega
    have hs3 : sigma (3 ^ 2) = 13 := by rw [sigma_prime_pow 3 2 hp3]; decide
    have hs61 : sigma (61 ^ 2) = 3783 := by rw [sigma_prime_pow 61 2 hp61]; decide
    have h5_excl : 5 ∣ t →
        ∀ q ∈ ({7, 11, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 67, 71, 73, 79, 83, 89} :
          Finset ℕ), ¬ (q ∣ t) := by
      intro h5 q hq_mem hqd
      have hs5 : sigma (5 ^ 2) = 31 := by rw [sigma_prime_pow 5 2 hp5]; decide
      have hs89 : sigma (89 ^ 2) = 8011 := by rw [sigma_prime_pow 89 2 hp89]; decide
      have hq_info : q.Prime ∧ 3 ≠ q ∧ 5 ≠ q ∧ 61 ≠ q ∧ q ≤ 89 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
        rcases hq_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      obtain ⟨hq, h3q, h5q, h61q, hq89⟩ := hq_info
      have hanti : sigma (89 ^ 2) * q ^ 2 ≤ sigma (q ^ 2) * 89 ^ 2 :=
        abundancy_sq_anti hq hp89 hq89
      have hgt89 : 337 * (3 ^ 2 * 5 ^ 2 * 61 ^ 2 * 89 ^ 2) <
          183 * sigma (3 ^ 2) * sigma (5 ^ 2) * sigma (61 ^ 2) * sigma (89 ^ 2) := by
        rw [hs3, hs5, hs61, hs89]; norm_num
      have hgt_q : 337 * (3 ^ 2 * 5 ^ 2 * 61 ^ 2 * q ^ 2) <
          183 * sigma (3 ^ 2) * sigma (5 ^ 2) * sigma (61 ^ 2) * sigma (q ^ 2) := by
        have hmul : 337 * (3 ^ 2 * 5 ^ 2 * 61 ^ 2 * q ^ 2) * 89 ^ 2 <
            183 * sigma (3 ^ 2) * sigma (5 ^ 2) * sigma (61 ^ 2) * sigma (q ^ 2) * 89 ^ 2 := by
          calc
            337 * (3 ^ 2 * 5 ^ 2 * 61 ^ 2 * q ^ 2) * 89 ^ 2
                = 337 * (3 ^ 2 * 5 ^ 2 * 61 ^ 2 * 89 ^ 2) * q ^ 2 := by ring
            _ < 183 * sigma (3 ^ 2) * sigma (5 ^ 2) * sigma (61 ^ 2) * sigma (89 ^ 2) * q ^ 2 :=
                Nat.mul_lt_mul_of_pos_right hgt89 (pow_pos hq.pos 2)
            _ = 183 * sigma (3 ^ 2) * sigma (5 ^ 2) * sigma (61 ^ 2) *
                (sigma (89 ^ 2) * q ^ 2) := by ring
            _ ≤ 183 * sigma (3 ^ 2) * sigma (5 ^ 2) * sigma (61 ^ 2) *
                (sigma (q ^ 2) * 89 ^ 2) :=
                Nat.mul_le_mul_left _ hanti
            _ = 183 * sigma (3 ^ 2) * sigma (5 ^ 2) * sigma (61 ^ 2) * sigma (q ^ 2) * 89 ^ 2 := by
                ring
        exact Nat.lt_of_mul_lt_mul_right hmul
      exact not_abundancy_4_y13 ht_ne hp3 hp5 hp61 hq
        (by decide) (by decide) h3q (by decide) h5q h61q
        h3 h5 h61 hqd heq hgt_q
    have h7_excl : 7 ∣ t → ¬ (11 ∣ t) := by
      intro h7 h11
      have hs7 : sigma (7 ^ 2) = 57 := by rw [sigma_prime_pow 7 2 hp7]; decide
      have hs11 : sigma (11 ^ 2) = 133 := by rw [sigma_prime_pow 11 2 hp11]; decide
      exact not_abundancy_4_y13 ht_ne hp3 hp7 hp11 hp61
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        h3 h7 h11 h61 heq (by rw [hs3, hs7, hs11, hs61]; norm_num)
    exact h1 t ht_odd hcop_yt hcop_pt h3 h61 hp_dvd h5_excl h7_excl heq
  · have hy15 : 15 ≤ y := by
      obtain ⟨k, hk⟩ := hy_odd
      omega
    exact h2 y t hy15 hy_odd ht_odd hcop_yt hp hcop_pt hp_dvd hdiv_dvd heq

end OMA.R_mo_412500_R2_H1_R1_H2_R1_H2_R1_H2_R1
