import OMAReductions.R_mo_412500_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Eliminating three more infinite families, `y = 19, 21, 23`, and sharpening `y = 25`

In `mo-412500.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2`, we have odd `y ≥ 19` with
`2 * y ^ 2 - 1` prime, `Nat.Coprime y t`, `¬ (y.factorization 3 = 1 ∧ y.factorization 5 = 1)`,
and `sigma (y ^ 2) * sigma (t ^ 2) = (2 * y ^ 2 - 1) * t ^ 2`.

Unconditional Lean theorems proved in this file:
1. `not_dvd3_v7_eq1`: `¬ (3 ∣ y ∧ y.factorization 7 = 1)`, since `3 ∣ 57 = sigma (7 ^ 2) ∣
   sigma (y ^ 2)` and prime `2 * y ^ 2 - 1 ≥ 721 > 3` force `3 ∣ t`, contradicting
   `Nat.Coprime y t`. (In particular, `y ≠ 21`.)
2. `not_v3_eq1_v5_eq2`: `¬ (y.factorization 3 = 1 ∧ y.factorization 5 = 2)`, since
   `sigma (5 ^ 4) = 781 = 11 * 71` forces `11 ∣ t` and `71 ∣ t`, and
   `I(3^2 * 5^4 * 11^2 * 71^2) = 8840377 / 4393125 > 2 > (2 * y ^ 2 - 1) / y ^ 2`.
3. `not_v3_eq2_v5_eq1`: `¬ (y.factorization 3 = 2 ∧ y.factorization 5 = 1)`, since
   `sigma (3 ^ 4) = 121 = 11 ^ 2` and `sigma (5 ^ 2) = 31` force `11 ∣ t` and `31 ∣ t`, and
   `I(3^4 * 5^2 * 11^2 * 31^2) = 44023 / 20925 > 2 > (2 * y ^ 2 - 1) / y ^ 2`.
4. `y ≠ 19` (`2 * 19^2 - 1 = 721` not prime), `y ≠ 21`, `y ≠ 23` (`2 * 23^2 - 1 = 1057`
   not prime).
5. For `y = 25` (`sigma (25 ^ 2) = 781 = 11 * 71`, `2 * 25 ^ 2 - 1 = 1249`,
   `gcd(781, 1249) = 1`): `11 ∣ t`, `71 ∣ t`, `1249 ∣ sigma (t ^ 2)`, and `¬ (3 ∣ t)`
   since `I(3^2 * 11^2 * 71^2) > 1249 / 781`.

This splits into the sharpened `y = 25` case (`H1`) and `27 ≤ y` with all four infinite
families excluded (`H2`).
-/

namespace OMA.R_mo_412500_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_mo_412500 (sigma)

/-- The sharpened `y = 25` case: `781 * sigma (t ^ 2) ≠ 1249 * t ^ 2`, strengthened with
`11 ∣ t`, `71 ∣ t`, `1249 ∣ sigma (t ^ 2)`, and `¬ (3 ∣ t)`. -/
def H1 : Prop :=
  ∀ t : ℕ, Odd t → Nat.Coprime 25 t → Nat.Coprime 1249 t →
    11 ∣ t → 71 ∣ t → 1249 ∣ sigma (t ^ 2) → ¬ (3 ∣ t) →
    781 * sigma (t ^ 2) ≠ 1249 * t ^ 2

/-- The `27 ≤ y` case, with four infinite families excluded unconditionally. -/
def H2 : Prop :=
  ∀ y t : ℕ, 27 ≤ y → Odd y → Odd t → Nat.Coprime y t →
    Nat.Prime (2 * y ^ 2 - 1) → Nat.Coprime (2 * y ^ 2 - 1) t →
    ¬ (y.factorization 3 = 1 ∧ y.factorization 5 = 1) →
    ¬ (y.factorization 3 = 1 ∧ y.factorization 5 = 2) →
    ¬ (y.factorization 3 = 2 ∧ y.factorization 5 = 1) →
    ¬ (3 ∣ y ∧ y.factorization 7 = 1) →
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

private lemma not_dvd_factor_pow_succ {q t u a : ℕ} (hq : q.Prime) (ht : t ≠ 0)
    (htu : t = a * q ^ t.factorization q * u) : ¬ q ∣ u := by
  intro ⟨v, hv⟩
  have h1 : q ^ (t.factorization q + 1) ∣ t := ⟨a * v, by
    calc t = a * q ^ t.factorization q * u := htu
         _ = a * q ^ t.factorization q * (q * v) := by rw [hv]
         _ = q ^ (t.factorization q + 1) * (a * v) := by rw [pow_succ]; ring⟩
  exact Nat.not_succ_le_self _ ((Nat.Prime.pow_dvd_iff_le_factorization hq ht).mp h1)

private lemma sigma_prime_pow_dvd_sigma_sq {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    sigma (p ^ (2 * n.factorization p)) ∣ sigma (n ^ 2) := by
  set e := n.factorization p
  set u := n / p ^ e
  have hnu : n = p ^ e * u := (Nat.mul_div_cancel' (Nat.ordProj_dvd n p)).symm
  have hnd : ¬ p ∣ u := not_dvd_factor_pow_succ hp hn (a := 1) (by
    calc n = p ^ e * u := hnu
         _ = 1 * p ^ e * u := by ring)
  have hcop : Nat.Coprime (p ^ (2 * e)) (u ^ 2) :=
    ((hp.coprime_iff_not_dvd.mpr hnd).pow_left _).pow_right _
  have hn2 : n ^ 2 = p ^ (2 * e) * u ^ 2 := by
    calc n ^ 2 = (p ^ e * u) ^ 2 := by rw [hnu]
         _ = p ^ (2 * e) * u ^ 2 := by rw [mul_pow, ← pow_mul, Nat.mul_comm e 2]
  rw [hn2, sigma_mul_coprime hcop]
  exact dvd_mul_right _ _

private lemma abundancy_2_pow {n p₁ p₂ a₁ a₂ : ℕ}
    (hn : n ≠ 0) (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (h12 : p₁ ≠ p₂)
    (ha₁ : a₁ ≤ n.factorization p₁) (ha₂ : a₂ ≤ n.factorization p₂) :
    sigma (p₁ ^ (2 * a₁)) * sigma (p₂ ^ (2 * a₂)) * n ^ 2 ≤
      sigma (n ^ 2) * (p₁ ^ (2 * a₁) * p₂ ^ (2 * a₂)) := by
  set e₁ := n.factorization p₁
  set e₂ := n.factorization p₂
  have hc12 : Nat.Coprime (p₁ ^ e₁) (p₂ ^ e₂) := ((Nat.coprime_primes hp₁ hp₂).mpr h12).pow _ _
  have hdvd : p₁ ^ e₁ * p₂ ^ e₂ ∣ n :=
    hc12.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd n p₁) (Nat.ordProj_dvd n p₂)
  set u := n / (p₁ ^ e₁ * p₂ ^ e₂)
  have hnu : n = p₁ ^ e₁ * p₂ ^ e₂ * u := (Nat.mul_div_cancel' hdvd).symm
  have hu_pos : 0 < u := Nat.pos_of_ne_zero fun hu0 => hn (by rw [hnu, hu0, mul_zero])
  have hnd1 : ¬ p₁ ∣ u := not_dvd_factor_pow_succ hp₁ hn (a := p₂ ^ e₂) (by
    calc n = p₁ ^ e₁ * p₂ ^ e₂ * u := hnu
         _ = p₂ ^ e₂ * p₁ ^ e₁ * u := by ring)
  have hnd2 : ¬ p₂ ∣ u := not_dvd_factor_pow_succ hp₂ hn (a := p₁ ^ e₁) hnu
  have hc2_12 : Nat.Coprime (p₁ ^ (2 * e₁)) (p₂ ^ (2 * e₂)) :=
    ((Nat.coprime_primes hp₁ hp₂).mpr h12).pow _ _
  have hcu1 : Nat.Coprime (p₁ ^ (2 * e₁)) (u ^ 2) :=
    ((hp₁.coprime_iff_not_dvd.mpr hnd1).pow_left _).pow_right _
  have hcu2 : Nat.Coprime (p₂ ^ (2 * e₂)) (u ^ 2) :=
    ((hp₂.coprime_iff_not_dvd.mpr hnd2).pow_left _).pow_right _
  have hn2 : n ^ 2 = (p₁ ^ (2 * e₁) * p₂ ^ (2 * e₂)) * u ^ 2 := by
    calc n ^ 2 = (p₁ ^ e₁ * p₂ ^ e₂ * u) ^ 2 := by rw [hnu]
         _ = (p₁ ^ (2 * e₁) * p₂ ^ (2 * e₂)) * u ^ 2 := by
             rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm e₁ 2, Nat.mul_comm e₂ 2]
  have hsig_n2 : sigma (n ^ 2) =
      sigma (p₁ ^ (2 * e₁)) * sigma (p₂ ^ (2 * e₂)) * sigma (u ^ 2) := by
    rw [hn2, sigma_mul_coprime (hcu1.mul_left hcu2), sigma_mul_coprime hc2_12]
  have hm1 := abundancy_mono hp₁ (by omega : 2 * a₁ ≤ 2 * e₁)
  have hm2 := abundancy_mono hp₂ (by omega : 2 * a₂ ≤ 2 * e₂)
  have hu_le : u ^ 2 ≤ sigma (u ^ 2) := le_sigma (pow_pos hu_pos 2)
  calc
    sigma (p₁ ^ (2 * a₁)) * sigma (p₂ ^ (2 * a₂)) * n ^ 2
        = (sigma (p₁ ^ (2 * a₁)) * p₁ ^ (2 * e₁)) *
          (sigma (p₂ ^ (2 * a₂)) * p₂ ^ (2 * e₂)) * u ^ 2 := by rw [hn2]; ring
    _ ≤ (sigma (p₁ ^ (2 * e₁)) * p₁ ^ (2 * a₁)) *
        (sigma (p₂ ^ (2 * e₂)) * p₂ ^ (2 * a₂)) * sigma (u ^ 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul hm1 hm2) hu_le
    _ = sigma (n ^ 2) * (p₁ ^ (2 * a₁) * p₂ ^ (2 * a₂)) := by rw [hsig_n2]; ring

private lemma abundancy_3 {n p₁ p₂ p₃ : ℕ}
    (hn : n ≠ 0) (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (hd1 : p₁ ∣ n) (hd2 : p₂ ∣ n) (hd3 : p₃ ∣ n) :
    sigma (p₁ ^ 2) * sigma (p₂ ^ 2) * sigma (p₃ ^ 2) * n ^ 2 ≤
      sigma (n ^ 2) * (p₁ ^ 2 * p₂ ^ 2 * p₃ ^ 2) := by
  set e₁ := n.factorization p₁
  set e₂ := n.factorization p₂
  set e₃ := n.factorization p₃
  have he1 : 1 ≤ e₁ := hp₁.factorization_pos_of_dvd hn hd1
  have he2 : 1 ≤ e₂ := hp₂.factorization_pos_of_dvd hn hd2
  have he3 : 1 ≤ e₃ := hp₃.factorization_pos_of_dvd hn hd3
  have hc12 : Nat.Coprime (p₁ ^ e₁) (p₂ ^ e₂) := ((Nat.coprime_primes hp₁ hp₂).mpr h12).pow _ _
  have hc13 : Nat.Coprime (p₁ ^ e₁) (p₃ ^ e₃) := ((Nat.coprime_primes hp₁ hp₃).mpr h13).pow _ _
  have hc23 : Nat.Coprime (p₂ ^ e₂) (p₃ ^ e₃) := ((Nat.coprime_primes hp₂ hp₃).mpr h23).pow _ _
  have hdvd : p₁ ^ e₁ * p₂ ^ e₂ * p₃ ^ e₃ ∣ n :=
    (hc13.mul_left hc23).mul_dvd_of_dvd_of_dvd
      (hc12.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd n p₁) (Nat.ordProj_dvd n p₂))
      (Nat.ordProj_dvd n p₃)
  set u := n / (p₁ ^ e₁ * p₂ ^ e₂ * p₃ ^ e₃)
  have hnu : n = p₁ ^ e₁ * p₂ ^ e₂ * p₃ ^ e₃ * u := (Nat.mul_div_cancel' hdvd).symm
  have hu_pos : 0 < u := Nat.pos_of_ne_zero fun hu0 => hn (by rw [hnu, hu0, mul_zero])
  have hnd1 : ¬ p₁ ∣ u := not_dvd_factor_pow_succ hp₁ hn (a := p₂ ^ e₂ * p₃ ^ e₃) (by
    calc n = p₁ ^ e₁ * p₂ ^ e₂ * p₃ ^ e₃ * u := hnu
         _ = (p₂ ^ e₂ * p₃ ^ e₃) * p₁ ^ e₁ * u := by ring)
  have hnd2 : ¬ p₂ ∣ u := not_dvd_factor_pow_succ hp₂ hn (a := p₁ ^ e₁ * p₃ ^ e₃) (by
    calc n = p₁ ^ e₁ * p₂ ^ e₂ * p₃ ^ e₃ * u := hnu
         _ = (p₁ ^ e₁ * p₃ ^ e₃) * p₂ ^ e₂ * u := by ring)
  have hnd3 : ¬ p₃ ∣ u := not_dvd_factor_pow_succ hp₃ hn (a := p₁ ^ e₁ * p₂ ^ e₂) hnu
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
  have hn2 : n ^ 2 = (p₁ ^ (2 * e₁) * p₂ ^ (2 * e₂) * p₃ ^ (2 * e₃)) * u ^ 2 := by
    calc n ^ 2 = (p₁ ^ e₁ * p₂ ^ e₂ * p₃ ^ e₃ * u) ^ 2 := by rw [hnu]
         _ = (p₁ ^ (2 * e₁) * p₂ ^ (2 * e₂) * p₃ ^ (2 * e₃)) * u ^ 2 := by
             rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
               Nat.mul_comm e₁ 2, Nat.mul_comm e₂ 2, Nat.mul_comm e₃ 2]
  have hsig_n2 : sigma (n ^ 2) =
      sigma (p₁ ^ (2 * e₁)) * sigma (p₂ ^ (2 * e₂)) * sigma (p₃ ^ (2 * e₃)) * sigma (u ^ 2) := by
    rw [hn2, sigma_mul_coprime ((hcu1.mul_left hcu2).mul_left hcu3),
      sigma_mul_coprime (hc2_13.mul_left hc2_23), sigma_mul_coprime hc2_12]
  have hm1 := abundancy_mono hp₁ (by omega : 2 ≤ 2 * e₁)
  have hm2 := abundancy_mono hp₂ (by omega : 2 ≤ 2 * e₂)
  have hm3 := abundancy_mono hp₃ (by omega : 2 ≤ 2 * e₃)
  have hu_le : u ^ 2 ≤ sigma (u ^ 2) := le_sigma (pow_pos hu_pos 2)
  calc
    sigma (p₁ ^ 2) * sigma (p₂ ^ 2) * sigma (p₃ ^ 2) * n ^ 2
        = (sigma (p₁ ^ 2) * p₁ ^ (2 * e₁)) * (sigma (p₂ ^ 2) * p₂ ^ (2 * e₂)) *
          (sigma (p₃ ^ 2) * p₃ ^ (2 * e₃)) * u ^ 2 := by rw [hn2]; ring
    _ ≤ (sigma (p₁ ^ (2 * e₁)) * p₁ ^ 2) * (sigma (p₂ ^ (2 * e₂)) * p₂ ^ 2) *
        (sigma (p₃ ^ (2 * e₃)) * p₃ ^ 2) * sigma (u ^ 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm1 hm2) hm3) hu_le
    _ = sigma (n ^ 2) * (p₁ ^ 2 * p₂ ^ 2 * p₃ ^ 2) := by rw [hsig_n2]; ring

private lemma not_dvd3_v7_eq1 {y t : ℕ}
    (hy19 : 19 ≤ y) (hcop_yt : Nat.Coprime y t) (hp : Nat.Prime (2 * y ^ 2 - 1))
    (h3y : 3 ∣ y) (hv7 : y.factorization 7 = 1)
    (heq : sigma (y ^ 2) * sigma (t ^ 2) = (2 * y ^ 2 - 1) * t ^ 2) : False := by
  have hp3 : Nat.Prime 3 := by decide
  have hp7 : Nat.Prime 7 := by decide
  have hy_ne : y ≠ 0 := by omega
  have hs7 : sigma (7 ^ 2) = 57 := by rw [sigma_prime_pow 7 2 hp7]; decide
  have hsd : 57 ∣ sigma (y ^ 2) := by
    have h := sigma_prime_pow_dvd_sigma_sq hp7 hy_ne
    rw [hv7, Nat.mul_one, hs7] at h
    exact h
  have h3_mul : 3 ∣ (2 * y ^ 2 - 1) * t ^ 2 := by
    rw [← heq]
    exact dvd_mul_of_dvd_left ((by decide : 3 ∣ 57).trans hsd) _
  have hp_gt : 3 < 2 * y ^ 2 - 1 := by
    have : 361 ≤ y ^ 2 := by nlinarith
    omega
  have hcop3 : Nat.Coprime 3 (2 * y ^ 2 - 1) :=
    (Nat.coprime_primes hp3 hp).mpr (by omega)
  have h3t : 3 ∣ t := hp3.dvd_of_dvd_pow (hcop3.dvd_of_dvd_mul_left h3_mul)
  have h3g : 3 ∣ Nat.gcd y t := Nat.dvd_gcd h3y h3t
  rw [hcop_yt] at h3g
  omega

private lemma dvd_t_of_dvd_sigma_y2 {y t q : ℕ}
    (hy19 : 19 ≤ y) (hp : Nat.Prime (2 * y ^ 2 - 1)) (hq : q.Prime) (hq_lt : q ≤ 71)
    (hd : q ∣ sigma (y ^ 2))
    (heq : sigma (y ^ 2) * sigma (t ^ 2) = (2 * y ^ 2 - 1) * t ^ 2) : q ∣ t := by
  have hp_gt : 71 < 2 * y ^ 2 - 1 := by
    have : 361 ≤ y ^ 2 := by nlinarith
    omega
  have hmul : q ∣ (2 * y ^ 2 - 1) * t ^ 2 := by
    rw [← heq]
    exact dvd_mul_of_dvd_left hd _
  have hcop : Nat.Coprime q (2 * y ^ 2 - 1) :=
    (Nat.coprime_primes hq hp).mpr (by omega)
  exact hq.dvd_of_dvd_pow (hcop.dvd_of_dvd_mul_left hmul)

private lemma not_v3_eq1_v5_eq2 {y t : ℕ}
    (hy19 : 19 ≤ y) (ht_ne : t ≠ 0) (hp : Nat.Prime (2 * y ^ 2 - 1))
    (hv3 : y.factorization 3 = 1) (hv5 : y.factorization 5 = 2)
    (heq : sigma (y ^ 2) * sigma (t ^ 2) = (2 * y ^ 2 - 1) * t ^ 2) : False := by
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have hp11 : Nat.Prime 11 := by decide
  have hp71 : Nat.Prime 71 := by norm_num
  have hy_ne : y ≠ 0 := by omega
  have hs3 : sigma (3 ^ 2) = 13 := by rw [sigma_prime_pow 3 2 hp3]; decide
  have hs5_4 : sigma (5 ^ 4) = 781 := by rw [sigma_prime_pow 5 4 hp5]; decide
  have hs11 : sigma (11 ^ 2) = 133 := by rw [sigma_prime_pow 11 2 hp11]; decide
  have hs71 : sigma (71 ^ 2) = 5113 := by rw [sigma_prime_pow 71 2 hp71]; decide
  have hsd5 : 781 ∣ sigma (y ^ 2) := by
    have h := sigma_prime_pow_dvd_sigma_sq hp5 hy_ne
    rw [hv5, show 2 * 2 = 4 by decide, hs5_4] at h
    exact h
  have h11t : 11 ∣ t := dvd_t_of_dvd_sigma_y2 hy19 hp hp11 (by decide)
    ((by decide : 11 ∣ 781).trans hsd5) heq
  have h71t : 71 ∣ t := dvd_t_of_dvd_sigma_y2 hy19 hp hp71 (by decide)
    ((by decide : 71 ∣ 781).trans hsd5) heq
  have hby := abundancy_2_pow (a₁ := 1) (a₂ := 2) hy_ne hp3 hp5 (by decide)
    (by omega) (by omega)
  have hbt := abundancy_2_pow (a₁ := 1) (a₂ := 1) ht_ne hp11 hp71 (by decide)
    (hp11.factorization_pos_of_dvd ht_ne h11t) (hp71.factorization_pos_of_dvd ht_ne h71t)
  have hprod :
      (sigma (3 ^ (2 * 1)) * sigma (5 ^ (2 * 2)) *
        sigma (11 ^ (2 * 1)) * sigma (71 ^ (2 * 1))) * (y ^ 2 * t ^ 2) ≤
      (2 * (3 ^ (2 * 1) * 5 ^ (2 * 2) * 11 ^ (2 * 1) * 71 ^ (2 * 1))) * (y ^ 2 * t ^ 2) := by
    calc
      (sigma (3 ^ (2 * 1)) * sigma (5 ^ (2 * 2)) *
        sigma (11 ^ (2 * 1)) * sigma (71 ^ (2 * 1))) * (y ^ 2 * t ^ 2)
          = (sigma (3 ^ (2 * 1)) * sigma (5 ^ (2 * 2)) * y ^ 2) *
            (sigma (11 ^ (2 * 1)) * sigma (71 ^ (2 * 1)) * t ^ 2) := by ring
      _ ≤ (sigma (y ^ 2) * (3 ^ (2 * 1) * 5 ^ (2 * 2))) *
          (sigma (t ^ 2) * (11 ^ (2 * 1) * 71 ^ (2 * 1))) := Nat.mul_le_mul hby hbt
      _ = (3 ^ (2 * 1) * 5 ^ (2 * 2) * 11 ^ (2 * 1) * 71 ^ (2 * 1)) *
          (sigma (y ^ 2) * sigma (t ^ 2)) := by ring
      _ = (3 ^ (2 * 1) * 5 ^ (2 * 2) * 11 ^ (2 * 1) * 71 ^ (2 * 1)) *
          ((2 * y ^ 2 - 1) * t ^ 2) := by rw [heq]
      _ ≤ (3 ^ (2 * 1) * 5 ^ (2 * 2) * 11 ^ (2 * 1) * 71 ^ (2 * 1)) *
          ((2 * y ^ 2) * t ^ 2) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
      _ = (2 * (3 ^ (2 * 1) * 5 ^ (2 * 2) * 11 ^ (2 * 1) * 71 ^ (2 * 1))) *
          (y ^ 2 * t ^ 2) := by ring
  have hnum := Nat.le_of_mul_le_mul_right hprod
    (Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero hy_ne) 2) (pow_pos (Nat.pos_of_ne_zero ht_ne) 2))
  rw [show 2 * 1 = 2 by decide, show 2 * 2 = 4 by decide, hs3, hs5_4, hs11, hs71] at hnum
  norm_num at hnum

private lemma not_v3_eq2_v5_eq1 {y t : ℕ}
    (hy19 : 19 ≤ y) (ht_ne : t ≠ 0) (hp : Nat.Prime (2 * y ^ 2 - 1))
    (hv3 : y.factorization 3 = 2) (hv5 : y.factorization 5 = 1)
    (heq : sigma (y ^ 2) * sigma (t ^ 2) = (2 * y ^ 2 - 1) * t ^ 2) : False := by
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have hp11 : Nat.Prime 11 := by decide
  have hp31 : Nat.Prime 31 := by decide
  have hy_ne : y ≠ 0 := by omega
  have hs3_4 : sigma (3 ^ 4) = 121 := by rw [sigma_prime_pow 3 4 hp3]; decide
  have hs5 : sigma (5 ^ 2) = 31 := by rw [sigma_prime_pow 5 2 hp5]; decide
  have hs11 : sigma (11 ^ 2) = 133 := by rw [sigma_prime_pow 11 2 hp11]; decide
  have hs31 : sigma (31 ^ 2) = 993 := by rw [sigma_prime_pow 31 2 hp31]; decide
  have hsd3 : 121 ∣ sigma (y ^ 2) := by
    have h := sigma_prime_pow_dvd_sigma_sq hp3 hy_ne
    rw [hv3, show 2 * 2 = 4 by decide, hs3_4] at h
    exact h
  have hsd5 : 31 ∣ sigma (y ^ 2) := by
    have h := sigma_prime_pow_dvd_sigma_sq hp5 hy_ne
    rw [hv5, Nat.mul_one, hs5] at h
    exact h
  have h11t : 11 ∣ t := dvd_t_of_dvd_sigma_y2 hy19 hp hp11 (by decide)
    ((by decide : 11 ∣ 121).trans hsd3) heq
  have h31t : 31 ∣ t := dvd_t_of_dvd_sigma_y2 hy19 hp hp31 (by decide) hsd5 heq
  have hby := abundancy_2_pow (a₁ := 2) (a₂ := 1) hy_ne hp3 hp5 (by decide)
    (by omega) (by omega)
  have hbt := abundancy_2_pow (a₁ := 1) (a₂ := 1) ht_ne hp11 hp31 (by decide)
    (hp11.factorization_pos_of_dvd ht_ne h11t) (hp31.factorization_pos_of_dvd ht_ne h31t)
  have hprod :
      (sigma (3 ^ (2 * 2)) * sigma (5 ^ (2 * 1)) *
        sigma (11 ^ (2 * 1)) * sigma (31 ^ (2 * 1))) * (y ^ 2 * t ^ 2) ≤
      (2 * (3 ^ (2 * 2) * 5 ^ (2 * 1) * 11 ^ (2 * 1) * 31 ^ (2 * 1))) * (y ^ 2 * t ^ 2) := by
    calc
      (sigma (3 ^ (2 * 2)) * sigma (5 ^ (2 * 1)) *
        sigma (11 ^ (2 * 1)) * sigma (31 ^ (2 * 1))) * (y ^ 2 * t ^ 2)
          = (sigma (3 ^ (2 * 2)) * sigma (5 ^ (2 * 1)) * y ^ 2) *
            (sigma (11 ^ (2 * 1)) * sigma (31 ^ (2 * 1)) * t ^ 2) := by ring
      _ ≤ (sigma (y ^ 2) * (3 ^ (2 * 2) * 5 ^ (2 * 1))) *
          (sigma (t ^ 2) * (11 ^ (2 * 1) * 31 ^ (2 * 1))) := Nat.mul_le_mul hby hbt
      _ = (3 ^ (2 * 2) * 5 ^ (2 * 1) * 11 ^ (2 * 1) * 31 ^ (2 * 1)) *
          (sigma (y ^ 2) * sigma (t ^ 2)) := by ring
      _ = (3 ^ (2 * 2) * 5 ^ (2 * 1) * 11 ^ (2 * 1) * 31 ^ (2 * 1)) *
          ((2 * y ^ 2 - 1) * t ^ 2) := by rw [heq]
      _ ≤ (3 ^ (2 * 2) * 5 ^ (2 * 1) * 11 ^ (2 * 1) * 31 ^ (2 * 1)) *
          ((2 * y ^ 2) * t ^ 2) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
      _ = (2 * (3 ^ (2 * 2) * 5 ^ (2 * 1) * 11 ^ (2 * 1) * 31 ^ (2 * 1))) *
          (y ^ 2 * t ^ 2) := by ring
  have hnum := Nat.le_of_mul_le_mul_right hprod
    (Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero hy_ne) 2) (pow_pos (Nat.pos_of_ne_zero ht_ne) 2))
  rw [show 2 * 1 = 2 by decide, show 2 * 2 = 4 by decide, hs3_4, hs5, hs11, hs31] at hnum
  norm_num at hnum

end Helpers

theorem main : H1 → H2 → OMA.R_mo_412500_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 y t hy19 hy_odd ht_odd hcop_yt hp hcop_pt hnot11 hp_dvd hdiv_dvd heq
  have ht_ne : t ≠ 0 := by obtain ⟨k, hk⟩ := ht_odd; omega
  have hnot12 : ¬ (y.factorization 3 = 1 ∧ y.factorization 5 = 2) :=
    fun ⟨hv3, hv5⟩ => not_v3_eq1_v5_eq2 hy19 ht_ne hp hv3 hv5 heq
  have hnot21 : ¬ (y.factorization 3 = 2 ∧ y.factorization 5 = 1) :=
    fun ⟨hv3, hv5⟩ => not_v3_eq2_v5_eq1 hy19 ht_ne hp hv3 hv5 heq
  have hnot37 : ¬ (3 ∣ y ∧ y.factorization 7 = 1) :=
    fun ⟨h3y, hv7⟩ => not_dvd3_v7_eq1 hy19 hcop_yt hp h3y hv7 heq
  by_cases hy25 : y = 25
  · subst hy25
    have hp3 : Nat.Prime 3 := by decide
    have hp11 : Nat.Prime 11 := by decide
    have hp71 : Nat.Prime 71 := by norm_num
    have hs625 : sigma (25 ^ 2) = 781 := by
      rw [show (25 : ℕ) ^ 2 = 5 ^ 4 by norm_num, sigma_prime_pow 5 4 (by decide)]; decide
    have hp1249 : 2 * 25 ^ 2 - 1 = 1249 := by decide
    have hg1 : Nat.gcd 781 1249 = 1 := by decide
    rw [hs625, hp1249] at heq hp_dvd hdiv_dvd
    rw [hg1, Nat.div_one] at hp_dvd hdiv_dvd
    rw [hp1249] at hcop_pt
    have h11t : 11 ∣ t := hp11.dvd_of_dvd_pow ((by decide : 11 ∣ 781).trans hdiv_dvd)
    have h71t : 71 ∣ t := hp71.dvd_of_dvd_pow ((by decide : 71 ∣ 781).trans hdiv_dvd)
    have hnd3 : ¬ (3 ∣ t) := fun h3t => by
      have hs3 : sigma (3 ^ 2) = 13 := by rw [sigma_prime_pow 3 2 hp3]; decide
      have hs11 : sigma (11 ^ 2) = 133 := by rw [sigma_prime_pow 11 2 hp11]; decide
      have hs71 : sigma (71 ^ 2) = 5113 := by rw [sigma_prime_pow 71 2 hp71]; decide
      have hb := abundancy_3 ht_ne hp3 hp11 hp71 (by decide) (by decide) (by decide)
        h3t h11t h71t
      have hmul :
          781 * (sigma (3 ^ 2) * sigma (11 ^ 2) * sigma (71 ^ 2)) * t ^ 2 ≤
          1249 * (3 ^ 2 * 11 ^ 2 * 71 ^ 2) * t ^ 2 := by
        calc
          781 * (sigma (3 ^ 2) * sigma (11 ^ 2) * sigma (71 ^ 2)) * t ^ 2
              = 781 * (sigma (3 ^ 2) * sigma (11 ^ 2) * sigma (71 ^ 2) * t ^ 2) := by ring
          _ ≤ 781 * (sigma (t ^ 2) * (3 ^ 2 * 11 ^ 2 * 71 ^ 2)) :=
              Nat.mul_le_mul_left 781 hb
          _ = (781 * sigma (t ^ 2)) * (3 ^ 2 * 11 ^ 2 * 71 ^ 2) := by ring
          _ = (1249 * t ^ 2) * (3 ^ 2 * 11 ^ 2 * 71 ^ 2) := by rw [heq]
          _ = 1249 * (3 ^ 2 * 11 ^ 2 * 71 ^ 2) * t ^ 2 := by ring
      have hnum := Nat.le_of_mul_le_mul_right hmul (pow_pos (Nat.pos_of_ne_zero ht_ne) 2)
      rw [hs3, hs11, hs71] at hnum
      norm_num at hnum
    exact h1 t ht_odd hcop_yt hcop_pt h11t h71t hp_dvd hnd3 heq
  · have hy27 : 27 ≤ y := by
      by_contra hlt
      have hy_cases : y = 19 ∨ y = 21 ∨ y = 23 := by obtain ⟨k, hk⟩ := hy_odd; omega
      rcases hy_cases with rfl | rfl | rfl
      · norm_num at hp
      · have hv7 : (21 : ℕ).factorization 7 = 1 := by
          rw [show (21 : ℕ) = 3 * 7 by decide,
            Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
            (by decide : Nat.Prime 7).factorization_self,
            (by decide : Nat.Prime 3).factorization, Finsupp.single_eq_of_ne (by decide)]
        exact hnot37 ⟨by decide, hv7⟩
      · norm_num at hp
    exact h2 y t hy27 hy_odd ht_odd hcop_yt hp hcop_pt hnot11 hnot12 hnot21 hnot37
      hp_dvd hdiv_dvd heq

end OMA.R_mo_412500_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
