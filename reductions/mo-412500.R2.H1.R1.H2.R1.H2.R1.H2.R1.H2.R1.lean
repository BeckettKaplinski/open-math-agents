import OMAReductions.R_mo_412500_R2_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Eliminating the infinite family `v_3(y) = 1 ∧ v_5(y) = 1` and splitting `y = 17` vs `19 ≤ y`

In `mo-412500.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2`, we have odd `y ≥ 15` with `2 * y ^ 2 - 1`
prime and `sigma (y ^ 2) * sigma (t ^ 2) = (2 * y ^ 2 - 1) * t ^ 2`.

Unconditional Lean theorems proved in this file:
1. `not_v3_eq1_v5_eq1`: for any `y ≥ 15` with `y.factorization 3 = 1` and
   `y.factorization 5 = 1`, we have `13 = sigma (3 ^ 2) ∣ sigma (y ^ 2)` and
   `31 = sigma (5 ^ 2) ∣ sigma (y ^ 2)`. Since `2 * y ^ 2 - 1 ≥ 449 > 31` is prime,
   `13 ∣ t` and `31 ∣ t`. Applying `abundancy_2` to `(y, 3, 5)` and `(t, 13, 31)` gives
   `403 * 181719 * y ^ 2 * t ^ 2 ≤ 225 * 162409 * (2 * y ^ 2 - 1) * t ^ 2 ≤ 450 * 162409 * y ^ 2 * t ^ 2`,
   contradicting `73232757 > 73084050`. In particular, `y = 15` is eliminated.
2. Splitting `y = 17` (`sigma (17 ^ 2) = 307`, `2 * 17 ^ 2 - 1 = 577`, `gcd(307, 577) = 1`,
   forcing `307 ∣ t` and `577 ∣ sigma (t ^ 2)`) from `19 ≤ y` with
   `¬ (y.factorization 3 = 1 ∧ y.factorization 5 = 1)`.
-/

namespace OMA.R_mo_412500_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_mo_412500 (sigma)

/-- The sharpened `y = 17` case: `307 * sigma (t ^ 2) ≠ 577 * t ^ 2`, strengthened with
`307 ∣ t` and `577 ∣ sigma (t ^ 2)`. -/
def H1 : Prop :=
  ∀ t : ℕ, Odd t → Nat.Coprime 17 t → Nat.Coprime 577 t →
    307 ∣ t → 577 ∣ sigma (t ^ 2) →
    307 * sigma (t ^ 2) ≠ 577 * t ^ 2

/-- The `19 ≤ y` case, with the infinite family `v_3(y) = 1 ∧ v_5(y) = 1` eliminated. -/
def H2 : Prop :=
  ∀ y t : ℕ, 19 ≤ y → Odd y → Odd t → Nat.Coprime y t →
    Nat.Prime (2 * y ^ 2 - 1) → Nat.Coprime (2 * y ^ 2 - 1) t →
    ¬ (y.factorization 3 = 1 ∧ y.factorization 5 = 1) →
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

private lemma abundancy_2 {n p₁ p₂ : ℕ}
    (hn : n ≠ 0) (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (h12 : p₁ ≠ p₂)
    (hd1 : p₁ ∣ n) (hd2 : p₂ ∣ n) :
    sigma (p₁ ^ 2) * sigma (p₂ ^ 2) * n ^ 2 ≤ sigma (n ^ 2) * (p₁ ^ 2 * p₂ ^ 2) := by
  set e₁ := n.factorization p₁
  set e₂ := n.factorization p₂
  have he1 : 1 ≤ e₁ := hp₁.factorization_pos_of_dvd hn hd1
  have he2 : 1 ≤ e₂ := hp₂.factorization_pos_of_dvd hn hd2
  have hc12 : Nat.Coprime (p₁ ^ e₁) (p₂ ^ e₂) := ((Nat.coprime_primes hp₁ hp₂).mpr h12).pow _ _
  have hdvd : p₁ ^ e₁ * p₂ ^ e₂ ∣ n :=
    hc12.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd n p₁) (Nat.ordProj_dvd n p₂)
  set u := n / (p₁ ^ e₁ * p₂ ^ e₂)
  have hnu : n = p₁ ^ e₁ * p₂ ^ e₂ * u := (Nat.mul_div_cancel' hdvd).symm
  have hu_pos : 0 < u := Nat.pos_of_ne_zero fun hu0 => hn (by rw [hnu, hu0, mul_zero])
  have hnd1 : ¬ p₁ ∣ u := not_dvd_factor_pow_succ hp₁ hn (a := p₂ ^ e₂) (by
    calc n = p₁ ^ e₁ * p₂ ^ e₂ * u := hnu
         _ = p₂ ^ e₂ * p₁ ^ e₁ * u := by ring)
  have hnd2 : ¬ p₂ ∣ u := not_dvd_factor_pow_succ hp₂ hn (a := p₁ ^ e₁) (by
    calc n = p₁ ^ e₁ * p₂ ^ e₂ * u := hnu
         _ = p₁ ^ e₁ * p₂ ^ e₂ * u := rfl)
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
  have hm1 := abundancy_mono hp₁ (by omega : 2 ≤ 2 * e₁)
  have hm2 := abundancy_mono hp₂ (by omega : 2 ≤ 2 * e₂)
  have hu_le : u ^ 2 ≤ sigma (u ^ 2) := le_sigma (pow_pos hu_pos 2)
  calc
    sigma (p₁ ^ 2) * sigma (p₂ ^ 2) * n ^ 2
        = (sigma (p₁ ^ 2) * p₁ ^ (2 * e₁)) * (sigma (p₂ ^ 2) * p₂ ^ (2 * e₂)) * u ^ 2 := by
          rw [hn2]; ring
    _ ≤ (sigma (p₁ ^ (2 * e₁)) * p₁ ^ 2) * (sigma (p₂ ^ (2 * e₂)) * p₂ ^ 2) * sigma (u ^ 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul hm1 hm2) hu_le
    _ = sigma (n ^ 2) * (p₁ ^ 2 * p₂ ^ 2) := by rw [hsig_n2]; ring

private lemma not_v3_eq1_v5_eq1 {y t : ℕ}
    (hy15 : 15 ≤ y) (ht_ne : t ≠ 0) (hp : Nat.Prime (2 * y ^ 2 - 1))
    (hv3 : y.factorization 3 = 1) (hv5 : y.factorization 5 = 1)
    (heq : sigma (y ^ 2) * sigma (t ^ 2) = (2 * y ^ 2 - 1) * t ^ 2) : False := by
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp31 : Nat.Prime 31 := by decide
  have hy_ne : y ≠ 0 := by omega
  have hs3 : sigma (3 ^ 2) = 13 := by rw [sigma_prime_pow 3 2 hp3]; decide
  have hs5 : sigma (5 ^ 2) = 31 := by rw [sigma_prime_pow 5 2 hp5]; decide
  have hs13 : sigma (13 ^ 2) = 183 := by rw [sigma_prime_pow 13 2 hp13]; decide
  have hs31 : sigma (31 ^ 2) = 993 := by rw [sigma_prime_pow 31 2 hp31]; decide
  have h3_dvd : 3 ∣ y := by
    have : 3 ^ 1 ∣ y := (Nat.Prime.pow_dvd_iff_le_factorization hp3 hy_ne).mpr (by omega)
    simpa using this
  have h5_dvd : 5 ∣ y := by
    have : 5 ^ 1 ∣ y := (Nat.Prime.pow_dvd_iff_le_factorization hp5 hy_ne).mpr (by omega)
    simpa using this
  have hp_gt : 31 < 2 * y ^ 2 - 1 := by
    have : 225 ≤ y ^ 2 := by nlinarith
    omega
  have h13_dvd_t : 13 ∣ t := by
    have hsd : 13 ∣ sigma (y ^ 2) := by
      have h := sigma_prime_pow_dvd_sigma_sq hp3 hy_ne
      rw [hv3, Nat.mul_one, hs3] at h
      exact h
    have hmul : 13 ∣ (2 * y ^ 2 - 1) * t ^ 2 := by
      rw [← heq]
      exact dvd_mul_of_dvd_left hsd _
    have hcop : Nat.Coprime 13 (2 * y ^ 2 - 1) :=
      (Nat.coprime_primes hp13 hp).mpr (by omega)
    exact hp13.dvd_of_dvd_pow (hcop.dvd_of_dvd_mul_left hmul)
  have h31_dvd_t : 31 ∣ t := by
    have hsd : 31 ∣ sigma (y ^ 2) := by
      have h := sigma_prime_pow_dvd_sigma_sq hp5 hy_ne
      rw [hv5, Nat.mul_one, hs5] at h
      exact h
    have hmul : 31 ∣ (2 * y ^ 2 - 1) * t ^ 2 := by
      rw [← heq]
      exact dvd_mul_of_dvd_left hsd _
    have hcop : Nat.Coprime 31 (2 * y ^ 2 - 1) :=
      (Nat.coprime_primes hp31 hp).mpr (by omega)
    exact hp31.dvd_of_dvd_pow (hcop.dvd_of_dvd_mul_left hmul)
  have hby := abundancy_2 hy_ne hp3 hp5 (by decide) h3_dvd h5_dvd
  have hbt := abundancy_2 ht_ne hp13 hp31 (by decide) h13_dvd_t h31_dvd_t
  have hprod :
      (sigma (3 ^ 2) * sigma (5 ^ 2) * sigma (13 ^ 2) * sigma (31 ^ 2)) * (y ^ 2 * t ^ 2) ≤
      (2 * (3 ^ 2 * 5 ^ 2 * 13 ^ 2 * 31 ^ 2)) * (y ^ 2 * t ^ 2) := by
    calc
      (sigma (3 ^ 2) * sigma (5 ^ 2) * sigma (13 ^ 2) * sigma (31 ^ 2)) * (y ^ 2 * t ^ 2)
          = (sigma (3 ^ 2) * sigma (5 ^ 2) * y ^ 2) *
            (sigma (13 ^ 2) * sigma (31 ^ 2) * t ^ 2) := by ring
      _ ≤ (sigma (y ^ 2) * (3 ^ 2 * 5 ^ 2)) * (sigma (t ^ 2) * (13 ^ 2 * 31 ^ 2)) :=
          Nat.mul_le_mul hby hbt
      _ = (3 ^ 2 * 5 ^ 2 * 13 ^ 2 * 31 ^ 2) * (sigma (y ^ 2) * sigma (t ^ 2)) := by ring
      _ = (3 ^ 2 * 5 ^ 2 * 13 ^ 2 * 31 ^ 2) * ((2 * y ^ 2 - 1) * t ^ 2) := by rw [heq]
      _ ≤ (3 ^ 2 * 5 ^ 2 * 13 ^ 2 * 31 ^ 2) * ((2 * y ^ 2) * t ^ 2) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
      _ = (2 * (3 ^ 2 * 5 ^ 2 * 13 ^ 2 * 31 ^ 2)) * (y ^ 2 * t ^ 2) := by ring
  have hnum := Nat.le_of_mul_le_mul_right hprod
    (Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero hy_ne) 2) (pow_pos (Nat.pos_of_ne_zero ht_ne) 2))
  rw [hs3, hs5, hs13, hs31] at hnum
  norm_num at hnum

end Helpers

theorem main : H1 → H2 → OMA.R_mo_412500_R2_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 y t hy15 hy_odd ht_odd hcop_yt hp hcop_pt hp_dvd hdiv_dvd heq
  have ht_ne : t ≠ 0 := by obtain ⟨k, hk⟩ := ht_odd; omega
  have hnot_35 : ¬ (y.factorization 3 = 1 ∧ y.factorization 5 = 1) :=
    fun ⟨hv3, hv5⟩ => not_v3_eq1_v5_eq1 hy15 ht_ne hp hv3 hv5 heq
  by_cases hy17 : y = 17
  · subst hy17
    have hs289 : sigma (17 ^ 2) = 307 := by rw [sigma_prime_pow 17 2 (by decide)]; decide
    have hp577 : 2 * 17 ^ 2 - 1 = 577 := by decide
    have hg1 : Nat.gcd 307 577 = 1 := by decide
    rw [hs289, hp577] at heq hp_dvd hdiv_dvd
    rw [hg1, Nat.div_one] at hp_dvd hdiv_dvd
    rw [hp577] at hcop_pt
    have h307 : 307 ∣ t := (by norm_num : Nat.Prime 307).dvd_of_dvd_pow hdiv_dvd
    exact h1 t ht_odd hcop_yt hcop_pt h307 hp_dvd heq
  · have hy19 : 19 ≤ y := by
      by_contra hlt
      have hy_eq : y = 15 := by obtain ⟨k, hk⟩ := hy_odd; omega
      subst hy_eq
      have hv3 : (15 : ℕ).factorization 3 = 1 := by
        rw [show (15 : ℕ) = 3 * 5 by decide,
          Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
          (by decide : Nat.Prime 3).factorization_self,
          (by decide : Nat.Prime 5).factorization, Finsupp.single_eq_of_ne (by decide)]
        rfl
      have hv5 : (15 : ℕ).factorization 5 = 1 := by
        rw [show (15 : ℕ) = 3 * 5 by decide,
          Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
          (by decide : Nat.Prime 5).factorization_self,
          (by decide : Nat.Prime 3).factorization, Finsupp.single_eq_of_ne (by decide)]
      exact hnot_35 ⟨hv3, hv5⟩
    exact h2 y t hy19 hy_odd ht_odd hcop_yt hp hcop_pt hnot_35 hp_dvd hdiv_dvd heq

end OMA.R_mo_412500_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
