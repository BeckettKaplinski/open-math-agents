import OMAReductions.R_mo_412500_R2_H1_R1_H2_R1
import Mathlib

/-!
# Splitting `y = 11` vs `13 ≤ y` in `mo-412500.R2.H1.R1.H2.R1.H2`

In `mo-412500.R2.H1.R1.H2.R1.H2`, we have odd `y ≥ 11` with `2 * y ^ 2 - 1` prime and
`sigma (y ^ 2) * sigma (t ^ 2) = (2 * y ^ 2 - 1) * t ^ 2`.

For `y = 11`, we have `sigma (11 ^ 2) = 133 = 7 * 19`, `2 * 11 ^ 2 - 1 = 241`, and
`gcd(133, 241) = 1`. Thus `7 ∣ t`, `19 ∣ t`, `241 ∣ sigma (t ^ 2)`, and if `3 ∣ t` then
exact abundancy `I(3^2 * 7^2 * 19^2 * q^2) > 241/133` eliminates every prime
`q ∈ {5, 13, 17, 23, 29, 31, 37, 41, 43}`.

This splits `mo-412500.R2.H1.R1.H2.R1.H2` into the sharpened `y = 11` case (`H1`) and
the `13 ≤ y` case (`H2`).
-/

namespace OMA.R_mo_412500_R2_H1_R1_H2_R1_H2_R1

open OMA.S_mo_412500 (sigma)

/-- The sharpened `y = 11` case: `133 * sigma (t ^ 2) ≠ 241 * t ^ 2`, strengthened with
`7 ∣ t`, `19 ∣ t`, `241 ∣ sigma (t ^ 2)`, and abundancy exclusions under `3 ∣ t`. -/
def H1 : Prop :=
  ∀ t : ℕ, Odd t → Nat.Coprime 11 t → Nat.Coprime 241 t →
    7 ∣ t → 19 ∣ t → 241 ∣ sigma (t ^ 2) →
    (3 ∣ t → ¬ (5 ∣ t) ∧ ¬ (13 ∣ t) ∧ ¬ (17 ∣ t) ∧ ¬ (23 ∣ t) ∧ ¬ (29 ∣ t) ∧
      ¬ (31 ∣ t) ∧ ¬ (37 ∣ t) ∧ ¬ (41 ∣ t) ∧ ¬ (43 ∣ t)) →
    133 * sigma (t ^ 2) ≠ 241 * t ^ 2

/-- The `13 ≤ y` case (with `y = 11` split off). -/
def H2 : Prop :=
  ∀ y t : ℕ, 13 ≤ y → Odd y → Odd t → Nat.Coprime y t →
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

private lemma not_dvd_factor_pow_succ {q t u a : ℕ} (hq : q.Prime) (ht : t ≠ 0)
    (htu : t = a * q ^ t.factorization q * u) : ¬ q ∣ u := by
  intro ⟨v, hv⟩
  have h1 : q ^ (t.factorization q + 1) ∣ t := ⟨a * v, by
    calc t = a * q ^ t.factorization q * u := htu
         _ = a * q ^ t.factorization q * (q * v) := by rw [hv]
         _ = q ^ (t.factorization q + 1) * (a * v) := by rw [pow_succ]; ring⟩
  exact Nat.not_succ_le_self _ ((Nat.Prime.pow_dvd_iff_le_factorization hq ht).mp h1)

private lemma not_abundancy_4_y11 {t q : ℕ}
    (ht : t ≠ 0) (hq : q.Prime)
    (h3q : 3 ≠ q) (h7q : 7 ≠ q) (h19q : 19 ≠ q)
    (h3 : 3 ∣ t) (h7 : 7 ∣ t) (h19 : 19 ∣ t) (hdq : q ∣ t)
    (heq : 133 * sigma (t ^ 2) = 241 * t ^ 2)
    (hgt : 241 * (3 ^ 2 * 7 ^ 2 * 19 ^ 2 * q ^ 2) <
      133 * sigma (3 ^ 2) * sigma (7 ^ 2) * sigma (19 ^ 2) * sigma (q ^ 2)) : False := by
  have hp3 : Nat.Prime 3 := by decide
  have hp7 : Nat.Prime 7 := by decide
  have hp19 : Nat.Prime 19 := by decide
  set e₁ := t.factorization 3
  set e₂ := t.factorization 7
  set e₃ := t.factorization 19
  set e₄ := t.factorization q
  have he1 : 1 ≤ e₁ := hp3.factorization_pos_of_dvd ht h3
  have he2 : 1 ≤ e₂ := hp7.factorization_pos_of_dvd ht h7
  have he3 : 1 ≤ e₃ := hp19.factorization_pos_of_dvd ht h19
  have he4 : 1 ≤ e₄ := hq.factorization_pos_of_dvd ht hdq
  have hd12 : 3 ^ e₁ * 7 ^ e₂ ∣ t :=
    ((by decide : Nat.Coprime 3 7).pow _ _).mul_dvd_of_dvd_of_dvd
      (Nat.ordProj_dvd t 3) (Nat.ordProj_dvd t 7)
  have hd123 : 3 ^ e₁ * 7 ^ e₂ * 19 ^ e₃ ∣ t :=
    (((by decide : Nat.Coprime 3 19).pow _ _).mul_left
      ((by decide : Nat.Coprime 7 19).pow _ _)).mul_dvd_of_dvd_of_dvd
      hd12 (Nat.ordProj_dvd t 19)
  have hdvd : 3 ^ e₁ * 7 ^ e₂ * 19 ^ e₃ * q ^ e₄ ∣ t :=
    (((((Nat.coprime_primes hp3 hq).mpr h3q).pow _ _).mul_left
      (((Nat.coprime_primes hp7 hq).mpr h7q).pow _ _)).mul_left
      (((Nat.coprime_primes hp19 hq).mpr h19q).pow _ _)).mul_dvd_of_dvd_of_dvd
      hd123 (Nat.ordProj_dvd t q)
  set u := t / (3 ^ e₁ * 7 ^ e₂ * 19 ^ e₃ * q ^ e₄)
  have htu : t = 3 ^ e₁ * 7 ^ e₂ * 19 ^ e₃ * q ^ e₄ * u := (Nat.mul_div_cancel' hdvd).symm
  have hu_pos : 0 < u := Nat.pos_of_ne_zero fun hu0 => ht (by rw [htu, hu0, mul_zero])
  have hnd1 : ¬ 3 ∣ u := not_dvd_factor_pow_succ hp3 ht (a := 7 ^ e₂ * 19 ^ e₃ * q ^ e₄) (by
    calc t = 3 ^ e₁ * 7 ^ e₂ * 19 ^ e₃ * q ^ e₄ * u := htu
         _ = (7 ^ e₂ * 19 ^ e₃ * q ^ e₄) * 3 ^ e₁ * u := by ring)
  have hnd2 : ¬ 7 ∣ u := not_dvd_factor_pow_succ hp7 ht (a := 3 ^ e₁ * 19 ^ e₃ * q ^ e₄) (by
    calc t = 3 ^ e₁ * 7 ^ e₂ * 19 ^ e₃ * q ^ e₄ * u := htu
         _ = (3 ^ e₁ * 19 ^ e₃ * q ^ e₄) * 7 ^ e₂ * u := by ring)
  have hnd3 : ¬ 19 ∣ u := not_dvd_factor_pow_succ hp19 ht (a := 3 ^ e₁ * 7 ^ e₂ * q ^ e₄) (by
    calc t = 3 ^ e₁ * 7 ^ e₂ * 19 ^ e₃ * q ^ e₄ * u := htu
         _ = (3 ^ e₁ * 7 ^ e₂ * q ^ e₄) * 19 ^ e₃ * u := by ring)
  have hnd4 : ¬ q ∣ u := not_dvd_factor_pow_succ hq ht (a := 3 ^ e₁ * 7 ^ e₂ * 19 ^ e₃) (by
    calc t = 3 ^ e₁ * 7 ^ e₂ * 19 ^ e₃ * q ^ e₄ * u := htu
         _ = (3 ^ e₁ * 7 ^ e₂ * 19 ^ e₃) * q ^ e₄ * u := by ring)
  have hc2_12 : Nat.Coprime (3 ^ (2 * e₁)) (7 ^ (2 * e₂)) :=
    (by decide : Nat.Coprime 3 7).pow _ _
  have hc2_13 : Nat.Coprime (3 ^ (2 * e₁)) (19 ^ (2 * e₃)) :=
    (by decide : Nat.Coprime 3 19).pow _ _
  have hc2_14 : Nat.Coprime (3 ^ (2 * e₁)) (q ^ (2 * e₄)) :=
    ((Nat.coprime_primes hp3 hq).mpr h3q).pow _ _
  have hc2_23 : Nat.Coprime (7 ^ (2 * e₂)) (19 ^ (2 * e₃)) :=
    (by decide : Nat.Coprime 7 19).pow _ _
  have hc2_24 : Nat.Coprime (7 ^ (2 * e₂)) (q ^ (2 * e₄)) :=
    ((Nat.coprime_primes hp7 hq).mpr h7q).pow _ _
  have hc2_34 : Nat.Coprime (19 ^ (2 * e₃)) (q ^ (2 * e₄)) :=
    ((Nat.coprime_primes hp19 hq).mpr h19q).pow _ _
  have hcu1 : Nat.Coprime (3 ^ (2 * e₁)) (u ^ 2) :=
    ((hp3.coprime_iff_not_dvd.mpr hnd1).pow_left _).pow_right _
  have hcu2 : Nat.Coprime (7 ^ (2 * e₂)) (u ^ 2) :=
    ((hp7.coprime_iff_not_dvd.mpr hnd2).pow_left _).pow_right _
  have hcu3 : Nat.Coprime (19 ^ (2 * e₃)) (u ^ 2) :=
    ((hp19.coprime_iff_not_dvd.mpr hnd3).pow_left _).pow_right _
  have hcu4 : Nat.Coprime (q ^ (2 * e₄)) (u ^ 2) :=
    ((hq.coprime_iff_not_dvd.mpr hnd4).pow_left _).pow_right _
  have ht2 : t ^ 2 = (3 ^ (2 * e₁) * 7 ^ (2 * e₂) * 19 ^ (2 * e₃) * q ^ (2 * e₄)) * u ^ 2 := by
    calc t ^ 2 = (3 ^ e₁ * 7 ^ e₂ * 19 ^ e₃ * q ^ e₄ * u) ^ 2 := by rw [htu]
         _ = (3 ^ (2 * e₁) * 7 ^ (2 * e₂) * 19 ^ (2 * e₃) * q ^ (2 * e₄)) * u ^ 2 := by
             rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
               Nat.mul_comm e₁ 2, Nat.mul_comm e₂ 2, Nat.mul_comm e₃ 2, Nat.mul_comm e₄ 2]
  have hsig_t2 : sigma (t ^ 2) =
      sigma (3 ^ (2 * e₁)) * sigma (7 ^ (2 * e₂)) * sigma (19 ^ (2 * e₃)) *
        sigma (q ^ (2 * e₄)) * sigma (u ^ 2) := by
    rw [ht2, sigma_mul_coprime (((hcu1.mul_left hcu2).mul_left hcu3).mul_left hcu4),
      sigma_mul_coprime ((hc2_14.mul_left hc2_24).mul_left hc2_34),
      sigma_mul_coprime (hc2_13.mul_left hc2_23), sigma_mul_coprime hc2_12]
  have hm1 := abundancy_mono hp3 (by omega : 2 ≤ 2 * e₁)
  have hm2 := abundancy_mono hp7 (by omega : 2 ≤ 2 * e₂)
  have hm3 := abundancy_mono hp19 (by omega : 2 ≤ 2 * e₃)
  have hm4 := abundancy_mono hq (by omega : 2 ≤ 2 * e₄)
  have hu_le : u ^ 2 ≤ sigma (u ^ 2) := le_sigma (pow_pos hu_pos 2)
  have hbound : sigma (3 ^ 2) * sigma (7 ^ 2) * sigma (19 ^ 2) * sigma (q ^ 2) * t ^ 2 ≤
      sigma (t ^ 2) * (3 ^ 2 * 7 ^ 2 * 19 ^ 2 * q ^ 2) := by
    calc
      sigma (3 ^ 2) * sigma (7 ^ 2) * sigma (19 ^ 2) * sigma (q ^ 2) * t ^ 2
          = (sigma (3 ^ 2) * 3 ^ (2 * e₁)) * (sigma (7 ^ 2) * 7 ^ (2 * e₂)) *
            (sigma (19 ^ 2) * 19 ^ (2 * e₃)) * (sigma (q ^ 2) * q ^ (2 * e₄)) * u ^ 2 := by
            rw [ht2]; ring
      _ ≤ (sigma (3 ^ (2 * e₁)) * 3 ^ 2) * (sigma (7 ^ (2 * e₂)) * 7 ^ 2) *
          (sigma (19 ^ (2 * e₃)) * 19 ^ 2) * (sigma (q ^ (2 * e₄)) * q ^ 2) * sigma (u ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm1 hm2) hm3) hm4) hu_le
      _ = sigma (t ^ 2) * (3 ^ 2 * 7 ^ 2 * 19 ^ 2 * q ^ 2) := by rw [hsig_t2]; ring
  have hmul :
      133 * sigma (3 ^ 2) * sigma (7 ^ 2) * sigma (19 ^ 2) * sigma (q ^ 2) * t ^ 2 ≤
      241 * (3 ^ 2 * 7 ^ 2 * 19 ^ 2 * q ^ 2) * t ^ 2 := by
    calc
      133 * sigma (3 ^ 2) * sigma (7 ^ 2) * sigma (19 ^ 2) * sigma (q ^ 2) * t ^ 2
          = 133 * (sigma (3 ^ 2) * sigma (7 ^ 2) * sigma (19 ^ 2) *
              sigma (q ^ 2) * t ^ 2) := by ring
      _ ≤ 133 * (sigma (t ^ 2) * (3 ^ 2 * 7 ^ 2 * 19 ^ 2 * q ^ 2)) :=
          Nat.mul_le_mul_left 133 hbound
      _ = (133 * sigma (t ^ 2)) * (3 ^ 2 * 7 ^ 2 * 19 ^ 2 * q ^ 2) := by ring
      _ = (241 * t ^ 2) * (3 ^ 2 * 7 ^ 2 * 19 ^ 2 * q ^ 2) := by rw [heq]
      _ = 241 * (3 ^ 2 * 7 ^ 2 * 19 ^ 2 * q ^ 2) * t ^ 2 := by ring
  have hnum := Nat.le_of_mul_le_mul_right hmul (pow_pos (Nat.pos_of_ne_zero ht) 2)
  omega

end Helpers

theorem main : H1 → H2 → OMA.R_mo_412500_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 y t hy11 hy_odd ht_odd hcop_yt hp hcop_pt hp_dvd hdiv_dvd heq
  by_cases hy_eq : y = 11
  · subst hy_eq
    have hs121 : sigma (11 ^ 2) = 133 := by rw [sigma_prime_pow 11 2 (by decide)]; decide
    have hp241 : 2 * 11 ^ 2 - 1 = 241 := by decide
    have hg1 : Nat.gcd 133 241 = 1 := by decide
    rw [hs121, hp241] at heq hp_dvd hdiv_dvd
    rw [hg1, Nat.div_one] at hp_dvd hdiv_dvd
    rw [hp241] at hcop_pt
    have h7 : 7 ∣ t := (by decide : Nat.Prime 7).dvd_of_dvd_pow
      ((by decide : 7 ∣ 133).trans hdiv_dvd)
    have h19 : 19 ∣ t := (by decide : Nat.Prime 19).dvd_of_dvd_pow
      ((by decide : 19 ∣ 133).trans hdiv_dvd)
    have ht_ne : t ≠ 0 := by obtain ⟨k, hk⟩ := ht_odd; omega
    have h3_excl : 3 ∣ t → ¬ (5 ∣ t) ∧ ¬ (13 ∣ t) ∧ ¬ (17 ∣ t) ∧ ¬ (23 ∣ t) ∧ ¬ (29 ∣ t) ∧
        ¬ (31 ∣ t) ∧ ¬ (37 ∣ t) ∧ ¬ (41 ∣ t) ∧ ¬ (43 ∣ t) := by
      intro h3
      have hs3 : sigma (3 ^ 2) = 13 := by rw [sigma_prime_pow 3 2 (by decide)]; decide
      have hs7 : sigma (7 ^ 2) = 57 := by rw [sigma_prime_pow 7 2 (by decide)]; decide
      have hs19 : sigma (19 ^ 2) = 381 := by rw [sigma_prime_pow 19 2 (by decide)]; decide
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hd
        have hsq : sigma (5 ^ 2) = 31 := by rw [sigma_prime_pow 5 2 (by decide)]; decide
        exact not_abundancy_4_y11 ht_ne (by decide) (by decide) (by decide) (by decide)
          h3 h7 h19 hd heq (by rw [hs3, hs7, hs19, hsq]; norm_num)
      · intro hd
        have hsq : sigma (13 ^ 2) = 183 := by rw [sigma_prime_pow 13 2 (by decide)]; decide
        exact not_abundancy_4_y11 ht_ne (by decide) (by decide) (by decide) (by decide)
          h3 h7 h19 hd heq (by rw [hs3, hs7, hs19, hsq]; norm_num)
      · intro hd
        have hsq : sigma (17 ^ 2) = 307 := by rw [sigma_prime_pow 17 2 (by decide)]; decide
        exact not_abundancy_4_y11 ht_ne (by decide) (by decide) (by decide) (by decide)
          h3 h7 h19 hd heq (by rw [hs3, hs7, hs19, hsq]; norm_num)
      · intro hd
        have hsq : sigma (23 ^ 2) = 553 := by rw [sigma_prime_pow 23 2 (by decide)]; decide
        exact not_abundancy_4_y11 ht_ne (by decide) (by decide) (by decide) (by decide)
          h3 h7 h19 hd heq (by rw [hs3, hs7, hs19, hsq]; norm_num)
      · intro hd
        have hsq : sigma (29 ^ 2) = 871 := by rw [sigma_prime_pow 29 2 (by decide)]; decide
        exact not_abundancy_4_y11 ht_ne (by decide) (by decide) (by decide) (by decide)
          h3 h7 h19 hd heq (by rw [hs3, hs7, hs19, hsq]; norm_num)
      · intro hd
        have hsq : sigma (31 ^ 2) = 993 := by rw [sigma_prime_pow 31 2 (by decide)]; decide
        exact not_abundancy_4_y11 ht_ne (by decide) (by decide) (by decide) (by decide)
          h3 h7 h19 hd heq (by rw [hs3, hs7, hs19, hsq]; norm_num)
      · intro hd
        have hsq : sigma (37 ^ 2) = 1407 := by rw [sigma_prime_pow 37 2 (by decide)]; decide
        exact not_abundancy_4_y11 ht_ne (by decide) (by decide) (by decide) (by decide)
          h3 h7 h19 hd heq (by rw [hs3, hs7, hs19, hsq]; norm_num)
      · intro hd
        have hsq : sigma (41 ^ 2) = 1723 := by rw [sigma_prime_pow 41 2 (by decide)]; decide
        exact not_abundancy_4_y11 ht_ne (by decide) (by decide) (by decide) (by decide)
          h3 h7 h19 hd heq (by rw [hs3, hs7, hs19, hsq]; norm_num)
      · intro hd
        have hsq : sigma (43 ^ 2) = 1893 := by rw [sigma_prime_pow 43 2 (by decide)]; decide
        exact not_abundancy_4_y11 ht_ne (by decide) (by decide) (by decide) (by decide)
          h3 h7 h19 hd heq (by rw [hs3, hs7, hs19, hsq]; norm_num)
    exact h1 t ht_odd hcop_yt hcop_pt h7 h19 hp_dvd h3_excl heq
  · have hy13 : 13 ≤ y := by
      obtain ⟨k, hk⟩ := hy_odd
      omega
    exact h2 y t hy13 hy_odd ht_odd hcop_yt hp hcop_pt hp_dvd hdiv_dvd heq

end OMA.R_mo_412500_R2_H1_R1_H2_R1_H2_R1
