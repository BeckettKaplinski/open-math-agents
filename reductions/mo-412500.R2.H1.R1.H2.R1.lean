import OMAReductions.R_mo_412500_R2_H1_R1
import Mathlib

/-!
# Elimination of `y = 5, 9` and abundancy obstructions for `y = 7` in `mo-412500.R2.H1.R1.H2`

In `mo-412500.R2.H1.R1.H2`, we have odd `y ≥ 5` with `2 * y ^ 2 - 1` prime and
`sigma (y ^ 2) * sigma (t ^ 2) = (2 * y ^ 2 - 1) * t ^ 2`.

Unconditional Lean theorems proved in this file:
1. `y ≠ 5` (since `2 * 5 ^ 2 - 1 = 49 = 7 ^ 2` is not prime) and `y ≠ 9` (since
   `2 * 9 ^ 2 - 1 = 161 = 7 * 23` is not prime), so every non-`7` case satisfies `11 ≤ y`.
2. For `y = 7` (`57 * sigma (t ^ 2) = 97 * t ^ 2`, `7 ∤ t`, `97 ∤ t`):
   - `3 ∣ t`, `19 ∣ t`, and `97 ∣ sigma (t ^ 2)` (since `gcd(57, 97) = 1` and `57 = 3 * 19`);
   - `not_dvd_5_y7`: `¬ (5 ∣ t)`, since `(σ(9)/9) * (σ(25)/25) * (σ(361)/361) = 1.8903 > 97/57`;
   - `not_dvd_11_and_13_y7`: `¬ (11 ∣ t ∧ 13 ∣ t)`, since
     `(σ(9)/9) * (σ(121)/121) * (σ(169)/169) * (σ(361)/361) = 1.8145 > 97/57`.

This splits `mo-412500.R2.H1.R1.H2` into the sharpened `y = 7` case (`H1`) and the
`11 ≤ y` case (`H2`).
-/

namespace OMA.R_mo_412500_R2_H1_R1_H2_R1

open OMA.S_mo_412500 (sigma)

/-- The sharpened `y = 7` case: `57 * sigma (t ^ 2) ≠ 97 * t ^ 2`, strengthened with
`3 ∣ t`, `19 ∣ t`, `97 ∣ sigma (t ^ 2)`, `¬ (5 ∣ t)`, and `¬ (11 ∣ t ∧ 13 ∣ t)`. -/
def H1 : Prop :=
  ∀ t : ℕ, Odd t → Nat.Coprime 7 t → Nat.Coprime 97 t →
    3 ∣ t → 19 ∣ t → 97 ∣ sigma (t ^ 2) → ¬ (5 ∣ t) → ¬ (11 ∣ t ∧ 13 ∣ t) →
    57 * sigma (t ^ 2) ≠ 97 * t ^ 2

/-- The `11 ≤ y` case (with `y = 5` and `y = 9` eliminated). -/
def H2 : Prop :=
  ∀ y t : ℕ, 11 ≤ y → Odd y → Odd t → Nat.Coprime y t →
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

private lemma not_dvd_5_y7 {t : ℕ} (ht : t ≠ 0) (h3 : 3 ∣ t) (h19 : 19 ∣ t)
    (heq : 57 * sigma (t ^ 2) = 97 * t ^ 2) : ¬ (5 ∣ t) := by
  intro h5
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have hp19 : Nat.Prime 19 := by decide
  set e3 := t.factorization 3
  set e5 := t.factorization 5
  set e19 := t.factorization 19
  have he3 : 1 ≤ e3 := hp3.factorization_pos_of_dvd ht h3
  have he5 : 1 ≤ e5 := hp5.factorization_pos_of_dvd ht h5
  have he19 : 1 ≤ e19 := hp19.factorization_pos_of_dvd ht h19
  have hc3_5 : Nat.Coprime (3 ^ e3) (5 ^ e5) := (by decide : Nat.Coprime 3 5).pow _ _
  have hc3_19 : Nat.Coprime (3 ^ e3) (19 ^ e19) := (by decide : Nat.Coprime 3 19).pow _ _
  have hc5_19 : Nat.Coprime (5 ^ e5) (19 ^ e19) := (by decide : Nat.Coprime 5 19).pow _ _
  have hdvd : 3 ^ e3 * 5 ^ e5 * 19 ^ e19 ∣ t :=
    (hc3_19.mul_left hc5_19).mul_dvd_of_dvd_of_dvd
      (hc3_5.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd t 3) (Nat.ordProj_dvd t 5))
      (Nat.ordProj_dvd t 19)
  set u := t / (3 ^ e3 * 5 ^ e5 * 19 ^ e19)
  have htu : t = 3 ^ e3 * 5 ^ e5 * 19 ^ e19 * u := (Nat.mul_div_cancel' hdvd).symm
  have hu_pos : 0 < u := Nat.pos_of_ne_zero fun hu0 => ht (by rw [htu, hu0, mul_zero])
  have hnd3 : ¬ 3 ∣ u := not_dvd_factor_pow_succ hp3 ht (a := 5 ^ e5 * 19 ^ e19) (by
    calc t = 3 ^ e3 * 5 ^ e5 * 19 ^ e19 * u := htu
         _ = (5 ^ e5 * 19 ^ e19) * 3 ^ e3 * u := by ring)
  have hnd5 : ¬ 5 ∣ u := not_dvd_factor_pow_succ hp5 ht (a := 3 ^ e3 * 19 ^ e19) (by
    calc t = 3 ^ e3 * 5 ^ e5 * 19 ^ e19 * u := htu
         _ = (3 ^ e3 * 19 ^ e19) * 5 ^ e5 * u := by ring)
  have hnd19 : ¬ 19 ∣ u := not_dvd_factor_pow_succ hp19 ht (a := 3 ^ e3 * 5 ^ e5) (by
    calc t = 3 ^ e3 * 5 ^ e5 * 19 ^ e19 * u := htu
         _ = (3 ^ e3 * 5 ^ e5) * 19 ^ e19 * u := by ring)
  have hc2_3_5 : Nat.Coprime (3 ^ (2 * e3)) (5 ^ (2 * e5)) := (by decide : Nat.Coprime 3 5).pow _ _
  have hc2_3_19 : Nat.Coprime (3 ^ (2 * e3)) (19 ^ (2 * e19)) := (by decide : Nat.Coprime 3 19).pow _ _
  have hc2_5_19 : Nat.Coprime (5 ^ (2 * e5)) (19 ^ (2 * e19)) := (by decide : Nat.Coprime 5 19).pow _ _
  have hcu3 : Nat.Coprime (3 ^ (2 * e3)) (u ^ 2) := ((hp3.coprime_iff_not_dvd.mpr hnd3).pow_left _).pow_right _
  have hcu5 : Nat.Coprime (5 ^ (2 * e5)) (u ^ 2) := ((hp5.coprime_iff_not_dvd.mpr hnd5).pow_left _).pow_right _
  have hcu19 : Nat.Coprime (19 ^ (2 * e19)) (u ^ 2) := ((hp19.coprime_iff_not_dvd.mpr hnd19).pow_left _).pow_right _
  have ht2 : t ^ 2 = (3 ^ (2 * e3) * 5 ^ (2 * e5) * 19 ^ (2 * e19)) * u ^ 2 := by
    conv_lhs => rw [htu]
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
      Nat.mul_comm e3 2, Nat.mul_comm e5 2, Nat.mul_comm e19 2]
  have hsig_t2 : sigma (t ^ 2) =
      sigma (3 ^ (2 * e3)) * sigma (5 ^ (2 * e5)) * sigma (19 ^ (2 * e19)) * sigma (u ^ 2) := by
    rw [ht2, sigma_mul_coprime ((hcu3.mul_left hcu5).mul_left hcu19),
      sigma_mul_coprime (hc2_3_19.mul_left hc2_5_19), sigma_mul_coprime hc2_3_5]
  have hm3 := abundancy_mono hp3 (by omega : 2 ≤ 2 * e3)
  have hm5 := abundancy_mono hp5 (by omega : 2 ≤ 2 * e5)
  have hm19 := abundancy_mono hp19 (by omega : 2 ≤ 2 * e19)
  have hu_le : u ^ 2 ≤ sigma (u ^ 2) := le_sigma (pow_pos hu_pos 2)
  have hbound : sigma (3 ^ 2) * sigma (5 ^ 2) * sigma (19 ^ 2) * t ^ 2 ≤
      sigma (t ^ 2) * (3 ^ 2 * 5 ^ 2 * 19 ^ 2) := by
    calc
      sigma (3 ^ 2) * sigma (5 ^ 2) * sigma (19 ^ 2) * t ^ 2
          = (sigma (3 ^ 2) * 3 ^ (2 * e3)) * (sigma (5 ^ 2) * 5 ^ (2 * e5)) *
            (sigma (19 ^ 2) * 19 ^ (2 * e19)) * u ^ 2 := by rw [ht2]; ring
      _ ≤ (sigma (3 ^ (2 * e3)) * 3 ^ 2) * (sigma (5 ^ (2 * e5)) * 5 ^ 2) *
          (sigma (19 ^ (2 * e19)) * 19 ^ 2) * sigma (u ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm3 hm5) hm19) hu_le
      _ = sigma (t ^ 2) * (3 ^ 2 * 5 ^ 2 * 19 ^ 2) := by rw [hsig_t2]; ring
  have hmul : 57 * sigma (3 ^ 2) * sigma (5 ^ 2) * sigma (19 ^ 2) * t ^ 2 ≤
      97 * (3 ^ 2 * 5 ^ 2 * 19 ^ 2) * t ^ 2 := by
    calc
      57 * sigma (3 ^ 2) * sigma (5 ^ 2) * sigma (19 ^ 2) * t ^ 2
          = 57 * (sigma (3 ^ 2) * sigma (5 ^ 2) * sigma (19 ^ 2) * t ^ 2) := by ring
      _ ≤ 57 * (sigma (t ^ 2) * (3 ^ 2 * 5 ^ 2 * 19 ^ 2)) := Nat.mul_le_mul_left 57 hbound
      _ = (57 * sigma (t ^ 2)) * (3 ^ 2 * 5 ^ 2 * 19 ^ 2) := by ring
      _ = (97 * t ^ 2) * (3 ^ 2 * 5 ^ 2 * 19 ^ 2) := by rw [heq]
      _ = 97 * (3 ^ 2 * 5 ^ 2 * 19 ^ 2) * t ^ 2 := by ring
  have hnum := Nat.le_of_mul_le_mul_right hmul (pow_pos (Nat.pos_of_ne_zero ht) 2)
  have hs3 : sigma (3 ^ 2) = 13 := by rw [sigma_prime_pow 3 2 hp3]; decide
  have hs5 : sigma (5 ^ 2) = 31 := by rw [sigma_prime_pow 5 2 hp5]; decide
  have hs19 : sigma (19 ^ 2) = 381 := by rw [sigma_prime_pow 19 2 hp19]; decide
  rw [hs3, hs5, hs19] at hnum
  norm_num at hnum

private lemma not_dvd_11_and_13_y7 {t : ℕ} (ht : t ≠ 0) (h3 : 3 ∣ t) (h19 : 19 ∣ t)
    (h11 : 11 ∣ t) (h13 : 13 ∣ t) (heq : 57 * sigma (t ^ 2) = 97 * t ^ 2) : False := by
  have hp3 : Nat.Prime 3 := by decide
  have hp11 : Nat.Prime 11 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp19 : Nat.Prime 19 := by decide
  set e3 := t.factorization 3
  set e11 := t.factorization 11
  set e13 := t.factorization 13
  set e19 := t.factorization 19
  have he3 : 1 ≤ e3 := hp3.factorization_pos_of_dvd ht h3
  have he11 : 1 ≤ e11 := hp11.factorization_pos_of_dvd ht h11
  have he13 : 1 ≤ e13 := hp13.factorization_pos_of_dvd ht h13
  have he19 : 1 ≤ e19 := hp19.factorization_pos_of_dvd ht h19
  have hd3_11 : 3 ^ e3 * 11 ^ e11 ∣ t :=
    ((by decide : Nat.Coprime 3 11).pow _ _).mul_dvd_of_dvd_of_dvd
      (Nat.ordProj_dvd t 3) (Nat.ordProj_dvd t 11)
  have hd3_11_13 : 3 ^ e3 * 11 ^ e11 * 13 ^ e13 ∣ t :=
    (((by decide : Nat.Coprime 3 13).pow _ _).mul_left
      ((by decide : Nat.Coprime 11 13).pow _ _)).mul_dvd_of_dvd_of_dvd
      hd3_11 (Nat.ordProj_dvd t 13)
  have hdvd : 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 ∣ t :=
    ((((by decide : Nat.Coprime 3 19).pow _ _).mul_left
      ((by decide : Nat.Coprime 11 19).pow _ _)).mul_left
      ((by decide : Nat.Coprime 13 19).pow _ _)).mul_dvd_of_dvd_of_dvd
      hd3_11_13 (Nat.ordProj_dvd t 19)
  set u := t / (3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19)
  have htu : t = 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * u := (Nat.mul_div_cancel' hdvd).symm
  have hu_pos : 0 < u := Nat.pos_of_ne_zero fun hu0 => ht (by rw [htu, hu0, mul_zero])
  have hnd3 : ¬ 3 ∣ u := not_dvd_factor_pow_succ hp3 ht (a := 11 ^ e11 * 13 ^ e13 * 19 ^ e19) (by
    calc t = 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * u := htu
         _ = (11 ^ e11 * 13 ^ e13 * 19 ^ e19) * 3 ^ e3 * u := by ring)
  have hnd11 : ¬ 11 ∣ u := not_dvd_factor_pow_succ hp11 ht (a := 3 ^ e3 * 13 ^ e13 * 19 ^ e19) (by
    calc t = 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * u := htu
         _ = (3 ^ e3 * 13 ^ e13 * 19 ^ e19) * 11 ^ e11 * u := by ring)
  have hnd13 : ¬ 13 ∣ u := not_dvd_factor_pow_succ hp13 ht (a := 3 ^ e3 * 11 ^ e11 * 19 ^ e19) (by
    calc t = 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * u := htu
         _ = (3 ^ e3 * 11 ^ e11 * 19 ^ e19) * 13 ^ e13 * u := by ring)
  have hnd19 : ¬ 19 ∣ u := not_dvd_factor_pow_succ hp19 ht (a := 3 ^ e3 * 11 ^ e11 * 13 ^ e13) (by
    calc t = 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * u := htu
         _ = (3 ^ e3 * 11 ^ e11 * 13 ^ e13) * 19 ^ e19 * u := by ring)
  have hc2_3_11 : Nat.Coprime (3 ^ (2 * e3)) (11 ^ (2 * e11)) := (by decide : Nat.Coprime 3 11).pow _ _
  have hc2_3_13 : Nat.Coprime (3 ^ (2 * e3)) (13 ^ (2 * e13)) := (by decide : Nat.Coprime 3 13).pow _ _
  have hc2_11_13 : Nat.Coprime (11 ^ (2 * e11)) (13 ^ (2 * e13)) := (by decide : Nat.Coprime 11 13).pow _ _
  have hc2_3_19 : Nat.Coprime (3 ^ (2 * e3)) (19 ^ (2 * e19)) := (by decide : Nat.Coprime 3 19).pow _ _
  have hc2_11_19 : Nat.Coprime (11 ^ (2 * e11)) (19 ^ (2 * e19)) := (by decide : Nat.Coprime 11 19).pow _ _
  have hc2_13_19 : Nat.Coprime (13 ^ (2 * e13)) (19 ^ (2 * e19)) := (by decide : Nat.Coprime 13 19).pow _ _
  have hcu3 : Nat.Coprime (3 ^ (2 * e3)) (u ^ 2) := ((hp3.coprime_iff_not_dvd.mpr hnd3).pow_left _).pow_right _
  have hcu11 : Nat.Coprime (11 ^ (2 * e11)) (u ^ 2) := ((hp11.coprime_iff_not_dvd.mpr hnd11).pow_left _).pow_right _
  have hcu13 : Nat.Coprime (13 ^ (2 * e13)) (u ^ 2) := ((hp13.coprime_iff_not_dvd.mpr hnd13).pow_left _).pow_right _
  have hcu19 : Nat.Coprime (19 ^ (2 * e19)) (u ^ 2) := ((hp19.coprime_iff_not_dvd.mpr hnd19).pow_left _).pow_right _
  have ht2 : t ^ 2 = (3 ^ (2 * e3) * 11 ^ (2 * e11) * 13 ^ (2 * e13) * 19 ^ (2 * e19)) * u ^ 2 := by
    conv_lhs => rw [htu]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      Nat.mul_comm e3 2, Nat.mul_comm e11 2, Nat.mul_comm e13 2, Nat.mul_comm e19 2]
  have hsig_t2 : sigma (t ^ 2) =
      sigma (3 ^ (2 * e3)) * sigma (11 ^ (2 * e11)) * sigma (13 ^ (2 * e13)) *
        sigma (19 ^ (2 * e19)) * sigma (u ^ 2) := by
    rw [ht2, sigma_mul_coprime (((hcu3.mul_left hcu11).mul_left hcu13).mul_left hcu19),
      sigma_mul_coprime ((hc2_3_19.mul_left hc2_11_19).mul_left hc2_13_19),
      sigma_mul_coprime (hc2_3_13.mul_left hc2_11_13), sigma_mul_coprime hc2_3_11]
  have hm3 := abundancy_mono hp3 (by omega : 2 ≤ 2 * e3)
  have hm11 := abundancy_mono hp11 (by omega : 2 ≤ 2 * e11)
  have hm13 := abundancy_mono hp13 (by omega : 2 ≤ 2 * e13)
  have hm19 := abundancy_mono hp19 (by omega : 2 ≤ 2 * e19)
  have hu_le : u ^ 2 ≤ sigma (u ^ 2) := le_sigma (pow_pos hu_pos 2)
  have hbound : sigma (3 ^ 2) * sigma (11 ^ 2) * sigma (13 ^ 2) * sigma (19 ^ 2) * t ^ 2 ≤
      sigma (t ^ 2) * (3 ^ 2 * 11 ^ 2 * 13 ^ 2 * 19 ^ 2) := by
    calc
      sigma (3 ^ 2) * sigma (11 ^ 2) * sigma (13 ^ 2) * sigma (19 ^ 2) * t ^ 2
          = (sigma (3 ^ 2) * 3 ^ (2 * e3)) * (sigma (11 ^ 2) * 11 ^ (2 * e11)) *
            (sigma (13 ^ 2) * 13 ^ (2 * e13)) * (sigma (19 ^ 2) * 19 ^ (2 * e19)) * u ^ 2 := by
            rw [ht2]; ring
      _ ≤ (sigma (3 ^ (2 * e3)) * 3 ^ 2) * (sigma (11 ^ (2 * e11)) * 11 ^ 2) *
          (sigma (13 ^ (2 * e13)) * 13 ^ 2) * (sigma (19 ^ (2 * e19)) * 19 ^ 2) * sigma (u ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm3 hm11) hm13) hm19) hu_le
      _ = sigma (t ^ 2) * (3 ^ 2 * 11 ^ 2 * 13 ^ 2 * 19 ^ 2) := by rw [hsig_t2]; ring
  have hmul : 57 * sigma (3 ^ 2) * sigma (11 ^ 2) * sigma (13 ^ 2) * sigma (19 ^ 2) * t ^ 2 ≤
      97 * (3 ^ 2 * 11 ^ 2 * 13 ^ 2 * 19 ^ 2) * t ^ 2 := by
    calc
      57 * sigma (3 ^ 2) * sigma (11 ^ 2) * sigma (13 ^ 2) * sigma (19 ^ 2) * t ^ 2
          = 57 * (sigma (3 ^ 2) * sigma (11 ^ 2) * sigma (13 ^ 2) * sigma (19 ^ 2) * t ^ 2) := by ring
      _ ≤ 57 * (sigma (t ^ 2) * (3 ^ 2 * 11 ^ 2 * 13 ^ 2 * 19 ^ 2)) := Nat.mul_le_mul_left 57 hbound
      _ = (57 * sigma (t ^ 2)) * (3 ^ 2 * 11 ^ 2 * 13 ^ 2 * 19 ^ 2) := by ring
      _ = (97 * t ^ 2) * (3 ^ 2 * 11 ^ 2 * 13 ^ 2 * 19 ^ 2) := by rw [heq]
      _ = 97 * (3 ^ 2 * 11 ^ 2 * 13 ^ 2 * 19 ^ 2) * t ^ 2 := by ring
  have hnum := Nat.le_of_mul_le_mul_right hmul (pow_pos (Nat.pos_of_ne_zero ht) 2)
  have hs3 : sigma (3 ^ 2) = 13 := by rw [sigma_prime_pow 3 2 hp3]; decide
  have hs11 : sigma (11 ^ 2) = 133 := by rw [sigma_prime_pow 11 2 hp11]; decide
  have hs13 : sigma (13 ^ 2) = 183 := by rw [sigma_prime_pow 13 2 hp13]; decide
  have hs19 : sigma (19 ^ 2) = 381 := by rw [sigma_prime_pow 19 2 hp19]; decide
  rw [hs3, hs11, hs13, hs19] at hnum
  norm_num at hnum

end Helpers

theorem main : H1 → H2 → OMA.R_mo_412500_R2_H1_R1.H2 := by
  intro h1 h2 y t hy5 hy_odd ht_odd hcop_yt hp hcop_pt hp_dvd hdiv_dvd heq
  by_cases hy7 : y = 7
  · subst hy7
    have hs49 : sigma (7 ^ 2) = 57 := by rw [sigma_prime_pow 7 2 (by decide)]; decide
    have hp97 : 2 * 7 ^ 2 - 1 = 97 := by decide
    have hg1 : Nat.gcd 57 97 = 1 := by decide
    rw [hs49, hp97] at heq hp_dvd hdiv_dvd
    rw [hg1, Nat.div_one] at hp_dvd hdiv_dvd
    rw [hp97] at hcop_pt
    have h3 : 3 ∣ t := (by decide : Nat.Prime 3).dvd_of_dvd_pow
      ((by decide : 3 ∣ 57).trans hdiv_dvd)
    have h19 : 19 ∣ t := (by decide : Nat.Prime 19).dvd_of_dvd_pow
      ((by decide : 19 ∣ 57).trans hdiv_dvd)
    have ht_ne : t ≠ 0 := by obtain ⟨k, hk⟩ := ht_odd; omega
    have hnd5 : ¬ (5 ∣ t) := not_dvd_5_y7 ht_ne h3 h19 heq
    have hnd11_13 : ¬ (11 ∣ t ∧ 13 ∣ t) := fun ⟨h11, h13⟩ =>
      not_dvd_11_and_13_y7 ht_ne h3 h19 h11 h13 heq
    exact h1 t ht_odd hcop_yt hcop_pt h3 h19 hp_dvd hnd5 hnd11_13 heq
  · have hy11 : 11 ≤ y := by
      by_contra hlt
      have hy_cases : y = 5 ∨ y = 9 := by obtain ⟨k, hk⟩ := hy_odd; omega
      rcases hy_cases with rfl | rfl <;> norm_num at hp
    exact h2 y t hy11 hy_odd ht_odd hcop_yt hp hcop_pt hp_dvd hdiv_dvd heq

end OMA.R_mo_412500_R2_H1_R1_H2_R1
