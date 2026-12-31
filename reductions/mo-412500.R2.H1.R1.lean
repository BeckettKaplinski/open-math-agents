import OMAReductions.R_mo_412500_R2
import Mathlib

/-!
# Divisibility and mod-3 exponent obstructions for `mo-412500.R2.H1`

`mo-412500.R2.H1` asserts that for odd `y ≥ 3`, odd `t` coprime to `y` and to the prime
`p = 2 * y ^ 2 - 1`, we never have `sigma (y ^ 2) * sigma (t ^ 2) = p * t ^ 2`.

Unconditional Lean theorems proved in this file:
1. `p_dvd_sigma_t2`: `p ∣ sigma (t ^ 2)` (since `p` is prime and coprime to `t ^ 2`).
2. `sigma_y2_div_dvd_t2`: `sigma (y ^ 2) / gcd (sigma (y ^ 2)) p ∣ t ^ 2`.
3. For `y = 3` (`13 * sigma (t ^ 2) = 17 * t ^ 2`, `3 ∤ t`):
   - `sigma (t ^ 2) % 3 = 2` (so `3 ∤ sigma (t ^ 2)`);
   - `prime_one_mod3_exp`: for every prime `q ∣ t` with `q % 3 = 1`, `t.factorization q % 3 ≠ 1`
     (otherwise `sigma (q ^ (2 * e)) ≡ 2 * e + 1 ≡ 0 (mod 3)`, dividing `sigma (t ^ 2)`);
   - `thirteen_sq_dvd_t`: since `13 ∣ t` and `13 % 3 = 1`, `13 ^ 2 ∣ t`.

This splits `mo-412500.R2.H1` into the sharpened `y = 3` core (`H1`) and the strengthened
`5 ≤ y` branch (`H2`).
-/

namespace OMA.R_mo_412500_R2_H1_R1

open OMA.S_mo_412500 (sigma)

/-- The sharpened `y = 3` case: `13 * sigma (t ^ 2) ≠ 17 * t ^ 2`, strengthened with
`13 ^ 2 ∣ t`, `17 ∣ sigma (t ^ 2)`, `sigma (t ^ 2) % 3 = 2`, and the mod-3 exponent obstruction. -/
def H1 : Prop :=
  ∀ t : ℕ, Odd t → Nat.Coprime 3 t → Nat.Coprime 17 t →
    13 ^ 2 ∣ t → 17 ∣ sigma (t ^ 2) → sigma (t ^ 2) % 3 = 2 →
    (∀ q ∈ t.primeFactors, q % 3 = 1 → t.factorization q % 3 ≠ 1) →
    13 * sigma (t ^ 2) ≠ 17 * t ^ 2

/-- The strengthened `5 ≤ y` case, with `p / gcd (sigma (y ^ 2)) p ∣ sigma (t ^ 2)` and
`sigma (y ^ 2) / gcd (sigma (y ^ 2)) p ∣ t ^ 2`. -/
def H2 : Prop :=
  ∀ y t : ℕ, 5 ≤ y → Odd y → Odd t → Nat.Coprime y t →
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

private lemma p_div_dvd_sigma_t2 {p s t : ℕ} (hp : p ≠ 0)
    (heq : s * sigma (t ^ 2) = p * t ^ 2) :
    p / Nat.gcd s p ∣ sigma (t ^ 2) := by
  set g := Nat.gcd s p
  by_cases hg : g = 0
  · exact absurd (Nat.gcd_eq_zero_iff.mp hg).2 hp
  · have hg_pos : 0 < g := Nat.pos_of_ne_zero hg
    have hs_eq : s = g * (s / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left s p)).symm
    have hp_eq : p = g * (p / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right s p)).symm
    have hcop : Nat.Coprime (p / g) (s / g) := (Nat.coprime_div_gcd_div_gcd hg_pos).symm
    have hcancel : (p / g) * t ^ 2 = (s / g) * sigma (t ^ 2) := by
      apply Nat.eq_of_mul_eq_mul_left hg_pos
      calc
        g * ((p / g) * t ^ 2) = (g * (p / g)) * t ^ 2 := by ring
        _ = p * t ^ 2 := by rw [← hp_eq]
        _ = s * sigma (t ^ 2) := heq.symm
        _ = (g * (s / g)) * sigma (t ^ 2) := by rw [← hs_eq]
        _ = g * ((s / g) * sigma (t ^ 2)) := by ring
    exact hcop.dvd_of_dvd_mul_left ⟨t ^ 2, hcancel.symm⟩

private lemma sigma_y2_div_dvd_t2 {p s t : ℕ} (hp : p ≠ 0)
    (heq : s * sigma (t ^ 2) = p * t ^ 2) :
    s / Nat.gcd s p ∣ t ^ 2 := by
  set g := Nat.gcd s p
  by_cases hg : g = 0
  · exact absurd (Nat.gcd_eq_zero_iff.mp hg).2 hp
  · have hg_pos : 0 < g := Nat.pos_of_ne_zero hg
    have hs_eq : s = g * (s / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left s p)).symm
    have hp_eq : p = g * (p / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right s p)).symm
    have hcop : Nat.Coprime (s / g) (p / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    have hcancel : (s / g) * sigma (t ^ 2) = (p / g) * t ^ 2 := by
      apply Nat.eq_of_mul_eq_mul_left hg_pos
      calc
        g * ((s / g) * sigma (t ^ 2)) = (g * (s / g)) * sigma (t ^ 2) := by ring
        _ = s * sigma (t ^ 2) := by rw [← hs_eq]
        _ = p * t ^ 2 := heq
        _ = (g * (p / g)) * t ^ 2 := by rw [← hp_eq]
        _ = g * ((p / g) * t ^ 2) := by ring
    exact hcop.dvd_of_dvd_mul_left ⟨sigma (t ^ 2), hcancel.symm⟩

private lemma sigma_nine : sigma (3 ^ 2) = 13 := by
  rw [sigma_prime_pow 3 2 (by decide)]
  decide

private lemma sigma_t2_mod3 {t : ℕ} (h3t : Nat.Coprime 3 t)
    (heq : 13 * sigma (t ^ 2) = 17 * t ^ 2) : sigma (t ^ 2) % 3 = 2 := by
  have ht3 : t % 3 ≠ 0 := by
    intro h0
    have hd : 3 ∣ t := Nat.dvd_of_mod_eq_zero h0
    exact (by decide : ¬ (3 : ℕ) ∣ 1) (h3t.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl 3) hd)
  have ht2_mod : t ^ 2 % 3 = 1 := by
    rw [Nat.pow_mod]
    have : t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases this with h | h <;> simp [h]
  have hmod := congrArg (fun n => n % 3) heq
  rw [Nat.mul_mod, Nat.mul_mod 17, ht2_mod] at hmod
  omega

private lemma sigma_prime_pow_dvd_sigma_t2 {q t : ℕ} (ht : t ≠ 0) (hq : q.Prime) :
    sigma (q ^ (2 * t.factorization q)) ∣ sigma (t ^ 2) := by
  set e := t.factorization q
  set u := t / q ^ e
  have hq_pow_dvd : q ^ e ∣ t := Nat.ordProj_dvd t q
  have htu : t = q ^ e * u := (Nat.mul_div_cancel' hq_pow_dvd).symm
  have hndvd : ¬ q ∣ u := Nat.not_dvd_ordCompl hq ht
  have hcop : Nat.Coprime (q ^ (2 * e)) (u ^ 2) :=
    (hq.coprime_iff_not_dvd.mpr hndvd).pow_left (2 * e) |>.pow_right 2
  have ht2 : t ^ 2 = q ^ (2 * e) * u ^ 2 := by
    conv_lhs => rw [htu]
    rw [mul_pow, ← pow_mul, Nat.mul_comm e 2]
  rw [ht2, sigma_mul_coprime hcop]
  exact dvd_mul_right _ _

private lemma prime_one_mod3_exp {t : ℕ} (ht : t ≠ 0) (hmod : sigma (t ^ 2) % 3 = 2)
    {q : ℕ} (hqmem : q ∈ t.primeFactors) (hq3 : q % 3 = 1) :
    t.factorization q % 3 ≠ 1 := by
  intro he1
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hqmem
  set e := t.factorization q
  have h3_dvd_pow : 3 ∣ sigma (q ^ (2 * e)) := by
    apply Nat.dvd_of_mod_eq_zero
    rw [sigma_prime_pow q (2 * e) hq, Finset.sum_nat_mod]
    have hterm : ∀ i, q ^ i % 3 = 1 := fun i => by
      rw [Nat.pow_mod, hq3, one_pow]
      decide
    simp only [hterm, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    omega
  have h3_dvd : 3 ∣ sigma (t ^ 2) :=
    h3_dvd_pow.trans (sigma_prime_pow_dvd_sigma_t2 ht hq)
  have := Nat.mod_eq_zero_of_dvd h3_dvd
  omega

private lemma thirteen_sq_dvd_t {t : ℕ} (ht : t ≠ 0)
    (heq : 13 * sigma (t ^ 2) = 17 * t ^ 2) (hmod : sigma (t ^ 2) % 3 = 2) :
    13 ^ 2 ∣ t := by
  have h13_dvd_t2 : 13 ∣ t ^ 2 :=
    (by decide : Nat.Coprime 13 17).dvd_of_dvd_mul_left ⟨sigma (t ^ 2), heq.symm⟩
  have h13_dvd_t : 13 ∣ t := (by decide : Nat.Prime 13).dvd_of_dvd_pow h13_dvd_t2
  have h13_mem : 13 ∈ t.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h13_dvd_t, ht⟩
  have he_pos : 1 ≤ t.factorization 13 :=
    (by decide : Nat.Prime 13).factorization_pos_of_dvd ht h13_dvd_t
  have he_ne1 : t.factorization 13 % 3 ≠ 1 :=
    prime_one_mod3_exp ht hmod h13_mem (by decide)
  have he2 : 2 ≤ t.factorization 13 := by omega
  exact (Nat.pow_dvd_pow 13 he2).trans (Nat.ordProj_dvd t 13)

end Helpers

theorem main : H1 → H2 → OMA.R_mo_412500_R2.H1 := by
  intro h1 h2 y t hy3 hy_odd ht_odd hcop_yt hp hcop_pt heq
  have hp_dvd : (2 * y ^ 2 - 1) / Nat.gcd (sigma (y ^ 2)) (2 * y ^ 2 - 1) ∣ sigma (t ^ 2) :=
    p_div_dvd_sigma_t2 hp.ne_zero heq
  have hdiv_dvd : sigma (y ^ 2) / Nat.gcd (sigma (y ^ 2)) (2 * y ^ 2 - 1) ∣ t ^ 2 :=
    sigma_y2_div_dvd_t2 hp.ne_zero heq
  by_cases hy_eq : y = 3
  · subst hy_eq
    have h13 : sigma (3 ^ 2) = 13 := sigma_nine
    rw [h13] at heq
    have h17_eq : 2 * 3 ^ 2 - 1 = 17 := by decide
    rw [h17_eq] at heq hp_dvd hcop_pt
    have h17_dvd : 17 ∣ sigma (t ^ 2) := by
      have hg : Nat.gcd 13 17 = 1 := by decide
      rw [h13, hg, Nat.div_one] at hp_dvd
      exact hp_dvd
    have ht_ne : t ≠ 0 := by obtain ⟨k, hk⟩ := ht_odd; omega
    have hmod : sigma (t ^ 2) % 3 = 2 := sigma_t2_mod3 hcop_yt heq
    have h13sq : 13 ^ 2 ∣ t := thirteen_sq_dvd_t ht_ne heq hmod
    have hexp : ∀ q ∈ t.primeFactors, q % 3 = 1 → t.factorization q % 3 ≠ 1 :=
      fun _ hq hq3 => prime_one_mod3_exp ht_ne hmod hq hq3
    exact h1 t ht_odd hcop_yt hcop_pt h13sq h17_dvd hmod hexp heq
  · have hy5 : 5 ≤ y := by
      obtain ⟨k, hk⟩ := hy_odd
      omega
    exact h2 y t hy5 hy_odd ht_odd hcop_yt hp hcop_pt hp_dvd hdiv_dvd heq

end OMA.R_mo_412500_R2_H1_R1
