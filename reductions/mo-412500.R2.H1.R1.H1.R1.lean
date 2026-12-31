import OMAReductions.R_mo_412500_R2_H1_R1
import Mathlib

/-!
# Abundancy and mod-17 obstructions for `mo-412500.R2.H1.R1.H1` (`y = 3`)

For odd `t` with `3 ∤ t`, `17 ∤ t`, `13 ^ 2 ∣ t`, `17 ∣ sigma (t ^ 2)`, `sigma (t ^ 2) % 3 = 2`,
and `13 * sigma (t ^ 2) = 17 * t ^ 2`, this file proves unconditionally:

1. `not_dvd_5`: `¬ (5 ∣ t)`, since `(σ(25)/25) * (σ(13^4)/13^4) = 959171/714025 > 17/13`.
2. `not_dvd_7_and_11`: `¬ (7 ∣ t ∧ 11 ∣ t)`, since `7 % 3 = 1` forces `7 ^ 2 ∣ t`, and
   `(σ(7^4)/7^4) * (σ(11^2)/11^2) * (σ(13^4)/13^4) > 17/13`.
3. `exists_prime_1_mod17_pow8`: since `17 ∣ sigma (t ^ 2)` and `gcd(16, 2e + 1) = 1`, there is a
   prime `q ∣ t` with `q % 17 = 1` (hence `103 ≤ q`), `17 ∣ 2 * t.factorization q + 1` (hence
   `8 ≤ t.factorization q`), and `13 ^ 2 * 103 ^ 8 ≤ t`.

This splits the `y = 3` case into `7 ∣ t` (`H1`, where additionally `7 ^ 2 ∣ t` and `¬ 11 ∣ t`)
and `¬ (7 ∣ t)` (`H2`).
-/

namespace OMA.R_mo_412500_R2_H1_R1_H1_R1

open OMA.S_mo_412500 (sigma)

/-- The `y = 3`, `7 ∣ t` subcase, strengthened with `¬ (5 ∣ t)`, `¬ (11 ∣ t)`, `7 ^ 2 ∣ t`,
and a prime factor `q ∣ t` with `q % 17 = 1`, `103 ≤ q`, `8 ≤ t.factorization q`. -/
def H1 : Prop :=
  ∀ t : ℕ, Odd t → Nat.Coprime 3 t → Nat.Coprime 17 t →
    13 ^ 2 ∣ t → 17 ∣ sigma (t ^ 2) → sigma (t ^ 2) % 3 = 2 →
    (∀ q ∈ t.primeFactors, q % 3 = 1 → t.factorization q % 3 ≠ 1) →
    ¬ (5 ∣ t) → 7 ^ 2 ∣ t → ¬ (11 ∣ t) →
    (∃ q ∈ t.primeFactors, q % 17 = 1 ∧ 103 ≤ q ∧ 8 ≤ t.factorization q ∧
      17 ∣ 2 * t.factorization q + 1) →
    13 * sigma (t ^ 2) ≠ 17 * t ^ 2

/-- The `y = 3`, `¬ (7 ∣ t)` subcase, strengthened with `¬ (5 ∣ t)` and a prime factor
`q ∣ t` with `q % 17 = 1`, `103 ≤ q`, `8 ≤ t.factorization q`. -/
def H2 : Prop :=
  ∀ t : ℕ, Odd t → Nat.Coprime 3 t → Nat.Coprime 17 t →
    13 ^ 2 ∣ t → 17 ∣ sigma (t ^ 2) → sigma (t ^ 2) % 3 = 2 →
    (∀ q ∈ t.primeFactors, q % 3 = 1 → t.factorization q % 3 ≠ 1) →
    ¬ (5 ∣ t) → ¬ (7 ∣ t) →
    (∃ q ∈ t.primeFactors, q % 17 = 1 ∧ 103 ≤ q ∧ 8 ≤ t.factorization q ∧
      17 ∣ 2 * t.factorization q + 1) →
    13 * sigma (t ^ 2) ≠ 17 * t ^ 2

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

private lemma not_dvd_5 {t : ℕ} (ht : t ≠ 0) (h13sq : 13 ^ 2 ∣ t)
    (heq : 13 * sigma (t ^ 2) = 17 * t ^ 2) : ¬ (5 ∣ t) := by
  intro h5
  have hp5 : Nat.Prime 5 := by decide
  have hp13 : Nat.Prime 13 := by decide
  set e5 := t.factorization 5
  set e13 := t.factorization 13
  have he5 : 1 ≤ e5 := hp5.factorization_pos_of_dvd ht h5
  have he13 : 2 ≤ e13 := by
    have := (Nat.Prime.pow_dvd_iff_le_factorization hp13 ht).mp h13sq
    exact this
  set u := t / (5 ^ e5 * 13 ^ e13)
  have hdvd : 5 ^ e5 * 13 ^ e13 ∣ t :=
    (show Nat.Coprime (5 ^ e5) (13 ^ e13) from (by decide : Nat.Coprime 5 13).pow _ _).mul_dvd_of_dvd_of_dvd
      (Nat.ordProj_dvd t 5) (Nat.ordProj_dvd t 13)
  have htu : t = 5 ^ e5 * 13 ^ e13 * u := (Nat.mul_div_cancel' hdvd).symm
  have hu_pos : 0 < u :=
    Nat.pos_of_ne_zero fun hu0 => ht (by rw [htu, hu0, mul_zero])
  have hnd5 : ¬ 5 ∣ u := by
    intro h
    have h1 : 5 ^ (e5 + 1) ∣ t := by
      rw [htu, pow_succ]
      obtain ⟨v, hv⟩ := h
      exact ⟨13 ^ e13 * v, by rw [hv]; ring⟩
    have := (Nat.Prime.pow_dvd_iff_le_factorization hp5 ht).mp h1
    exact Nat.not_succ_le_self e5 this
  have hnd13 : ¬ 13 ∣ u := by
    intro h
    have h1 : 13 ^ (e13 + 1) ∣ t := by
      rw [htu, pow_succ]
      obtain ⟨v, hv⟩ := h
      exact ⟨5 ^ e5 * v, by rw [hv]; ring⟩
    have := (Nat.Prime.pow_dvd_iff_le_factorization hp13 ht).mp h1
    exact Nat.not_succ_le_self e13 this
  have hc5_13 : Nat.Coprime (5 ^ (2 * e5)) (13 ^ (2 * e13)) :=
    (by decide : Nat.Coprime 5 13).pow _ _
  have hc5_u : Nat.Coprime (5 ^ (2 * e5)) (u ^ 2) :=
    ((hp5.coprime_iff_not_dvd.mpr hnd5).pow_left _).pow_right _
  have hc13_u : Nat.Coprime (13 ^ (2 * e13)) (u ^ 2) :=
    ((hp13.coprime_iff_not_dvd.mpr hnd13).pow_left _).pow_right _
  have ht2 : t ^ 2 = (5 ^ (2 * e5) * 13 ^ (2 * e13)) * u ^ 2 := by
    conv_lhs => rw [htu]
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm e5 2, Nat.mul_comm e13 2]
  have hsig_t2 : sigma (t ^ 2) = sigma (5 ^ (2 * e5)) * sigma (13 ^ (2 * e13)) * sigma (u ^ 2) := by
    rw [ht2, sigma_mul_coprime (hc5_u.mul_left hc13_u), sigma_mul_coprime hc5_13]
  have hmono5 : sigma (5 ^ 2) * 5 ^ (2 * e5) ≤ sigma (5 ^ (2 * e5)) * 5 ^ 2 :=
    abundancy_mono hp5 (by omega)
  have hmono13 : sigma (13 ^ 4) * 13 ^ (2 * e13) ≤ sigma (13 ^ (2 * e13)) * 13 ^ 4 :=
    abundancy_mono hp13 (by omega)
  have hu_le : u ^ 2 ≤ sigma (u ^ 2) := le_sigma (pow_pos hu_pos 2)
  have hbound : sigma (5 ^ 2) * sigma (13 ^ 4) * t ^ 2 ≤
      sigma (t ^ 2) * (5 ^ 2 * 13 ^ 4) := by
    calc
      sigma (5 ^ 2) * sigma (13 ^ 4) * t ^ 2
          = (sigma (5 ^ 2) * 5 ^ (2 * e5)) * (sigma (13 ^ 4) * 13 ^ (2 * e13)) * u ^ 2 := by
            rw [ht2]; ring
      _ ≤ (sigma (5 ^ (2 * e5)) * 5 ^ 2) * (sigma (13 ^ (2 * e13)) * 13 ^ 4) * sigma (u ^ 2) := by
            exact Nat.mul_le_mul (Nat.mul_le_mul hmono5 hmono13) hu_le
      _ = sigma (t ^ 2) * (5 ^ 2 * 13 ^ 4) := by rw [hsig_t2]; ring
  have hmul : 13 * sigma (5 ^ 2) * sigma (13 ^ 4) * t ^ 2 ≤
      17 * (5 ^ 2 * 13 ^ 4) * t ^ 2 := by
    calc
      13 * sigma (5 ^ 2) * sigma (13 ^ 4) * t ^ 2
          = 13 * (sigma (5 ^ 2) * sigma (13 ^ 4) * t ^ 2) := by ring
      _ ≤ 13 * (sigma (t ^ 2) * (5 ^ 2 * 13 ^ 4)) := Nat.mul_le_mul_left 13 hbound
      _ = (13 * sigma (t ^ 2)) * (5 ^ 2 * 13 ^ 4) := by ring
      _ = (17 * t ^ 2) * (5 ^ 2 * 13 ^ 4) := by rw [heq]
      _ = 17 * (5 ^ 2 * 13 ^ 4) * t ^ 2 := by ring
  have ht2_pos : 0 < t ^ 2 := pow_pos (Nat.pos_of_ne_zero ht) 2
  have hnum : 13 * sigma (5 ^ 2) * sigma (13 ^ 4) ≤ 17 * (5 ^ 2 * 13 ^ 4) :=
    Nat.le_of_mul_le_mul_right hmul ht2_pos
  rw [sigma_prime_pow 5 2 hp5, sigma_prime_pow 13 4 hp13] at hnum
  norm_num [Finset.sum_range_succ] at hnum

private lemma not_dvd_7_and_11 {t : ℕ} (ht : t ≠ 0) (h13sq : 13 ^ 2 ∣ t)
    (h7sq : 7 ^ 2 ∣ t) (h11 : 11 ∣ t)
    (heq : 13 * sigma (t ^ 2) = 17 * t ^ 2) : False := by
  have hp7 : Nat.Prime 7 := by decide
  have hp11 : Nat.Prime 11 := by decide
  have hp13 : Nat.Prime 13 := by decide
  set e7 := t.factorization 7
  set e11 := t.factorization 11
  set e13 := t.factorization 13
  have he7 : 2 ≤ e7 := (Nat.Prime.pow_dvd_iff_le_factorization hp7 ht).mp h7sq
  have he11 : 1 ≤ e11 := hp11.factorization_pos_of_dvd ht h11
  have he13 : 2 ≤ e13 := (Nat.Prime.pow_dvd_iff_le_factorization hp13 ht).mp h13sq
  have hc7_11 : Nat.Coprime (7 ^ e7) (11 ^ e11) := (by decide : Nat.Coprime 7 11).pow _ _
  have hc7_13 : Nat.Coprime (7 ^ e7) (13 ^ e13) := (by decide : Nat.Coprime 7 13).pow _ _
  have hc11_13 : Nat.Coprime (11 ^ e11) (13 ^ e13) := (by decide : Nat.Coprime 11 13).pow _ _
  have hdvd : 7 ^ e7 * 11 ^ e11 * 13 ^ e13 ∣ t :=
    (hc7_13.mul_left hc11_13).mul_dvd_of_dvd_of_dvd
      (hc7_11.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd t 7) (Nat.ordProj_dvd t 11))
      (Nat.ordProj_dvd t 13)
  set u := t / (7 ^ e7 * 11 ^ e11 * 13 ^ e13)
  have htu : t = 7 ^ e7 * 11 ^ e11 * 13 ^ e13 * u := (Nat.mul_div_cancel' hdvd).symm
  have hu_pos : 0 < u :=
    Nat.pos_of_ne_zero fun hu0 => ht (by rw [htu, hu0, mul_zero])
  have hnd : ∀ q : ℕ, q.Prime → q = 7 ∨ q = 11 ∨ q = 13 → ¬ q ∣ u := by
    intro q hq hqcases hqu
    obtain ⟨v, hv⟩ := hqu
    rcases hqcases with rfl | rfl | rfl
    · have h1 : 7 ^ (e7 + 1) ∣ t := ⟨11 ^ e11 * 13 ^ e13 * v, by rw [htu, hv, pow_succ]; ring⟩
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization hp7 ht).mp h1
      exact Nat.not_succ_le_self e7 hle
    · have h1 : 11 ^ (e11 + 1) ∣ t := ⟨7 ^ e7 * 13 ^ e13 * v, by rw [htu, hv, pow_succ]; ring⟩
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization hp11 ht).mp h1
      exact Nat.not_succ_le_self e11 hle
    · have h1 : 13 ^ (e13 + 1) ∣ t := ⟨7 ^ e7 * 11 ^ e11 * v, by rw [htu, hv, pow_succ]; ring⟩
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization hp13 ht).mp h1
      exact Nat.not_succ_le_self e13 hle
  have hcu7 : Nat.Coprime (7 ^ (2 * e7)) (u ^ 2) :=
    ((hp7.coprime_iff_not_dvd.mpr (hnd 7 hp7 (Or.inl rfl))).pow_left _).pow_right _
  have hcu11 : Nat.Coprime (11 ^ (2 * e11)) (u ^ 2) :=
    ((hp11.coprime_iff_not_dvd.mpr (hnd 11 hp11 (Or.inr (Or.inl rfl)))).pow_left _).pow_right _
  have hcu13 : Nat.Coprime (13 ^ (2 * e13)) (u ^ 2) :=
    ((hp13.coprime_iff_not_dvd.mpr (hnd 13 hp13 (Or.inr (Or.inr rfl)))).pow_left _).pow_right _
  have hc2_7_11 : Nat.Coprime (7 ^ (2 * e7)) (11 ^ (2 * e11)) := (by decide : Nat.Coprime 7 11).pow _ _
  have hc2_7_13 : Nat.Coprime (7 ^ (2 * e7)) (13 ^ (2 * e13)) := (by decide : Nat.Coprime 7 13).pow _ _
  have hc2_11_13 : Nat.Coprime (11 ^ (2 * e11)) (13 ^ (2 * e13)) := (by decide : Nat.Coprime 11 13).pow _ _
  have ht2 : t ^ 2 = (7 ^ (2 * e7) * 11 ^ (2 * e11) * 13 ^ (2 * e13)) * u ^ 2 := by
    conv_lhs => rw [htu]
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
      Nat.mul_comm e7 2, Nat.mul_comm e11 2, Nat.mul_comm e13 2]
  have hsig_t2 : sigma (t ^ 2) =
      sigma (7 ^ (2 * e7)) * sigma (11 ^ (2 * e11)) * sigma (13 ^ (2 * e13)) * sigma (u ^ 2) := by
    rw [ht2, sigma_mul_coprime ((hcu7.mul_left hcu11).mul_left hcu13),
      sigma_mul_coprime (hc2_7_13.mul_left hc2_11_13), sigma_mul_coprime hc2_7_11]
  have hm7 := abundancy_mono hp7 (by omega : 4 ≤ 2 * e7)
  have hm11 := abundancy_mono hp11 (by omega : 2 ≤ 2 * e11)
  have hm13 := abundancy_mono hp13 (by omega : 4 ≤ 2 * e13)
  have hu_le : u ^ 2 ≤ sigma (u ^ 2) := le_sigma (pow_pos hu_pos 2)
  have hbound : sigma (7 ^ 4) * sigma (11 ^ 2) * sigma (13 ^ 4) * t ^ 2 ≤
      sigma (t ^ 2) * (7 ^ 4 * 11 ^ 2 * 13 ^ 4) := by
    calc
      sigma (7 ^ 4) * sigma (11 ^ 2) * sigma (13 ^ 4) * t ^ 2
          = (sigma (7 ^ 4) * 7 ^ (2 * e7)) * (sigma (11 ^ 2) * 11 ^ (2 * e11)) *
            (sigma (13 ^ 4) * 13 ^ (2 * e13)) * u ^ 2 := by rw [ht2]; ring
      _ ≤ (sigma (7 ^ (2 * e7)) * 7 ^ 4) * (sigma (11 ^ (2 * e11)) * 11 ^ 2) *
          (sigma (13 ^ (2 * e13)) * 13 ^ 4) * sigma (u ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm7 hm11) hm13) hu_le
      _ = sigma (t ^ 2) * (7 ^ 4 * 11 ^ 2 * 13 ^ 4) := by rw [hsig_t2]; ring
  have hmul : 13 * sigma (7 ^ 4) * sigma (11 ^ 2) * sigma (13 ^ 4) * t ^ 2 ≤
      17 * (7 ^ 4 * 11 ^ 2 * 13 ^ 4) * t ^ 2 := by
    calc
      13 * sigma (7 ^ 4) * sigma (11 ^ 2) * sigma (13 ^ 4) * t ^ 2
          = 13 * (sigma (7 ^ 4) * sigma (11 ^ 2) * sigma (13 ^ 4) * t ^ 2) := by ring
      _ ≤ 13 * (sigma (t ^ 2) * (7 ^ 4 * 11 ^ 2 * 13 ^ 4)) := Nat.mul_le_mul_left 13 hbound
      _ = (13 * sigma (t ^ 2)) * (7 ^ 4 * 11 ^ 2 * 13 ^ 4) := by ring
      _ = (17 * t ^ 2) * (7 ^ 4 * 11 ^ 2 * 13 ^ 4) := by rw [heq]
      _ = 17 * (7 ^ 4 * 11 ^ 2 * 13 ^ 4) * t ^ 2 := by ring
  have ht2_pos : 0 < t ^ 2 := pow_pos (Nat.pos_of_ne_zero ht) 2
  have hnum : 13 * sigma (7 ^ 4) * sigma (11 ^ 2) * sigma (13 ^ 4) ≤
      17 * (7 ^ 4 * 11 ^ 2 * 13 ^ 4) :=
    Nat.le_of_mul_le_mul_right hmul ht2_pos
  have hs7 : sigma (7 ^ 4) = 2801 := by rw [sigma_prime_pow 7 4 hp7]; decide
  have hs11 : sigma (11 ^ 2) = 133 := by rw [sigma_prime_pow 11 2 hp11]; decide
  have hs13 : sigma (13 ^ 4) = 30941 := by rw [sigma_prime_pow 13 4 hp13]; decide
  rw [hs7, hs11, hs13] at hnum
  norm_num at hnum

private lemma exists_prime_dvd_sigma_t2 {p t : ℕ} (hp : p.Prime) (ht : t ≠ 0)
    (hdvd : p ∣ sigma (t ^ 2)) :
    ∃ q ∈ t.primeFactors, p ∣ sigma (q ^ (2 * t.factorization q)) := by
  have hfact : ∀ n : ℕ, n ≠ 0 → p ∣ sigma (n ^ 2) →
      ∃ q ∈ n.primeFactors, p ∣ sigma (q ^ (2 * n.factorization q)) := by
    intro n
    induction n using Nat.recOnPrimeCoprime with
    | zero => intro h; exact absurd rfl h
    | prime_pow q e hq =>
      intro hn hd
      by_cases he : e = 0
      · subst he
        simp [sigma] at hd
        exact absurd hd hp.ne_one
      · refine ⟨q, ?_, ?_⟩
        · exact Nat.mem_primeFactors.mpr ⟨hq, dvd_pow_self q he, hn⟩
        · rw [Nat.factorization_pow_self hq, ← pow_mul, Nat.mul_comm e 2] at *
          exact hd
    | coprime a b ha hb hcop iha ihb =>
      intro hn hd
      have ha0 : a ≠ 0 := by omega
      have hb0 : b ≠ 0 := by omega
      rw [mul_pow, sigma_mul_coprime ((hcop.pow_left 2).pow_right 2)] at hd
      rcases hp.dvd_mul.mp hd with hda | hdb
      · obtain ⟨q, hqmem, hqd⟩ := iha ha0 hda
        have hq := Nat.prime_of_mem_primeFactors hqmem
        have hq_nd_b : ¬ q ∣ b := fun hqb =>
          hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hqmem) hqb)
        refine ⟨q, ?_, ?_⟩
        · exact Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hqmem) b, hn⟩
        · rwa [Nat.factorization_mul ha0 hb0, Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hq_nd_b, add_zero]
      · obtain ⟨q, hqmem, hqd⟩ := ihb hb0 hdb
        have hq := Nat.prime_of_mem_primeFactors hqmem
        have hq_nd_a : ¬ q ∣ a := fun hqa =>
          hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqa (Nat.dvd_of_mem_primeFactors hqmem))
        refine ⟨q, ?_, ?_⟩
        · exact Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hqmem) a, hn⟩
        · rwa [Nat.factorization_mul ha0 hb0, Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hq_nd_a, zero_add]
  exact hfact t ht hdvd

private lemma exists_prime_1_mod17_pow8 {t : ℕ} (ht : t ≠ 0) (h17t : Nat.Coprime 17 t)
    (h17s : 17 ∣ sigma (t ^ 2)) :
    ∃ q ∈ t.primeFactors, q % 17 = 1 ∧ 103 ≤ q ∧ 8 ≤ t.factorization q ∧
      17 ∣ 2 * t.factorization q + 1 := by
  have hp17 : Fact (Nat.Prime 17) := ⟨by decide⟩
  obtain ⟨q, hqmem, hqdvd⟩ := exists_prime_dvd_sigma_t2 hp17.out ht h17s
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hqmem
  set e := t.factorization q
  have hq_ne17 : q ≠ 17 := by
    intro h; subst h
    have := Nat.dvd_of_mem_primeFactors hqmem
    exact (by decide : ¬ (17 : ℕ) ∣ 1) (h17t.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl 17) this)
  have hq_z_ne : (q : ZMod 17) ≠ 0 := by
    intro hz
    have hd : 17 ∣ q := (ZMod.natCast_eq_zero_iff q 17).mp hz
    exact hq_ne17 ((Nat.prime_dvd_prime_iff_eq hp17.out hq).mp hd).symm
  have hgeom_mul : (q - 1) * sigma (q ^ (2 * e)) = q ^ (2 * e + 1) - 1 := by
    rw [sigma_prime_pow q (2 * e) hq]
    have h := mul_geom_sum (q : ℤ) (2 * e + 1)
    have hle : 1 ≤ q ^ (2 * e + 1) := Nat.one_le_pow _ _ hq.pos
    zify [hq.one_le, hle]
    exact h
  have hq_pow_dvd : 17 ∣ q ^ (2 * e + 1) - 1 := hgeom_mul ▸ dvd_mul_of_dvd_right hqdvd (q - 1)
  have hpow_one : (q : ZMod 17) ^ (2 * e + 1) = 1 := by
    have h1 : 1 ≤ q ^ (2 * e + 1) := Nat.one_le_pow _ _ hq.pos
    have hz : ((q ^ (2 * e + 1) - 1 : ℕ) : ZMod 17) = 0 :=
      (ZMod.natCast_eq_zero_iff _ 17).mpr hq_pow_dvd
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one] at hz
    exact sub_eq_zero.mp hz
  have hflt : (q : ZMod 17) ^ 16 = 1 := by
    simpa using ZMod.pow_card_sub_one_eq_one hq_z_ne
  have hord1 : orderOf (q : ZMod 17) ∣ 2 * e + 1 := orderOf_dvd_of_pow_eq_one hpow_one
  have hord2 : orderOf (q : ZMod 17) ∣ 16 := orderOf_dvd_of_pow_eq_one hflt
  have hgcd1 : Nat.gcd (2 * e + 1) 16 = 1 := by
    have hodd : Nat.Coprime (2 * e + 1) 2 :=
      Nat.coprime_comm.mp (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))
    have : Nat.Coprime (2 * e + 1) (2 ^ 4) := hodd.pow_right 4
    simpa using this.gcd_eq_one
  have hord_one : orderOf (q : ZMod 17) = 1 :=
    Nat.eq_one_of_dvd_one (hgcd1 ▸ Nat.dvd_gcd hord1 hord2)
  have hq_z_one : (q : ZMod 17) = 1 := orderOf_eq_one_iff.mp hord_one
  have hq_mod17 : q % 17 = 1 := by
    have := congrArg ZMod.val hq_z_one
    simpa [ZMod.val_natCast, ZMod.val_one] using this
  have h17_div_exp : 17 ∣ 2 * e + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    have h0 : sigma (q ^ (2 * e)) % 17 = 0 := Nat.mod_eq_zero_of_dvd hqdvd
    rw [sigma_prime_pow q (2 * e) hq, Finset.sum_nat_mod] at h0
    have hterm : ∀ i, q ^ i % 17 = 1 := fun i => by
      rw [Nat.pow_mod, hq_mod17, one_pow]
      decide
    simp only [hterm, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h0
    exact h0
  have he8 : 8 ≤ e := by
    have hle : 17 ≤ 2 * e + 1 := Nat.le_of_dvd (by omega) h17_div_exp
    omega
  have hq103 : 103 ≤ q := by
    by_contra hlt
    push Not at hlt
    have hk : q / 17 ≤ 5 := by omega
    have hq_eq : q = 17 * (q / 17) + 1 := by omega
    set k := q / 17
    interval_cases k <;> (rw [hq_eq] at hq; norm_num at hq)
  exact ⟨q, hqmem, hq_mod17, hq103, he8, h17_div_exp⟩

end Helpers

theorem main : H1 → H2 → OMA.R_mo_412500_R2_H1_R1.H1 := by
  intro h1 h2 t ht_odd h3t h17t h13sq h17s hmod hexp heq
  have ht_ne : t ≠ 0 := by obtain ⟨k, hk⟩ := ht_odd; omega
  have hnd5 : ¬ (5 ∣ t) := not_dvd_5 ht_ne h13sq heq
  have hq17 := exists_prime_1_mod17_pow8 ht_ne h17t h17s
  by_cases h7 : 7 ∣ t
  · have h7mem : 7 ∈ t.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h7, ht_ne⟩
    have he7_pos : 1 ≤ t.factorization 7 :=
      (by decide : Nat.Prime 7).factorization_pos_of_dvd ht_ne h7
    have he7_ne1 : t.factorization 7 % 3 ≠ 1 := hexp 7 h7mem (by decide)
    have h7sq : 7 ^ 2 ∣ t :=
      (Nat.pow_dvd_pow 7 (by omega : 2 ≤ t.factorization 7)).trans (Nat.ordProj_dvd t 7)
    have hnd11 : ¬ (11 ∣ t) := fun h11 => not_dvd_7_and_11 ht_ne h13sq h7sq h11 heq
    exact h1 t ht_odd h3t h17t h13sq h17s hmod hexp hnd5 h7sq hnd11 hq17 heq
  · exact h2 t ht_odd h3t h17t h13sq h17s hmod hexp hnd5 h7 hq17 heq

end OMA.R_mo_412500_R2_H1_R1_H1_R1
