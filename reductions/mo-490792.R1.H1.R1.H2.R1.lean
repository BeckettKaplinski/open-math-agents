import OMAReductions.R_mo_490792_R1_H1_R1
import Mathlib

/-!
# Perfect-power classes covered by `11`, `29`, `53` and `101`

Source: https://mathoverflow.net/questions/490792

Step `mo-490792.R1.H1.R1.H2` asks that `n^6 + 6^n` is composite for `n = b^p ≡ 7 (mod 42)` with
`n ≡ 0, 1, 4 (mod 5)`; here `(b^6)^p = n^6`. For a prime `q` with `6^o ≡ 1 (mod q)`, the residue of
`n^6 + 6^n` modulo `q` depends only on `n mod q` and `n mod o`. The listed pairs
`(n mod q, n mod o)` for `(q, o) = (11, 10), (29, 14), (53, 26), (101, 10)` are exactly those,
compatible with `n ≡ 7 (mod 42)`, where `q ∣ n^6 + 6^n`. As the number exceeds `q`, it is
composite there. These classes are settled here (`H1`, theorem `covered`). The remaining classes
stay open as `H2`.
-/

namespace OMA.R_mo_490792_R1_H1_R1_H2_R1

private lemma hit {p o n r s : ℕ} (hp : 1 < p) (ho : 6 ^ o % p = 1) (hr : n % p = r)
    (hs : n % o = s) (hc : (r ^ 6 + 6 ^ s) % p = 0) : p ∣ n ^ 6 + 6 ^ n := by
  apply Nat.dvd_of_mod_eq_zero
  have h1 : n ^ 6 % p = r ^ 6 % p := by rw [Nat.pow_mod, hr]
  have h2 : 6 ^ n % p = 6 ^ s % p := by
    conv_lhs => rw [← Nat.mod_add_div n o, pow_add, pow_mul, Nat.mul_mod,
      Nat.pow_mod (6 ^ o), ho, one_pow, Nat.mod_eq_of_lt hp, mul_one, Nat.mod_mod, hs]
  rw [Nat.add_mod, h1, h2, ← Nat.add_mod, hc]

private lemma k11 : ∀ x ∈ ([(1, 5), (2, 9), (3, 7), (4, 3), (5, 1), (6, 1), (7, 3), (8, 7), (9, 9),
    (10, 5)] : List (ℕ × ℕ)), (x.1 ^ 6 + 6 ^ x.2) % 11 = 0 := by decide +kernel

private lemma k29 : ∀ x ∈ ([(1, 7), (28, 7)] : List (ℕ × ℕ)), (x.1 ^ 6 + 6 ^ x.2) % 29 = 0 := by
  decide +kernel

private lemma k53 : ∀ x ∈ ([(1, 13), (4, 5), (6, 19), (7, 9), (9, 7), (10, 3), (11, 15), (13, 21),
    (15, 17), (16, 23), (17, 25), (24, 11), (25, 1), (28, 1), (29, 11), (36, 25), (37, 23), (38, 17),
    (40, 21), (42, 15), (43, 3), (44, 7), (46, 9), (47, 19), (49, 5), (52, 13)] : List (ℕ × ℕ)),
    (x.1 ^ 6 + 6 ^ x.2) % 53 = 0 := by decide +kernel

private lemma k101 : ∀ x ∈ ([(1, 5), (6, 1), (14, 3), (17, 9), (36, 7), (65, 7), (84, 9), (87, 3),
    (95, 1), (100, 5)] : List (ℕ × ℕ)), (x.1 ^ 6 + 6 ^ x.2) % 101 = 0 := by decide +kernel

/-- The classes where `11`, `29`, `53` or `101` divides `n^6 + 6^n`, with `n = b^p`. -/
def H1 : Prop := ∀ b p : ℕ, 1 < b → p.Prime → p.Coprime b → b^p % 42 = 7 →
  (b^p % 5 = 0 ∨ b^p % 5 = 1 ∨ b^p % 5 = 4) →
  ((b^p % 11, b^p % 10) ∈ ([(1, 5), (2, 9), (3, 7), (4, 3), (5, 1), (6, 1), (7, 3), (8, 7), (9, 9),
      (10, 5)] : List (ℕ × ℕ)) ∨
    (b^p % 29, b^p % 14) ∈ ([(1, 7), (28, 7)] : List (ℕ × ℕ)) ∨
    (b^p % 53, b^p % 26) ∈ ([(1, 13), (4, 5), (6, 19), (7, 9), (9, 7), (10, 3), (11, 15), (13, 21),
      (15, 17), (16, 23), (17, 25), (24, 11), (25, 1), (28, 1), (29, 11), (36, 25), (37, 23),
      (38, 17), (40, 21), (42, 15), (43, 3), (44, 7), (46, 9), (47, 19), (49, 5), (52, 13)] :
      List (ℕ × ℕ)) ∨
    (b^p % 101, b^p % 10) ∈ ([(1, 5), (6, 1), (14, 3), (17, 9), (36, 7), (65, 7), (84, 9), (87, 3),
      (95, 1), (100, 5)] : List (ℕ × ℕ))) →
  ¬ ((b^6)^p + 6^(b^p)).Prime

/-- The classes not covered by these four primes. -/
def H2 : Prop := ∀ b p : ℕ, 1 < b → p.Prime → p.Coprime b → b^p % 42 = 7 →
  (b^p % 5 = 0 ∨ b^p % 5 = 1 ∨ b^p % 5 = 4) →
  ¬ ((b^p % 11, b^p % 10) ∈ ([(1, 5), (2, 9), (3, 7), (4, 3), (5, 1), (6, 1), (7, 3), (8, 7),
      (9, 9), (10, 5)] : List (ℕ × ℕ)) ∨
    (b^p % 29, b^p % 14) ∈ ([(1, 7), (28, 7)] : List (ℕ × ℕ)) ∨
    (b^p % 53, b^p % 26) ∈ ([(1, 13), (4, 5), (6, 19), (7, 9), (9, 7), (10, 3), (11, 15), (13, 21),
      (15, 17), (16, 23), (17, 25), (24, 11), (25, 1), (28, 1), (29, 11), (36, 25), (37, 23),
      (38, 17), (40, 21), (42, 15), (43, 3), (44, 7), (46, 9), (47, 19), (49, 5), (52, 13)] :
      List (ℕ × ℕ)) ∨
    (b^p % 101, b^p % 10) ∈ ([(1, 5), (6, 1), (14, 3), (17, 9), (36, 7), (65, 7), (84, 9), (87, 3),
      (95, 1), (100, 5)] : List (ℕ × ℕ))) →
  ¬ ((b^6)^p + 6^(b^p)).Prime

theorem covered : H1 := by
  intro b p _ _ _ h42 _ hc hpr
  rw [show (b ^ 6) ^ p = (b ^ p) ^ 6 by rw [← pow_mul, ← pow_mul, mul_comm]] at hpr
  generalize b ^ p = n at h42 hc hpr
  have hn : 7 ≤ n := by omega
  have hbig : 101 < n ^ 6 + 6 ^ n := by
    have h1 : 7 ^ 6 ≤ n ^ 6 := Nat.pow_le_pow_left hn 6
    have h2 : n ^ 6 ≤ n ^ 6 + 6 ^ n := Nat.le_add_right _ _
    have h3 : (101 : ℕ) < 7 ^ 6 := by norm_num
    omega
  have hd : ∃ q, 1 < q ∧ q ≤ 101 ∧ q ∣ n ^ 6 + 6 ^ n := by
    rcases hc with h | h | h | h
    · exact ⟨11, by norm_num, by norm_num,
        hit (by norm_num) (by norm_num) rfl rfl (k11 _ h)⟩
    · exact ⟨29, by norm_num, by norm_num,
        hit (by norm_num) (by norm_num) rfl rfl (k29 _ h)⟩
    · exact ⟨53, by norm_num, by norm_num,
        hit (by norm_num) (by norm_num) rfl rfl (k53 _ h)⟩
    · exact ⟨101, by norm_num, by norm_num,
        hit (by norm_num) (by norm_num) rfl rfl (k101 _ h)⟩
  obtain ⟨q, hq1, hq2, hqd⟩ := hd
  have := hpr.eq_one_or_self_of_dvd q hqd
  omega

theorem main : H1 → H2 → OMA.R_mo_490792_R1_H1_R1.H2 := by
  intro h1 h2 b p hb hp hcop h42 h5
  by_cases h : (b^p % 11, b^p % 10) ∈ ([(1, 5), (2, 9), (3, 7), (4, 3), (5, 1), (6, 1), (7, 3),
      (8, 7), (9, 9), (10, 5)] : List (ℕ × ℕ)) ∨
    (b^p % 29, b^p % 14) ∈ ([(1, 7), (28, 7)] : List (ℕ × ℕ)) ∨
    (b^p % 53, b^p % 26) ∈ ([(1, 13), (4, 5), (6, 19), (7, 9), (9, 7), (10, 3), (11, 15), (13, 21),
      (15, 17), (16, 23), (17, 25), (24, 11), (25, 1), (28, 1), (29, 11), (36, 25), (37, 23),
      (38, 17), (40, 21), (42, 15), (43, 3), (44, 7), (46, 9), (47, 19), (49, 5), (52, 13)] :
      List (ℕ × ℕ)) ∨
    (b^p % 101, b^p % 10) ∈ ([(1, 5), (6, 1), (14, 3), (17, 9), (36, 7), (65, 7), (84, 9), (87, 3),
      (95, 1), (100, 5)] : List (ℕ × ℕ))
  · exact h1 b p hb hp hcop h42 h5 h
  · exact h2 b p hb hp hcop h42 h5 h

end OMA.R_mo_490792_R1_H1_R1_H2_R1
