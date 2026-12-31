import OMAReductions.R_oeis_a175402_R1_H1_R1
import Mathlib

/-!
# Zero-free tails of the powers of five

Source: https://oeis.org/A175402

The last 80 decimal digits of 5^e repeat with period 2^79 once e ≥ 80: the factor 2^80 is
handled by Euler's theorem, 5^(2^79) ≡ 1 mod 2^80, and 5^80 divides 5^e. A zero among these
digits is not the leading digit, because e ≥ 300 gives 5^e ≥ 10^81. So only exponents whose
80-digit tail is zero-free remain open. These form a set of residue classes modulo 2^79, about
0.9^80 < 3 * 10^-4 of all classes. They are split by the parity of e, which the residue
determines.
-/

namespace OMA.R_oeis_a175402_R1_H1_R1_H3_R1

/-- Even exponents whose last 80 digits, read through the period, contain no zero. -/
def H1 : Prop :=
  ∀ e : ℕ, 300 ≤ e → e % 2 = 0 →
    (∀ i < 80, 5 ^ (80 + (e - 80) % 2 ^ 79) % 10 ^ 80 / 10 ^ i % 10 ≠ 0) →
    0 ∈ (Nat.digits 10 (5 ^ e)).reverse.tail

/-- Odd exponents whose last 80 digits, read through the period, contain no zero. -/
def H2 : Prop :=
  ∀ e : ℕ, 300 ≤ e → e % 2 = 1 →
    (∀ i < 80, 5 ^ (80 + (e - 80) % 2 ^ 79) % 10 ^ 80 / 10 ^ i % 10 ≠ 0) →
    0 ∈ (Nat.digits 10 (5 ^ e)).reverse.tail

/-- A zero digit strictly below the leading digit. -/
lemma digit {n i : ℕ} (lo : 10 ^ (i + 1) ≤ n) (zero : n / 10 ^ i % 10 = 0) :
    0 ∈ (Nat.digits 10 n).reverse.tail := by
  have h : i + 1 < (Nat.digits 10 n).length := by
    by_contra! small
    exact not_lt.mpr lo ((Nat.digits_length_le_iff (by decide : 1 < 10) n).mp small)
  have e := Nat.getD_digits n i (by decide : 2 ≤ 10)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), zero] at e
  change (Nat.digits 10 n)[i] = 0 at e
  rw [List.tail_reverse, List.mem_reverse]
  have hd : i < (Nat.digits 10 n).dropLast.length := by
    rw [List.length_dropLast]
    omega
  rw [← e, ← List.getElem_dropLast (h := hd)]
  exact List.getElem_mem hd

/-- A digit below position 80 only depends on the residue modulo 10^80. -/
lemma low {n i : ℕ} (hi : i < 80) : n % 10 ^ 80 / 10 ^ i % 10 = n / 10 ^ i % 10 := by
  have split : 10 ^ 80 = 10 ^ i * 10 ^ (80 - i) := by
    rw [← pow_add]
    congr 1
    omega
  rw [split, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact dvd_pow_self 10 (by omega)

/-- Multiplying by a unit modulo 2^80 fixes a multiple of 5^80 modulo 10^80. -/
lemma fix {a b : ℕ} (ha : a ≡ 1 [MOD 2 ^ 80]) (hb : 5 ^ 80 ∣ b) :
    b * a ≡ b [MOD 10 ^ 80] := by
  rw [show (10 : ℕ) ^ 80 = 2 ^ 80 * 5 ^ 80 by norm_num]
  refine (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num)).mp ⟨?_, ?_⟩
  · simpa using ha.mul_left b
  · exact ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hb a)).trans
      (Nat.modEq_zero_iff_dvd.mpr hb).symm)

lemma big {e i : ℕ} (he : 300 ≤ e) (hi : i < 80) : 10 ^ (i + 1) ≤ 5 ^ e := by
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = 27 := ⟨_, rfl⟩
  calc 10 ^ (i + 1) ≤ 10 ^ (3 * t) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = (10 ^ 3) ^ t := pow_mul 10 3 t
    _ ≤ (5 ^ 10) ^ t := Nat.pow_le_pow_left (by norm_num) t
    _ = 5 ^ (10 * t) := (pow_mul 5 10 t).symm
    _ ≤ 5 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma period (e : ℕ) (he : 80 ≤ e) :
    5 ^ e % 10 ^ 80 = 5 ^ (80 + (e - 80) % 2 ^ 79) % 10 ^ 80 := by
  set r := 80 + (e - 80) % 2 ^ 79
  have hsplit : e = r + 2 ^ 79 * ((e - 80) / 2 ^ 79) := by
    have := Nat.mod_add_div (e - 80) (2 ^ 79)
    omega
  have tot : Nat.totient (2 ^ 80) = 2 ^ 79 := by
    rw [Nat.totient_prime_pow Nat.prime_two (by norm_num)]
    norm_num
  have unit : 5 ^ (2 ^ 79) ≡ 1 [MOD 2 ^ 80] := by
    rw [← tot]
    exact Nat.ModEq.pow_totient (Nat.Coprime.pow_right 80 (by norm_num))
  have u2 := unit.pow ((e - 80) / 2 ^ 79)
  rw [one_pow] at u2
  have dvd : 5 ^ 80 ∣ 5 ^ r := pow_dvd_pow 5 (by omega)
  have key := fix u2 dvd
  rw [← pow_mul, ← pow_add, ← hsplit] at key
  exact key

theorem main : H1 → H2 → OMA.R_oeis_a175402_R1_H1_R1.H3 := by
  intro h1 h2 e he
  by_cases hyp : ∀ i < 80, 5 ^ (80 + (e - 80) % 2 ^ 79) % 10 ^ 80 / 10 ^ i % 10 ≠ 0
  · rcases Nat.mod_two_eq_zero_or_one e with h | h
    · exact h1 e he h hyp
    · exact h2 e he h hyp
  · push Not at hyp
    obtain ⟨i, hi, zero⟩ := hyp
    rw [← period e (by omega), low hi] at zero
    exact digit (big he hi) zero

end OMA.R_oeis_a175402_R1_H1_R1_H3_R1
