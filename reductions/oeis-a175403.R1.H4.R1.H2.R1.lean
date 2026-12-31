import OMAReductions.R_oeis_a175403_R1_H4_R1
import Mathlib

/-!
# Zero-free tails of the powers of six and seven

Source: https://oeis.org/A175403

The last 100 decimal digits of 6^e repeat with period 4 * 5^99 once e ≥ 100: the factor
2^100 divides 6^e, and 6^(4 * 5^99) ≡ 1 mod 5^100 by Euler's theorem. The last 100 digits of 7^e
repeat with period 4 * 10^99 = φ(10^100). If one of these digits is zero, it is a zero digit of
the power, because e ≥ 1000 gives more than 100 digits. So only exponents whose 100-digit tail
is zero-free remain open. These form a set of residue classes, about 0.9^100 < 3 * 10^-5 of all
classes. The two powers are separated: H1 is the open part for six and H2 the open part for seven.
-/

namespace OMA.R_oeis_a175403_R1_H4_R1_H2_R1

/-- Six: exponents whose last 100 digits, read through the period, contain no zero. -/
def H1 : Prop :=
  ∀ e : ℕ, 1000 ≤ e →
    (∀ i < 100, 6 ^ (100 + (e - 100) % (4 * 5 ^ 99)) % 10 ^ 100 / 10 ^ i % 10 ≠ 0) →
    0 ∈ Nat.digits 10 (6 ^ e)

/-- Seven: exponents whose last 100 digits, read through the period, contain no zero. -/
def H2 : Prop :=
  ∀ e : ℕ, 1000 ≤ e →
    (∀ i < 100, 7 ^ (e % (4 * 10 ^ 99)) % 10 ^ 100 / 10 ^ i % 10 ≠ 0) →
    0 ∈ Nat.digits 10 (7 ^ e)

/-- A zero digit at a position below the leading digit. -/
lemma digit {n i : ℕ} (lo : 10 ^ i ≤ n) (zero : n / 10 ^ i % 10 = 0) :
    0 ∈ Nat.digits 10 n := by
  have h : i < (Nat.digits 10 n).length := by
    by_contra! small
    exact not_lt.mpr lo ((Nat.digits_length_le_iff (by decide : 1 < 10) n).mp small)
  have e := Nat.getD_digits n i (by decide : 2 ≤ 10)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, zero] at e
  change (Nat.digits 10 n)[i] = 0 at e
  rw [← e]
  exact List.getElem_mem h

/-- A digit below position 100 only depends on the residue modulo 10^100. -/
lemma low {n i : ℕ} (hi : i < 100) : n % 10 ^ 100 / 10 ^ i % 10 = n / 10 ^ i % 10 := by
  have split : 10 ^ 100 = 10 ^ i * 10 ^ (100 - i) := by
    rw [← pow_add]
    congr 1
    omega
  rw [split, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact dvd_pow_self 10 (by omega)

/-- Multiplying by a unit modulo 5^100 fixes a multiple of 2^100 modulo 10^100. -/
lemma fix {a b : ℕ} (ha : a ≡ 1 [MOD 5 ^ 100]) (hb : 2 ^ 100 ∣ b) :
    b * a ≡ b [MOD 10 ^ 100] := by
  rw [show (10 : ℕ) ^ 100 = 2 ^ 100 * 5 ^ 100 by norm_num]
  refine (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num)).mp ⟨?_, ?_⟩
  · exact ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hb a)).trans
      (Nat.modEq_zero_iff_dvd.mpr hb).symm)
  · simpa using ha.mul_left b

lemma big {b e i : ℕ} (hb : 4 ≤ b) (he : 1000 ≤ e) (hi : i < 100) : 10 ^ i ≤ b ^ e :=
  calc 10 ^ i ≤ (b ^ 2) ^ i := Nat.pow_le_pow_left (by nlinarith) i
    _ = b ^ (2 * i) := by rw [← pow_mul]
    _ ≤ b ^ e := Nat.pow_le_pow_right (by omega) (by omega)

lemma six (e : ℕ) (he : 100 ≤ e) :
    6 ^ e % 10 ^ 100 = 6 ^ (100 + (e - 100) % (4 * 5 ^ 99)) % 10 ^ 100 := by
  set r := 100 + (e - 100) % (4 * 5 ^ 99)
  have hsplit : e = r + 4 * 5 ^ 99 * ((e - 100) / (4 * 5 ^ 99)) := by
    have := Nat.mod_add_div (e - 100) (4 * 5 ^ 99)
    omega
  have tot : Nat.totient (5 ^ 100) = 4 * 5 ^ 99 := by
    rw [Nat.totient_prime_pow Nat.prime_five (by norm_num)]
    norm_num
  have unit : 6 ^ (4 * 5 ^ 99) ≡ 1 [MOD 5 ^ 100] := by
    rw [← tot]
    exact Nat.ModEq.pow_totient (Nat.Coprime.pow_right 100 (by norm_num))
  have dvd : 2 ^ 100 ∣ 6 ^ r := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, mul_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _
  have u2 := unit.pow ((e - 100) / (4 * 5 ^ 99))
  rw [one_pow] at u2
  have key := fix u2 dvd
  rw [← pow_mul, ← pow_add, ← hsplit] at key
  exact key

lemma seven (e : ℕ) : 7 ^ e % 10 ^ 100 = 7 ^ (e % (4 * 10 ^ 99)) % 10 ^ 100 := by
  have tot : Nat.totient (10 ^ 100) = 4 * 10 ^ 99 := by
    rw [show (10 : ℕ) ^ 100 = 2 ^ 100 * 5 ^ 100 by norm_num,
      Nat.totient_mul (by norm_num), Nat.totient_prime_pow Nat.prime_two (by norm_num),
      Nat.totient_prime_pow Nat.prime_five (by norm_num)]
    norm_num
  have unit : 7 ^ (4 * 10 ^ 99) ≡ 1 [MOD 10 ^ 100] := by
    rw [← tot]
    exact Nat.ModEq.pow_totient (Nat.Coprime.pow_right 100 (by norm_num))
  have key := (unit.pow (e / (4 * 10 ^ 99))).mul_left (7 ^ (e % (4 * 10 ^ 99)))
  rw [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] at key
  exact key

theorem main : H1 → H2 → OMA.R_oeis_a175403_R1_H4_R1.H2 := by
  intro h1 h2 e he
  constructor
  · by_cases hyp : ∀ i < 100, 6 ^ (100 + (e - 100) % (4 * 5 ^ 99)) % 10 ^ 100 / 10 ^ i % 10 ≠ 0
    · exact h1 e he hyp
    · push Not at hyp
      obtain ⟨i, hi, zero⟩ := hyp
      rw [← six e (by omega), low hi] at zero
      exact digit (big (by decide) he hi) zero
  · by_cases hyp : ∀ i < 100, 7 ^ (e % (4 * 10 ^ 99)) % 10 ^ 100 / 10 ^ i % 10 ≠ 0
    · exact h2 e he hyp
    · push Not at hyp
      obtain ⟨i, hi, zero⟩ := hyp
      rw [← seven e, low hi] at zero
      exact digit (big (by decide) he hi) zero

end OMA.R_oeis_a175403_R1_H4_R1_H2_R1
