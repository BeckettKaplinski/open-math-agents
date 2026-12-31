import OMAReductions.R_oeis_a004642_R1_H1_R1_H4_R1
import Mathlib

/-!
# Sixty ternary digits of 2^n

Source: https://oeis.org/A004642

The lowest 60 ternary digits of 2^n repeat with period 2 * 3^59 = φ(3^60), by Euler's theorem.
Every exponent in the listed residue classes modulo 39366 is at least 1156, so 2^n ≥ 3^59 and a
zero among these 60 digits is a zero of 2^n. So only exponents whose 60-digit tail is zero-free
remain open, about (2/3)^50 < 2 * 10^-9 of the parent classes, as the parent classes already fix
the lowest 10 digits as zero-free. They are split by the parity of n, which the residue
determines.
-/

namespace OMA.R_oeis_a004642_R1_H1_R1_H4_R1_H1_R1

/-- Even exponents whose 60-digit ternary tail, read through the period, has no zero. -/
def H1 : Prop := ∀ n : ℕ, 15 < n → n % 39366 ∈ [2582, 6956, 15704, 17162, 20078, 21536, 30284, 34658, 1156, 15736, 18652, 24484,
    27400, 28858, 31774, 37606, 5536, 6994, 15742, 20116, 23032, 28864, 31780, 36154, 2642, 4100,
    24512, 25970, 28886, 30344, 37634, 39092] →
  n % 2 = 0 →
  (∀ i < 60, 2 ^ (n % (2 * 3 ^ 59)) % 3 ^ 60 / 3 ^ i % 3 ≠ 0) → 0 ∈ Nat.digits 3 (2 ^ n)

/-- Odd exponents whose 60-digit ternary tail, read through the period, has no zero. -/
def H2 : Prop := ∀ n : ℕ, 15 < n → n % 39366 ∈ [2582, 6956, 15704, 17162, 20078, 21536, 30284, 34658, 1156, 15736, 18652, 24484,
    27400, 28858, 31774, 37606, 5536, 6994, 15742, 20116, 23032, 28864, 31780, 36154, 2642, 4100,
    24512, 25970, 28886, 30344, 37634, 39092] →
  n % 2 = 1 →
  (∀ i < 60, 2 ^ (n % (2 * 3 ^ 59)) % 3 ^ 60 / 3 ^ i % 3 ≠ 0) → 0 ∈ Nat.digits 3 (2 ^ n)

/-- A digit value at a position below the length is a digit. -/
lemma digit {n i d : ℕ} (lo : 3 ^ i ≤ n) (hd : n / 3 ^ i % 3 = d) : d ∈ Nat.digits 3 n := by
  have h : i < (Nat.digits 3 n).length := by
    by_contra! small
    exact not_lt.mpr lo ((Nat.digits_length_le_iff (by decide : 1 < 3) n).mp small)
  have e := Nat.getD_digits n i (by decide : 2 ≤ 3)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, hd] at e
  change (Nat.digits 3 n)[i] = d at e
  rw [← e]
  exact List.getElem_mem h

/-- A digit below position 60 only depends on the residue modulo 3^60. -/
lemma low {n i : ℕ} (hi : i < 60) : n % 3 ^ 60 / 3 ^ i % 3 = n / 3 ^ i % 3 := by
  have split : 3 ^ 60 = 3 ^ i * 3 ^ (60 - i) := by
    rw [← pow_add]
    congr 1
    omega
  rw [split, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact dvd_pow_self 3 (by omega)

lemma period (n : ℕ) : 2 ^ n % 3 ^ 60 = 2 ^ (n % (2 * 3 ^ 59)) % 3 ^ 60 := by
  have tot : Nat.totient (3 ^ 60) = 2 * 3 ^ 59 := by
    rw [Nat.totient_prime_pow Nat.prime_three (by norm_num)]
    norm_num
  have unit : 2 ^ (2 * 3 ^ 59) ≡ 1 [MOD 3 ^ 60] := by
    rw [← tot]
    exact Nat.ModEq.pow_totient (Nat.Coprime.pow_right 60 (by norm_num))
  have key := (unit.pow (n / (2 * 3 ^ 59))).mul_left (2 ^ (n % (2 * 3 ^ 59)))
  rw [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] at key
  exact key

lemma big {n i : ℕ} (hn : 94 ≤ n) (hi : i < 60) : 3 ^ i ≤ 2 ^ n :=
  calc 3 ^ i ≤ 3 ^ 59 := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ 2 ^ 94 := by norm_num
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn

theorem main : H1 → H2 → OMA.R_oeis_a004642_R1_H1_R1_H4_R1.H1 := by
  intro h1 h2 n hn hS
  have lo : 1156 ≤ n % 39366 := by
    have key : ∀ x ∈ ([2582, 6956, 15704, 17162, 20078, 21536, 30284, 34658, 1156, 15736, 18652,
        24484, 27400, 28858, 31774, 37606, 5536, 6994, 15742, 20116, 23032, 28864, 31780, 36154,
        2642, 4100, 24512, 25970, 28886, 30344, 37634, 39092] : List ℕ), 1156 ≤ x := by
      decide
    exact key _ hS
  have hn94 : 94 ≤ n := by
    have := Nat.mod_le n 39366
    omega
  by_cases hyp : ∀ i < 60, 2 ^ (n % (2 * 3 ^ 59)) % 3 ^ 60 / 3 ^ i % 3 ≠ 0
  · rcases Nat.mod_two_eq_zero_or_one n with h | h
    · exact h1 n hn hS h hyp
    · exact h2 n hn hS h hyp
  · push Not at hyp
    obtain ⟨i, hi, z⟩ := hyp
    rw [← period n, low hi] at z
    exact digit (big hn94 hi) z

end OMA.R_oeis_a004642_R1_H1_R1_H4_R1_H1_R1
