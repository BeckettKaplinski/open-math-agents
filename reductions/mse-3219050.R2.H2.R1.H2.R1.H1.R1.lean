import OMAReductions.R_mse_3219050_R2_H2_R1_H2_R1
import Mathlib

/-!
# The classes modulo `20` where `5` divides `2^n - n` or `2^n + n`

Source: https://math.stackexchange.com/questions/3219050

Step `mse-3219050.R2.H2.R1.H2.R1.H1` asks that `2^n - n` and `2^n + n` are not both prime, for odd
`n` divisible by `3` with `n > 9` and `n % 7 ∈ {0, 2, 3}`. Since `2^4 ≡ 1 (mod 5)`, the residue of `2^n`
modulo `5` depends only on `n mod 4`. For `n % 20 ∈ {3, 17}` this gives `5 ∣ 2^n - n`, and for
`n % 20 ∈ {7, 13}` it gives `5 ∣ 2^n + n`. Both numbers exceed `5`, so one of them is composite.
These classes are settled here (`H1`, theorem `mod_twenty`). The remaining classes stay open as
`H2`.
-/

namespace OMA.R_mse_3219050_R2_H2_R1_H2_R1_H1_R1

private lemma pow_mod5 (n : ℕ) : 2 ^ n % 5 = 2 ^ (n % 4) % 5 := by
  conv_lhs => rw [← Nat.mod_add_div n 4, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod (2 ^ 4)]
  norm_num

private lemma big (n : ℕ) (h : 9 < n) : n + 6 ≤ 2 ^ n := by
  have h1 : n - 4 < 2 ^ (n - 4) := Nat.lt_two_pow_self
  have h2 : 2 ^ n = 2 ^ (n - 4) * 2 ^ 4 := by rw [← pow_add]; congr 1; omega
  omega

/-- The classes `n % 20 ∈ {3, 7, 13, 17}`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ∣ n → 9 < n → Odd n → (n % 7 = 0 ∨ n % 7 = 2 ∨ n % 7 = 3) →
    (n % 20 = 3 ∨ n % 20 = 7 ∨ n % 20 = 13 ∨ n % 20 = 17) →
    (2 ^ n - n).Prime → ¬ (2 ^ n + n).Prime

/-- The remaining classes modulo `20`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ∣ n → 9 < n → Odd n → (n % 7 = 0 ∨ n % 7 = 2 ∨ n % 7 = 3) →
    ¬ (n % 20 = 3 ∨ n % 20 = 7 ∨ n % 20 = 13 ∨ n % 20 = 17) →
    (2 ^ n - n).Prime → ¬ (2 ^ n + n).Prime

theorem mod_twenty : H1 := by
  intro n _ hn _ _ h20 hp hq
  have hb := big n hn
  have hm := pow_mod5 n
  rcases h20 with h | h | h | h
  · rw [show n % 4 = 3 by omega] at hm
    norm_num at hm
    have hd : 5 ∣ 2 ^ n - n := Nat.dvd_of_mod_eq_zero (by omega)
    have := hp.eq_one_or_self_of_dvd 5 hd
    omega
  · rw [show n % 4 = 3 by omega] at hm
    norm_num at hm
    have hd : 5 ∣ 2 ^ n + n := Nat.dvd_of_mod_eq_zero (by omega)
    have := hq.eq_one_or_self_of_dvd 5 hd
    omega
  · rw [show n % 4 = 1 by omega] at hm
    norm_num at hm
    have hd : 5 ∣ 2 ^ n + n := Nat.dvd_of_mod_eq_zero (by omega)
    have := hq.eq_one_or_self_of_dvd 5 hd
    omega
  · rw [show n % 4 = 1 by omega] at hm
    norm_num at hm
    have hd : 5 ∣ 2 ^ n - n := Nat.dvd_of_mod_eq_zero (by omega)
    have := hp.eq_one_or_self_of_dvd 5 hd
    omega

theorem main : H1 → H2 → OMA.R_mse_3219050_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 n h3 hn ho h7
  by_cases h : n % 20 = 3 ∨ n % 20 = 7 ∨ n % 20 = 13 ∨ n % 20 = 17
  · exact h1 n h3 hn ho h7 h
  · exact h2 n h3 hn ho h7 h

end OMA.R_mse_3219050_R2_H2_R1_H2_R1_H1_R1
