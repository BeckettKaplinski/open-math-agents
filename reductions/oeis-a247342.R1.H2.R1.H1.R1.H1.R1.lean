import OMAReductions.R_oeis_a247342_R1_H2_R1_H1_R1

/-!
Bisect H1 band (100, 250] at n = 175.
-/

namespace OMA.R_oeis_a247342_R1_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a247342

def H1 : Prop :=
  ∀ n : ℕ, 100 < n → n ≤ 175 → ∃ k : ℕ, 1 ≤ k ∧
      ((10 ^ k - 1) / 3 * 5 ^ (Nat.digits 10 (2 ^ n)).length +
        2 ^ (n - (Nat.digits 10 (2 ^ n)).length)).Prime

def H2 : Prop :=
  ∀ n : ℕ, 175 < n → n ≤ 250 → ∃ k : ℕ, 1 ≤ k ∧
      ((10 ^ k - 1) / 3 * 5 ^ (Nat.digits 10 (2 ^ n)).length +
        2 ^ (n - (Nat.digits 10 (2 ^ n)).length)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a247342_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 175
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a247342_R1_H2_R1_H1_R1_H1_R1
