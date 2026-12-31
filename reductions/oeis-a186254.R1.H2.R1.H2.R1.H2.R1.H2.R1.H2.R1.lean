import OMAReductions.R_oeis_a186254_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at j = 2400.
-/

namespace OMA.R_oeis_a186254_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a186254
open OMA.S_oeis_a186254

def H1 : Prop :=
  ∀ j n : ℕ, 1200 < j → j ≤ 2400 → 2 ≤ j → j < n → u 2 n = 0 →
    (∀ k, j ≤ k → k < n → u 2 k ≠ 0 ∧ Nat.gcd (u 2 k) (2 * k + 1) = 1) →
    u 2 (j - 1) ≠ 0 → Nat.gcd (u 2 (j - 1)) (2 * j - 1) ≠ 1 →
    2 * j < (u 2 j) ^ 2

def H2 : Prop :=
  ∀ j n : ℕ, 2400 < j → 2 ≤ j → j < n → u 2 n = 0 →
    (∀ k, j ≤ k → k < n → u 2 k ≠ 0 ∧ Nat.gcd (u 2 k) (2 * k + 1) = 1) →
    u 2 (j - 1) ≠ 0 → Nat.gcd (u 2 (j - 1)) (2 * j - 1) ≠ 1 →
    2 * j < (u 2 j) ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a186254_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 j n hlo
  by_cases h : j ≤ 2400
  · exact h1 j n hlo h
  · exact h2 j n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a186254_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
