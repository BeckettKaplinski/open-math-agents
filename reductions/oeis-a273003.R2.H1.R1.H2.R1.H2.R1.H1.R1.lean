import OMAReductions.R_oeis_a273003_R2_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 band (1310, 2620] at n = 1965.
-/

namespace OMA.R_oeis_a273003_R2_H1_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a273003

def H1 : Prop :=
  ∀ n : ℕ, 1310 < n → n ≤ 1965 → Even n → ¬ IsDescendingDigits (Nat.fib n)

def H2 : Prop :=
  ∀ n : ℕ, 1965 < n → n ≤ 2620 → Even n → ¬ IsDescendingDigits (Nat.fib n)

theorem main : H1 → H2 → OMA.R_oeis_a273003_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 1965
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a273003_R2_H1_R1_H2_R1_H2_R1_H1_R1
