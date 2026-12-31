import OMAReductions.R_oeis_a113191_R1_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 at u = 75.
-/

namespace OMA.R_oeis_a113191_R1_H2_R1_H2_R1_H1_R1_H1_R1

open Nat (fib)

def H1 : Prop :=
  ∀ u v a p : ℕ, u ≤ 75 → 0 < v → v ≤ u → Even v → (5 ∣ u ∨ 5 ∣ v) →
    ((5 ∣ u ∧ 5 ∣ v) ∨ 25 ∣ u ∨ 25 ∣ v) → p.Prime → 5 ≤ p → ¬ IsSquare a →
    5 * fib u * fib v ≠ a ^ p

def H2 : Prop :=
  ∀ u v a p : ℕ, 75 < u → u ≤ 150 → 0 < v → v ≤ u → Even v → (5 ∣ u ∨ 5 ∣ v) →
    ((5 ∣ u ∧ 5 ∣ v) ∨ 25 ∣ u ∨ 25 ∣ v) → p.Prime → 5 ≤ p → ¬ IsSquare a →
    5 * fib u * fib v ≠ a ^ p

theorem main : H1 → H2 → OMA.R_oeis_a113191_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 u v a p hhi
  by_cases h : u ≤ 75
  · exact h1 u v a p h
  · exact h2 u v a p (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a113191_R1_H2_R1_H2_R1_H1_R1_H1_R1
