import OMAReductions.R_oeis_a247838_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 band (600, 1200] at p = 900.
-/

namespace OMA.R_oeis_a247838_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ p a q b : ℕ, 600 < p → p ≤ 900 → p.Prime → 0 < a → q.Prime → Odd q → 2 ≤ b →
    (∑ i ∈ range (a + 1), p ^ i) = q ^ b → p = 3 ∧ a = 4 ∧ q = 11 ∧ b = 2

def H2 : Prop :=
  ∀ p a q b : ℕ, 900 < p → p ≤ 1200 → p.Prime → 0 < a → q.Prime → Odd q → 2 ≤ b →
    (∑ i ∈ range (a + 1), p ^ i) = q ^ b → p = 3 ∧ a = 4 ∧ q = 11 ∧ b = 2

theorem main : H1 → H2 → OMA.R_oeis_a247838_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 p a q b hlo hhi
  by_cases h : p ≤ 900
  · exact h1 p a q b hlo h
  · exact h2 p a q b (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a247838_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
