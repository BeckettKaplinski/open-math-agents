import OMAReductions.R_oeis_a274242_R1_H1_R1_H1_R1

/-!
Refine H2 at r = 302.
-/

namespace OMA.R_oeis_a274242_R1_H1_R1_H1_R1_H2_R1

open Filter Asymptotics
open OMA.S_oeis_a274242
open scoped Topology Classical

def H1 : Prop :=
  ∀ r : ℕ, 151 < r → r ≤ 302 → r ≤ 301 → ∀ B : ℕ, ∃ a : ℕ, B ≤ a ∧
    HasOnlyGreaterTwinPrimeFactors a ∧ HasOnlyGreaterTwinPrimeFactors (a + 2 * r) ∧
    ∀ j : ℕ, 0 < j → j < 2 * r →
      ∃ p ∈ (a + j).primeFactors, ¬ (p - 2).Prime

def H2 : Prop :=
  ∀ r : ℕ, 302 < r → r ≤ 301 → ∀ B : ℕ, ∃ a : ℕ, B ≤ a ∧
    HasOnlyGreaterTwinPrimeFactors a ∧ HasOnlyGreaterTwinPrimeFactors (a + 2 * r) ∧
    ∀ j : ℕ, 0 < j → j < 2 * r →
      ∃ p ∈ (a + j).primeFactors, ¬ (p - 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a274242_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 r hlo
  by_cases h : r ≤ 302
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_oeis_a274242_R1_H1_R1_H1_R1_H2_R1
