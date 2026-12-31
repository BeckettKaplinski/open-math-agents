import OMAReductions.R_oeis_a185101_R1_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at m = 2432.
-/

namespace OMA.R_oeis_a185101_R1_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a185101

def H1 : Prop :=
  ∀ m : ℕ, 1216 < m → m ≤ 2432 → m % 2 = 0 →
    ∃ a b : ℕ, a < b ∧ a % 2 = 1 ∧ b % 2 = 1 ∧
      IsNoncomposite a ∧ IsNoncomposite b ∧ (m = a + b ∨ m = 2 + a + b)

def H2 : Prop :=
  ∀ m : ℕ, 2432 < m → m % 2 = 0 →
    ∃ a b : ℕ, a < b ∧ a % 2 = 1 ∧ b % 2 = 1 ∧
      IsNoncomposite a ∧ IsNoncomposite b ∧ (m = a + b ∨ m = 2 + a + b)

theorem main : H1 → H2 → OMA.R_oeis_a185101_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 2432
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a185101_R1_H1_R1_H2_R1_H2_R1_H2_R1
