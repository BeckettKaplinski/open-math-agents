import OMAReductions.R_GoldbachConjecture_goldbach_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (10700, 21400] at m = 16050.
-/

namespace OMA.R_GoldbachConjecture_goldbach_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, 10700 < m → m ≤ 16050 → ∃ p : ℕ, 3 ≤ p ∧ p ≤ m ∧
    (p = 3 ∨ p = 5 ∨ Nat.Coprime p 30) ∧ Nat.Coprime (2 * m - p) 30 ∧
    (∀ r : ℕ, r.Prime → 7 ≤ r → r ^ 2 ≤ p → ¬ r ∣ p) ∧
    (∀ r : ℕ, r.Prime → 7 ≤ r → r ^ 2 ≤ 2 * m - p → ¬ r ∣ (2 * m - p))

def H2 : Prop :=
  ∀ m : ℕ, 16050 < m → m ≤ 21400 → ∃ p : ℕ, 3 ≤ p ∧ p ≤ m ∧
    (p = 3 ∨ p = 5 ∨ Nat.Coprime p 30) ∧ Nat.Coprime (2 * m - p) 30 ∧
    (∀ r : ℕ, r.Prime → 7 ≤ r → r ^ 2 ≤ p → ¬ r ∣ p) ∧
    (∀ r : ℕ, r.Prime → 7 ≤ r → r ^ 2 ≤ 2 * m - p → ¬ r ∣ (2 * m - p))

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 16050
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_GoldbachConjecture_goldbach_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
