import OMAReductions.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1_H1_R1_H1_R1_H1_R1

/-!
Bisect H1 at a = 75.
-/

namespace OMA.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1_H1_R1_H1_R1_H1_R1_H1_R1

open DiophantineTuple

def H1 : Prop :=
  ∀ a b c d e r : ℕ, a ≤ 75 → 0 < a → a < b → 3 ≤ b → 2 ≤ r →
    a * b + 1 = r ^ 2 →
    c = a + b + 2 * r →
    d = 4 * r * (a + r) * (b + r) →
    120 ≤ d →
    c + d + 2 * (c * r + (a + r) * (b + r)) ≤ e →
    4 ∣ d → 4 ∣ e →
    ¬ IsIntegralDiophantineTuple {a, b, c, d, e}

def H2 : Prop :=
  ∀ a b c d e r : ℕ, 75 < a → a ≤ 150 → 0 < a → a < b → 3 ≤ b → 2 ≤ r →
    a * b + 1 = r ^ 2 →
    c = a + b + 2 * r →
    d = 4 * r * (a + r) * (b + r) →
    120 ≤ d →
    c + d + 2 * (c * r + (a + r) * (b + r)) ≤ e →
    4 ∣ d → 4 ∣ e →
    ¬ IsIntegralDiophantineTuple {a, b, c, d, e}

theorem main : H1 → H2 → OMA.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 a b c d e r hhi
  by_cases h : a ≤ 75
  · exact h1 a b c d e r h
  · exact h2 a b c d e r (Nat.lt_of_not_ge h) hhi

end OMA.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1_H1_R1_H1_R1_H1_R1_H1_R1
