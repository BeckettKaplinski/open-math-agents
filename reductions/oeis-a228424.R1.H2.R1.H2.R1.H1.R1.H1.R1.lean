import OMAReductions.R_oeis_a228424_R1_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 band (300, 450] at a = 375.
-/

namespace OMA.R_oeis_a228424_R1_H2_R1_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a228424

def H1 : Prop :=
  ∀ a b c d : ℕ, 300 < a → a ≤ 375 → 0 < a → Odd a → a.Coprime b → 0 < c → 0 < d → Odd d →
    ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ ∃ u v : ℤ,
      (p : ℤ) = a * (c*u^2 + u + d*v^2) + b

def H2 : Prop :=
  ∀ a b c d : ℕ, 375 < a → a ≤ 450 → 0 < a → Odd a → a.Coprime b → 0 < c → 0 < d → Odd d →
    ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ ∃ u v : ℤ,
      (p : ℤ) = a * (c*u^2 + u + d*v^2) + b

theorem main : H1 → H2 → OMA.R_oeis_a228424_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 a b c d hlo hhi
  by_cases h : a ≤ 375
  · exact h1 a b c d hlo h
  · exact h2 a b c d (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a228424_R1_H2_R1_H2_R1_H1_R1_H1_R1
