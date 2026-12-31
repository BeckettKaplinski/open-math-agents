import OMAReductions.R_oeis_a228424_R1_H2_R1_H1_R1

/-!
Bisect H1 at a = 75.
-/

namespace OMA.R_oeis_a228424_R1_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a228424

def H1 : Prop :=
  ∀ a b c d : ℕ, a ≤ 75 → 0 < a → Odd a → a.Coprime b → 0 < c → 0 < d → Odd d →
    ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ ∃ u v : ℤ,
      (p : ℤ) = a * (c*u^2 + u + d*v^2) + b

def H2 : Prop :=
  ∀ a b c d : ℕ, 75 < a → a ≤ 150 → 0 < a → Odd a → a.Coprime b → 0 < c → 0 < d → Odd d →
    ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ ∃ u v : ℤ,
      (p : ℤ) = a * (c*u^2 + u + d*v^2) + b

theorem main : H1 → H2 → OMA.R_oeis_a228424_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 a b c d hhi
  by_cases h : a ≤ 75
  · exact h1 a b c d h
  · exact h2 a b c d (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a228424_R1_H2_R1_H1_R1_H1_R1
