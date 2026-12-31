import OMAReductions.R_oeis_a390352_R1_H3_R1_H1_R1

/-!
Bisect H1 band (1, 151] at m = 76.
-/

namespace OMA.R_oeis_a390352_R1_H3_R1_H1_R1_H1_R1

open OMA.S_oeis_a390352

def H1 : Prop :=
  ∀ m : ℕ, 1 < m → m ≤ 76 → Odd m → ∀ a b : ℕ, Odd a → Odd b →
    ∃ p ∈ P m, ∃ q ∈ P m, (a : ℚ) / b = (p : ℚ) / q

def H2 : Prop :=
  ∀ m : ℕ, 76 < m → m ≤ 151 → Odd m → ∀ a b : ℕ, Odd a → Odd b →
    ∃ p ∈ P m, ∃ q ∈ P m, (a : ℚ) / b = (p : ℚ) / q

theorem main : H1 → H2 → OMA.R_oeis_a390352_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 76
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a390352_R1_H3_R1_H1_R1_H1_R1
