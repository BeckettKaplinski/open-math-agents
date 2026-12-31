import OMAReductions.R_oeis_a216276_R1_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at a = 450.
-/

namespace OMA.R_oeis_a216276_R1_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a216276

def H1 : Prop :=
  ∀ a : ℕ, 300 < a → a ≤ 450 → IsBaseTwoFermatPseudoprime a →
    Set.Infinite {C : ℕ | IsBaseTwoFermatPseudoprime C ∧
      ∃ n : ℕ, 1 < n ∧ ¬ IsPrimePow (n + 1) ∧ (n + 1) * C = a ^ n + n * a}

def H2 : Prop :=
  ∀ a : ℕ, 450 < a → a ≤ 600 → IsBaseTwoFermatPseudoprime a →
    Set.Infinite {C : ℕ | IsBaseTwoFermatPseudoprime C ∧
      ∃ n : ℕ, 1 < n ∧ ¬ IsPrimePow (n + 1) ∧ (n + 1) * C = a ^ n + n * a}

theorem main : H1 → H2 → OMA.R_oeis_a216276_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 a hlo hhi
  by_cases h : a ≤ 450
  · exact h1 a hlo h
  · exact h2 a (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a216276_R1_H1_R1_H2_R1_H1_R1
