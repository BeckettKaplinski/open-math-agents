import OMAReductions.R_oeis_a370789_R1_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at n = 450.
-/

namespace OMA.R_oeis_a370789_R1_H1_R1_H2_R1_H2_R1_H1_R1

open ArithmeticFunction Finset
open scoped sigma

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 450 → Odd n → n.Perfect → ∀ d ∈ n.divisors, 1 < d → d < n → ¬ 3 ∣ d →
    ¬ IsPrimePow d → IsSquare d →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ d = p^2 * q^2) →
    ¬ OMA.S_oeis_a370789.IsOre d

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → n ≤ 600 → Odd n → n.Perfect → ∀ d ∈ n.divisors, 1 < d → d < n → ¬ 3 ∣ d →
    ¬ IsPrimePow d → IsSquare d →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ d = p^2 * q^2) →
    ¬ OMA.S_oeis_a370789.IsOre d

theorem main : H1 → H2 → OMA.R_oeis_a370789_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 450
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a370789_R1_H1_R1_H2_R1_H2_R1_H1_R1
