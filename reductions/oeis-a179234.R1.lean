import OMAStatements.S_oeis_a179234

-- Reduction oeis-a179234.R1 of A179234: a(n) is the smallest prime q such that, for the previous prime p and the following prime r, the fraction (r-q)/(q-p) has denominat
-- Credit: @adavidzh

namespace OMA.R_oeis_a179234_R1
open OMA.S_oeis_a179234

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → ∃ i : ℕ, 1 ≤ i ∧
      (((Nat.nth Nat.Prime (i + 1) - Nat.nth Nat.Prime i : ℕ) : ℚ) /
        ((Nat.nth Nat.Prime i - Nat.nth Nat.Prime (i - 1) : ℕ) : ℚ)).den = n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → ∃ i : ℕ, 1 ≤ i ∧
      (((Nat.nth Nat.Prime (i + 1) - Nat.nth Nat.Prime i : ℕ) : ℚ) /
        ((Nat.nth Nat.Prime i - Nat.nth Nat.Prime (i - 1) : ℕ) : ℚ)).den = n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a179234.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a179234_R1
