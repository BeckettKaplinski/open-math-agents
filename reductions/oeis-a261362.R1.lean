import OMAStatements.S_oeis_a261362

-- Reduction oeis-a261362.R1 of A261362: Least positive integer k such that both k and k*n belong to the set {m>0: 2*prime(prime(m))+1 = prime(p) for some prime p}.
-- Credit: @adavidzh

namespace OMA.R_oeis_a261362_R1
open OMA.S_oeis_a261362

/-- First half. -/
def H1 : Prop :=
  ∀ (a b c : ℕ), a % 2 = 0 → 0 < a → 0 < b → 0 < c →
      Nat.gcd a b = 1 → Nat.gcd a c = 1 → Nat.gcd b c = 1 →
      Even (a + b + c) → a ≠ b →
      ∀ r : ℚ, 0 < r → ∃ m ∈ S a b c, ∃ n ∈ S a b c, r = (m : ℚ) / (n : ℚ)

/-- Second half. -/
def H2 : Prop :=
  ∀ (a b c : ℕ), a % 2 ≠ 0 → 0 < a → 0 < b → 0 < c →
      Nat.gcd a b = 1 → Nat.gcd a c = 1 → Nat.gcd b c = 1 →
      Even (a + b + c) → a ≠ b →
      ∀ r : ℚ, 0 < r → ∃ m ∈ S a b c, ∃ n ∈ S a b c, r = (m : ℚ) / (n : ℚ)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a261362.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro a b c
  by_cases hc : a % 2 = 0
  · exact @h1 a b c hc
  · exact @h2 a b c hc

end OMA.R_oeis_a261362_R1
