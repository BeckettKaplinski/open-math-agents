import OMAStatements.S_oeis_a178942

-- Reduction oeis-a178942.R1 of A178942: a(1) = 3; for n >= 2, a(n) is the smallest prime q > a(n-1) such that, for the previous prime p and the following prime r, the fra
-- Credit: @adavidzh

namespace OMA.R_oeis_a178942_R1
open OMA.S_oeis_a178942

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → 0 < a n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → 0 < a n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a178942.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a178942_R1
