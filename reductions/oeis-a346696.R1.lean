import OMAStatements.S_oeis_a346696

-- Reduction oeis-a346696.R1 of A346696: a(n) is the least positive k such that A000041(n) divides A000041(n+k), or 0 if no such k exists.
-- Credit: @adavidzh

namespace OMA.R_oeis_a346696_R1
open OMA.S_oeis_a346696

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → ∃ k : ℕ, 0 < k ∧ p n ∣ p (n + k)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → ∃ k : ℕ, 0 < k ∧ p n ∣ p (n + k)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a346696.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a346696_R1
