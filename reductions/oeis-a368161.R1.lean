import OMAStatements.S_oeis_a368161

-- Reduction oeis-a368161.R1 of A368161: a(n) = least perfect power m that is the sum of n consecutive perfect powers, or -1 if m does not exist.
-- Credit: @adavidzh

namespace OMA.R_oeis_a368161_R1
open OMA.S_oeis_a368161

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → ∃ i : ℕ, PPow (∑ k ∈ Finset.range n, Nat.nth PPow (i + k))

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → ∃ i : ℕ, PPow (∑ k ∈ Finset.range n, Nat.nth PPow (i + k))

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a368161.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a368161_R1
