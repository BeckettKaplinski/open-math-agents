import OMAStatements.S_oeis_a256461

-- Reduction oeis-a256461.R1 of A256461: Smallest k such that A098550(n) + A098550(n+1) + ... + A098550(n+k) is prime, or -1 if there is no such k.
-- Credit: @adavidzh

namespace OMA.R_oeis_a256461_R1
open OMA.S_oeis_a256461

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → ∃ k : ℕ, (∑ i ∈ Finset.range (k + 1), Y (n + i)).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → ∃ k : ℕ, (∑ i ∈ Finset.range (k + 1), Y (n + i)).Prime

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a256461.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a256461_R1
