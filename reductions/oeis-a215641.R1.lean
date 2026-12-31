import OMAStatements.S_oeis_a215641

-- Reduction oeis-a215641.R1 of A215641: Smallest prime whose decimal expansion consists of the concatenation of a 1-digit prime, a 2-digit prime, a 3-digit prime, ..., an
-- Credit: @adavidzh

namespace OMA.R_oeis_a215641_R1
open OMA.S_oeis_a215641

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → ∃ p : Fin n → ℕ, (∀ i, (p i).Prime ∧
    (Nat.digits 10 (p i)).length = i.val + 1) ∧
    (concat p).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → ∃ p : Fin n → ℕ, (∀ i, (p i).Prime ∧
    (Nat.digits 10 (p i)).length = i.val + 1) ∧
    (concat p).Prime

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a215641.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a215641_R1
