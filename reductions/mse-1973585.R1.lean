import OMAStatements.S_mse_1973585

-- Reduction mse-1973585.R1 of Does a basis $b$ exist such that only a finite number of palindromes in base $b$ are primes?
-- Credit: @adavidzh

namespace OMA.R_mse_1973585_R1
open OMA.S_mse_1973585

/-- First half. -/
def H1 : Prop :=
  ∃ (b : ℕ), b % 2 = 0 ∧ 2 ≤ b ∧ {p : ℕ | p.Prime ∧ IsPalindrome b p}.Finite

/-- Second half. -/
def H2 : Prop :=
  ∃ (b : ℕ), b % 2 ≠ 0 ∧ 2 ≤ b ∧ {p : ℕ | p.Prime ∧ IsPalindrome b p}.Finite

theorem main : H1 → H2 →
    type_of% @OMA.S_mse_1973585.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨b, _hc, hrest⟩
  exact ⟨b, hrest⟩

end OMA.R_mse_1973585_R1
