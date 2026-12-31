import OMAStatements.S_mo_472452

-- Reduction mo-472452.R1 of Primes such that a given number has very small order
-- Credit: @adavidzh

namespace OMA.R_mo_472452_R1
open OMA.S_mo_472452

/-- First half. -/
def H1 : Prop :=
  ∀ (a : ℕ), a % 2 = 0 → 1 < a → ∀ f : Polynomial ℤ, 0 < f.leadingCoeff →
    ∃ p : ℕ, p.Prime ∧ ¬ p ∣ a ∧ f.eval (orderOf (a : ZMod p) : ℤ) < (p : ℤ)

/-- Second half. -/
def H2 : Prop :=
  ∀ (a : ℕ), a % 2 ≠ 0 → 1 < a → ∀ f : Polynomial ℤ, 0 < f.leadingCoeff →
    ∃ p : ℕ, p.Prime ∧ ¬ p ∣ a ∧ f.eval (orderOf (a : ZMod p) : ℤ) < (p : ℤ)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_472452.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro a
  by_cases hc : a % 2 = 0
  · exact @h1 a hc
  · exact @h2 a hc

end OMA.R_mo_472452_R1
