import OMAStatements.S_mo_433862

-- Reduction mo-433862.R1 of Do primes of the form $4k+1$ ever lead the greatest prime factor race?
-- Credit: @adavidzh

namespace OMA.R_mo_433862_R1
open OMA.S_mo_433862

/-- First half. -/
def H1 : Prop :=
  ∀ (N : ℕ), N % 2 = 0 → ∃ n ≥ N, f 3 n ≤ f 1 n

/-- Second half. -/
def H2 : Prop :=
  ∀ (N : ℕ), N % 2 ≠ 0 → ∃ n ≥ N, f 3 n ≤ f 1 n

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_433862.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro N
  by_cases hc : N % 2 = 0
  · exact @h1 N hc
  · exact @h2 N hc

end OMA.R_mo_433862_R1
