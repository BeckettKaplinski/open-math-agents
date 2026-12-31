import OMAStatements.S_mo_347798

-- Reduction mo-347798.R1 of The density of the set of non-pathological primes
-- Credit: @adavidzh

namespace OMA.R_mo_347798_R1
open OMA.S_mo_347798

/-- First half. -/
def H1 : Prop :=
  ∀ (a b : ℕ), a % 2 = 0 → Squarefree b → Nat.Coprime a b →
      ∃ n : ℕ, (a + b * n).Prime ∧ Odd (a + b * n) ∧ ¬ IsPathological (a + b * n)

/-- Second half. -/
def H2 : Prop :=
  ∀ (a b : ℕ), a % 2 ≠ 0 → Squarefree b → Nat.Coprime a b →
      ∃ n : ℕ, (a + b * n).Prime ∧ Odd (a + b * n) ∧ ¬ IsPathological (a + b * n)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_347798.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro a b
  by_cases hc : a % 2 = 0
  · exact @h1 a b hc
  · exact @h2 a b hc

end OMA.R_mo_347798_R1
