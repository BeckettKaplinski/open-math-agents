import OMAStatements.S_mo_156761

-- Reduction mo-156761.R1 of Computing the pro-solvable closure of a finitely generated subgroup of a free group
-- Credit: @adavidzh

namespace OMA.R_mo_156761_R1
open OMA.S_mo_156761

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → ∃ algorithm : List (Word n) → List (Word n),
    Computable algorithm ∧ ∀ (input : List (Word n)) (g : FreeGroup (Fin n)),
      g ∈ generated (algorithm input) ↔ InProsolvableClosure (generated input) g

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → ∃ algorithm : List (Word n) → List (Word n),
    Computable algorithm ∧ ∀ (input : List (Word n)) (g : FreeGroup (Fin n)),
      g ∈ generated (algorithm input) ↔ InProsolvableClosure (generated input) g

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_156761.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_mo_156761_R1
