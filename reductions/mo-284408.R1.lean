import OMAStatements.S_mo_284408

-- Reduction mo-284408.R1 of Seifert-Fibered 3-Manifolds and Rotation Numbers
-- Credit: @adavidzh

namespace OMA.R_mo_284408_R1
open OMA.S_mo_284408
open CircleDeg1Lift

/-- First half. -/
def H1 : Prop :=
  ∀ (w : FreeGroup (Fin 2)) (r s : ℚ), Nonempty (FreeGroup (Fin 2)) → (∃ q : ℚ, RMinus w r s = q) ∧ ∃ q : ℚ, R w r s = q

/-- Second half. -/
def H2 : Prop :=
  ∀ (w : FreeGroup (Fin 2)) (r s : ℚ), ¬ Nonempty (FreeGroup (Fin 2)) → (∃ q : ℚ, RMinus w r s = q) ∧ ∃ q : ℚ, R w r s = q

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_284408.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro w r s
  by_cases hc : Nonempty (FreeGroup (Fin 2))
  · exact @h1 w r s hc
  · exact @h2 w r s hc

end OMA.R_mo_284408_R1
