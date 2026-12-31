import OMAStatements.S_mo_475717

-- Reduction mo-475717.R1 of Fano manifold with vanishing cohomologies of the tangent bundle
-- Credit: @adavidzh

namespace OMA.R_mo_475717_R1
open OMA.S_mo_475717
open scoped ContDiff
open AlgebraicTopology

/-- First half. -/
def H1 : Prop :=
  ∃ (n : ℕ), n % 2 = 0 ∧ ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CompactSpace X) (_ : ConnectedSpace X) (A : Atlas n X), Fano A ∧ Module.finrank ℚ (SecondHomology X) = 1 ∧ TangentAcyclic A

/-- Second half. -/
def H2 : Prop :=
  ∃ (n : ℕ), n % 2 ≠ 0 ∧ ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CompactSpace X) (_ : ConnectedSpace X) (A : Atlas n X), Fano A ∧ Module.finrank ℚ (SecondHomology X) = 1 ∧ TangentAcyclic A

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_475717.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨n, _hc, hrest⟩
  exact ⟨n, hrest⟩

end OMA.R_mo_475717_R1
