import OMAStatements.S_mo_478250

-- Reduction mo-478250.R1 of Space of thick ending laminations
-- Credit: @adavidzh

namespace OMA.R_mo_478250_R1
open OMA.S_mo_478250
open Filter Topology
open scoped commutatorElement

/-- First half. -/
def H1 : Prop :=
  ∀ (g : ℕ), g % 2 = 0 → 1 < g → ∀ (S : Type) [TopologicalSpace S],
    IsClosedOrientableSurface S g → IsPathConnected (thickEndingLaminations S)

/-- Second half. -/
def H2 : Prop :=
  ∀ (g : ℕ), g % 2 ≠ 0 → 1 < g → ∀ (S : Type) [TopologicalSpace S],
    IsClosedOrientableSurface S g → IsPathConnected (thickEndingLaminations S)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_478250.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro g
  by_cases hc : g % 2 = 0
  · exact @h1 g hc
  · exact @h2 g hc

end OMA.R_mo_478250_R1
