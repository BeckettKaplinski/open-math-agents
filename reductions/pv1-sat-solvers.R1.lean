import OMAStatements.S_pv1_sat_solvers

-- Reduction pv1-sat-solvers.R1 of Can PV1 prove that some polynomial-time algorithm solves SAT?
-- Credit: @adavidzh

namespace OMA.R_pv1_sat_solvers_R1
open OMA.S_pv1_sat_solvers
open FO
open Build

/-- First half. -/
def H1 : Prop :=
  ∀ (g : PV.Sym 1), Nonempty (PV.Sym 1) → ¬ FO.Derives PV.Proof.Axiom [] (PV.Proof.search g)

/-- Second half. -/
def H2 : Prop :=
  ∀ (g : PV.Sym 1), ¬ Nonempty (PV.Sym 1) → ¬ FO.Derives PV.Proof.Axiom [] (PV.Proof.search g)

theorem main : H1 → H2 →
    type_of% @OMA.S_pv1_sat_solvers.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro g
  by_cases hc : Nonempty (PV.Sym 1)
  · exact @h1 g hc
  · exact @h2 g hc

end OMA.R_pv1_sat_solvers_R1
