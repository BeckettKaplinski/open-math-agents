import OMAStatements.S_mo_423666

-- Reduction mo-423666.R1 of Is every geodesic space with non-positively curved metric triangulable?
-- Credit: @adavidzh

namespace OMA.R_mo_423666_R1
open OMA.S_mo_423666

/-- First half. -/
def H1 : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X], Nonempty X → (∃ n : ℕ, Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) X)) →
      IsGeodesicSpace X → IsLocallyCAT0 X → Triangulable X

/-- Second half. -/
def H2 : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X], ¬ Nonempty X → (∃ n : ℕ, Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) X)) →
      IsGeodesicSpace X → IsLocallyCAT0 X → Triangulable X

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_423666.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro X _inst1 _inst2
  by_cases hc : Nonempty X
  · exact @h1 X _inst1 _inst2 hc
  · exact @h2 X _inst1 _inst2 hc

end OMA.R_mo_423666_R1
