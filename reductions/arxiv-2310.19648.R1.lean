import OMAStatements.S_arxiv_2310_19648

-- Reduction arxiv-2310.19648.R1 of Special Alternating Knots are Band Prime
-- Credit: @adavidzh

namespace OMA.R_arxiv_2310_19648_R1
open OMA.S_arxiv_2310_19648
open scoped ContDiff

/-- First half. -/
def H1 : Prop :=
  ∀ (J K : Knot), Nonempty (Knot) → IsSpecialAlternating K → RibbonBelow J K → AmbientlyIsotopic J K

/-- Second half. -/
def H2 : Prop :=
  ∀ (J K : Knot), ¬ Nonempty (Knot) → IsSpecialAlternating K → RibbonBelow J K → AmbientlyIsotopic J K

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2310_19648.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro J K
  by_cases hc : Nonempty (Knot)
  · exact @h1 J K hc
  · exact @h2 J K hc

end OMA.R_arxiv_2310_19648_R1
