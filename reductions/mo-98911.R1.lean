import OMAStatements.S_mo_98911

-- Reduction mo-98911.R1 of Subfactors of $L(F_{\infty})$
-- Credit: @adavidzh

namespace OMA.R_mo_98911_R1
open OMA.S_mo_98911
open scoped InnerProductSpace

/-- First half. -/
def H1 : Prop :=
  ∀ (M N : VonNeumannAlgebra H) (h : N ≤ M), Nonempty (VonNeumannAlgebra H) → (M : Set (H →L[ℂ] H)) = Set.centralizer (Set.centralizer leftTranslations) →
      IsFactor N → HasFiniteIndex N M h →
      Nonempty (N.toStarSubalgebra ≃⋆ₐ[ℂ] M.toStarSubalgebra)

/-- Second half. -/
def H2 : Prop :=
  ∀ (M N : VonNeumannAlgebra H) (h : N ≤ M), ¬ Nonempty (VonNeumannAlgebra H) → (M : Set (H →L[ℂ] H)) = Set.centralizer (Set.centralizer leftTranslations) →
      IsFactor N → HasFiniteIndex N M h →
      Nonempty (N.toStarSubalgebra ≃⋆ₐ[ℂ] M.toStarSubalgebra)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_98911.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro M N h
  by_cases hc : Nonempty (VonNeumannAlgebra H)
  · exact @h1 M N h hc
  · exact @h2 M N h hc

end OMA.R_mo_98911_R1
