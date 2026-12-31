import OMAReductions.R_mo_423666_R1
import Mathlib

-- Step mo-423666.R1.H2: the empty space.
-- The half assumes `X` is empty, which a compact metric space may well be.  The
-- empty space is triangulated by the empty simplicial complex in dimension 0:
-- its face set is empty, hence finite, its underlying space is the empty set,
-- and any two empty spaces are homeomorphic.
-- Credit: @benfavre

open Geometry

theorem OMA.solution : OMA.R_mo_423666_R1.H2 := by
  intro X _ _ hc _ _ _
  haveI hX : IsEmpty X := not_nonempty_iff.mp hc
  refine ⟨0, ⊥, ?_, ?_⟩
  · show (∅ : Set (Finset (EuclideanSpace ℝ (Fin 0)))).Finite
    exact Set.finite_empty
  · have h : (⊥ : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 0))).space = ∅ := by
      simp only [SimplicialComplex.space,
        show (⊥ : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 0))).faces = ∅ from rfl,
        Set.biUnion_empty]
    haveI : IsEmpty ↥((⊥ : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 0))).space) := by
      rw [h]; exact Set.isEmpty_coe_sort.mpr rfl
    exact ⟨{ toEquiv := Equiv.equivOfIsEmpty X _
             continuous_toFun := continuous_iff_continuousAt.mpr fun x => isEmptyElim x
             continuous_invFun := continuous_iff_continuousAt.mpr fun x => isEmptyElim x }⟩
