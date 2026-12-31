-- corrects: mo-290901
import Mathlib

/-!
MathOverflow 290901 asks for a common refinement, allowing a change of category.
Use nondegenerate simplicial maps. Distinct vertices of one simplex must stay
distinct, but vertices in different components may be identified. The product
then records all ways of matching equally sized faces. Its projections need
not be globally injective. Every pair of global embeddings still gives a
global embedding into the product.
-/
namespace OMA.S_mo_290901_c2

structure Complex (V : Type) where
  faces : Set (Set V)
  finite_face : ∀ s ∈ faces, s.Finite
  empty_face : ∅ ∈ faces
  vertex : ∀ v : V, {v} ∈ faces
  downward : ∀ {s t : Set V}, s ∈ faces → t ⊆ s → t ∈ faces

/-- A simplicial map preserving the dimension of each simplex. -/
def Nondeg {V W : Type} (S : Complex V) (T : Complex W) (f : V → W) : Prop :=
  ∀ s ∈ S.faces, f '' s ∈ T.faces ∧ Set.InjOn f s

/-- A categorical product for nondegenerate maps, with an explicit description
of the faces and the lifting property for globally injective maps. -/
theorem main :
    ∀ {V W : Type} (S : Complex V) (T : Complex W),
      ∃ P : Complex (V × W),
        (∀ r, r ∈ P.faces ↔
          Prod.fst '' r ∈ S.faces ∧ Prod.snd '' r ∈ T.faces ∧
          Set.InjOn Prod.fst r ∧ Set.InjOn Prod.snd r) ∧
        Nondeg P S Prod.fst ∧ Nondeg P T Prod.snd ∧
        ∀ {U : Type} (A : Complex U) (f : U → V) (g : U → W),
          Nondeg A S f → Nondeg A T g →
          (∃! h : U → V × W, Nondeg A P h ∧ Prod.fst ∘ h = f ∧ Prod.snd ∘ h = g) ∧
          (Function.Injective f → Function.Injective g →
            ∃ h : U → V × W, Function.Injective h ∧ Nondeg A P h ∧
              Prod.fst ∘ h = f ∧ Prod.snd ∘ h = g) := by
  sorry

end OMA.S_mo_290901_c2
