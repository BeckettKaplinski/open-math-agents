-- corrects: mo-17742
import Mathlib

/-!
# Automorphism group objects

Vipul Naik, https://mathoverflow.net/questions/17742
We prove the sufficient condition proposed in S. Carnahan's answer
https://mathoverflow.net/a/17834 for all four questions. The monoidal
structure is cartesian, it is closed, and the category admits pullbacks.

Actions are actual arrows. Their diagrams are tested on generalized points
with arbitrary common domain T, so the same parameter acts on both factors
in the multiplication law. The global point isomorphisms are required to
be the ones induced by the universal actions.
-/

namespace OMA.S_mo_17742_c2

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

variable {C : Type 1} [Category.{0} C] [CartesianMonoidalCategory C]

def actAt {G X T : C} (a : G ⊗ X ⟶ X) (g : T ⟶ G) (x : T ⟶ X) : T ⟶ X :=
  lift g x ≫ a

def LeftAction {G X : C} [GrpObj G] (a : G ⊗ X ⟶ X) : Prop :=
  (∀ (T : C) (x : T ⟶ X), actAt a 1 x = x) ∧
  (∀ (T : C) (g h : T ⟶ G) (x : T ⟶ X),
    actAt a (g * h) x = actAt a g (actAt a h x))

/-- Each action map respects multiplication. Its inverse is the action
of the inverse group element, and multiplicativity also forces preservation
of the unit and inverses in the target group. -/
def ByAut {G X : C} [GrpObj X] (a : G ⊗ X ⟶ X) : Prop :=
  ∀ (T : C) (g : T ⟶ G) (x y : T ⟶ X),
    actAt a g (x * y) = actAt a g x * actAt a g y

theorem main : ∀ (C : Type 1) [Category.{0} C] [CartesianMonoidalCategory C]
    [MonoidalClosed C] [Limits.HasPullbacks C],
    (∀ X : C, ∃ (A : Grp C) (a : A.X ⊗ X ⟶ X), LeftAction a ∧
      (∀ (G : Grp C) (b : G.X ⊗ X ⟶ X), LeftAction b ↔
        ∃! f : G ⟶ A, b = (f.hom.hom ▷ X) ≫ a) ∧
      ∃ e : (𝟙_ C ⟶ A.X) ≃* Aut X,
        ∀ u, (e u).hom = actAt a (toUnit X ≫ u) (𝟙 X)) ∧
    (∀ H : Grp C, ∃ (A : Grp C) (a : A.X ⊗ H.X ⟶ H.X), LeftAction a ∧ ByAut a ∧
      (∀ (G : Grp C) (b : G.X ⊗ H.X ⟶ H.X), LeftAction b ∧ ByAut b ↔
        ∃! f : G ⟶ A, b = (f.hom.hom ▷ H.X) ≫ a) ∧
      ∃ e : (𝟙_ C ⟶ A.X) ≃* Aut H,
        ∀ u, (e u).hom.hom.hom = actAt a (toUnit H.X ≫ u) (𝟙 H.X)) := by
  sorry

end OMA.S_mo_17742_c2
