-- corrects: mo-499555
import Mathlib

/-!
MathOverflow 499555, left–right reversal.

In any bicategory, a specified unit exhibits a right adjoint exactly when
it presents an absolute left Kan extension of the identity. In fact it
suffices that the extension be preserved by the proposed left adjoint.
In Cat, taking f to be the map to the terminal category recovers the
terminal-object example. The second clause spells out both universal
properties of a split idempotent after applying any functor.
-/

namespace OMA.S_mo_499555_c2

open CategoryTheory CategoryTheory.Bicategory

theorem main :
    (∀ {B : Type*} [Bicategory B] {a b : B} (f : a ⟶ b) (u : b ⟶ a)
        (η : 𝟙 a ⟶ f ≫ u),
      let t : LeftExtension f (𝟙 a) := LeftExtension.mk u η
      ((∃ adj : Bicategory.Adjunction f u, adj.unit = η) ↔
        Nonempty (LeftExtension.IsAbsKan t)) ∧
      (Nonempty (LeftExtension.IsAbsKan t) ↔
        Nonempty (LeftExtension.IsKan t) ∧
        Nonempty (LeftExtension.IsKan (t.whisker f)))) ∧
    (∀ {C D : Type*} [Category C] [Category D] {X Y : C}
        (e : X ⟶ X) (i : Y ⟶ X) (p : X ⟶ Y)
        (_ : i ≫ p = 𝟙 Y) (_ : p ≫ i = e) (F : C ⥤ D),
      (F.map i ≫ F.map e = F.map i ∧
        ∀ (Z : D) (g : Z ⟶ F.obj X), g ≫ F.map e = g →
          ∃! h : Z ⟶ F.obj Y, h ≫ F.map i = g) ∧
      (F.map e ≫ F.map p = F.map p ∧
        ∀ (Z : D) (g : F.obj X ⟶ Z), F.map e ≫ g = g →
          ∃! h : F.obj Y ⟶ Z, F.map p ≫ h = g)) := by
  sorry

end OMA.S_mo_499555_c2
