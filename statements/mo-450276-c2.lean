-- corrects: mo-450276
import Mathlib

/-!
# Ultra*powers* in the category of structures and elementary embeddings
https://mathoverflow.net/questions/450276

Any intrinsic categorical characterization of being an ultrapower of a given
object, up to isomorphism, must be invariant under autoequivalences fixing
that object. We give a negative answer even for a fixed complete theory.
The image of one countably indexed ultrapower fails to be isomorphic to
any ultrapower of the same object, allowing the index set and ultrafilter
to change.
-/

namespace OMA.S_mo_450276_c2

open FirstOrder FirstOrder.Language CategoryTheory Filter

abbrev Models {L : FirstOrder.Language.{0, 0}} (T : L.Theory) := Theory.ModelType.{0, 0, 0} T

instance elementaryCategory {L : FirstOrder.Language.{0, 0}} (T : L.Theory) :
    Category.{0} (Models T) where
  Hom M N := M ↪ₑ[L] N
  id M := ElementaryEmbedding.refl L M
  comp f g := g.comp f
  id_comp := by intros; rfl
  comp_id := by intros; rfl
  assoc := by intros; rfl

def ultrapower {L : FirstOrder.Language.{0, 0}} {T : L.Theory} {I : Type}
    (U : Ultrafilter I) (M : Models T) : Models T :=
  let X := fun _ : I => M.Carrier
  letI : ∀ i, L.Structure (X i) := fun _ => M.struc
  letI : ∀ i, Nonempty (X i) := fun _ => M.nonempty'
  letI : (U : Filter I).Product X ⊨ T :=
    ⟨fun φ hφ => (Ultraproduct.sentence_realize (M := X) (u := U) φ).2
      (Eventually.of_forall fun _ => T.realize_sentence_of_mem hφ)⟩
  Theory.ModelType.of T ((U : Filter I).Product X)

theorem main :
    ∃ (L : FirstOrder.Language.{0, 0}) (T : L.Theory), T.IsComplete ∧
      ∃ (F : Models T ≌ Models T) (M : Models T) (U : Ultrafilter ℕ),
        F.functor.obj M = M ∧
          ∀ (I : Type) (V : Ultrafilter I),
            ¬ Nonempty (F.functor.obj (ultrapower U M) ≅ ultrapower V M) := by sorry

end OMA.S_mo_450276_c2
