-- corrects: mo-294278
import Mathlib

/-!
The claim of MathOverflow 294278. We spell out the reduced crystallographic root
system axioms in a real Euclidean space. The simple basis determines positivity
by the signs of the root coordinates. Only roots in the parabolic span are
tested for the zero or minuscule condition.
-/
namespace OMA.S_mo_294278_c2
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def pairing (x a : E) : ℝ := 2 * ⟪x, a⟫ / ⟪a, a⟫

structure RootData (R : Finset E) {n : ℕ} (b : Module.Basis (Fin n) ℝ E) : Prop where
  nonzero : ∀ a ∈ R, a ≠ 0
  reduced : ∀ a ∈ R, ∀ t : ℝ, t • a ∈ R → t = 1 ∨ t = -1
  reflect : ∀ a ∈ R, ∀ x ∈ R, x - pairing x a • a ∈ R
  integral : ∀ a ∈ R, ∀ x ∈ R, ∃ k : ℤ, pairing x a = k
  simple : ∀ i, b i ∈ R
  signs : ∀ a ∈ R, (∀ i, 0 ≤ b.repr a i) ∨ (∀ i, b.repr a i ≤ 0)

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (n : ℕ) (R : Finset E) (b : Module.Basis (Fin n) ℝ E),
      RootData R b → ∀ (I : Set (Fin n)) (u : E),
      u ∈ Submodule.span ℝ (b '' I) →
      (∀ a ∈ R, a ∈ Submodule.span ℝ (b '' I) →
        (∀ i, 0 ≤ b.repr a i) → pairing u a = 0 ∨ pairing u a = 1) →
      ∀ j, -2 < pairing u (b j) := by sorry

end OMA.S_mo_294278_c2
