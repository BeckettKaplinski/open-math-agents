-- corrects: mo-451044
import Mathlib

/-!
Parametrization of topological algebraic objects
https://mathoverflow.net/questions/451044

A criterion for arbitrary families of unary and binary operations.
Constants are automatically nonexpansive. Binary operations use the sum
distance on the product, so both partial translations are nonexpansive.
For example, addition and negation on a commutative uniform group admit
the equicontinuous family of translations and translated inversions.
No separation, countability or nonarchimedean assumption is needed.
-/
namespace OMA.S_mo_451044_c2

def Compatible {A U B : Type} (u : U → A → A) (b : B → A → A → A)
    (d : A → A → ℝ) : Prop :=
  (∀ x, d x x = 0) ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = d y x) ∧
  (∀ x y z, d x z ≤ d x y + d y z) ∧
  (∀ i x y, d (u i x) (u i y) ≤ d x y) ∧
  (∀ i x y z w, d (b i x z) (b i y w) ≤ d x y + d z w)

theorem main : ∀ (A U B : Type) [UniformSpace A] (u : U → A → A) (b : B → A → A → A),
    (∃ T : Set (A → A), id ∈ T ∧ (∀ f ∈ T, ∀ g ∈ T, f ∘ g ∈ T) ∧
      (∀ i, u i ∈ T) ∧ (∀ i a, b i a ∈ T) ∧ (∀ i a, (fun x => b i x a) ∈ T) ∧
      (∀ V ∈ uniformity A, {p : A × A | ∀ f ∈ T, (f p.1, f p.2) ∈ V} ∈ uniformity A)) ↔
    ∃ D : Set (A → A → ℝ), (∀ d ∈ D, Compatible u b d) ∧
      (uniformity A).HasBasis (fun q : (A → A → ℝ) × ℝ => q.1 ∈ D ∧ 0 < q.2)
        (fun q => {p | q.1 p.1 p.2 < q.2}) := by sorry

end OMA.S_mo_451044_c2
