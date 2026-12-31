-- corrects: mo-162578
import Mathlib

/-!
# Which diagrams of smooth manifolds have limits?

Source: https://mathoverflow.net/questions/162578

We use the standard description of smooth manifolds by their smooth plots.
Objects are Hausdorff, second countable and locally diffeomorphic to Euclidean
space, without boundary. The finite dimension may vary between components.
One can use whole Euclidean spaces as chart domains by shrinking to balls.
On such spaces preservation of plots is exactly smoothness in local coordinates.

For background see J. D. Christensen, G. Sinnamon and E. Wu, *The D-topology
for diffeological spaces*, https://arxiv.org/abs/1302.2935, Theorems 2.3
and 2.5 and Example 3.2(1), on the full embedding, computation of limits
in diffeological spaces, and recovery of the usual manifold topology.

The criterion below tests the equations of any small diagram, including all
finite ones. It uses only their point solutions and smoothly parametrized
solutions. It does not prescribe the subspace topology of the product or
impose transversality.
-/

open CategoryTheory CategoryTheory.Limits Diffeology Set TopologicalSpace
open scoped ContDiff

namespace OMA.S_mo_162578_c2

abbrev Eucl (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- An inverse chart onto a D-open set. Its coordinate function is tested
on the open part of each plot lying in that set. -/
def IsPatch {X : Type} [DiffeologicalSpace X] {n : ℕ} (p : Eucl n → X) : Prop :=
  IsPlot p ∧ @IsOpen X dTopology (range p) ∧
    ∃ q : X → Eucl n, Function.LeftInverse q p ∧
      ∀ (m : ℕ) (f : Eucl m → X), IsPlot f →
        ContDiffOn ℝ ∞ (q ∘ f) (f ⁻¹' range p)

/-- Smooth manifolds in the plot description, including the empty manifold. -/
structure SmoothMfd where
  carrier : Type
  [diff : DiffeologicalSpace carrier]
  hausdorff : @T2Space carrier dTopology
  second : @SecondCountableTopology carrier dTopology
  charts : ∀ x : carrier, ∃ (n : ℕ) (p : Eucl n → carrier), IsPatch p ∧ x ∈ range p

instance (M : SmoothMfd) : DiffeologicalSpace M.carrier := M.diff

structure SmoothArrow (M N : SmoothMfd) where
  toFun : M.carrier → N.carrier
  smooth : DSmooth toFun

instance : Category.{0} SmoothMfd where
  Hom := SmoothArrow
  id _ := ⟨id, dSmooth_id⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.smooth.comp f.smooth⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

variable {J : Type} [SmallCategory J] (D : J ⥤ SmoothMfd)

/-- The set of simultaneous solutions of all arrow equations. -/
def Points : Type :=
  {x : ∀ j, (D.obj j).carrier //
    ∀ ⦃i j : J⦄ (a : i ⟶ j), (D.map a).toFun (x i) = x j}

def FamilyPlot {m : ℕ} (f : Eucl m → Points D) : Prop :=
  ∀ j, IsPlot (fun t => (f t).val j)

/-- A one-to-one smooth family of solutions such that any smooth family
meeting it factors through it smoothly near each parameter of contact. -/
def RegularParam {n : ℕ} (p : Eucl n → Points D) : Prop :=
  Function.Injective p ∧ FamilyPlot D p ∧
    ∀ (m : ℕ) (f : Eucl m → Points D), FamilyPlot D f →
      ∀ x, f x ∈ range p →
        ∃ (U : Set (Eucl m)) (g : Eucl m → Eucl n),
          IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ g U ∧ EqOn f (p ∘ g) U

/-- Existence is equivalent to a countable cover by regular parametrizations. -/
theorem main :
    ∀ (J : Type) [SmallCategory J] (D : J ⥤ SmoothMfd),
      HasLimit D ↔
        ∃ (ι : Type) (_ : Countable ι) (d : ι → ℕ) (p : ∀ i, Eucl (d i) → Points D),
          (∀ i, RegularParam D (p i)) ∧ ∀ x : Points D, ∃ i, x ∈ range (p i) := by sorry

end OMA.S_mo_162578_c2
