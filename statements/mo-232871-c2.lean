-- corrects: mo-232871
import Mathlib

/-!
A sufficient condition for MathOverflow 232871. Work over an algebraically closed
field. Assume every nonconstant endomorphism of X is invertible and Aut(X)
has at least three orbits on rational points. This includes smooth projective
curves of genus at least two in characteristic zero (by Hurwitz and finiteness
of the automorphism group). Point separation on the power is made explicit.
-/
namespace OMA.S_mo_232871_c2

open CategoryTheory AlgebraicGeometry

def ProjectiveOver (K : Type) [Field K] (X : Over (Spec (.of K))) : Prop :=
  ∃ n : ℕ,
    letI := MvPolynomial.gradedAlgebra (σ := Fin (n+1)) (R := K)
    ∃ (j : X.left ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n+1)) K))
    (e : Spec (.of (MvPolynomial.homogeneousSubmodule (Fin (n+1)) K 0)) ≅ Spec (.of K)),
    IsClosedImmersion j ∧ X.hom = j ≫ Proj.toSpecZero _ ≫ e.hom

variable {S : Scheme.{0}} {X P : Over S} {r : ℕ}

abbrev pt (S : Scheme.{0}) := Over.mk (𝟙 S)

/-- Universal property of the power in schemes over S. -/
structure Power (X P : Over S) (r : ℕ) where
  coord (T : Over S) : (T ⟶ P) ≃ (Fin r → (T ⟶ X))
  natural {T U : Over S} (a : U ⟶ T) (b : T ⟶ P) (i : Fin r) :
    coord U (a ≫ b) i = a ≫ coord T b i

def onTuples (p : Power X P r) (g : P ≅ P) (T : Over S)
    (x : Fin r → (T ⟶ X)) := p.coord T ((p.coord T).symm x ≫ g.hom)

/-- Equal coordinates in each fibre cut out a partial diagonal with m free factors. -/
def diag {m : ℕ} (q : Fin r → Fin m) {A : Type} (x : Fin r → A) : Prop :=
  ∀ i j, q i = q j → x i = x j

def AutDelta (p : Power X P r) : Set (P ≅ P) :=
  {g | ∀ (m : ℕ) (q : Fin r → Fin m), Function.Surjective q →
    ∃ q' : Fin r → Fin m, Function.Surjective q' ∧
      ∀ (T : Over S) (x : Fin r → (T ⟶ X)), diag q x ↔ diag q' (onTuples p g T x)}

def standard (p : Power X P r) : Set (P ≅ P) :=
  {g | ∃ (σ : Equiv.Perm (Fin r)) (a : X ≅ X),
    ∀ (T : Over S) (x : Fin r → (T ⟶ X)) (i : Fin r),
      onTuples p g T x i = x (σ i) ≫ a.hom}

theorem main : ∀ (K : Type) [Field K] [IsAlgClosed K]
    (X P : Over (Spec (.of K))) (_ : Smooth X.hom) (_ : IsIntegral X.left)
    (_ : ProjectiveOver K X) (r : ℕ) (_ : 2 ≤ r) (p : Power X P r),
    (∀ f : X ⟶ X, (∃ c : pt _ ⟶ X, ∀ x : pt _ ⟶ X, x ≫ f = c) ∨ IsIso f) →
    (∃ color : (pt _ ⟶ X) → Fin 3, Function.Surjective color ∧
      ∀ (a : X ≅ X) (x : pt _ ⟶ X), color (x ≫ a.hom) = color x) →
    (∀ f h : P ⟶ X, (∀ x : pt _ ⟶ P, x ≫ f = x ≫ h) → f = h) →
    AutDelta p = standard p := by sorry

end OMA.S_mo_232871_c2
