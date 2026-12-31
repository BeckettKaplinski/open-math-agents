-- corrects: mo-401567
import Mathlib

/-!
Local equation in the proof of Proposition 3.4 of Corvaja, Turchet and Zannier.
Work on an affine open of the base and its finite inverse image. Dominance
identifies the base coordinate ring A with a subalgebra of B. The degree d
is recorded by a basis over Frac(A) with denominators cleared in B.

On D(s), the powers below d must form a basis. This is equivalent to
a presentation by one monic equation of degree d: expand the d-th power
in that basis and use monic division. A generator in B[1/s] can be scaled
by a power of s into B without changing the basis property.
-/
namespace OMA.S_mo_401567_c2

variable {B : Type} [CommRing B] [Algebra ℂ B]

def HasDegree (A : Subalgebra ℂ B) (d : ℕ) : Prop :=
  ∃ v : Fin d → B, LinearIndependent A v ∧
    ∀ b : B, ∃ a : A, a ≠ 0 ∧ ∃ c : Fin d → A,
      (a : B) * b = ∑ i, (c i : B) * v i

def LocalEquation (A : Subalgebra ℂ B) (d : ℕ) (x : A →ₐ[ℂ] ℂ) : Prop :=
  ∃ s : A, x s ≠ 0 ∧ ∃ y : B,
    LinearIndependent A (fun i : Fin d => y ^ i.val) ∧
    ∀ b : B, ∃ n : ℕ, ∃ c : Fin d → A,
      (s : B) ^ n * b = ∑ i, (c i : B) * y ^ i.val

theorem main : ∀ (B : Type) [CommRing B] [IsDomain B] [Algebra ℂ B]
    [Algebra.FiniteType ℂ B] (A : Subalgebra ℂ B), A.FG → Module.Finite A B →
    ∀ d : ℕ, 0 < d → HasDegree A d →
    (∀ x : A →ₐ[ℂ] ℂ, Nonempty ({w : B →ₐ[ℂ] ℂ // w.comp A.val = x} ≃ Fin d)) →
    ∀ x : A →ₐ[ℂ] ℂ, LocalEquation A d x := by
  sorry

end OMA.S_mo_401567_c2
