-- corrects: mo-226457
import Mathlib

namespace OMA.S_mo_226457_c2
open Polynomial

/-! The kernel of ι selects a prime of R. The fraction condition makes K
the residue field at this prime. The last divisibility test asks only for
inverses of nonzero base coefficients modulo the irreducible factor. -/
def FactorData {R : Type} [CommRing R] (f : R[X]) {K : Type} [Field K]
    (ι : R →+* K) (h : K[X]) : Prop :=
  (∀ z : K, ∃ a b : R, ι b ≠ 0 ∧ z * ι b = ι a) ∧
  Irreducible h ∧ h ∣ f.map ι ∧
  ∀ b : R, ι b ≠ 0 → ∃ p : R[X], h ∣ C (ι b) * p.map ι - 1

theorem main : ∀ (R : Type) [CommRing R] (f : R[X]),
    (∀ M : Ideal R[X], (M.IsMaximal ∧ f ∈ M) ↔
      ∃ (K : Type) (_ : Field K) (ι : R →+* K) (h : K[X]),
        FactorData f ι h ∧ ∀ g : R[X], g ∈ M ↔ h ∣ g.map ι) ∧
    (∀ g : R[X], (∀ M : Ideal R[X], M.IsMaximal → f ∈ M → g ∈ M) ↔
      ∀ (K : Type) [Field K] (ι : R →+* K) (h : K[X]),
        FactorData f ι h → h ∣ g.map ι) := by sorry

end OMA.S_mo_226457_c2
