-- corrects: mo-53488
import Mathlib

/-!
MathOverflow 53488, Algebraic local charts.
The étale topology refines the Zariski topology. On the small étale site
charts cover precisely by joint surjectivity. Subcanonicity says that
compatible maps into any scheme glue uniquely over étale covers.

For an affine étale chart Spec A over Spec R, a lift of the closed subscheme
Spec (S/I) to the chart extends uniquely over Spec S when S is I-adically
complete. In particular, taking I maximal in a complete local ring gives
the unique extension of a residue-field point over the given base map.
-/

namespace OMA.S_mo_53488_c2

open AlgebraicGeometry CategoryTheory

theorem main :
    (Scheme.zariskiTopology.{0} ≤ Scheme.etaleTopology) ∧
    (∀ (X : Scheme.{0}) (W : X.Etale) (ι : Type) (Z : ι → X.Etale)
      (f : ∀ i, Z i ⟶ W),
      Sieve.ofArrows Z f ∈ Scheme.smallEtaleTopology X W ↔
        ⋃ i, Set.range (f i).left = Set.univ) ∧
    Scheme.etaleTopology.{0}.Subcanonical ∧
    (∀ (R A S : Type) [CommRing R] [CommRing A] [CommRing S]
      [Algebra R A] [Algebra R S] [Algebra.Etale R A]
      (I : Ideal S) [IsAdicComplete I S],
      Function.Bijective ((Ideal.Quotient.mkₐ R I).comp :
        (A →ₐ[R] S) → (A →ₐ[R] S ⧸ I))) := by sorry

end OMA.S_mo_53488_c2
