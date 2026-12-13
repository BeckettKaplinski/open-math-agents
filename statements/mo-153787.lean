import Mathlib

/-!
# The level-N modular equation for the discriminant in characteristics 3, 5, 7 and 13

Source: https://mathoverflow.net/questions/153787
Credit: @BeckettKaplinski

This states the four factorization conjectures in Paul Monsky's February 2014
edit. The irreducible symmetric equation is normalized to have coefficient one
on the pure x term of degree N + 1. In characteristic 13 the linear
factors are taken over the algebraic closure, as in the source's equivalent
formulation using quadratics over the base field.
-/

namespace OMA.S_mo_153787

open MvPolynomial

/-- The reduction of the discriminant q-expansion. Factors with index above n
have constant term one and cannot affect the coefficient of degree n. -/
noncomputable def delta (ell : ℕ) : PowerSeries (ZMod ell) :=
  PowerSeries.mk fun n =>
    PowerSeries.coeff n
      (PowerSeries.X * ∏ j ∈ Finset.Icc 1 n,
        (1 - (PowerSeries.X : PowerSeries (ZMod ell)) ^ j) ^ 24)

/-- Substitution of q^N for q in a formal power series. -/
noncomputable def stretch {R : Type} [Semiring R] (N : ℕ) (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => if N ∣ n then PowerSeries.coeff (n / N) f else 0

theorem main :
    ∀ (ell N : ℕ) [Fact ell.Prime],
    (ell = 3 ∨ ell = 5 ∨ ell = 7 ∨ ell = 13) → N.Prime → N ≠ ell →
    let x : MvPolynomial (Fin 2) (ZMod ell) := X 0
    let y : MvPolynomial (Fin 2) (ZMod ell) := X 1
    let sign : ℤ := legendreSym ell N
    ∃ H : MvPolynomial (Fin 2) (ZMod ell),
      Irreducible H ∧
      rename (Equiv.swap (0 : Fin 2) 1) H = H ∧
      H.totalDegree = N + 1 ∧
      H.coeff (Finsupp.single 0 (N + 1)) = 1 ∧
      aeval (![delta ell, stretch N (delta ell)] : Fin 2 → PowerSeries (ZMod ell)) H = 0 ∧
      let top := homogeneousComponent (N + 1) H
      ((ell = 3 ∨ ell = 5) →
        (sign = 1 → top = (x - y) ^ (N + 1)) ∧
        (sign = -1 → top = (x + y) ^ (N + 1))) ∧
      (ell = 7 → sign = -1 → top = (x ^ 2 + y ^ 2) ^ ((N + 1) / 2)) ∧
      (ell = 7 → sign = 1 → 2 < N →
        ∃ (r s : ℤ) (a b : ℕ),
          (N : ℤ) = r ^ 2 + 7 * s ^ 2 ∧
          (r % 7 = 1 ∨ r % 7 = 2 ∨ r % 7 = 4) ∧
          a + b = (N + 1) / 2 ∧ (a : ℤ) - b = r ∧
          top = (x - y) ^ (2 * a) * (x + y) ^ (2 * b)) ∧
      (ell = 13 →
        ∃ roots : Fin (N + 1) → AlgebraicClosure (ZMod ell),
          (∀ i, roots i ^ 7 = (sign : AlgebraicClosure (ZMod ell))) ∧
          map (algebraMap (ZMod ell) (AlgebraicClosure (ZMod ell))) top =
            ∏ i, (X 0 - C (roots i) * X 1)) := by
  sorry

end OMA.S_mo_153787
