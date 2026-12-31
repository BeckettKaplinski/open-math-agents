-- corrects: mo-180758
import Mathlib

/-!
MathOverflow 180758, pankajarm. For all sizes, the cone in the Hermitian
subspace is the linear inverse image of the nonnegative ternary forms of
degree 2(n+1). We store a real polynomial as the real part of a complex
polynomial on real arguments. The extra factor T² makes the chart boundary
vanish, including when the input has deficient degree.

For membership, form B = (1-X²-Y²-T²)² H. Test real feasibility of four
polynomial equations in four unknowns (e.g. by real quantifier elimination).
Accept exactly when infeasible. This reduction to equations needs no generic
rank or isolated-root assumption. It does not implement the real solver.
-/

namespace OMA.S_mo_180758_c2

noncomputable section
open MvPolynomial

abbrev Poly := MvPolynomial (Fin 3) ℂ
abbrev Point := Fin 3 → ℝ

def value (p : Poly) (x : Point) : ℝ :=
  (eval (fun i => (x i : ℂ)) p).re

def curvePos {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ z : ℂ, let v := fun i : Fin n => z ^ (i.val + 1)
           0 ≤ (star v ⬝ᵥ M.mulVec v).re

def liftPower {n : ℕ} (i : Fin n) (w : Poly) : Poly :=
  w ^ (i.val + 1) * X 2 ^ (n - i.val)

def form {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Poly :=
  ∑ i, ∑ j, liftPower i (X 0 - X 1 * C Complex.I) *
    (C (M i j) * liftPower j (X 0 + X 1 * C Complex.I))

def nonnegativeForms : Set Poly := {p | ∀ x, 0 ≤ value p x}

def barrier (p : Poly) : Poly :=
  (1 - (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2)) ^ 2 * p

def hasRoot (p : Poly) : Prop :=
  ∃ (x : Point) (s : ℝ), (∀ i : Fin 3, value (pderiv i p) x = 0) ∧
    1 + s ^ 2 * value p x = 0

theorem main :
    ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ), M.IsHermitian →
      (curvePos M ↔ form M ∈ nonnegativeForms) ∧
      (curvePos M ↔ ¬ hasRoot (barrier (form M))) := by sorry

end
end OMA.S_mo_180758_c2
