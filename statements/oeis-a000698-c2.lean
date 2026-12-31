-- corrects: oeis-a000698
import Mathlib

/-!
Edgar, Transseries for Beginners, Problem 4.32, and Peter Bala's solution
in https://oeis.org/A000698 (2011). This formalizes the known identification
of the two factors, without claiming a new open-problem resolution.

Use t = 1/x and represent an arbitrary formal Laurent series at infinity
as x^m f(t), with f a real power series. These integer-power series are
transseries. The outer factor and the second-order operator both return
their answers in units of x^(m+1), so no division by t is needed.
-/

namespace OMA.S_oeis_a000698_c2
open PowerSeries
noncomputable section

def weight (n : ℕ) : ℤ := Nat.doubleFactorial (2 * n - 1)

/-- A000698 by its defining convolution, indexed by the argument of a. -/
def a : ℕ → ℤ
  | 0 => 1
  | n + 1 => weight (n + 1) -
      ∑ k ∈ (Finset.range n).attach, a (k.val + 1) * weight (n - k.val)
termination_by n => n
decreasing_by exact Nat.succ_lt_succ (Finset.mem_range.mp k.property)

/-- β = -B(1/x), with coefficient -a(n+1) at t^(2n+1). -/
def beta : PowerSeries ℝ :=
  -(X * expand 2 (by decide) (mk fun n => (a (n + 1) : ℝ)))

/-- tα for α = -(x + β). -/
def tAlpha : PowerSeries ℝ := -(1 + X * beta)

/-- d/dx on x^m f(t), with the common x^m removed. -/
def D (m : ℤ) (f : PowerSeries ℝ) : PowerSeries ℝ :=
  (m : PowerSeries ℝ) * X * f - X^2 * derivative ℝ f

def innerFactor (m : ℤ) (f : PowerSeries ℝ) := D m f - beta * f

def outerFactor (m : ℤ) (g : PowerSeries ℝ) := X * D m g - tAlpha * g

/-- The Riccati identity multiplied by t, and Edgar's operator identity
(D - α)(D - β) = D² + xD + I on every formal Laurent series. -/
theorem main :
    X * D 0 beta = -X + tAlpha * beta ∧
    ∀ (m : ℤ) (f : PowerSeries ℝ),
      outerFactor m (innerFactor m f) = X * D m (D m f) + D m f + X * f := by
  sorry

end
end OMA.S_oeis_a000698_c2
