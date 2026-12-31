-- corrects: mo-260077
import Mathlib

/-!
# Odd sine polynomials, an integral formula for optimal coefficients

https://mathoverflow.net/questions/260077

Write n = K - 1. The formula uses definite integrals and zero tests (discontinuous
step functions). It selects the lexicographically largest minimizer. It is an
exact quadrature identity, with no assertion of numerical stability or of an
elementary closed form. No optimization oracle enters the formula.
-/

namespace OMA.S_mo_260077_c2
open Real MeasureTheory Set
noncomputable section

abbrev Coeff (n : ℕ) := Fin n → ℝ
variable {n : ℕ}

def wave (k : ℕ) (t : ℝ) := sin (2 * π * k * t)

def cost (a : Coeff n) : ℝ :=
  ∫ t in (0 : ℝ)..1, |wave 1 t + ∑ i, a i * wave (2 * i.val + 3) t|

/-- For continuous nonnegative f, integrate the levels below its minimum
on the coefficient cube, clipping the result at one. -/
def levels (f : Coeff n → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, if (∫ x : Coeff n, max (2 - ‖x‖) 0 * max (s - f x) 0) = 0
    then (1 : ℝ) else 0

/-- Length of the feasible threshold interval, translated back to [-2,2]. -/
def extract (g : Coeff n → ℝ) (i : Fin n) : ℝ :=
  (∫ t in (0 : ℝ)..4, if levels (fun x => g x + max (t - (x i + 2)) 0) = 0
    then (1 : ℝ) else 0) - 2

/-- Successively constrain earlier coordinates to their extracted values. -/
def penalty (n : ℕ) : ℕ → Coeff n → ℝ
  | 0 => fun x => |cost x - levels (@cost n)|
  | j + 1 => fun x => penalty n j x + if hj : j < n then
      |x ⟨j, hj⟩ - extract (penalty n j) ⟨j, hj⟩| else 0

def coefficients (n : ℕ) : Coeff n := fun i => extract (penalty n i.val) i

theorem main : ∀ (n : ℕ) (a : Coeff n), cost (coefficients n) ≤ cost a := by
  sorry

end
end OMA.S_mo_260077_c2
