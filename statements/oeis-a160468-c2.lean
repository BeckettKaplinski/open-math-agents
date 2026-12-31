-- corrects: oeis-a160468
import Mathlib

/-!
OEIS A160468 and A094665. Row m = k + 1 corresponds to argument 1 - 2m.
The question is whether the RES1 generating function has the indicated
integer numerator of triangular shape with exactly the Gould denominator.
The odd coefficient clause rules out cancellation of a factor of two.
For positive k the rightmost coefficient is A048896(k-1).
-/

namespace OMA.S_oeis_a160468_c2
open PowerSeries

def ecgp : ℕ → ℕ → ℤ
  | 0, _ => 1
  | k+1, j => (j : ℤ) * (2*j+1) * ecgp k (j+1) - 2*(j : ℤ)^2 * ecgp k j

def res1 (k j : ℕ) : ℚ := (-1 : ℚ)^k * ecgp k j / 2^(k+1)

def gould (k : ℕ) : ℕ := 2 ^ (Nat.digits 2 k).sum

def gf (k : ℕ) : PowerSeries ℚ := mk fun n => res1 k (n+1)

/-- RE(z, 1-2m), initially a formal series over the rationals. -/
noncomputable def reSeries (k : ℕ) : PowerSeries ℚ :=
  -C (2 * (gould k : ℚ)) * (X - 1)^(k+1) * gf k

noncomputable def triangle (k i : ℕ) : ℚ := coeff i (reSeries k)

theorem main : ∀ k : ℕ,
    (∀ i, ∃ a : ℤ, triangle k i = a) ∧
    (∀ i, max 1 k ≤ i → triangle k i = 0) ∧
    (∃ i, i < max 1 k ∧ ∃ a : ℤ, Odd a ∧ triangle k i = a) ∧
    (0 < k → 2 * triangle k (k-1) = gould k) := by
  sorry

end OMA.S_oeis_a160468_c2
