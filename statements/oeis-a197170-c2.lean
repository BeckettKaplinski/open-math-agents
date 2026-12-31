-- corrects: oeis-a197170
import Mathlib

/-!
# OEIS A197170

For nonsquare k, write the unit greater than one as t/2 + q √k.
Its trace t is integral and its norm s is ±1. Conversely these conditions
give an algebraic integer with integral inverse by its monic polynomial.
We allow every positive rational q, since k may have square factors.
The OEIS program takes the numerator of q in lowest terms.

Minimality is taken in the positive real embedding among all units
above one. Positive trace and positive radical coefficient select exactly
these units: the conjugate is s divided by the unit.
-/

namespace OMA.S_oeis_a197170_c2

def UnitData (k : ℕ) (t : ℤ) (q : ℚ) : Prop :=
  0 < t ∧ 0 < q ∧ ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
    (t : ℚ)^2 - 4 * k * q^2 = 4 * s

def Realizes (n k : ℕ) : Prop :=
  1 < k ∧ ¬ IsSquare k ∧ ∃ (t : ℤ) (q : ℚ), UnitData k t q ∧
    (∀ a b, UnitData k a b → (t : ℝ)/2 + (q : ℝ)*Real.sqrt k ≤
      (a : ℝ)/2 + (b : ℝ)*Real.sqrt k) ∧ Nat.gcd k q.num.natAbs = n

theorem main : ∀ n : ℕ, 2 ≤ n → ∃ k, IsLeast {k | Realizes n k} k := by
  sorry

end OMA.S_oeis_a197170_c2
