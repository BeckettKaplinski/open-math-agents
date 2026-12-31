-- corrects: oeis-a033212
import Mathlib

/-!
# OEIS A033212 — quadratic forms for primes congruent to 1 or 19 modulo 30

https://oeis.org/A033212

We retain both nonnegative representations in Noe's first item and the
integral representation in Sloane's third. In the second item the form of
discriminant −75 must allow integer coordinates. For example, 919 requires
opposite signs, as in (−3, 7). This corrects the sign restriction while
keeping the equivalence for every prime.
-/

namespace OMA.S_oeis_a033212_c2

theorem main : ∀ p : ℕ, p.Prime →
    ((p % 30 = 1 ∨ p % 30 = 19) ↔ ∃ x y : ℕ, (p : ℤ) = x ^ 2 - x * y + 4 * y ^ 2) ∧
    ((p % 30 = 1 ∨ p % 30 = 19) ↔ ∃ x y : ℕ, (p : ℤ) = x ^ 2 - x * y + 19 * y ^ 2) ∧
    ((p % 30 = 1 ∨ p % 30 = 19) ↔ ∃ x y : ℤ, (p : ℤ) = x ^ 2 + x * y + 19 * y ^ 2) ∧
    ((p % 30 = 1 ∨ p % 30 = 19) ↔ ∃ x y : ℤ, (p : ℤ) = x ^ 2 + 5 * x * y - 5 * y ^ 2) := by
  sorry

end OMA.S_oeis_a033212_c2

