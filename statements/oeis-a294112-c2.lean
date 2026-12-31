-- corrects: oeis-a294112
import Mathlib

/-!
# OEIS A294112 · Zhi-Wei Sun's two conjectures
https://oeis.org/A294112

We count distinct hypotenuses for gcd 4 and distinct triples for gcd 6.
The practical-number convention and first assertion follow the original
statement by @JeremyDevs. All three sides must be positive.
-/

namespace OMA.S_oeis_a294112_c2

/-- Every integer through the divisor sum is a sum of distinct divisors. -/
def Practical (m : ℕ) : Prop :=
  0 < m ∧ ∀ k : ℕ, k ≤ ∑ d ∈ m.divisors, d → ∃ s : Finset ℕ, s ⊆ m.divisors ∧ ∑ d ∈ s, d = k

/-- Practical Pythagorean triples with prescribed common gcd. -/
def Triple (d x y z : ℕ) : Prop :=
  Practical x ∧ Practical y ∧ Practical z ∧ z ^ 2 = x ^ 2 + y ^ 2 ∧
    Nat.gcd (Nat.gcd x y) z = d

theorem main :
    Set.Infinite {z : ℕ | ∃ x y, Triple 4 x y z} ∧
    Set.Infinite {t : ℕ × ℕ × ℕ | Triple 6 t.1 t.2.1 t.2.2} := by sorry

end OMA.S_oeis_a294112_c2
