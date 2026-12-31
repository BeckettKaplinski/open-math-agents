-- corrects: oeis-a344185
import Mathlib

namespace OMA.S_oeis_a344185_c2

open Polynomial

/-- Evaluate the binary coefficient string as a natural number. -/
def code (p : (ZMod 2)[X]) : ℕ := ∑ i ∈ p.support, 2 ^ i

/-- A344185(n) is the code of the tail of the first monic irreducible
of degree n in binary order, with the leading term removed. -/
def FirstTail (n : ℕ) (p : (ZMod 2)[X]) : Prop :=
  p.natDegree < n ∧ Irreducible (X ^ n + p) ∧
    ∀ q : (ZMod 2)[X], q.natDegree < n → Irreducible (X ^ n + q) → code p ≤ code q

/-- The forbidden tail has code P_m(2^k). Indeed, in characteristic two
each set bit d of m contributes the factor 1 + X^(k * 2^d) to (X^k + 1)^m.
The subset sums of these exponents are distinct since k is positive,
so evaluating the binary coefficients at 2 gives exactly the OEIS product.
Require at least two set bits, excluding the single-factor cases. -/
theorem main : ∀ n m k : ℕ, 1 ≤ n → 0 < m → (∀ d : ℕ, m ≠ 2 ^ d) → Odd k →
    ¬ FirstTail n ((X ^ k + 1) ^ m) := by sorry

end OMA.S_oeis_a344185_c2
