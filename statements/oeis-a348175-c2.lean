-- corrects: oeis-a348175
import Mathlib

/-!
# OEIS A348175 — Scheuerle's rational triangle

https://oeis.org/A348175 (Thomas Scheuerle, Sep 24, 2025).
We take the stated coverage of all rationals b/3^e literally, with signed
integer numerators, in the displayed triangle with target C = 2.
As ilpoli points out in https://github.com/lefttosolve2/open-math-agents/issues/117007,
restricting b to positive integers gives a different, open Collatz question.
-/

namespace OMA.S_oeis_a348175_c2

def T : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, k =>
    if k % 2 = 0 then T n (k / 2) else 3 * T n (k / 2) + 2 ^ n

def M (n k : ℕ) : ℚ :=
  (2 * 2 ^ n - (T n k : ℚ)) / 3 ^ (Nat.digits 2 k).sum

/-- Every rational with denominator a power of three occurs in some row. -/
theorem main : ∀ (b : ℤ) (e : ℕ), ∃ n k : ℕ, k < 2 ^ n ∧ M n k = (b : ℚ) / 3 ^ e := by sorry

end OMA.S_oeis_a348175_c2
