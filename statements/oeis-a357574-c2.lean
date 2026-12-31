-- corrects: oeis-a357574
import Mathlib

/-!
# OEIS A357574 (Sudharsan Rajendiran)

Source: https://oeis.org/A357574
We allow negative odd numbers as in the OEIS example. Both increments are
included. With the zero-based indexing of A020515, the odd interval starts
at index k - 1, as explained in community review #151833.
-/

namespace OMA.S_oeis_a357574_c2

open Classical in
/-- The number of pairs `i < j < n` with `(s + 2i) + (s + 2j)` a power of 2. -/
noncomputable def pairCount (s : ℤ) (n : ℕ) : ℕ :=
  ((Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 < p.2 ∧
    ∃ j : ℕ, (s + 2 * p.1) + (s + 2 * p.2) = 2 ^ j)).card

/-- A357574(n): the maximum of `pairCount s n` over odd integers `s`. -/
noncomputable def a (n : ℕ) : ℕ := sSup {c | ∃ s : ℤ, Odd s ∧ pairCount s n = c}

/-- A129868(j) = 2^(2j+1) - 2^j - 1. -/
def A129868 (j : ℕ) : ℕ := 2 ^ (2 * j + 1) - 2 ^ j - 1

/-- A020515(j) = 4^j - 2^j + 1. -/
def A020515 (j : ℕ) : ℕ := 2 ^ (2 * j) - 2 ^ j + 1

theorem main : ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
    ((Even n ∧ A129868 (k - 1) < n ∧ n < A129868 k) ∨
     (Odd n ∧ A020515 (k - 1) ≤ n ∧ n < A020515 k)) →
    a (n + 1) - a n = k := by sorry

end OMA.S_oeis_a357574_c2
