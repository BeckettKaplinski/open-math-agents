-- corrects: oeis-a224067
import Mathlib

/-!
OEIS A224067 and A224165 (Jon Perry)
https://oeis.org/A224067 and https://oeis.org/A224165

The conjecture concerns the positive indices of zero terms. The initial
state counts as term one, and zero means that the target is never reached.
The initial real coordinate is 1 for A224067 and 3 for A224165.
-/

namespace OMA.S_oeis_a224067_c2

/-- Each division of a nonzero even integer strictly decreases its
absolute value, so its initial absolute value suffices as a bound. -/
def strip : ℕ → ℤ → ℤ
  | 0, u => u
  | k + 1, u => if u % 2 = 0 then strip k (u / 2) else u

def oddPart (u : ℤ) : ℤ := strip u.natAbs u

def step (z : ℤ × ℤ) : ℤ × ℤ :=
  (oddPart (1 - 3 * z.2), oddPart (1 + 3 * z.1))

noncomputable def terms (r : ℤ) (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, step^[k] (r, 2 * (n : ℤ) - 1) = (1, 1) then
    Nat.find h + 1
  else
    0

def zeros (r : ℤ) : Set ℕ := {n | 0 < n ∧ terms r n = 0}

theorem main : (zeros 1).Infinite ∧ zeros 1 = zeros 3 := by
  sorry

end OMA.S_oeis_a224067_c2
