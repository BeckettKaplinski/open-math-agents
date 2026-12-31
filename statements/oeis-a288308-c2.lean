-- corrects: oeis-a288308
import Mathlib

/-!
OEIS A288308, positions of ones in A288306.
https://oeis.org/A288308 and https://oeis.org/A288306 (CC BY-SA 4.0).

Each pass scans left to right with nonoverlapping replacements. Both the
rank and the position are one-based in the conjecture. The first position
is 3, attaining the excluded endpoint. The strict bounds start at rank 2.
-/

namespace OMA.S_oeis_a288308_c2

open Filter

def step : List Bool → List Bool
  | false :: false :: xs => false :: false :: true :: false :: step xs
  | true :: xs => true :: true :: false :: step xs
  | b :: xs => b :: step xs
  | [] => []

def word : ℕ → List Bool
  | 0 => [false, false]
  | t + 1 => step (word t)

/-- One-based position of the one of zero-based rank k, if present. -/
def locate : List Bool → ℕ → Option ℕ
  | [], _ => none
  | false :: xs, k => (locate xs k).map Nat.succ
  | true :: _, 0 => some 1
  | true :: xs, k + 1 => (locate xs k).map Nat.succ

def isPosition (n p : ℕ) : Prop :=
  ∀ᶠ t : ℕ in atTop, locate (word t) (n - 1) = some p

theorem main : ∃ a : ℕ → ℕ,
    (∀ n, 1 ≤ n → isPosition n (a n)) ∧ a 1 = 3 ∧
    (∀ n : ℕ, 2 ≤ n → -1 < 2 - (a n : ℝ) / n ∧
      2 - (a n : ℝ) / n < 1) := by sorry

end OMA.S_oeis_a288308_c2
