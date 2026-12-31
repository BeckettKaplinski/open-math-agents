-- corrects: oeis-a288625
import Mathlib

/-!
OEIS A288625 (https://oeis.org/A288625), zeros of A288375
(https://oeis.org/A288375), CC BY-SA 4.0.

Each pass replaces nonoverlapping pairs from left to right. Both the zero
number and its position start at one. The first two ratios are 2 and 3/2,
so the strict inequalities start at 3. We include both endpoints explicitly.
-/

namespace OMA.S_oeis_a288625_c2

open Filter Topology

def step : List Bool → List Bool
  | false :: false :: xs => true :: false :: false :: false :: step xs
  | true :: false :: xs => true :: false :: false :: true :: step xs
  | b :: xs => b :: step xs
  | [] => []

def word : ℕ → List Bool
  | 0 => [false, false]
  | t + 1 => step (word t)

def isPosition (n p : ℕ) : Prop :=
  ∀ᶠ t : ℕ in atTop, ∃ l r : List Bool,
    word t = l ++ false :: r ∧ l.count false + 1 = n ∧ l.length + 1 = p

theorem main : ∃ a : ℕ → ℕ,
    (∀ n, 1 ≤ n → isPosition n (a n)) ∧
    a 1 = 2 ∧ a 2 = 3 ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 2) ∧
    (∀ n : ℕ, 3 ≤ n → 0 < 2 - (a n : ℝ) / n ∧
      2 - (a n : ℝ) / n < 1 / 2) := by
  sorry

end OMA.S_oeis_a288625_c2
