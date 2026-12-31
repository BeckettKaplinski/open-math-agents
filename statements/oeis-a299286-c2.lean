-- corrects: oeis-a299286
import Mathlib

/-!
A299286, partial sums of A299285. Source https://oeis.org/A299286
We use the RCSR tca net (called tea in the entry), following the geometric
description by @tomo3141592653 in open-math-agents issue 188740.
Write x = i and y = -j in the triangular layer coordinates of that description.
The layer shifts B,A,A,B repeat with B at height index 0. In one layer
the six moves are ±(1,0), ±(0,1), ±(1,-1). From B to an adjacent A
the offsets are (0,0),(1,0),(0,1), with their negatives from A to B.
Between equal shifts only the vertical edge occurs.
-/

namespace OMA.S_oeis_a299286_c2

def shift (l : ℤ) : ℤ := ((l + 1) / 2) % 2

def region (u v x y : ℤ) : Prop :=
  -v ≤ x ∧ x ≤ u ∧ -v ≤ y ∧ y ≤ u ∧ -v ≤ x + y ∧ x + y ≤ u

/-- One edge or a wait. The three bounds describe the offsets listed above. -/
def step (k l dx dy : ℤ) : Prop :=
  (k = l ∧ region 1 1 dx dy) ∨
  ((l = k + 1 ∨ l = k - 1) ∧
    region (max (shift l - shift k) 0) (max (shift k - shift l) 0) dx dy)

def reach : ℕ → ℤ → ℤ → ℤ → Prop
  | 0, l, x, y => l = 0 ∧ x = 0 ∧ y = 0
  | n+1, l, x, y => ∃ k i j, reach n k i j ∧ step k l (x-i) (y-j)

noncomputable def row (n : ℕ) (l x : ℤ) : ℤ :=
  (Set.ncard {y : ℤ | reach n l x y} : ℤ)

/-- Each step changes x by at most one. Count x = 0 and both signs of 1 through n. -/
noncomputable def layer (n : ℕ) (l : ℤ) : ℤ :=
  row n l 0 + ∑ i ∈ Finset.range n, (row n l (↑i+1) + row n l (-(↑i+1)))

/-- Ball about the origin, partitioned by layer 0 and layers ±1 through ±n. -/
noncomputable def a (n : ℕ) : ℤ :=
  layer n 0 + ∑ i ∈ Finset.range n, (layer n (↑i+1) + layer n (-(↑i+1)))

open PowerSeries

theorem main :
    (∀ n : ℕ, a (n+7) = 3*a (n+6) - 3*a (n+5) + a (n+4) + a (n+3) -
      3*a (n+2) + 3*a (n+1) - a n) ∧
    mk a * ((1 - X)^4 * (1 + X) * (1 + X^2)) =
      (1 + 8*X + 14*X^2 + 17*X^3 + 14*X^4 + 8*X^5 + X^6 : PowerSeries ℤ) := by sorry

end OMA.S_oeis_a299286_c2
