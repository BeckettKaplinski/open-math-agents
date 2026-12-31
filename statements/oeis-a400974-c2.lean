-- corrects: oeis-a400974
import Mathlib

/-!
A400974, https://oeis.org/A400974. The divisor list and ruler conventions
follow the original formalization by @sobrien032.

Use the leg widths of the symmetric representation (A249223, Munn's
interval formula), allowing repetitions of identical consecutive widths.
On the first half, the integer coordinate k records the interval [k,k+1).
Reflection reverses the order of boundary events t by t ↦ 2n/t.
Thus at k on the second half we sample just below 2n/k, i.e. at
⌊(2n-1)/k⌋. The last first-half index is the largest r with r(r+1) ≤ 2n.
All event coordinates divide 2n, so reflection preserves every transition.
Leg lengths do not affect connected components of a layer.

As in A279387, layer h consists of positions of width at least h.
A subpart is a maximal consecutive run in one such layer. At each step
the positive width increment counts precisely the layers starting a run.
-/

namespace OMA.S_oeis_a400974_c2

/-- The final entry of each maximal contiguous block with adjacent ratio at most `c`. -/
def blockEnds (s : Finset ℕ) (c : ℕ) : Finset ℕ :=
  s.filter fun x => ∀ y ∈ s, x < y → c * x < y

/-- The number of block ends strictly before an entry in the ordered set. -/
def blockIndex (s : Finset ℕ) (c x : ℕ) : ℕ :=
  ((blockEnds s c).filter fun y => y < x).card

/-- The middle block, with the empty set representing its absence. -/
def middleBlock (s : Finset ℕ) (c : ℕ) : Finset ℕ :=
  if Odd (blockEnds s c).card then
    s.filter fun x => blockIndex s c x = (blockEnds s c).card / 2
  else ∅

/-- A400974(n), the number of divisors in the central 2-dense sublist. -/
def a (n : ℕ) : ℕ := (middleBlock n.divisors 2).card

/-- A001511(n), the ruler function. -/
def A001511 (n : ℕ) : ℕ := n.factorization 2 + 1

def legWidth (n k : ℕ) : ℕ :=
  (n.divisors.filter fun d => d ≤ k ∧ k < 2 * d).card

def width (n k : ℕ) : ℕ :=
  legWidth n (if k * (k + 1) ≤ 2 * n then k else (2 * n - 1) / k)

/-- First zero following each positive run of the reflected profile. -/
def exits (n : ℕ) : Finset ℕ :=
  (Finset.range (2 * n + 1)).filter fun k => 0 < width n (k - 1) ∧ width n k = 0

/-- Positions inside the central part of the symmetric representation. -/
def centralPart (n : ℕ) : Finset ℕ :=
  if Odd (exits n).card then
    (Finset.range (2 * n)).filter fun k =>
      0 < width n k ∧ ((exits n).filter fun i => i ≤ k).card = (exits n).card / 2
  else ∅

/-- Count starts of width-one subparts over all layers of the central part. -/
def A384230 (n : ℕ) : ℕ :=
  ∑ k ∈ centralPart n, (width n k - width n (k - 1))

theorem main : ∀ n : ℕ, 1 ≤ n → a n = A001511 n * A384230 n := by
  sorry

end OMA.S_oeis_a400974_c2
