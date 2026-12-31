-- corrects: oeis-a359859
import Mathlib

/-!
# Circles on a two-row square grid

Source: https://oeis.org/A359859 (Scott R. Shannon, 2023).

The count in the conjecture concerns distinct circles, represented by their
center and squared radius. The two Boolean values encode the two grid rows.

What changed in this edition: only the range, from `0 < n` to `1 < n`. For n = 1 (two points) there are 2 circles while the formula
gives 0; from n = 2 on it is right.

Known result: @chalu72 reported this and published a corrected statement with a Lean proof (30 Nov 2026),
https://github.com/lefttosolve2/open-math-agents/issues/115702.
-/

namespace OMA.S_oeis_a359859_c2

abbrev Center (n : ℕ) := Bool × Fin n

def horizontal {n : ℕ} (i j : Fin n) : ℕ :=
  (i.val - j.val) + (j.val - i.val)

def squaredRadius {n : ℕ} (c p : Center n) : ℕ :=
  horizontal c.2 p.2 ^ 2 + if c.1 = p.1 then 0 else 1

def centerRadii {n : ℕ} (c : Center n) : Finset ℕ :=
  ((Finset.univ : Finset (Center n)).erase c).image (squaredRadius c)

def circles (n : ℕ) : Finset (Σ _ : Center n, ℕ) :=
  Finset.univ.sigma centerRadii

def a001859 (n : ℕ) : ℕ := n * (n + 1) / 2 + (n + 1)^2 / 4

/-- The formula, for every grid with at least two columns. -/
def Conjecture : Prop := ∀ n : ℕ, 1 < n → (circles n).card = 4 * a001859 (n - 1)

theorem main : Conjecture := by
  sorry

end OMA.S_oeis_a359859_c2
