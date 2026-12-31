-- corrects: oeis-a298022
import Mathlib

/-!
# A298022 — Dual of the elongated triangular tiling at a trivalent vertex

Sources: https://oeis.org/A298022 and https://oeis.org/A049347.
We reindex the face coordinates of @etaubman as used by @Aryan-Poonacha.
Rows 3j-1, 3j, 3j+1 are respectively square j, up j, down j.
Every face shares sides with the faces immediately above and below at the
same index. Squares also meet their horizontal neighbors. Up triangle i
also meets down triangle i-1 in the same strip, and conversely.
The root is up triangle 0 in strip 0. A half-turn exchanges orientations.

The numerator has a nonzero term of degree eight, so Barker's homogeneous
recurrence is stated for n > 8. Spezia's formula is cleared of denominators.
-/

namespace OMA.S_oeis_a298022_c2

/-- Reachability within n dual edges, by taking at most one more step. -/
def reach : ℕ → ℤ → ℤ → Prop
  | 0, k, i => k = 0 ∧ i = 0
  | n+1, k, i =>
    reach n k i ∨ reach n (k-1) i ∨ reach n (k+1) i ∨
    (k % 3 = 0 ∧ reach n (k+1) (i-1)) ∨
    (k % 3 = 1 ∧ reach n (k-1) (i+1)) ∨
    (k % 3 = 2 ∧ (reach n k (i-1) ∨ reach n k (i+1)))

noncomputable def row (n : ℕ) (k : ℤ) : ℤ :=
  ({i | reach n k i} : Set ℤ).ncard

/-- Each step changes the row by at most one. Sum rows -n through n. -/
noncomputable def ball (n : ℕ) : ℤ :=
  row n 0 + ∑ j ∈ Finset.range n, (row n (↑j+1) + row n (-(↑j+1)))

noncomputable def a : ℕ → ℤ
  | 0 => ball 0
  | n+1 => ball (n+1) - ball n

/-- A049347, with offset zero, repeats 1, −1, 0. -/
def periodThree (n : ℕ) : ℤ :=
  match n % 3 with
  | 0 => 1
  | 1 => -1
  | _ => 0

/-- Colin Barker's generating function and recurrence, and Stefano Spezia's formula.
The last equality clears the rational factors in the source. -/
def conjecture : Prop :=
  let S : PowerSeries ℤ := PowerSeries.mk a
  let X : PowerSeries ℤ := PowerSeries.X
  S * ((1-X)^2 * (1+X+X^2)) = 1+2*X+4*X^2+4*X^3+3*X^4+2*X^5-2*X^8 ∧
  (∀ n : ℕ, 8 < n → a n = a (n-1) + a (n-3) - a (n-4)) ∧
  (∀ n : ℕ, 4 < n → 9 * a n = 42 * (n : ℤ) + 3 * periodThree (n+2))

theorem main : conjecture := by
  sorry

end OMA.S_oeis_a298022_c2
