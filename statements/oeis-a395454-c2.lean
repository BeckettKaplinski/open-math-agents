-- corrects: oeis-a395454
import Mathlib

/-!
# OEIS A395454: the row polynomial recurrence, with rows numbered from 1

Source: https://oeis.org/A395454 (OEIS Foundation, CC BY-SA 4.0).
Credit: corrected version by @Masquer; the definitions are those of the former edition
(formalization by Sarkis Avetisyan, Vynet, @vynet-ai).

A395454 (Peter Luschny, offset 0): "Triangle read by rows: T(n, k) = Sum_{j=0..n}
C(-j-1, -n-1)*E2(j, n-k), E2 the Eulerian numbers A201637." Rows: 1; 0, 0; 0, 2, 0;
0, 6, 2, 0; 0, 24, 34, 2, 0; ...
Formula section: "Conjecture: Let P(n) be the generating polynomial (in t) of row n. Then
P(n) = (n - 2*t + n*t - 2)*P(n-1) + (t - t^2)*P'(n-1) + t*(2*n-4)*P(n-2). - Per W.
Alexandersson, Jun 27 2026".
Comment: "The recurrence holds with rows numbered from 1, that is, P(n) is the generating
polynomial of row n-1 above, for n >= 3. - Ximing Wang, Dec 30 2026".

Conventions (as in the former edition): C(-j-1, -n-1) for j <= n is read as in the entry's
Maple code, by symmetry, which gives (-1)^(n-j) * C(n, j); E2 is the second-order Eulerian
number of A201637, by its recurrence, indexed from 0.

What changed. The former edition numbered the rows from 0 in the recurrence, as the offset of
the entry suggests. In that reading the recurrence is false at n = 2: P(1) = 0 and 2n - 4 = 0,
so the right-hand side is 0, while P(2) = 2t. This edition takes the reading named by the
comment of the entry and by the project's review of the former edition: P(n) is the generating
polynomial of row n - 1, and the recurrence is stated for every n >= 3 (so that P(n-2) is a
row). The printed coefficients are unchanged. Nothing else changes.
Check at n = 3: P(3) = 2t (row 2), P(2) = 0 (row 1), P(1) = 1 (row 0), and
(3 - 2t + 3t - 2) * 0 + (t - t^2) * 0 + t * 2 * 1 = 2t.
-/

namespace OMA.S_oeis_a395454_c2

open Polynomial
open scoped BigOperators

/-- The A201637 recurrence, with zero entries beyond the row and with
`k + 1` as the index in the last equation. -/
def eulerian2 : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => eulerian2 n 0
  | n + 1, k + 1 =>
      if k ≤ n then
        ((k : ℤ) + 2) * eulerian2 n (k + 1) + (2 * (n : ℤ) - (k : ℤ)) * eulerian2 n k
      else 0

/-- Maple's `binomial(-j - 1, -n - 1)` for `j ≤ n`, by symmetry and the
negative upper argument identity. -/
def signedBinomial (n j : ℕ) : ℤ :=
  (-1) ^ (n - j) * (n.choose j : ℤ)

/-- The entry of the triangle at row `n`, column `k`, for `k ≤ n`. -/
def triangle (n k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n + 1), signedBinomial n j * eulerian2 j (n - k)

noncomputable def rowPolynomial (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (triangle n k) * X ^ k

/-- The right-hand side of the entry's recurrence, with rows numbered from 1: `P(n)` is the
generating polynomial of row `n - 1` of the triangle. -/
noncomputable def recurrenceRHS (n : ℕ) : ℤ[X] :=
  ((n : ℤ[X]) - 2 * X + (n : ℤ[X]) * X - 2) * rowPolynomial (n - 2) +
    (X - X ^ 2) * (rowPolynomial (n - 2)).derivative +
    X * (2 * (n : ℤ[X]) - 4) * rowPolynomial (n - 3)

/-- Alexandersson's recurrence with rows numbered from 1, for every n >= 3. -/
theorem main : ∀ n : ℕ, 3 ≤ n → rowPolynomial (n - 1) = recurrenceRHS n := by
  sorry

end OMA.S_oeis_a395454_c2
