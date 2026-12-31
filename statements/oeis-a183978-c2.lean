-- corrects: oeis-a183978
import Mathlib

/-!
# OEIS A183978: (n+1) X 2 binary arrays with equal 2 X 2 subblock sums, formula index shifted

Source: https://oeis.org/A183978 (OEIS Foundation, CC BY-SA 4.0).
Credit: corrected version by @Masquer; the definitions are those of the former edition
(formalization by @ceejcake).

A183978 (R. H. Hardin, offset 1): "1/4 the number of (n+1) X 2 binary arrays with all 2 X 2
subblock sums the same." Data: 4, 6, 9, 15, 25, 45, 81, 153, 289, 561, ...
Formula section: "Based on the conjectured recursion formula, we may prove (by a tedious
induction) that a(n) = (2^ceiling(n/2) + 1) * (2^floor(n/2) + 1) = A051032(n) * A051032(n-1)
for n >= 1. - Philippe Gibone, Jul 06 2016, corrected by Robert Israel, May 21 2019."

Formalization notes (as in the former edition).
* An (n+1) X 2 binary array is a function `Fin (n + 1) → Fin 2 → Bool` (row, column). Its
  2 X 2 subblocks are the ones with top-left corner `(i, 0)` for `i : Fin n`. The sequence is
  defined from this count (divided by 4), not from any formula.
* Ceiling and floor are taken of the rational number n/2.

What changed. The former edition stated the formula in the listed form and range, a(n) =
(2^ceiling(n/2) + 1) * (2^floor(n/2) + 1) for n >= 1. That is false at n = 1: every 2 X 2
binary array qualifies, so a(1) = 16/4 = 4, while the formula gives 3 * 2 = 6. The listed
right-hand side matches the data shifted by one index: it equals a(n + 1) (the values 4, 6,
9, 15, 25, ... at n = 0, 1, 2, 3, 4, ...), as the former edition's own header and the project's
review of it say. This edition states exactly that: the right-hand side is unchanged, the
left-hand side is a(n + 1), and n runs over all n >= 0, so every term a(1), a(2), ... is
covered. Nothing else changes.
-/

namespace OMA.S_oeis_a183978_c2

/-- The sum of the `2 × 2` subblock of a binary array `A : Fin (n + 1) → Fin 2 → Bool`
with top-left corner `(i, j)`. -/
def subblockSum {n : ℕ} (A : Fin (n + 1) → Fin 2 → Bool) (i : Fin n) (j : Fin 1) : ℕ :=
  (A i.castSucc j.castSucc).toNat + (A i.castSucc j.succ).toNat +
  (A i.succ j.castSucc).toNat + (A i.succ j.succ).toNat

/-- A binary array `A : Fin (n + 1) → Fin 2 → Bool` is valid if all of its `2 × 2`
subblocks have the same sum. -/
def isValid (n : ℕ) (A : Fin (n + 1) → Fin 2 → Bool) : Prop :=
  ∃ s : ℕ, ∀ (i : Fin n) (j : Fin 1), subblockSum A i j = s

/-- `a n` is `1/4` the number of `(n + 1) × 2` binary arrays with all `2 × 2`
subblock sums equal. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {A : Fin (n + 1) → Fin 2 → Bool // isValid n A} / 4

/-- Gibone's formula with the index shifted by one: its right-hand side at n is a(n + 1). -/
theorem main :
    ∀ n : ℕ, a (n + 1) = (2 ^ ⌈(n : ℚ) / 2⌉₊ + 1) * (2 ^ ⌊(n : ℚ) / 2⌋₊ + 1) := by
  sorry

end OMA.S_oeis_a183978_c2
