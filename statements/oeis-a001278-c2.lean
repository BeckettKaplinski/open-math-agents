-- corrects: oeis-a001278
import Mathlib

/-!
# Permutations with two maximal increasing consecutive strings (OEIS A001278)

OEIS A001278 (column 2 of triangle A136123) counts permutations `σ` of
`{0, ..., n - 1}` having exactly two maximal nontrivial strings of consecutive
integers in increasing order: the set of indices `i < n - 1` with
`σ (i + 1) = σ i + 1` is the union of two nonempty intervals `[a1, b1)` and
`[a2, b2)` separated by at least one non-rise (`b1 < a2`).

The parent statement `oeis-a001278` replaced this permutation count with a
nested inclusion-exclusion sum (`avoid`, `f`, `pre`, `a`) without proving its
equivalence to the permutation definition. This corrected edition defines the
sequence directly as the cardinality of the corresponding subset of
`Equiv.Perm (Fin n)` and states R. J. Mathar's order-6 D-finite recurrence for
all `n ≥ 6` (with `a k = 0` for `k < 4`, matching the zero values below the
OEIS offset `4`).

Not covered: the full triangle A136123 for `k ≠ 2`.

Source: https://oeis.org/A001278, https://oeis.org/A136123
Credit: @yhay81
-/

namespace OMA.S_oeis_a001278_c2

/-- A permutation `σ` of `Fin n` has a rise of value `1` at position `i`. -/
def isUnitRise {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : ℕ) : Prop :=
  ∃ h : i + 1 < n, (σ ⟨i + 1, h⟩).val = (σ ⟨i, by omega⟩).val + 1

/-- `σ` has exactly two maximal nontrivial strings of increasing consecutive values. -/
def HasTwoRiseRuns {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ a1 b1 a2 b2 : ℕ, a1 < b1 ∧ b1 < a2 ∧ a2 < b2 ∧ b2 < n ∧
    ∀ i : ℕ, i + 1 < n → (isUnitRise σ i ↔ (a1 ≤ i ∧ i < b1) ∨ (a2 ≤ i ∧ i < b2))

noncomputable def a (n : ℕ) : ℤ :=
  (Nat.card {σ : Equiv.Perm (Fin n) // HasTwoRiseRuns σ} : ℤ)

theorem main : ∀ n : ℕ, 6 ≤ n →
    a n + (-(n : ℤ) - 3) * a (n - 1) + 3 * ((n : ℤ) - 2) * a (n - 2) +
    2 * ((n : ℤ) - 1) * a (n - 3) + (-6 * (n : ℤ) + 17) * a (n - 4) +
    (-(n : ℤ) + 5) * a (n - 5) + 3 * ((n : ℤ) - 4) * a (n - 6) = 0 := by
  sorry

end OMA.S_oeis_a001278_c2
