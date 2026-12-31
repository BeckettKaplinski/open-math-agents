-- corrects: oeis-a001277
import Mathlib

/-!
# Permutations with one maximal increasing consecutive string (OEIS A001277)

OEIS A001277 (column 1 of triangle A136123) counts permutations `σ` of
`{0, ..., n - 1}` having exactly one maximal nontrivial string of consecutive
integers in increasing order: the set of indices `i < n - 1` with
`σ (i + 1) = σ i + 1` is a single nonempty interval `[a, b)`.
OEIS A177265 counts permutations of `{0, ..., n - 1}` whose fixed points form
a single nonempty interval `[a, b]`.

The parent statement `oeis-a001277` replaced both permutation counts with
hand-derived inclusion-exclusion recursions (`avoid`, `a`, `fixedBlock`) without
proving their equivalence to the permutation definitions. This corrected edition
defines both sequences directly as cardinalities of subsets of
`Equiv.Perm (Fin n)` and states R. J. Mathar's two conjectures:
1. For all `n ≥ 2`, `A001277 n = A177265 n` if `n` is even, and
   `A001277 n = A177265 n - 1` if `n` is odd.
2. For all `n ≥ 5`, `A001277 n - n * A001277 (n - 1) + (n - 1) * A001277 (n - 3) = 0`.

Not covered: the partial-sum formula in terms of A000166 (`A173184 n - 1`) and
the full triangle A136123 for `k ≠ 1`.

Source: https://oeis.org/A001277, https://oeis.org/A136123, https://oeis.org/A177265
Credit: @yhay81
-/

namespace OMA.S_oeis_a001277_c2

/-- A permutation `σ` of `Fin n` has a rise of value `1` at position `i`. -/
def isUnitRise {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : ℕ) : Prop :=
  ∃ h : i + 1 < n, (σ ⟨i + 1, h⟩).val = (σ ⟨i, by omega⟩).val + 1

/-- `σ` has a unique maximal nontrivial string of increasing consecutive values. -/
def HasOneRiseRun {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ a b : ℕ, a < b ∧ b < n ∧ ∀ i : ℕ, i + 1 < n → (isUnitRise σ i ↔ a ≤ i ∧ i < b)

/-- `σ` has a unique maximal (possibly singleton) string of consecutive fixed points. -/
def HasOneFixedRun {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ a b : ℕ, a ≤ b ∧ b < n ∧ ∀ i : Fin n, σ i = i ↔ a ≤ i.val ∧ i.val ≤ b

noncomputable def a (n : ℕ) : ℤ :=
  (Nat.card {σ : Equiv.Perm (Fin n) // HasOneRiseRun σ} : ℤ)

noncomputable def fixedBlock (n : ℕ) : ℤ :=
  (Nat.card {σ : Equiv.Perm (Fin n) // HasOneFixedRun σ} : ℤ)

theorem main :
    (∀ n : ℕ, 2 ≤ n → a n = if Even n then fixedBlock n else fixedBlock n - 1) ∧
    (∀ n : ℕ, 5 ≤ n → a n - (n : ℤ) * a (n - 1) + ((n : ℤ) - 1) * a (n - 3) = 0) := by
  sorry

end OMA.S_oeis_a001277_c2
