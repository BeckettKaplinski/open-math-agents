-- corrects: mo-393440
import Mathlib

/-! # Symbol sets of contiguous substrings: exact diagonal, first superdiagonal, and saturation bounds
Source: https://mathoverflow.net/questions/393440

This corrects `mo-393440`, which checked only small finite cases (`1 ≤ m ≤ n ≤ 4`). The question
(score 7, 2 answers, 1 question comment) asks for the maximum cardinality `best m n` of the set of
symbol sets of contiguous substrings (including the empty substring) over all surjective strings
`s : Fin n → Fin m`.

Using the parent definitions `subsets` and `best` verbatim, what is stated here:
1. **Universal bounds and monotonicity:** `best m n ≤ 2 ^ m`, `best m n ≤ 1 + n * (n + 1) / 2`,
   and `best m n ≤ best m n'` for all `1 ≤ m ≤ n ≤ n'`.
2. **Exact main diagonal (all `m : ℕ`):** `best m m = 1 + m * (m + 1) / 2`.
3. **Exact first-superdiagonal formula per string (all `m : ℕ`) and maximum (all `m ≥ 2`):**
   Every surjective `s : Fin (m + 1) → Fin m` has a unique repeated pair `i < j` with `s i = s j`,
   and its exact image size is `1 + m * (m + 1) / 2` if `i.val + 1 = j.val`, or
   `m * (m + 1) / 2 + (j.val - i.val - 1)` otherwise. Consequently, for all `m ≥ 2`,
   `best m (m + 1) = m * (m + 3) / 2 - 1`.
4. **Full-power-set saturation (`2 ^ m`) for `m = 1..5` (MO answer, score 1, not accepted):**
   `best 1 n = 2` for `n ≥ 1`, `best 2 n = 4` for `n ≥ 2`, `best 3 n = 8` for `n ≥ 4`,
   `best 4 n = 16` for `n ≥ 8`, and `best 5 n = 32` for `n ≥ 13`.
5. **Parent assertion verbatim:** all small cases `best 1 1..4 = 2`, `best 2 2..4 = 4`,
   `best 3 3 = 7`, `best 3 4 = 8`, `best 4 4 = 11`.

Not stated: a general closed form for `best m n` when `m + 2 ≤ n < T(m)` (beyond the bounds
above), or the exact minimal saturation length `T(m)` for `m ≥ 6` (which remain open in the thread).

Formalization notes: parent `mo-393440` was AI-generated with Claude Code (model claude-sonnet-5-5)
and submitted by @Genbox.
Credit: @Genbox, @yhay81
-/

namespace OMA.S_mo_393440_c2

/-- The set of symbol sets of contiguous substrings `s[i..j)` (`0 ≤ i ≤ j ≤ n`, empty one included). -/
def subsets {m n : ℕ} (s : Fin n → Fin m) : Finset (Finset (Fin m)) :=
  ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun p => p.1 ≤ p.2).image fun p =>
    Finset.univ.filter fun a : Fin m => ∃ k : Fin n, p.1 ≤ k.val ∧ k.val < p.2 ∧ s k = a

/-- The maximum image size over strings using each of the `m` symbols at least once. -/
def best (m n : ℕ) : ℕ :=
  (Finset.univ.filter fun s : Fin n → Fin m => ∀ a : Fin m, ∃ k, s k = a).sup
    fun s => (subsets s).card

/-- Universal bounds and monotonicity, exact main diagonal, exact first-superdiagonal formula
and per-string characterization, saturation `best m n = 2 ^ m` for `m ≤ 5`, and parent cases verbatim. -/
theorem main :
    ((∀ m n : ℕ, best m n ≤ 2 ^ m) ∧
      (∀ m n : ℕ, best m n ≤ 1 + n * (n + 1) / 2) ∧
      (∀ m n n' : ℕ, 1 ≤ m → m ≤ n → n ≤ n' → best m n ≤ best m n')) ∧
    (∀ m : ℕ, best m m = 1 + m * (m + 1) / 2) ∧
    ((∀ (m : ℕ) (s : Fin (m + 1) → Fin m), (∀ a : Fin m, ∃ k, s k = a) →
        ∀ i j : Fin (m + 1), i < j → s i = s j →
          (subsets s).card =
            if i.val + 1 = j.val then 1 + m * (m + 1) / 2
            else m * (m + 1) / 2 + (j.val - i.val - 1)) ∧
      (∀ m : ℕ, 2 ≤ m → best m (m + 1) = m * (m + 3) / 2 - 1)) ∧
    ((∀ n : ℕ, 1 ≤ n → best 1 n = 2) ∧
      (∀ n : ℕ, 2 ≤ n → best 2 n = 4) ∧
      (∀ n : ℕ, 4 ≤ n → best 3 n = 8) ∧
      (∀ n : ℕ, 8 ≤ n → best 4 n = 16) ∧
      (∀ n : ℕ, 13 ≤ n → best 5 n = 32)) ∧
    ((best 1 1 = 2 ∧ best 1 2 = 2 ∧ best 1 3 = 2 ∧ best 1 4 = 2) ∧
      (best 2 2 = 4 ∧ best 2 3 = 4 ∧ best 2 4 = 4) ∧
      (best 3 3 = 7 ∧ best 3 4 = 8) ∧ best 4 4 = 11) := by
  sorry

end OMA.S_mo_393440_c2
