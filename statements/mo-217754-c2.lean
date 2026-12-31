-- corrects: mo-217754
import Mathlib

/-!
# Separated Sauer-Shelah lemma (Haussler's packing lemma)

MathOverflow 217754 asks for a separated version of Sauer's lemma: given a set
family `Phi` of VC dimension at most `d` on a ground set `U`, an `n`-element
subset `X` of `U` (noting the asker's comment correcting a typo from `d` to `n`),
and a family `A` of traces `S inter X` (`S` in `Phi`) whose distinct members
satisfy `|A_1 symmDiff A_2| >= m`, what is a good upper bound on `|A|`?

Note on VC-dimension convention: the question writes `< 2^d` for `d`-element
subsets (which corresponds to VC dimension `< d`), while calling it VC dimension
at most `d` and writing `sum_{i=0}^d (n choose i)`. This file uses Mathlib's
standard `Finset.vcDim`, matching the parent statement `mo-217754` and the
standard Sauer-Shelah bound.

The unaccepted answer 1 by Cain cites Haussler's packing lemma (1995) and
Matousek's presentation, stating a bound of order `(n / (m + d))^d`.

The parent statement `mo-217754` stated only the classical Sauer-Shelah lemma.
This corrected edition states:
1. Haussler's unit-distance edge bound `|E_ord(B)| <= 2 * d * |B|` for every
   family `B` of subsets of `Fin n` with `B.vcDim <= d`,
2. the finite-binomial Haussler packing bound for all `n, d, m` with `m >= 1`
   (covering all `m`, including `m > n` and `4 * d > m`),
3. Haussler's explicit bound `|A| <= 2 * (4 * e * n / m)^d` for all `d` and
   all `1 <= m <= n`,
4. the `O((n / (m + d))^d)` bound `|A| <= 2 * (8 * e * n / (m + d))^d` for all
   `1 <= m <= n` and `d <= n`,
5. the general ground-set trace formulation matching the question for `Phi` on
   `U`, `X` of size `n`, and `A` consisting of traces `S inter X`, and
6. the parent Sauer-Shelah conjunct verbatim.

Not covered: sharp optimal constants in Haussler's packing lemma, matching
lower-bound constructions, and shallow or size-sensitive packing refinements.

Source: https://mathoverflow.net/questions/217754
Credit: @yhay81
-/

namespace OMA.S_mo_217754_c2

theorem main :
    (∀ (n d : ℕ) (B : Finset (Finset (Fin n))), B.vcDim ≤ d →
      ((B ×ˢ B).filter fun p => (symmDiff p.1 p.2).card = 1).card ≤ 2 * d * B.card) ∧
    (∀ (n d m : ℕ) (A : Finset (Finset (Fin n))), 1 ≤ m → A.vcDim ≤ d →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → m ≤ (symmDiff a b).card) →
      A.card ≤ 2 * ∑ i ∈ Finset.range (d + 1),
        (min n ((4 * d * n + m - 1) / m - 1)).choose i) ∧
    (∀ (n d m : ℕ) (A : Finset (Finset (Fin n))), 1 ≤ m → m ≤ n → A.vcDim ≤ d →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → m ≤ (symmDiff a b).card) →
      (A.card : ℝ) ≤ 2 * (4 * Real.exp 1 * (n : ℝ) / (m : ℝ)) ^ d) ∧
    (∀ (n d m : ℕ) (A : Finset (Finset (Fin n))), 1 ≤ m → m ≤ n → d ≤ n → A.vcDim ≤ d →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → m ≤ (symmDiff a b).card) →
      (A.card : ℝ) ≤ 2 * (8 * Real.exp 1 * (n : ℝ) / ((m : ℝ) + (d : ℝ))) ^ d) ∧
    (∀ (U : Type) [DecidableEq U] (Φ : Finset (Finset U)) (X : Finset U)
      (A : Finset (Finset U)) (d m : ℕ), 1 ≤ m → m ≤ X.card → Φ.vcDim ≤ d →
      (∀ a ∈ A, ∃ S ∈ Φ, S ∩ X = a) →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → m ≤ (symmDiff a b).card) →
      (A.card : ℝ) ≤ 2 * (4 * Real.exp 1 * (X.card : ℝ) / (m : ℝ)) ^ d) ∧
    (∀ (n : ℕ) (F : Finset (Finset (Fin n))),
      F.card ≤ ∑ k ∈ Finset.Iic F.vcDim, n.choose k) := by sorry

end OMA.S_mo_217754_c2
