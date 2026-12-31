-- corrects: mo-430023
import Mathlib

/-!
# Multisets of Hamming distances for a tour of all subsets

MathOverflow question 430023 asks which multisets of consecutive Hamming distances
can arise from an ordering (Hamiltonian path) of all `2^n` subsets of `{1, ..., n}`
encoded as integers `0, ..., 2^n - 1` in binary. The question states for `n = 3` that
`{1,1,1,1,1,1,1}` and `{1,1,1,3,3,3,3}` are possible while `{2,2,2,2,2,2,2}` and
`{1,1,3,3,3,3,3}` are not; comment 1 records the Anti-Gray upper bound
`M.sum ≤ n * 2^n - 2^(n-1) - n + 1`.

The parent statement `statements/mo-430023.lean` (flagged on 2026-11-30) checks only
the four explicit `n = 3` examples.

This corrected edition keeps the parent definitions `ham`, `dists`, and `Possible`
verbatim and states for all `n ≥ 1`:
1. Length and entry bounds: `M.length = 2^n - 1` and every `d ∈ M` satisfies `1 ≤ d ≤ n`.
2. Parity obstruction: every possible multiset contains at least one odd distance
   (generalizing the impossibility of `{2,...,2}`).
3. Maximum-distance multiplicity bound: `M.count n ≤ 2^(n-1)` (since distance-`n` steps
   form a complementary-pair matching; generalizing the impossibility of `{1,1,3,3,3,3,3}`).
4. Comment 1's Anti-Gray sum bound: `M.sum ≤ n * 2^n - 2^(n-1) - n + 1`.
5. General Gray-code family: `Possible n (List.replicate (2^n - 1) 1)`.
6. General alternating `{1, n}` family:
   `Possible n (List.replicate (2^(n-1) - 1) 1 ++ List.replicate (2^(n-1)) n)`
   (generalizing `{1,1,1,3,3,3,3}`).
7. The four parent `n = 3` claims verbatim.

Not covered: a complete necessary-and-sufficient characterization of all possible
multisets of Hamming distances.

Source: https://mathoverflow.net/questions/430023
Parent: statements/mo-430023.lean (submitted by @Genbox, model claude-sonnet-5-5).
Credit: @yhay81
-/

namespace OMA.S_mo_430023_c2

/-- Hamming distance of two `n`-bit numbers. -/
def ham (n a b : ℕ) : ℕ := ((List.range n).filter fun i => a.testBit i != b.testBit i).length

/-- The distances between consecutive entries of a list. -/
def dists (n : ℕ) (l : List ℕ) : List ℕ := (l.zip l.tail).map fun p => ham n p.1 p.2

/-- `M` (as a list, up to permutation, i.e. a multiset) is the multiset of consecutive Hamming
distances of some ordering of all `2^n` subsets. -/
def Possible (n : ℕ) (M : List ℕ) : Prop :=
  ∃ l ∈ (List.range (2 ^ n)).permutations', (dists n l).Perm M

theorem main :
    (∀ n : ℕ, 1 ≤ n → ∀ M : List ℕ, Possible n M →
      M.length = 2 ^ n - 1 ∧
      (∀ d ∈ M, 1 ≤ d ∧ d ≤ n) ∧
      (∃ d ∈ M, Odd d) ∧
      M.count n ≤ 2 ^ (n - 1) ∧
      M.sum ≤ n * 2 ^ n - 2 ^ (n - 1) - n + 1) ∧
    (∀ n : ℕ, 1 ≤ n → Possible n (List.replicate (2 ^ n - 1) 1)) ∧
    (∀ n : ℕ, 1 ≤ n →
      Possible n (List.replicate (2 ^ (n - 1) - 1) 1 ++ List.replicate (2 ^ (n - 1)) n)) ∧
    (Possible 3 [1, 1, 1, 1, 1, 1, 1] ∧ ¬ Possible 3 [2, 2, 2, 2, 2, 2, 2] ∧
     Possible 3 [1, 1, 1, 3, 3, 3, 3] ∧ ¬ Possible 3 [1, 1, 3, 3, 3, 3, 3]) := by
  sorry

end OMA.S_mo_430023_c2
