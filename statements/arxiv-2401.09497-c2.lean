-- corrects: arxiv-2401.09497
import Mathlib

/-!
# Weakly consecutive sequences: do the starting sequences and rules generate everything?

Source: Thomas Garrison, Chris Seiler and Andrew Knowles, *Weakly Consecutive Sequences*,
https://arxiv.org/abs/2401.09497 (v1), Conjecture 5.1, first sentence:

> Any WCS can be derived from one of the four starting sequences by applying the three rules.

The earlier formal statement was only Starting Sequence 2 of the paper, which the paper proves.
This file states the conjecture itself. The second sentence of Conjecture 5.1 (uniqueness of the
derivation for `k ≥ 12`) is a separate claim and is not stated here.

Conventions. A sequence of length `k` is a function `s : Fin k → ℕ`. The paper counts positions
from `1`, so the index `i : Fin k` is the paper's position `i + 1`.
-/

namespace OMA.S_arxiv_2401_09497_c2

/-- `s` is a permutation of `1, ..., k`. -/
def IsPermSeq (k : ℕ) (s : Fin k → ℕ) : Prop :=
  Function.Injective s ∧ ∀ i, 1 ≤ s i ∧ s i ≤ k

/-- Definition 1.1: a permutation `s` of `1, ..., k` is weakly consecutive if `m ∣ s i` and
`m ∣ i - j` imply `m ∣ s j`. -/
def IsWCS (k : ℕ) (s : Fin k → ℕ) : Prop :=
  IsPermSeq k s ∧
    ∀ (i j : Fin k) (m : ℕ), m ∣ s i → (m : ℤ) ∣ ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) → m ∣ s j

/-- Starting Sequence 1 (consecutive): `1, 2, ..., k`. -/
def Start1 (k : ℕ) (s : Fin k → ℕ) : Prop :=
  ∀ i : Fin k, s i = (i : ℕ) + 1

/-- Starting Sequence 2 (1-inversion): `k + 1` is prime and the sequence is `2, ..., k, 1`. -/
def Start2 (k : ℕ) (s : Fin k → ℕ) : Prop :=
  (k + 1).Prime ∧ ∀ i : Fin k, s i = if (i : ℕ) + 1 = k then 1 else (i : ℕ) + 2

/-- Starting Sequence 3 (twice twin prime): `p`, `p + 2` are prime, `k = 2p` or `k = 2p + 1`, and in
the consecutive sequence the entries `2, 2p` and the entries `p, p + 2` are exchanged. -/
def Start3 (k : ℕ) (s : Fin k → ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ (k = 2 * p ∨ k = 2 * p + 1) ∧
    ∀ i : Fin k, s i =
      if (i : ℕ) + 1 = 2 * p then 2
      else if (i : ℕ) + 1 = 2 then 2 * p
      else if (i : ℕ) + 1 = p + 2 then p
      else if (i : ℕ) + 1 = p then p + 2
      else (i : ℕ) + 1

/-- Starting Sequence 4 (twin Sophie Germain): `p`, `p + 2`, `2p + 1` are prime, `k = 2p - 1`, and the
sequence is `3, ..., k, 2, 1` with the entries `p` and `p + 2` exchanged. -/
def Start4 (k : ℕ) (s : Fin k → ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ (2 * p + 1).Prime ∧ k + 1 = 2 * p ∧
    ∀ i : Fin k, s i =
      if (i : ℕ) + 1 = k then 1
      else if (i : ℕ) + 2 = k then 2
      else if (i : ℕ) + 1 = p then p
      else if (i : ℕ) + 3 = p then p + 2
      else (i : ℕ) + 3

/-- Rule 1 (twin prime swap): `q`, `q + 2` are prime, `⌈k/2⌉ < q ≤ k`, the entry at position `q - 2` is
`q` and the entry at position `q` is `q + 2`; these two entries are exchanged. -/
def Rule1 (k : ℕ) (s t : Fin k → ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ (q + 2).Prime ∧ (k + 1) / 2 < q ∧ q ≤ k ∧
    (∀ i : Fin k, (i : ℕ) + 3 = q → s i = q) ∧
    (∀ i : Fin k, (i : ℕ) + 1 = q → s i = q + 2) ∧
    ∀ i : Fin k, t i =
      if (i : ℕ) + 3 = q then q + 2 else if (i : ℕ) + 1 = q then q else s i

/-- Rule 2 (prime power swap): `p` is prime, `c ≥ 1`, `p ^ c ≤ k < p ^ c + p ^ (c - 1)`; the entries
`p ^ c` and `p ^ (c - 1)` are exchanged. -/
def Rule2 (k : ℕ) (s t : Fin k → ℕ) : Prop :=
  ∃ p c : ℕ, p.Prime ∧ 1 ≤ c ∧ p ^ c ≤ k ∧ k < p ^ c + p ^ (c - 1) ∧
    ∀ i : Fin k, t i =
      if s i = p ^ (c - 1) then p ^ c else if s i = p ^ c then p ^ (c - 1) else s i

/-- Rule 3 (trivial reversal). -/
def Rule3 (k : ℕ) (s t : Fin k → ℕ) : Prop :=
  ∀ i : Fin k, t i = s (Fin.rev i)

/-- The sequences of length `k` obtained from one of the four starting sequences by applying the
three rules any number of times, in any order. -/
inductive Derivable (k : ℕ) : (Fin k → ℕ) → Prop
  | start (s : Fin k → ℕ) : Start1 k s ∨ Start2 k s ∨ Start3 k s ∨ Start4 k s → Derivable k s
  | step (s t : Fin k → ℕ) :
      Derivable k s → Rule1 k s t ∨ Rule2 k s t ∨ Rule3 k s t → Derivable k t

/-- Conjecture 5.1 (first sentence): every weakly consecutive sequence is derived from one of the
four starting sequences by the three rules. -/
theorem main : ∀ (k : ℕ) (s : Fin k → ℕ), IsWCS k s → Derivable k s := by
  sorry

end OMA.S_arxiv_2401_09497_c2
