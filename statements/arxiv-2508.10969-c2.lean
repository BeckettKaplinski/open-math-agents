-- corrects: arxiv-2508.10969
import Mathlib

/-!
# Rectangular increasing tableaux are determined by their promotion digraphs

Source: Rebecca Patrias, Oliver Pechenik and Jessica Striker, *Promotion digraphs*,
https://arxiv.org/abs/2508.10969, Definition 3.11 and Conjecture 3.28: "Suppose that T, T' are
rectangular increasing tableaux with the same tuples of promotion digraphs. Then T = T'."
Credit: @Qnia28 (correcting `arxiv-2508.10969`).

## What changed relative to `arxiv-2508.10969`

The parent statement allows tableaux with one row. A tableau with `r` rows has `r - 1` promotion
digraphs, so with one row there are none, and the accepted disproof compares two such tableaux. The
review issue 258958 of this repository points out that the conjecture is about at least two rows.
Here the number of rows is at least two. The definitions are written out again in a form closer to
the paper's text; the rules are the same.

## What the statement covers

* All rectangles with at least two rows. The two tableaux may have different numbers of columns: that
  these agree is part of the conclusion. The number of rows is shared, because it is the length of the
  tuple of digraphs plus one.
* The alphabet `[q]`, which is the vertex set of the digraphs, is the same for both. A tableau need not
  use every label.

## What was known

Corollary 3.26 of the paper proves the conjecture for `Inc^q(2 × c)` and `Inc^q(r × 2)`, and the
authors report a computer check for hundreds of thousands of tableaux. The other shapes are stated as
open there. No proof or counterexample for at least two rows was found in a search on
31 December 2026. A Zenodo record titled "A literal counterexample to promotion-digraph
reconstruction and a two-hole criterion" (10.5281/zenodo.24807717) was removed on 18 December 2026,
and its content could not be checked.
-/

namespace OMA.S_arxiv_2508_10969_c2

/-- A filling of the `r` by `c` rectangle with labels in `[q]`. A Lean label of value `k` is the
paper's label `k + 1`. -/
abbrev Filling (r c q : ℕ) := Fin r → Fin c → Fin q

/-- Rows increase strictly from left to right, columns from top to bottom. -/
def Increasing {r c q : ℕ} (T : Filling r c q) : Prop :=
  (∀ i, StrictMono (T i)) ∧ ∀ j, StrictMono fun i => T i j

/-- A partly slid filling; `none` is a dot. -/
abbrev Board (r c q : ℕ) := Fin r → Fin c → Option (Fin q)

/-- The boxes `(i, j)` and `(i', j')` share an edge. -/
def Adjacent {r c : ℕ} (i : Fin r) (j : Fin c) (i' : Fin r) (j' : Fin c) : Prop :=
  (i = i' ∧ (j.val + 1 = j'.val ∨ j'.val + 1 = j.val)) ∨
    (j = j' ∧ (i.val + 1 = i'.val ∨ i'.val + 1 = i.val))

open Classical in
/-- All dots next to a label `b` and all labels `b` next to a dot change places at once. -/
noncomputable def slide {r c q : ℕ} (b : Fin q) (B : Board r c q) : Board r c q := fun i j =>
  if B i j = none ∧ ∃ i' j', Adjacent i j i' j' ∧ B i' j' = some b then some b
  else if B i j = some b ∧ ∃ i' j', Adjacent i j i' j' ∧ B i' j' = none then none
  else B i j

/-- The label `k` places after `a` in the cyclic order of `[q]`. -/
def after {q : ℕ} (a : Fin q) (k : ℕ) : Fin q := ⟨(a.val + k) % q, Nat.mod_lt _ a.pos⟩

/-- K-gromotion that starts with the label `a`: erase `a`, then slide the next `k` labels. -/
noncomputable def board {r c q : ℕ} (a : Fin q) (T : Filling r c q) : ℕ → Board r c q
  | 0 => fun i j => if T i j = a then none else some (T i j)
  | k + 1 => slide (after a (k + 1)) (board a T k)

/-- K-gromotion: when the other `q - 1` labels have been slid, every dot becomes `a`. -/
noncomputable def gromotion {r c q : ℕ} (a : Fin q) (T : Filling r c q) : Filling r c q :=
  fun i j => (board a T (q - 1) i j).getD a

/-- The filling after gromotion with the first `n` labels. -/
noncomputable def orbit {r c q : ℕ} (T : Filling r c q) : ℕ → Filling r c q
  | 0 => T
  | n + 1 => if h : n < q then gromotion ⟨n, h⟩ (orbit T n) else orbit T n

/-- The arrows of the promotion digraphs (Definition 3.11). `prom T i a b` says that there is an arrow
from `a` to `b` in the digraph of the rows with indices `i` and `i + 1` counted from 0, which is the
paper's `prom_{i+1}(T)`: in the gromotion that starts with `a`, applied after those of all smaller
labels, some label `b` moves up from row `i + 1` to row `i`. -/
def prom {r c q : ℕ} (T : Filling r c q) (i : ℕ) (a b : Fin q) : Prop :=
  ∃ k, k + 1 < q ∧ b = after a (k + 1) ∧ ∃ (x y : Fin r) (j : Fin c), x.val = i ∧ y.val = i + 1 ∧
    board a (orbit T a) k x j = none ∧ board a (orbit T a) k y j = some b

/-- Conjecture 3.28 for at least two rows. -/
theorem main : ∀ (r c c' q : ℕ), 2 ≤ r → ∀ (T : Filling r c q) (T' : Filling r c' q),
    Increasing T → Increasing T' → (∀ i a b, prom T i a b ↔ prom T' i a b) →
    c = c' ∧ ∀ (i : Fin r) (j : Fin c) (j' : Fin c'), j.val = j'.val → T i j = T' i j' := by
  sorry

end OMA.S_arxiv_2508_10969_c2
