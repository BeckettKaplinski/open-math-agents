-- corrects: mo-334113
import Mathlib

/-!
# Extension of Standard English Peg Solitaire

Source: https://mathoverflow.net/questions/334113/extension-of-standard-english-peg-solitaire

We ask the first gameplay question for the proposed family: can every such
board be played down to one peg? As in standard English central solitaire,
the centre alone is vacant at the start. The survivor may be anywhere.
We do not ask for counts of winning sequences or their symmetry classes.

Index rows and columns from zero. Each of the four squares has side 2n+1,
with the midpoint of its inner edge adjacent to the centre (2n+1,2n+1).
Their union with the centre is the cross below. Overlaps are counted once.
For n = 1 this gives the usual 33 holes. This replaces the earlier question
about the incidental cell count, which did not model any jumps.
-/

namespace OMA.S_mo_334113_c2

def board (n : ℕ) : Finset (ℕ × ℕ) :=
  let side := Finset.range (4 * n + 3)
  (side ×ˢ side).filter fun p =>
    (n + 1 ≤ p.1 ∧ p.1 ≤ 3 * n + 1) ∨ (n + 1 ≤ p.2 ∧ p.2 ≤ 3 * n + 1)

def start (n : ℕ) : Finset (ℕ × ℕ) :=
  (board n).erase (2 * n + 1, 2 * n + 1)

/-- The first two cells are occupied, the third is the landing cell. -/
def aligned (p q r : ℕ × ℕ) : Prop :=
  ∃ x y : ℕ,
    (p = (x,y) ∧ q = (x+1,y) ∧ r = (x+2,y)) ∨
    (p = (x+2,y) ∧ q = (x+1,y) ∧ r = (x,y)) ∨
    (p = (x,y) ∧ q = (x,y+1) ∧ r = (x,y+2)) ∨
    (p = (x,y+2) ∧ q = (x,y+1) ∧ r = (x,y))

def jump (n : ℕ) (s t : Finset (ℕ × ℕ)) : Prop :=
  ∃ p q r, aligned p q r ∧ p ∈ s ∧ q ∈ s ∧ r ∈ board n ∧ r ∉ s ∧
    t = insert r ((s.erase p).erase q)

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ × ℕ,
    Relation.ReflTransGen (jump n) (start n) {p} := by
  sorry

end OMA.S_mo_334113_c2
