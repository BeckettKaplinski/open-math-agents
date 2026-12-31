-- corrects: mo-397650
import Mathlib

/-!
# MathOverflow 397650, finite graph question

A row records the days worked by one vertex. The daily subsets are the
columns of this incidence matrix. Count a covered pair only in increasing
order, however many days it shares.

The table merges partial schedules with identical staffing, identical
numbers of neighbours for every possible next row, and identical scores.
For fixed k the number of states is polynomial in n since all entries
except the score are bounded by n and the score is bounded by n².
Backtracking selects a predecessor and a row at each step.
-/

namespace OMA.S_mo_397650_c2

abbrev Row (k : ℕ) := Finset (Fin k)
abbrev Plan (n k : ℕ) := Fin n → Row k

def day {n k : ℕ} (a : Plan n k) (d : Fin k) : Finset (Fin n) :=
  Finset.univ.filter fun i => d ∈ a i

def hit {k : ℕ} (p q : Row k) : ℕ :=
  if ∃ d : Fin k, d ∈ p ∧ d ∈ q then 1 else 0

def edges {n k : ℕ} (a : Plan n k) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then hit (a i) (a j) else 0

structure Entry (k : ℕ) where
  staff : Fin k → ℕ
  reach : Row k → ℕ
  score : ℕ
  deriving DecidableEq

def start (k : ℕ) : Entry k := ⟨fun _ => 0, fun _ => 0, 0⟩

def addRow {k : ℕ} (e : Entry k) (p : Row k) : Entry k :=
  ⟨fun d => (if d ∈ p then 1 else 0) + e.staff d,
   fun q => hit q p + e.reach q, e.reach p + e.score⟩

def rows (k : ℕ) : List (Row k) :=
  (List.finRange k).sublists.map List.toFinset

def moves {k : ℕ} (l : List (Entry k)) := l.product (rows k)

def table (k : ℕ) : ℕ → List (Entry k)
  | 0 => [start k]
  | r + 1 => ((moves (table k r)).map fun t => addRow t.1 t.2).dedup

def finals (n k m : ℕ) :=
  (table k n).filter fun e => decide (∀ d, e.staff d = m)

def maximum (n k m : ℕ) : ℕ :=
  (finals n k m).toFinset.sup Entry.score

def winner (n k m : ℕ) : Entry k :=
  ((finals n k m).filter fun e => e.score == maximum n k m).headD (start k)

def previous {k : ℕ} (r : ℕ) (e : Entry k) : Entry k × Row k :=
  ((moves (table k r)).filter fun t => addRow t.1 t.2 == e).headD (start k, ∅)

def recover {k : ℕ} : (n : ℕ) → Entry k → Plan n k
  | 0, _ => Fin.elim0
  | r + 1, e =>
    let t := previous r e
    Fin.cons t.2 (recover r t.1)

def optimal (n k m : ℕ) : Plan n k := recover n (winner n k m)

theorem main : ∀ n k m : ℕ, 2 < n → 1 < k → m < n → n < k * m →
    (∀ d, (day (optimal n k m) d).card = m) ∧
    edges (optimal n k m) = maximum n k m ∧
    ∀ a : Plan n k, (∀ d, (day a d).card = m) → edges a ≤ maximum n k m := by
  sorry

end OMA.S_mo_397650_c2
