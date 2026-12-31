-- corrects: oeis-a321728
import Mathlib

/-!
# OEIS A321728

https://oeis.org/A321728 and https://oeis.org/A321729
A vertical section may cross columns. It meets each row in at most one square.
-/

namespace OMA.S_oeis_a321728_c2

abbrev Index {n : ℕ} (p : Nat.Partition n) := Fin (p.parts.sort (· ≥ ·)).length

def part {n : ℕ} (p : Nat.Partition n) (i : Index p) : ℕ :=
  (p.parts.sort (· ≥ ·)).get i

/-- Both rows and sections are indexed by occurrences of parts, including repetitions.
Entry (i,j) counts the squares of row i in section j. The row sum accounts for
every square exactly once: assign the indicated sections bijectively to the
squares of the row in any order. Column sums prescribe the section sizes. -/
def CanSection {n : ℕ} (p : Nat.Partition n) : Prop :=
  ∃ M : Index p → Index p → ℕ, (∀ i j, M i j ≤ 1) ∧
    (∀ i, ∑ j, M i j = part p i) ∧ (∀ j, ∑ i, M i j = part p j)

/-- Label vertices by occurrences of their degrees in the sorted partition.
A symmetric binary adjacency matrix has one ordinary edge per adjacent pair
of distinct vertices and one half-loop per diagonal 1, counted once. -/
def IsHalfLoopGraphical {n : ℕ} (p : Nat.Partition n) : Prop :=
  ∃ A : Index p → Index p → ℕ, (∀ i j, A i j ≤ 1) ∧
    (∀ i j, A i j = A j i) ∧ (∀ i, ∑ j, A i j = part p i)

open scoped Classical in
theorem main : ∀ n : ℕ,
    (Finset.univ.filter (fun p : Nat.Partition n => ¬ CanSection p)).card =
      (Finset.univ.filter (fun p : Nat.Partition n => ¬ IsHalfLoopGraphical p)).card := by
  sorry

end OMA.S_oeis_a321728_c2
