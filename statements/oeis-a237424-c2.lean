-- corrects: oeis-a237424
import Mathlib

namespace OMA.S_oeis_a237424_c2

/-!
David Applegate's conjecture in OEIS A237424 (2014) allowed a further case.
The parent proof exhibited a maximal extension of {2} ∪ A093137 ∪ A067275.
We include the fourth family suggested by that construction, allowing any
finite extras on the union of the two boundary sequences.

As in the parent, sequences are sets of positive integers ordered by inclusion.
Maximality means that no new positive integer can be adjoined. There is no
separate infinitude assumption. Products include squares.
-/

/-- Lean lists decimal digits starting with the units digit. -/
def IncreasingDigits (n : ℕ) : Prop :=
  (Nat.digits 10 n).Pairwise (fun a b => b ≤ a)

def HasProperty (s : Set ℕ) : Prop :=
  (∀ a ∈ s, 0 < a) ∧ ∀ a ∈ s, ∀ b ∈ s, IncreasingDigits (a * b)

def whole : Set ℕ := {a | ∃ i j : ℕ, 3 * a = 10^i + 10^j + 1}

/-- A093137, the case b = 0. -/
def leftFamily : Set ℕ := {a | ∃ i : ℕ, 3 * a = 10^i + 2}

/-- A067275, the case a = b. -/
def rightFamily : Set ℕ := {a | ∃ i : ℕ, 3 * a = 2 * 10^i + 1}

theorem main :
    ∀ s : Set ℕ, Maximal HasProperty s →
      s = whole ∨ (∃ e : Set ℕ, e.Finite ∧ s = e ∪ leftFamily) ∨
        (∃ e : Set ℕ, e.Finite ∧ s = e ∪ rightFamily) ∨
        (∃ e : Set ℕ, e.Finite ∧ s = e ∪ (leftFamily ∪ rightFamily)) := by sorry

end OMA.S_oeis_a237424_c2
