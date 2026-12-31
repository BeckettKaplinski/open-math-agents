-- corrects: oeis-a217626
import Mathlib

namespace OMA.S_oeis_a217626_c2

/-! OEIS A217626, Cano's Conjecture 1. Restrict the alphabet to decimal
digits. Index a window by its first permutation, storing units first.
Leading zeros are retained. -/

def rows (m : ℕ) : Finset (List ℕ) :=
  (List.range m).permutations.toFinset

def decimal : List ℕ → ℤ
  | [] => 0
  | d :: ds => d + 10 * decimal ds

/-- Scan from the units place. The accumulator lists the scanned
digits in increasing order. At the
first pivot, swap in the least larger digit and sort the remaining suffix
in increasing reading order. -/
def advance : List ℕ → List ℕ → Option (List ℕ)
  | _, [] => none
  | acc, d :: ds =>
    match acc.find? (fun a => d < a) with
    | none => advance (acc ++ [d]) ds
    | some a => some (((acc.erase a).orderedInsert (· ≤ ·) d).reverse ++ a :: ds)

/-- Up to w lexicographically consecutive decimal values, without wrapping. -/
def window : ℕ → List ℕ → List ℤ
  | 0, _ => []
  | 1, ds => [decimal ds]
  | w+2, ds => decimal ds :: (match advance [] ds with
    | none => []
    | some t => window (w+1) t)

def differences (x : List ℤ) := List.zipWith (fun b a => b-a) x.tail x

def word (k : ℕ) (x : List ℤ) : List ℤ :=
  differences^[k] ((differences x).map fun z => z/9)

def target (n k : ℕ) := word k (window n.factorial (List.range n).reverse)

/-- All occurrences, including overlapping ones and those crossing block boundaries. -/
def starts (n M k : ℕ) := (rows M).filter fun ds =>
  (window n.factorial ds).length = n.factorial ∧
  word k (window n.factorial ds) = target n k

def rank (M : ℕ) (ds : List ℕ) :=
  ((rows M).filter fun t => t.reverse < ds.reverse).card

theorem main : ∀ n M k : ℕ, 1 < n → n ≤ M → M ≤ 10 → k+1 < n.factorial →
    (starts n M k).card = (M-n+1).factorial ∧
    (∀ i, i+n.factorial ≤ M.factorial →
      (i ∈ (starts n M k).image (rank M) ↔
        M.factorial-n.factorial-i ∈ (starts n M k).image (rank M))) ∧
    (target n k).reverse = (target n k).map (fun z => (-1:ℤ)^k*z) := by sorry

end OMA.S_oeis_a217626_c2
