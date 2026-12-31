-- corrects: mo-254912
import Mathlib

namespace OMA.S_mo_254912_c2

open Finset

/-- An edge is indexed by its left and right endpoints, in that order. -/
abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev Graph (n : ℕ) := Edge n → Bool

variable {n : ℕ}

def left (g : Graph n) (p q : Fin n) : ℕ :=
  #{j | g (p,j) = true ∧ g (q,j) = true}

def right (g : Graph n) (p q : Fin n) : ℕ :=
  #{j | g (j,p) = true ∧ g (j,q) = true}

def valid (g : Graph n) : Prop := ∀ p q, left g p q = right g p q

instance (g : Graph n) : Decidable (valid g) := by
  unfold valid
  infer_instance

/-- Enumerate labelled graphs, testing degrees before the off-diagonal pairs. -/
def generate (n : ℕ) : Finset (Graph n) :=
  (univ.filter fun g : Graph n => ∀ p, left g p p = right g p p).filter
    fun g => ∀ p q, p ≠ q → left g p q = right g p q

/-! For each pair, interpolate the indicator of zero on [-n,n] by
∏ k ≠ 0, (1 - x/k). Expand each factor by choosing either its constant
or one common-neighbour term on one of the two sides. -/
abbrev Root (n : ℕ) :=
  ↥(((range (2*n+1)).image fun j : ℕ => (j : ℤ) - n).erase 0)
abbrev Index (n : ℕ) := (Fin n × Fin n) × Root n
abbrev Term (n : ℕ) := Option (Bool × Fin n)

def edges (i : Index n) : Term n → Finset (Edge n)
  | none => ∅
  | some (true,j) => {(i.1.1,j), (i.1.2,j)}
  | some (false,j) => {(j,i.1.1), (j,i.1.2)}

def weight (i : Index n) : Term n → ℚ
  | none => 1
  | some (true,_) => -1 / (i.2.val : ℚ)
  | some (false,_) => 1 / (i.2.val : ℚ)

/-- Each choice forces a union of edges. Every unused edge has two options. -/
def countFormula (n : ℕ) : ℚ :=
  ∑ f : Index n → Term n, (∏ i, weight i (f i)) *
    2 ^ (univ \ univ.biUnion (fun i => edges i (f i)) : Finset (Edge n)).card

theorem main : ∀ n : ℕ,
    ((univ.filter (valid (n := n))).card : ℚ) = countFormula n ∧
    ∀ g : Graph n, g ∈ generate n ↔ valid g := by sorry

end OMA.S_mo_254912_c2
