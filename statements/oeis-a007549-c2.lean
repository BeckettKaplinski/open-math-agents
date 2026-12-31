-- corrects: oeis-a007549
import Mathlib

namespace OMA.S_oeis_a007549_c2

open Finset

/-!
Canonical block representation of increasing rooted connected block graphs.
The root is 0. The blocks are cliques, including bridges as two-vertex cliques.
Read the labels in increasing order. At vertex v, inl u starts a new clique
{u,v}, while inr j adds v to clique j (numbered in order of creation).
The list stores the most recent instruction first.

Indeed each nonroot vertex has a unique parent block on the path towards
the root in the block-cut tree. Its vertex nearest the root has smaller
label. If v is the first child in that block it starts the block, otherwise
the block already exists. Thus the instructions are uniquely recoverable
from the graph. Conversely either insertion preserves the block condition
and increasing labels. No order on siblings or extra block labels is chosen.
-/

abbrev Code := List (ℕ ⊕ ℕ)

def blocks : Code → ℕ
  | [] => 0
  | .inl _ :: g => blocks g + 1
  | .inr _ :: g => blocks g

def choices (n k : ℕ) : Finset (ℕ ⊕ ℕ) :=
  (range n).disjSum (range k)

/-- Graphs on 0,...,m, represented by their canonical block instructions. -/
def graphs : ℕ → Finset Code
  | 0 => {[]}
  | m+1 => (graphs m).biUnion fun g =>
      (choices (m+1) (blocks g)).image fun c => c :: g

def a (n : ℕ) := (graphs (n-1)).card

def L (i : ℕ) := Nat.log 2 i
def f (i : ℕ) := i - 2 ^ L i
def R (i k : ℕ) := i / 2^k % 2

def Kurkov (b : ℕ → ℕ) : Prop :=
  b 0 = 1 ∧ ∀ i > 0, b i = (L i + 2) * b (f i) +
    ∑ k ∈ range (L i), (1 - R i k) * b (f i + 2^k * (1 - R i k))

noncomputable def D (F : ℝ → ℝ) (x : ℝ) :=
  Real.exp x * (1+x) * deriv F x

/-- Both conjectures for OEIS A007549, including existence of the bit recurrence. -/
theorem main :
    a 1 = 1 ∧ (∃ b, Kurkov b) ∧
    (∀ b, Kurkov b → ∀ n : ℕ, 1 < n → a n = ∑ i ∈ range (2^(n-2)), b i) ∧
    ∀ n : ℕ, 1 ≤ n → (a n : ℝ) = (D^[n-1] Real.exp) 0 := by
  sorry

end OMA.S_oeis_a007549_c2
