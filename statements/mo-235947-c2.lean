-- corrects: mo-235947
import Mathlib

namespace OMA.S_mo_235947_c2

open Equiv Finset

/-!
An undirected edge e has ends u e and v e. Its two arcs are inl e and
inr e, even for a loop. The reciprocal Ihara polynomial is det(1 - X B)
for the non-backtracking edge matrix B.

A directed circuit here is a cyclic ordering of distinct arcs. Vertices
may recur. A nontrivial circuit is encoded by a single cycle on its arcs,
fixing everything else. This removes any choice of starting point.
A family is unordered. Its first component records one-arc circuits
(loop arcs), since these cannot be recovered from a permutation's support.
-/

def follows {E V : Type} (u v : E → V) (a b : E ⊕ E) : Prop :=
  Sum.elim v u a = Sum.elim u v b ∧ b ≠ Sum.swap a

open Classical in
noncomputable def edgeMatrix {E V : Type} (u v : E → V) :
    Matrix (E ⊕ E) (E ⊕ E) ℤ :=
  fun a b => if follows u v a b then 1 else 0

abbrev CircuitFamily (E : Type) := Finset (E ⊕ E) × Finset (Perm (E ⊕ E))

variable {E V : Type} [Fintype E] [DecidableEq E]

def usedArcs (F : CircuitFamily E) : Finset (E ⊕ E) :=
  F.1 ∪ F.2.biUnion Perm.support

def doubled (F : CircuitFamily E) : Finset E :=
  (usedArcs F).toLeft ∩ (usedArcs F).toRight

def totalLength (F : CircuitFamily E) : ℕ :=
  F.1.card + ∑ c ∈ F.2, c.support.card

open Classical in
noncomputable def families (u v : E → V) (k : ℕ) : Finset (CircuitFamily E) :=
  univ.filter fun F =>
    totalLength F = k ∧
    (∀ a ∈ F.1, follows u v a a) ∧
    Disjoint F.1 (F.2.biUnion Perm.support) ∧
    (F.2 : Set (Perm (E ⊕ E))).Pairwise Perm.Disjoint ∧
    ∀ c ∈ F.2, c.IsCycle ∧ ∀ a ∈ c.support, follows u v a (c a)

noncomputable def clockwise (n : ℕ) [NeZero n] : Perm (ZMod n ⊕ ZMod n) :=
  Perm.sumCongr (Equiv.addRight 1) 1

noncomputable def anticlockwise (n : ℕ) [NeZero n] : Perm (ZMod n ⊕ ZMod n) :=
  Perm.sumCongr 1 (Equiv.addRight (-1))

/-!
Each circuit contributes one minus sign. Above the edge count m, at
least k - m edges must occur in both directions. For the n-gon the only
such family consists of its two opposite tours, together contributing +1.
-/
theorem main :
    (∀ (E V : Type) [Fintype E] [DecidableEq E] (u v : E → V) (k : ℕ),
      Fintype.card E < k → k ≤ 2 * Fintype.card E →
      (edgeMatrix u v).charpolyRev.coeff k =
        ∑ F ∈ families u v k, (-1 : ℤ) ^ (F.1.card + F.2.card) ∧
      ∀ F ∈ families u v k, (usedArcs F).card = k ∧
        k - Fintype.card E ≤ (doubled F).card ∧ (doubled F).Nonempty) ∧
    (∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ k : ℕ, n < k →
      families (id : ZMod n → ZMod n) (fun t => t + 1) k =
        (if k = 2*n then {(∅, {clockwise n, anticlockwise n})} else ∅) ∧
      (edgeMatrix (id : ZMod n → ZMod n) (fun t => t + 1)).charpolyRev.coeff k =
        (if k = 2*n then 1 else 0)) := by sorry

end OMA.S_mo_235947_c2
