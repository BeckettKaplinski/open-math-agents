-- corrects: arxiv-2105.15160
import Mathlib

/-!
# How many truth values does Angell's logic of analytic containment need?

Source: https://arxiv.org/abs/2105.15160, Richard Zach, *An epimorphism between Fine and Ferguson's
matrices for Angell's AC*. Ferguson's nine-valued matrix `NC` characterizes Angell's logic `AC` of
analytic containment. The paper asks (as an open question) whether a matrix with fewer than nine
truth values characterizes `AC`.

`NC` has the pairs of the three weak Kleene values `f, u, t` as truth values. Negation swaps the two
coordinates, a conjunction is computed by the weak Kleene conjunction in the first coordinate and the
weak Kleene disjunction in the second one, and dually for a disjunction (`u` is infectious in both).
A pair is designated if its first coordinate is `t`. A formula follows from a set of premises in a
matrix if every valuation that makes all the premises designated makes the formula designated.

`AC` is given here by its matrix `NC`, that is, by Ferguson's theorem. The answer depends on whether
one or several premises are allowed, and both cases are settled:

* containments `A ⊨ B` with one premise, which are the formulas of Angell's system: seven truth
  values are enough;
* consequences `Δ ⊨ φ` with a set `Δ` of premises: every matrix has at least nine truth values.

The parent `arxiv-2105.15160` states the epimorphism of the title, a theorem of the source.
-/

namespace OMA.S_arxiv_2105_15160_c2

/-- Propositional formulas with negation, conjunction and disjunction. -/
inductive Formula : Type
  | var : ℕ → Formula
  | neg : Formula → Formula
  | conj : Formula → Formula → Formula
  | disj : Formula → Formula → Formula

/-- A logical matrix: a set of truth values with operations and designated values. -/
structure Matrix (V : Type) where
  neg : V → V
  conj : V → V → V
  disj : V → V → V
  designated : V → Prop

/-- The truth value of a formula under a valuation of the variables. -/
def Matrix.eval {V : Type} (M : Matrix V) (v : ℕ → V) : Formula → V
  | .var n => v n
  | .neg A => M.neg (M.eval v A)
  | .conj A B => M.conj (M.eval v A) (M.eval v B)
  | .disj A B => M.disj (M.eval v A) (M.eval v B)

/-- `φ` follows from the premises `Δ` in `M`: designated values are preserved. -/
def Matrix.Entails {V : Type} (M : Matrix V) (Δ : Set Formula) (φ : Formula) : Prop :=
  ∀ v : ℕ → V, (∀ ψ ∈ Δ, M.designated (M.eval v ψ)) → M.designated (M.eval v φ)

/-- The three weak Kleene values. -/
inductive K : Type
  | f | u | t
  deriving DecidableEq

/-- Weak Kleene conjunction. -/
def K.and : K → K → K
  | .u, _ => .u
  | _, .u => .u
  | .t, .t => .t
  | _, _ => .f

/-- Weak Kleene disjunction. -/
def K.or : K → K → K
  | .u, _ => .u
  | _, .u => .u
  | .f, .f => .f
  | _, _ => .t

/-- Ferguson's nine-valued matrix for `AC`. -/
def NC : Matrix (K × K) where
  neg x := (x.2, x.1)
  conj x y := (x.1.and y.1, x.2.or y.2)
  disj x y := (x.1.or y.1, x.2.and y.2)
  designated x := x.1 = .t

/-- For one premise, seven truth values characterize analytic containment; for sets of premises,
no matrix with fewer than nine truth values has the same consequences as `NC`. -/
theorem main :
    (∃ (V : Type) (_ : Fintype V) (M : Matrix V), Fintype.card V = 7 ∧
      ∀ A B : Formula, M.Entails {A} B ↔ NC.Entails {A} B) ∧
    (∀ (V : Type) [Fintype V] (M : Matrix V),
      (∀ (Δ : Set Formula) (φ : Formula), M.Entails Δ φ ↔ NC.Entails Δ φ) →
        9 ≤ Fintype.card V) := by
  sorry

end OMA.S_arxiv_2105_15160_c2
