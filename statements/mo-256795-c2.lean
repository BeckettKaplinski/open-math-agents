-- corrects: mo-256795
import Mathlib

/-!
Harrop's rule in intuitionistic propositional calculus.
https://mathoverflow.net/questions/256795

Proofs are data. A closed derivation of the premise is the input to a
uniform transformation, which also reports the chosen disjunct with its proof.
-/

namespace OMA.S_mo_256795_c2

inductive Formula where
  | atom : Nat → Formula
  | bot : Formula
  | conj : Formula → Formula → Formula
  | disj : Formula → Formula → Formula
  | imp : Formula → Formula → Formula

open Formula

abbrev negation (A : Formula) := imp A bot

/-- Positions of assumptions in a natural deduction context. -/
inductive Var : List Formula → Formula → Type where
  | here {Γ A} : Var (A :: Γ) A
  | there {Γ A B} : Var Γ A → Var (B :: Γ) A

/-- IPC natural deduction. Disjunction elimination takes two implications,
so that branch assumptions are discharged by implication introduction. -/
inductive Deriv : List Formula → Formula → Type where
  | hyp {Γ A} : Var Γ A → Deriv Γ A
  | lam {Γ A B} : Deriv (A :: Γ) B → Deriv Γ (imp A B)
  | app {Γ A B} : Deriv Γ (imp A B) → Deriv Γ A → Deriv Γ B
  | pair {Γ A B} : Deriv Γ A → Deriv Γ B → Deriv Γ (conj A B)
  | fst {Γ A B} : Deriv Γ (conj A B) → Deriv Γ A
  | snd {Γ A B} : Deriv Γ (conj A B) → Deriv Γ B
  | inl {Γ A B} : Deriv Γ A → Deriv Γ (disj A B)
  | inr {Γ A B} : Deriv Γ B → Deriv Γ (disj A B)
  | split {Γ A B C} : Deriv Γ (disj A B) → Deriv Γ (imp A C) →
      Deriv Γ (imp B C) → Deriv Γ C
  | absurd {Γ A} : Deriv Γ bot → Deriv Γ A

/-- Computational admissibility, including both branch extraction and the
closed IPC derivation of the disjunction required by Harrop's rule. -/
theorem main :
    Nonempty (∀ A B C : Formula, Deriv [] (imp (negation A) (disj B C)) →
      (Deriv [] (imp (negation A) B) ⊕ Deriv [] (imp (negation A) C)) ×
      Deriv [] (disj (imp (negation A) B) (imp (negation A) C))) := by
  sorry

end OMA.S_mo_256795_c2
