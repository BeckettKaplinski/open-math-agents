-- corrects: mo-266241
import Mathlib

/-!
MathOverflow 266241, https://mathoverflow.net/questions/266241
Groups and their members are listed explicitly. In the minimum problem an empty
entry represents skipping that group (selecting an actual empty set can always
be omitted). In the maximum problem even an empty entry must belong to its group.
The exact optimizers return witnesses, with none recording infeasibility.

The feasibility obstruction is given by an explicit CNF-SAT reduction. For
maximum coverage the fixed-order greedy algorithm scans each group once,
scoring candidates by the size of the enlarged union.
-/
namespace OMA.S_mo_266241_c2

variable {V : Type} [DecidableEq V]

def legal (G : List (List (Finset V))) (xs : List (Finset V)) : Prop :=
  List.Forall₂ (fun A B => B ∈ A) G xs

def optionalGroups (G : List (List (Finset V))) := G.map (fun A => ∅ :: A)

def covered : List (Finset V) → Finset V
  | [] => ∅
  | B :: bs => B ∪ covered bs

def cost (xs : List (Finset V)) := (xs.filter (fun B => B != ∅)).length

def full (U : Finset V) (G : List (List (Finset V))) (xs : List (Finset V)) : Prop :=
  legal (optionalGroups G) xs ∧ covered xs = U

def selections : List (List (Finset V)) → List (List (Finset V))
  | [] => [[]]
  | A :: G => A.flatMap (fun B => (selections G).map (B :: ·))

def minimumCover (U : Finset V) (G : List (List (Finset V))) :=
  ((selections (optionalGroups G)).filter (fun xs => decide (covered xs = U))).argmin cost

def maximumCover (G : List (List (Finset V))) :=
  (selections G).argmax (fun xs => (covered xs).card)

def greedy : List (List (Finset V)) → Finset V → Option (List (Finset V))
  | [], _ => some []
  | A :: G, S => do
    let B ← A.argmax (fun B => (S ∪ B).card)
    let bs ← greedy G (S ∪ B)
    return B :: bs

/-- A clause contains signed variables, with the sign giving the satisfying value. -/
abbrev Clause := Finset (ℕ × Bool)

def hits (F : Finset Clause) (i : ℕ) (b : Bool) := F.filter (fun C => (i,b) ∈ C)

def encode (F : Finset Clause) (vars : List ℕ) :=
  vars.map (fun i => [hits F i true, hits F i false])

theorem main :
    (∀ {V : Type} [DecidableEq V] (U : Finset V) (G : List (List (Finset V))),
      (∀ A ∈ G, ∀ B ∈ A, B ⊆ U) →
      (minimumCover U G = none ↔ ¬ ∃ xs, full U G xs) ∧
      (∀ xs, minimumCover U G = some xs →
        full U G xs ∧ ∀ ys, full U G ys → cost xs ≤ cost ys) ∧
      (maximumCover G = none ↔ ¬ ∃ xs, legal G xs) ∧
      (∀ xs, maximumCover G = some xs →
        legal G xs ∧ ∀ ys, legal G ys → (covered ys).card ≤ (covered xs).card) ∧
      (∀ ys, legal G ys → ∃ xs, greedy G ∅ = some xs ∧ legal G xs ∧
        (covered ys).card ≤ 2 * (covered xs).card)) ∧
    (∀ (F : Finset Clause) (vars : List ℕ), vars.Nodup →
      (∀ C ∈ F, ∀ p ∈ C, p.1 ∈ vars) →
      (minimumCover F (encode F vars) ≠ none ↔
        ∃ σ : ℕ → Bool, ∀ C ∈ F, ∃ i, (i, σ i) ∈ C)) := by sorry

end OMA.S_mo_266241_c2
