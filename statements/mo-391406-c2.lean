-- corrects: mo-391406
import Mathlib

/-!
# Inverse of the "codimension matrix" of an abstract polytope

Source: https://mathoverflow.net/questions/391406

For a polytope P the question builds the matrix A indexed by all faces of P with
A(F1,F2) = t^m if F1 is a subface of F2 of codimension m and 0 otherwise, and observes
that A^{-1} seems to be A with the odd powers of t negated. (The question writes this as
"replace t^n by t^{-n} for odd n"; its own interval example, whose inverse has entries -t,
shows that negating odd powers, i.e. t^n -> (-t)^n, is meant, and that is what is
formalized.) The question starts "Let P be an abstract polytope" and asks: "Is this always
the case? Why?"

What was corrected (review #377626, supplementing #136502): the original edition `mo-391406`
states the claim only for the simplices (a Boolean lattice, where it is the binomial
identity). This edition states the claim, with the same two matrices and the same two-sided
inverse conclusion, for every finite abstract polytope in the sense of McMullen and Schulte:
- (P1) a least face `⊥` and a greatest face `⊤` (`BoundedOrder`);
- (P2) all flags have the same length: a rank function, here `grade ℕ` (rank + 1), that is
  strictly monotone, goes up by one along every cover and is `0` on the least face
  (`GradeMinOrder ℕ`); on a finite bounded poset this is the same as (P2);
- (P3) strong connectedness (`StronglyConnected`);
- (P4) the diamond condition (`Diamond`).
As in the original edition (and the question's interval example) the faces indexing the
matrices are all faces except the least one; the codimension of `F1 ≤ F2` is
`grade ℕ F2 - grade ℕ F1`. The face lattice of the `d`-simplex satisfies (P1)–(P4), so the
original edition is the special case of the simplices.
-/

namespace OMA.S_mo_391406_c2

/-- (P3) Strong connectedness: for faces `a`, `b` whose ranks differ by at least 3 (sections of
rank at least 2), any two faces strictly between `a` and `b` are joined by a sequence of faces
strictly between `a` and `b` in which consecutive faces are incident (comparable). -/
def StronglyConnected (α : Type) [PartialOrder α] [GradeOrder ℕ α] : Prop :=
  ∀ a b : α, grade ℕ a + 3 ≤ grade ℕ b → ∀ x y : α, a < x → x < b → a < y → y < b →
    Relation.ReflTransGen (fun u v : α => a < u ∧ u < b ∧ a < v ∧ v < b ∧ (u ≤ v ∨ v ≤ u)) x y

/-- (P4) The diamond condition: if `a < b` and their ranks differ by 2, then exactly two faces
lie strictly between `a` and `b`. -/
def Diamond (α : Type) [PartialOrder α] [GradeOrder ℕ α] : Prop :=
  ∀ a b : α, a < b → grade ℕ b = grade ℕ a + 2 → Set.ncard {c : α | a < c ∧ c < b} = 2

/-- The faces indexing the matrices: all faces except the least one. -/
abbrev Face (α : Type) [PartialOrder α] [OrderBot α] : Type := {a : α // a ≠ ⊥}

/-- The codimension matrix: entry `t ^ m` if `F1` is a subface of `F2` of codimension `m`. -/
def codimMatrix {R : Type} [CommRing R] (t : R) (α : Type) [Fintype α] [DecidableEq α]
    [PartialOrder α] [DecidableLE α] [BoundedOrder α] [GradeMinOrder ℕ α] :
    Matrix (Face α) (Face α) R :=
  fun F1 F2 => if F1.1 ≤ F2.1 then t ^ (grade ℕ F2.1 - grade ℕ F1.1) else 0

/-- The same matrix with the odd powers of `t` negated. -/
def oddNegated {R : Type} [CommRing R] (t : R) (α : Type) [Fintype α] [DecidableEq α]
    [PartialOrder α] [DecidableLE α] [BoundedOrder α] [GradeMinOrder ℕ α] :
    Matrix (Face α) (Face α) R :=
  fun F1 F2 =>
    if F1.1 ≤ F2.1 then
      (if Odd (grade ℕ F2.1 - grade ℕ F1.1) then -(t ^ (grade ℕ F2.1 - grade ℕ F1.1))
        else t ^ (grade ℕ F2.1 - grade ℕ F1.1))
    else 0

/-- The question's claim for every finite abstract polytope: the matrix with the odd powers of
`t` negated is a two-sided inverse of the codimension matrix. -/
theorem main : ∀ (R : Type) [CommRing R] (t : R) (α : Type) [Fintype α] [DecidableEq α]
    [PartialOrder α] [DecidableLE α] [BoundedOrder α] [GradeMinOrder ℕ α],
    StronglyConnected α → Diamond α →
    codimMatrix t α * oddNegated t α = 1 ∧ oddNegated t α * codimMatrix t α = 1 := by
  sorry

end OMA.S_mo_391406_c2
