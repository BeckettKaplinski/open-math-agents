-- corrects: mo-355519
import Mathlib

namespace OMA.S_mo_355519_c2

/-! We use nonempty faces. The ambient index type may contain unused labels.
Only incidence matters, so covers need no openness or separation assumptions.
Both multi-indices must be nonempty, as clarified by the questioner. -/

variable {I J X : Type}

def IsComplex (K : Finset I → Prop) : Prop :=
  ∀ ⦃s : Finset I⦄, K s → s.Nonempty ∧ ∀ ⦃t : Finset I⦄, t ⊆ s → t.Nonempty → K t

def Simplicial [DecidableEq J] (K : Finset I → Prop) (L : Finset J → Prop)
    (f : I → J) : Prop :=
  ∀ ⦃s : Finset I⦄, K s → L (s.image f)

def nerve (U : I → Set X) (s : Finset I) : Prop :=
  s.Nonempty ∧ ∃ x, ∀ i ∈ s, x ∈ U i

def refinement (U : I → Set X) (V : J → Set X) (p : I × J) : Set X :=
  U p.1 ∩ V p.2

def cell (U : I → Set X) (V : J → Set X) (p : Finset I × Finset J) : Prop :=
  p.1.Nonempty ∧ p.2.Nonempty ∧
    ∃ x, (∀ i ∈ p.1, x ∈ U i) ∧ (∀ j ∈ p.2, x ∈ V j)

def rectangles (U : I → Set X) (V : J → Set X) (s : Finset (I × J)) : Prop :=
  ∃ p, cell U V p ∧ s = p.1 ×ˢ p.2

def chains (A : Type) [PartialOrder A] (s : Finset A) : Prop :=
  s.Nonempty ∧ ∀ a ∈ s, ∀ b ∈ s, a ≤ b ∨ b ≤ a

variable [DecidableEq I] [DecidableEq J]

def supportPair (s : Finset (I × J)) : Finset I × Finset J :=
  (s.image Prod.fst, s.image Prod.snd)

def prodFaces (K : Finset I → Prop) (L : Finset J → Prop)
    (s : Finset (I × J)) : Prop :=
  K (supportPair s).1 ∧ L (supportPair s).2

/-- The two projections are simplicial and surjective on nonempty faces. -/
def projects (K : Finset (I × J) → Prop) (U : I → Set X) (V : J → Set X) : Prop :=
  Simplicial K (nerve U) Prod.fst ∧ Simplicial K (nerve V) Prod.snd ∧
  (∀ s, nerve U s → ∃ t, K t ∧ t.image Prod.fst = s) ∧
  (∀ s, nerve V s → ∃ t, K t ∧ t.image Prod.snd = s)

/-- The support quotient is a split order map with rectangular right adjoint.
Taking chains gives a simplicial model of the cells and maps to the
barycentric subdivisions of the two single nerves. -/
def comparison (U : I → Set X) (V : J → Set X) : Prop :=
  let F := {s // nerve (refinement U V) s}
  let C := {p // cell U V p}
  ∃ (q : F →o C) (r : C →o F) (a : C →o {s // nerve U s}) (b : C →o {s // nerve V s}),
    (∀ s, (q s).val = supportPair s.val) ∧
    (∀ p, (r p).val = p.val.1 ×ˢ p.val.2) ∧
    (∀ p, q (r p) = p) ∧ GaloisConnection q r ∧
    (∀ p, (a p).val = p.val.1 ∧ (b p).val = p.val.2) ∧
    Function.Surjective a ∧ Function.Surjective b ∧
    IsComplex (chains C) ∧ Simplicial (chains F) (chains C) q ∧
    Simplicial (chains C) (chains {s // nerve U s}) a ∧
    Simplicial (chains C) (chains {s // nerve V s}) b

theorem main :
    (∀ (I J X : Type) [DecidableEq I] [DecidableEq J] (U : I → Set X) (V : J → Set X),
      (∀ x, ∃ i, x ∈ U i) → (∀ x, ∃ j, x ∈ V j) →
      IsComplex (nerve U) ∧ IsComplex (nerve V) ∧
      IsComplex (prodFaces (nerve U) (nerve V)) ∧
      IsComplex (nerve (refinement U V)) ∧
      (∀ s, nerve (refinement U V) s → prodFaces (nerve U) (nerve V) s) ∧
      projects (nerve (refinement U V)) U V ∧
      (∀ p, cell U V p → ∀ t, t ≤ p → t.1.Nonempty → t.2.Nonempty → cell U V t) ∧
      comparison U V) ∧
    ¬ IsComplex (rectangles (fun _ : Bool => (Set.univ : Set Unit))
      (fun _ : Bool => (Set.univ : Set Unit))) := by sorry

end OMA.S_mo_355519_c2
