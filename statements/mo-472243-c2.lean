-- corrects: mo-472243
import Mathlib

namespace OMA.S_mo_472243_c2

/-!
Gro-Tsen, MathOverflow 472243. We use the sufficient topological condition
proposed by James E. Hanson in his answer of 12 June 2024.

Truth values range over any frame H. A stage w forces P when w ≤ P.
Conjunction, disjunction, implication, existential and universal quantification
use ⊓, ⊔, ⇨, ⨆ and ⨅ respectively. In particular a join covering w need
not have a single summand covering w. We include real sections on every
domain so that real witnesses and bounds can be local.
-/

/-- A Dedekind real on dom. The two halves express p < x and x < q. -/
structure Cut (H : Type) [Order.Frame H] where
  dom : H
  lo : ℚ → H
  hi : ℚ → H
  loDom : ∀ p, lo p ≤ dom
  hiDom : ∀ q, hi q ≤ dom
  hasLo : dom ≤ ⨆ p, lo p
  hasHi : dom ≤ ⨆ q, hi q
  down : ∀ {p q}, p < q → lo q ≤ lo p
  up : ∀ {p q}, p < q → hi p ≤ hi q
  roundLo : ∀ p, lo p ≤ ⨆ q, ⨆ _ : p < q, lo q
  roundHi : ∀ q, hi q ≤ ⨆ p, ⨆ _ : p < q, hi p
  sep : ∀ {p q}, q ≤ p → lo p ⊓ hi q ≤ ⊥
  located : ∀ {p q}, p < q → dom ≤ lo p ⊔ hi q

/-- Membership is supported on the section's domain and agrees wherever
two local sections agree. -/
structure RealSet (H : Type) [Order.Frame H] where
  mem : Cut H → H
  supported : ∀ x, mem x ≤ x.dom
  locality : ∀ (x y : Cut H) (v : H), v ≤ x.dom → v ≤ y.dom →
    (∀ q, v ⊓ x.lo q = v ⊓ y.lo q) → (∀ q, v ⊓ x.hi q = v ⊓ y.hi q) →
    v ⊓ mem x = v ⊓ mem y

variable {H : Type} [Order.Frame H]

/-- Each member has, locally, a rational interval neighbourhood inside U. -/
def OpenSet (U : Cut H → H) : Prop :=
  ∀ x, U x ≤ ⨆ a : ℚ, ⨆ b : ℚ, (x.lo a ⊓ x.hi b) ⊓
    (⨅ y : Cut H, ((y.lo a ⊓ y.hi b) ⇨ U y))

def Inside (S : RealSet H) (U : Cut H → H) : H :=
  ⨅ x, (S.mem x ⇨ U x)

def Hits (S : RealSet H) (V : Cut H → H) : H :=
  ⨆ x, S.mem x ⊓ V x

/-- For each two-open cover of the real line, either S lies in U or
S meets V. The disjunction is local, as is the cover premise. -/
def TwoOpenCover (S : RealSet H) (w : H) : Prop :=
  ∀ U V : Cut H → H, OpenSet U → OpenSet V →
    ∀ v ≤ w, (∀ x : Cut H, v ⊓ x.dom ≤ U x ⊔ V x) →
      v ≤ Inside S U ⊔ Hits S V

/-- b exists and for every x in S its lower half contains x's lower
half and its upper half is contained in x's upper half. -/
def Upper (S : RealSet H) (b : Cut H) : H :=
  b.dom ⊓ (⨅ q : ℚ, (Hits S (fun x => x.lo q) ⇨ b.lo q) ⊓
    (b.hi q ⇨ Inside S (fun x => x.hi q)))

/-- For every positive real d, locally some y in S satisfies s < y + d.
The strict comparison is witnessed by rationals a < y, b < d with s < a+b. -/
def Approximated (S : RealSet H) (s : Cut H) : Prop :=
  ∀ d : Cut H, s.dom ⊓ d.lo 0 ≤
    ⨆ y, S.mem y ⊓ (⨆ a : ℚ, ⨆ b : ℚ, (y.lo a ⊓ d.lo b) ⊓ s.hi (a + b))

theorem main :
    ∀ (H : Type) [Order.Frame H] (w : H) (S : RealSet H),
      w ≤ (⨆ x, S.mem x) → w ≤ (⨆ b, Upper S b) → TwoOpenCover S w →
      ∃ s : Cut H, s.dom = w ∧ w ≤ Upper S s ∧ Approximated S s := by sorry

end OMA.S_mo_472243_c2
