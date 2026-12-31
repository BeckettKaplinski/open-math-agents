-- corrects: mo-475438
import Mathlib

/-!
The annular alternative in https://mathoverflow.net/a/475562.
We use the incidence data of a reduced diagram on an annulus after suppressing
vertices of degree two. The proof works for any data satisfying these necessary
conditions, without assuming the one-layer/two-layer classification.
-/
namespace OMA.S_mo_475438_c2

abbrev Word := List (ℕ × Bool)

/-- R lists the oriented cyclic readings of relators. Only the common-prefix
condition is needed, so we can even allow arbitrary sets of readings. -/
def SmallCancellation (R : Set Word) (l : ℝ) : Prop :=
  ∀ r ∈ R, ∀ s ∈ R, r ≠ s → ∀ p : Word, p ≠ [] →
    p <+: r → p <+: s → (p.length : ℝ) < l * r.length

/-- Local side occurrences are numbered separately for exterior and interior
arcs. Each exterior arc has an interior successor and predecessor. If these
are the same occurrence, the face is a digon. -/
structure Region (R : Set Word) where
  ext : Finset ℕ
  inn : Finset ℕ
  side : ℕ → Bool
  afterArc : ℕ → ℕ
  beforeArc : ℕ → ℕ
  after_mem : ∀ a ∈ ext, afterArc a ∈ inn
  before_mem : ∀ a ∈ ext, beforeArc a ∈ inn
  after_inj : Set.InjOn afterArc ↑ext
  before_inj : Set.InjOn beforeArc ↑ext
  digon : ∀ a ∈ ext, afterArc a = beforeArc a → ext.card = 1
  perimeter : ℕ
  positive : 0 < perimeter
  outerLen : ℕ → ℕ
  label : ℕ → Word
  total : perimeter = (∑ a ∈ ext, outerLen a) + ∑ i ∈ inn, (label i).length
  reduced : ∀ i ∈ inn, label i ≠ [] ∧
    ∃ r ∈ R, ∃ s ∈ R, r ≠ s ∧ r.length = perimeter ∧ label i <+: r ∧ label i <+: s

/-- Bool indexes the two boundary circles. The relation paired identifies
opposite occurrences of an internal arc. At a gap consisting of one internal
arc, its two endpoints lie on the circles of the flanking exterior arcs.
The dual graph is connected since the surface is an annulus. -/
structure Annulus (R : Set Word) where
  n : ℕ
  face : Fin n → Region R
  vertices : ℕ
  edges : ℕ
  euler : vertices + n = edges
  degree : 3 * vertices ≤ 2 * edges
  counting : (∑ f, ((face f).inn.card + 2 * (face f).ext.card)) = 2 * edges
  occurs : ∀ b : Bool, ∃ f, ∃ a ∈ (face f).ext, (face f).side a = b
  paired : Fin n → ℕ → Fin n → ℕ → Prop
  endpointOn : Fin n → ℕ → Bool → Prop
  endpoints : ∀ f a, a ∈ (face f).ext → ∀ c, c ∈ (face f).ext →
    (face f).afterArc a = (face f).beforeArc c →
    ∀ b, endpointOn f ((face f).afterArc a) b ↔
      (face f).side a = b ∨ (face f).side c = b
  gluing : ∀ f i g j, paired f i g j → ∀ b, endpointOn f i b ↔ endpointOn g j b
  connected : ∀ P : Fin n → Prop, (∃ f, P f) →
    (∀ f i g j, i ∈ (face f).inn → j ∈ (face g).inn → paired f i g j → P f → P g) →
    ∀ f, P f

/-- The local Dehn bound on every exterior arc. -/
def DehnReduced {R : Set Word} (D : Annulus R) : Prop :=
  ∀ f a, a ∈ (D.face f).ext → 2 * (D.face f).outerLen a ≤ (D.face f).perimeter

/-- The two-layer case disappears. Every region meets both circles in edges
and has at most two internal arcs. -/
theorem main : ∀ (l : ℝ), 0 < l → l < 1 / 8 →
    ∀ R : Set Word, SmallCancellation R l → ∀ D : Annulus R, DehnReduced D →
    ∀ f, (D.face f).inn.card ≤ 2 ∧
      ∀ b : Bool, ∃ a ∈ (D.face f).ext, (D.face f).side a = b := by sorry

end OMA.S_mo_475438_c2
