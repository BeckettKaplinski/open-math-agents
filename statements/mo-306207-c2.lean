-- corrects: mo-306207
import Mathlib

/-!
# Local-Global Principle in Graph Spectrum
https://mathoverflow.net/questions/306207 (BharatRam, answer by Uriya First)

We give precise answers in the trace convention (rooted closed walks, including
backtracking). A real unit mode contributes a signed mass at each root. These
masses sum to the individual power and reconstruct each return count in a
complete orthonormal eigenbasis. We characterize when the masses can actually
be realized on the walks. An empty return set cannot carry nonzero mass.

For transformations on the same vertices we characterize preservation of
each mode with eigenvalue depending only on its old eigenvalue, by commutation
with the full commutant. For changes of vertex set we treat the whole family
of directed edge transitions with reversal weight 1+r. The value r = -1
gives the Hashimoto operator. The quadratic always gives an intertwining
identity, but a zero lift is not an eigenvector. We guarantee nonvanishing
away from the exceptional roots. No universal notion of locality is assumed.
-/

namespace OMA.S_mo_306207_c2

open Matrix
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

abbrev Returns (k : ℕ) (x : Fin n) := {p : G.Walk x x // p.length = k}

noncomputable def mass (k : ℕ) (t : ℝ) (f : Fin n → ℝ) (x : Fin n) :=
  t ^ k * f x ^ 2

/-- A mode-local action on the original vertices. -/
def LocalAction (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ t : ℝ, ∃ s : ℝ, ∀ f : Fin n → ℝ,
    G.adjMatrix ℝ *ᵥ f = t • f → B *ᵥ f = s • f

noncomputable def liftMode (r μ : ℂ) (f : Fin n → ℂ) (x y : Fin n) :=
  μ * f y + r * f x

/-- Only values on directed edges are used. -/
noncomputable def transition (r : ℂ) (g : Fin n → Fin n → ℂ) (x y : Fin n) :=
  (∑ z ∈ G.neighborFinset y, g y z) + r * g y x

theorem main :
    ∀ (n d : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.IsRegularOfDegree d →
    (∀ (k : ℕ) (t : ℝ) (f : Fin n → ℝ),
      G.adjMatrix ℝ *ᵥ f = t • f → (∑ x, f x ^ 2) = 1 →
      (∑ x, mass k t f x) = t ^ k ∧
      (∀ x, mass k t f x =
        ∑ y, (Fintype.card {p : G.Walk x y // p.length = k} : ℝ) * f y * f x) ∧
      ((∃ w : ∀ x, Returns G k x → ℝ, ∀ x, ∑ p, w x p = mass k t f x) ↔
        ∀ x, mass k t f x ≠ 0 → Nonempty (Returns G k x))) ∧
    (∀ (t : Fin n → ℝ) (f : Fin n → Fin n → ℝ),
      (∀ i, G.adjMatrix ℝ *ᵥ f i = t i • f i) →
      (∀ x y, ∑ i, f i x * f i y = if x = y then 1 else 0) →
      ∀ k x, ∑ i, mass k (t i) (f i) x = (Fintype.card (Returns G k x) : ℝ)) ∧
    (∀ B : Matrix (Fin n) (Fin n) ℝ, LocalAction G B ↔
      ∀ C : Matrix (Fin n) (Fin n) ℝ, Commute (G.adjMatrix ℝ) C → Commute B C) ∧
    (∀ (t r μ : ℂ) (f : Fin n → ℂ), f ≠ 0 →
      G.adjMatrix ℂ *ᵥ f = t • f → μ ^ 2 - t * μ - r * ((d : ℂ) + r) = 0 →
      (∀ x y, G.Adj x y →
        transition G r (liftMode r μ f) x y = μ * liftMode r μ f x y) ∧
      (0 < d → μ ^ 2 ≠ r ^ 2 → ∃ x y, G.Adj x y ∧ liftMode r μ f x y ≠ 0)) := by
  sorry

end OMA.S_mo_306207_c2
