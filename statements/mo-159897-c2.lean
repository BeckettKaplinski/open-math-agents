-- corrects: mo-159897
import Mathlib

/-!
MathOverflow 159897, https://mathoverflow.net/questions/159897
We ask the closing homotopy question. The source imposes no lower bound
of two on the number of outcomes. Interior is ambient, and a linear piece
means a nondegenerate segment in the boundary. We use Hausdorff convergence
(mutual uniform approximation), with the value at zero fixed to E.
-/

namespace OMA.S_mo_159897_c2

noncomputable def entropy {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  -(∑ i, x i * Real.log (x i))

noncomputable def score {n : ℕ} (p x : Fin n → ℝ) : ℝ :=
  -(∑ i, x i * Real.log (p i))

def closeSets {n : ℕ} (r : ℝ) (A B : Set (Fin n → ℝ)) : Prop :=
  (∀ x ∈ A, ∃ y ∈ B, dist x y < r) ∧
  (∀ y ∈ B, ∃ x ∈ A, dist x y < r)

def homotopy {n : ℕ} (E : Set (Fin n → ℝ)) (p : Fin n → ℝ)
    (U : ℝ → Set (Fin n → ℝ)) : Prop :=
  U 0 = E ∧
  (∀ t : ℝ, 0 ≤ t → ∀ r : ℝ, 0 < r → ∃ δ : ℝ, 0 < δ ∧
    ∀ s : ℝ, 0 < s → |s - t| < δ → closeSets r (U s) (U t)) ∧
  ∀ t : ℝ, 0 < t →
    IsClosed (U t) ∧ Convex ℝ (U t) ∧ (interior (U t)).Nonempty ∧
    (∀ x y : Fin n → ℝ, segment ℝ x y ⊆ frontier (U t) → x = y) ∧
    {x | x ∈ U t ∧ ∀ y ∈ U t, score p y ≤ score p x} = {(1 + t) • p}

theorem main :
    ∀ (n : ℕ) (E : Set (Fin n → ℝ)) (p : Fin n → ℝ),
      IsClosed E → Convex ℝ E →
      (∀ x ∈ E, (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1) →
      p ∈ E → (∀ i, 0 < p i) →
      (∀ x ∈ E, x ≠ p → entropy x < entropy p) →
      ∃ U : ℝ → Set (Fin n → ℝ), homotopy E p U := by sorry

end OMA.S_mo_159897_c2
