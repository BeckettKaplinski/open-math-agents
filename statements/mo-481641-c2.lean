-- corrects: mo-481641
import Mathlib

/-!
MathOverflow 481641, Neil Strickland, What is the best way to subdivide a simplex?

We ask for exact mutual congruence by ambient coordinate permutations and
uniform edge quality in addition to full symmetry. For dimensions at least
two the squared lengths must lie in [2/3, 2], giving ratio at most √3.
This is a proper subdivision into k+1 distinct maximal simplices. As in the
question there is no requirement of strict mesh contraction. In fact the
construction leaves the boundary intact in dimensions at least two.
-/

namespace OMA.S_mo_481641_c2

abbrev Index (k : ℕ) := Fin (k + 1)
abbrev Point (k : ℕ) := Index k → ℝ

def InDelta {k : ℕ} (x : Point k) : Prop :=
  (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1

noncomputable def mix {k : ℕ} (v : Index k → Point k) (w : Point k) : Point k :=
  fun j => ∑ a, w a * v a j

/-- A face is the convex hull of the vertices with labels in s. -/
def face {k : ℕ} (v : Index k → Point k) (s : Set (Index k)) : Set (Point k) :=
  {x | ∃ w, InDelta w ∧ (∀ a, a ∉ s → w a = 0) ∧ mix v w = x}

noncomputable def sqLen {k : ℕ} (x y : Point k) : ℝ :=
  ∑ j, (x j - y j)^2

/-- Injectivity on all real coefficients gives linear independence, hence
affine independence. Each pair of distinct cells shares a full facet.
Equivariance also gives congruence since permutations act transitively on
cell labels and preserve the Euclidean metric. -/
theorem main : ∀ k : ℕ, 1 ≤ k →
    ∃ V : Index k → Index k → Point k,
      (∀ i, Function.Injective (mix (V i))) ∧
      (∀ x, InDelta x ↔ ∃ i, x ∈ face (V i) Set.univ) ∧
      (∀ i j, i ≠ j →
        face (V i) Set.univ ≠ face (V j) Set.univ ∧
        face (V i) Set.univ ∩ face (V j) Set.univ =
          face (V i) {j}ᶜ ∧
        face (V i) {j}ᶜ = face (V j) {i}ᶜ) ∧
      (∀ (σ : Equiv.Perm (Index k)) i a b, V (σ i) (σ a) (σ b) = V i a b) ∧
      (∀ i j, ∃ σ : Equiv.Perm (Index k), ∀ a b,
        V j (σ a) (σ b) = V i a b) ∧
      (∀ i a b, a ≠ b →
        (if k = 1 then (1 : ℝ)/2 else 2/3) ≤ sqLen (V i a) (V i b) ∧
        sqLen (V i a) (V i b) ≤ 2) := by
  sorry

end OMA.S_mo_481641_c2
