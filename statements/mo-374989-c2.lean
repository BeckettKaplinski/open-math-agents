-- corrects: mo-374989
import Mathlib

/-!
MathOverflow 374989. Projected gradient with relaxation for Ax ≤ b.
No convexity of f or second derivatives are required. The direction d is
the Euclidean projection of x - g(x) minus x. Small positive steps give
sufficient decrease, so backtracking works. With a Lipschitz gradient,
a fixed relaxation works, and a lower bound gives square summability
of the stationarity residual. This is a first-order guarantee only.
-/
namespace OMA.S_mo_374989_c2
open Filter Topology
open scoped RealInnerProductSpace

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

def feasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Set (Vec n) := {x | ∀ i, ⟪(WithLp.toLp 2 (A i) : Vec n), x⟫ ≤ b i}

theorem main :
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
      (f : Vec n → ℝ) (g : Vec n → Vec n) (x₀ : Vec n),
    let C := feasible A b
    x₀ ∈ C → (∀ x ∈ C, HasGradientAt f (g x) x) →
    ∃ d : Vec n → Vec n,
      (∀ x ∈ C, x + d x ∈ C ∧
        ‖x - g x - (x + d x)‖ = ⨅ y : C, ‖x - g x - y.val‖) ∧
      (∀ x ∈ C, d x = 0 ↔ ∀ y ∈ C, 0 ≤ ⟪g x, y - x⟫) ∧
      (∀ x ∈ C, ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • d x ∈ C ∧
        f (x + t • d x) ≤ f x - t / 2 * ‖d x‖ ^ 2) ∧
      ∀ L : ℝ, 0 ≤ L →
        (∀ x ∈ C, ∀ y ∈ C, ‖g x - g y‖ ≤ L * ‖x - y‖) →
        ∀ t : ℝ, 0 < t → t ≤ 1 → 2 * L * t ≤ 1 →
        let X : ℕ → Vec n := fun k => (fun x => x + t • d x)^[k] x₀
        (∀ k, X k ∈ C ∧ f (X (k+1)) ≤ f (X k) - t / 2 * ‖d (X k)‖ ^ 2) ∧
        (∀ B : ℝ, (∀ x ∈ C, B ≤ f x) →
          Summable (fun k => ‖d (X k)‖ ^ 2) ∧
          Tendsto (fun k => ‖d (X k)‖) atTop (𝓝 0)) := by
  sorry

end OMA.S_mo_374989_c2
