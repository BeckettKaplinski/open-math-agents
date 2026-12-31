-- corrects: mo-306887
import Mathlib

/-!
MathOverflow 306887. Strong consistency of Monte Carlo integration for the
inverse covariance matrix. The product measure gives independent Gamma
coordinates with arbitrary positive shapes and rates. The coordinate none
is γ and some j is λⱼ. The result allows any number of columns.
-/
namespace OMA.S_mo_306887_c2

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology Matrix.Norms.L2Operator

noncomputable def response {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ)
    (x : Option (Fin m) → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  (A * diagonal (fun j => (((x (some j))⁻¹ : ℝ) : ℂ)) * Aᴴ +
    (x none)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹

theorem main :
    ∀ (n m : ℕ) (A : Matrix (Fin n) (Fin m) ℂ)
      (a r : Option (Fin m) → ℝ), (∀ i, 0 < a i) → (∀ i, 0 < r i) →
    let ν := Measure.pi (fun i => gammaMeasure (a i) (r i))
    Integrable (response A) ν ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Option (Fin m) → ℝ),
      (∀ k, HasLaw (X k) ν P) →
      (∀ i j, i ≠ j → IndepFun (X i) (X j) P) →
      ∀ᵐ ω ∂P, Tendsto (fun N : ℕ =>
        (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, response A (X k ω))
        atTop (𝓝 (∫ x, response A x ∂ν)) := by sorry

end OMA.S_mo_306887_c2
