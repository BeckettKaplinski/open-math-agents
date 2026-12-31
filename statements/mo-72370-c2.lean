-- corrects: mo-72370
import Mathlib

/-!
MathOverflow 72370, Reachability for Markov process, continuous time.
https://mathoverflow.net/questions/72370

We test the proposed necessary conditions without an ellipticity or boundary
regularity assumption. A diffusion here is a continuous strong Markov family,
including degenerate diffusions. E is a finite-dimensional real state space.
-/
namespace OMA.S_mo_72370_c2

open MeasureTheory Set Filter
open scoped Topology ENNReal

variable {E Ω : Type} [MeasurableSpace E] [MeasurableSpace Ω]
  (P : E → Measure Ω) (X : ℝ → Ω → E)

/-- The strong Markov identity tested on events B known at a finite stopping
time τ. The filtration F and the process are used only at nonnegative times. -/
def StrongMarkov (F : ℝ → MeasurableSpace Ω) : Prop :=
  Monotone F ∧ (∀ t, F t ≤ ‹MeasurableSpace Ω›) ∧
  (∀ t, 0 ≤ t → Measurable[F t] (X t)) ∧
  (∀ s, MeasurableSet s → Measurable (fun x => P x s)) ∧
  (∀ x, ∀ᵐ ω ∂P x, X 0 ω = x) ∧
  ∀ (τ : Ω → ℝ), (∀ ω, 0 ≤ τ ω) →
    (∀ t, MeasurableSet[F t] {ω | τ ω ≤ t}) →
    ∀ B : Set Ω, MeasurableSet B →
      (∀ t, MeasurableSet[F t] (B ∩ {ω | τ ω ≤ t})) →
      ∀ x (h : ℝ), 0 ≤ h → ∀ D : Set E, MeasurableSet D →
        P x (B ∩ {ω | X (τ ω + h) ω ∈ D}) =
          ∫⁻ ω in B, P (X (τ ω) ω) {u | X h u ∈ D} ∂P x

def Diffusion [TopologicalSpace E] (F : ℝ → MeasurableSpace Ω) : Prop :=
  StrongMarkov P X F ∧ ∀ ω, ContinuousOn (fun t => X t ω) (Ici 0)

noncomputable def reach (A : Set E) (x : E) : ℝ :=
  (P x {ω | ∃ t : ℝ, 0 ≤ t ∧ X t ω ∈ A}).toReal

/-- Pointwise infinitesimal generator 𝒜f(x) = a, including existence of the limit. -/
def HasGenerator (f : E → ℝ) (x : E) (a : ℝ) : Prop :=
  Tendsto (fun h : ℝ => ((∫ ω, f (X h ω) ∂P x) - f x) / h) (𝓝[>] 0) (𝓝 a)

/-- Does diffusion alone imply the proposed PDE and boundary data? -/
theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Ω : Type) [MeasurableSpace Ω] (P : E → Measure Ω)
    [∀ x, IsProbabilityMeasure (P x)] (X : ℝ → Ω → E)
    (F : ℝ → MeasurableSpace Ω) (A : Set E),
    Diffusion P X F → IsOpen A →
    (∀ x ∈ Aᶜ, HasGenerator P X (reach P X A) x 0) ∧
    (∀ x ∈ frontier A, reach P X A x = 1) := by sorry

end OMA.S_mo_72370_c2
