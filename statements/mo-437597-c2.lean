-- corrects: mo-437597
import Mathlib

/-!
MathOverflow 437597, following the Fourier-space definition in the question and
Bazin's answer (437613). We use Plancherel normalization, with momentum units
chosen so the kinetic symbol is ‖p‖². The graph describes G(-ℏ²Δ) itself,
not its time evolution. Polynomial growth suffices on Schwartz data even for
nonlinear symbols such as the semi-relativistic negative square root.
-/
namespace OMA.S_mo_437597_c2
open MeasureTheory FourierTransform
open scoped NNReal SchwartzMap

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
noncomputable abbrev Wave (d : ℕ) := Lp ℂ 2 (volume : Measure (Space d))

noncomputable def product {d : ℕ} (G : ℝ≥0 → ℝ) (ψ : Wave d) (p : Space d) : ℂ :=
  (G ⟨‖p‖ ^ 2, sq_nonneg _⟩ : ℂ) * (𝓕 ψ) p

def Graph {d : ℕ} (G : ℝ≥0 → ℝ) (ψ u : Wave d) : Prop :=
  (fun p : Space d => (𝓕 u : Wave d) p) =ᵐ[volume] product G ψ

theorem main : ∀ (d : ℕ) (G : ℝ≥0 → ℝ), Measurable G →
    (∀ ψ : Wave d, (∃! u, Graph G ψ u) ↔ MemLp (product G ψ) 2 volume) ∧
    (∀ (ψ φ u v : Wave d) (a : ℂ), Graph G ψ u → Graph G φ v →
      Graph G (a • ψ + φ) (a • u + v)) ∧
    ((∃ C : ℝ, ∀ y, |G y| ≤ C) → ∀ ψ : Wave d, ∃! u, Graph G ψ u) ∧
    ((∃ (C : ℝ) (k : ℕ), ∀ y : ℝ≥0, |G y| ≤ C * (1 + (y : ℝ) ^ k)) →
      ∀ ψ : 𝓢(Space d, ℂ), ∃! u, Graph G (ψ.toLp 2) u) := by sorry

end OMA.S_mo_437597_c2
