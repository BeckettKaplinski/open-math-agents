import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R5
import Mathlib

/-!
# Determinantal conjecture: spectra on a common circle, and the rest

H1 is the case in which every entry of `d1` and the negative of every entry of `d2` lie on one
circle. It contains every pair of unitary matrices. The common line case is the step H1 of the
parent split. H2 is what remains. The theorem `main` only separates the cases.

Credit: split written by Claude Opus 5.6.
-/

namespace OMA.R_DeterminantalConjecture_determinantal_conjecture_R5_H3_R1

/-- The entries of `d1` and the negatives of the entries of `d2` have the same distance `ρ`
from one point `c`. -/
def H1 : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (d1 d2 : n → ℂ) (U1 U2 : unitary (Matrix n n ℂ)),
    (∃ (c : ℂ) (ρ : ℝ), (∀ i, ‖d1 i - c‖ = ρ) ∧ ∀ i, ‖-d2 i - c‖ = ρ) →
    (U1 * Matrix.diagonal d1 * star U1 + U2 * Matrix.diagonal d2 * star U2).det
      ∈ convexHull ℝ { ∏ i, (d1 i + d2 (σ i)) | σ : Equiv.Perm n }

/-- The remaining pairs of spectra. -/
def H2 : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (d1 d2 : n → ℂ) (U1 U2 : unitary (Matrix n n ℂ)),
    ¬ (∃ (z w : ℂ) (r s : n → ℝ), (∀ i, d1 i = z + w * r i) ∧ ∀ i, d2 i = -z + w * s i) →
    ¬ (∃ (c : ℂ) (k : n), (∀ j, j ≠ k → d1 j = c) ∨ ∀ j, j ≠ k → d2 j = c) →
    ¬ (∃ (c : ℂ) (ρ : ℝ), (∀ i, ‖d1 i - c‖ = ρ) ∧ ∀ i, ‖-d2 i - c‖ = ρ) →
    (U1 * Matrix.diagonal d1 * star U1 + U2 * Matrix.diagonal d2 * star U2).det
      ∈ convexHull ℝ { ∏ i, (d1 i + d2 (σ i)) | σ : Equiv.Perm n }

theorem main : H1 → H2 → OMA.R_DeterminantalConjecture_determinantal_conjecture_R5.H3 := by
  intro h1 h2 n _ _ d1 d2 U1 U2 hr hs
  by_cases hc : ∃ (c : ℂ) (ρ : ℝ), (∀ i, ‖d1 i - c‖ = ρ) ∧ ∀ i, ‖-d2 i - c‖ = ρ
  · exact h1 n d1 d2 U1 U2 hc
  · exact h2 n d1 d2 U1 U2 hr hs hc

end OMA.R_DeterminantalConjecture_determinantal_conjecture_R5_H3_R1
