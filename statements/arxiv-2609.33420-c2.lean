-- corrects: arxiv-2609.33420
import Mathlib

/-! Corrected edition of Problem 1 of Karapetyan, Ma, Wodecki and Marecek
(prescribed-accuracy recovery of lower-dimensional semialgebraic measure supports from
truncated moments).

Source: https://arxiv.org/abs/2609.33420 (Section 3.1, Problem 1, `problem_main`).
Parent formalization: `statements/arxiv-2609.33420.lean` by `@mushfique-dgist`.
Review context: the parent statement asks, for every fixed `n`, `d`, and `delta > 0`,
for a recovery rule using moments up to degree `2*d`, and was refuted in the degenerate
case `n = 1, d = 0` by two Dirac masses.

This corrected edition states both:
1. Non-degenerate fixed-degree impossibility: for every ambient dimension `n >= 1`,
   every moment order `d >= 0`, and every tolerance `0 < delta <= 1/4`, no recovery
   rule using only moments through degree `2*d` achieves Hausdorff error `< delta` on
   all admissible measures, even when restricted to atomless measures for `n >= 2`
   (witnessed by `2*d + 2` parallel segments for `n >= 2` and `2*d + 2` points for
   `n = 1`).
2. Asymptotic recovery as `d -> infinity`: for every `n >= 1`, there exists a sequence
   of recovery rules `recover d` using only moments through degree `2*d` such that, for
   every admissible measure satisfying a polynomial lower ball-mass bound
   `HasLowerBallGrowth`, `recover d (moments (2*d) mu)` converges to `mu.support` in
   Hausdorff distance as `d -> infinity`.

Conventions match the parent formalization (`Space`, `Admissible`, `Index`, `moments`).
Not covered: deriving `HasLowerBallGrowth` directly from semialgebraicity of
`Admissible` (which requires local conic structure / Lojasiewicz inequalities for
semialgebraic sets), connectedness of the counterexample support, computable threshold
formulas for the relative Christoffel-Darboux kernel on the algebraic carrier, and
finite-order convergence rates in terms of `d`.

Credit: @yhay81. -/

namespace OMA.S_arxiv_2609_33420_c2

open Set MeasureTheory
open scoped ENNReal NNReal

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The unknown support is cut out on an algebraic carrier by the ambient box
and finitely many polynomial inequalities. Its intrinsic density has a positive lower bound. -/
def Admissible {n : ℕ} (μ : Measure (Space n)) : Prop :=
  IsProbabilityMeasure μ ∧ IsCompact μ.support ∧
  ∃ (eqs ineqs : Finset (MvPolynomial (Fin n) ℝ)) (s : ℕ),
    let Z := {x : Space n | ∀ p ∈ eqs, MvPolynomial.eval (fun i => x i) p = 0}
    let intrinsic := (Measure.hausdorffMeasure (s : ℝ) : Measure (Space n)).restrict μ.support
    s < n ∧ dimH Z = s ∧
    μ.support = {x ∈ Z | (∀ i, |x i| ≤ 1) ∧
      ∀ p ∈ ineqs, 0 ≤ MvPolynomial.eval (fun i => x i) p} ∧
    μ ≪ intrinsic ∧ ∃ c : ℝ≥0, 0 < c ∧ c • intrinsic ≤ μ

/-- Polynomial lower bound on the measure of small balls centered on the support. -/
def HasLowerBallGrowth {n : ℕ} (μ : Measure (Space n)) : Prop :=
  ∃ (c : ℝ) (M : ℕ), 0 < c ∧ ∀ x ∈ μ.support, ∀ r : ℝ, 0 < r → r ≤ 1 →
    ENNReal.ofReal (c * r ^ M) ≤ μ (Metric.ball x r)

abbrev Index (n k : ℕ) := {α : Fin n → ℕ // ∑ i, α i ≤ k}

noncomputable def moments {n : ℕ} (k : ℕ) (μ : Measure (Space n)) (α : Index n k) : ℝ :=
  ∫ x, ∏ i, (x i) ^ (α.val i) ∂μ

/-- Corrected formulation of Problem 1: fixed-degree recovery fails for every
`n >= 1`, `d >= 0`, and `0 < delta <= 1/4` even among atomless admissible measures
when `n >= 2`, while as `d -> infinity` there exists a sequence of moment-based
recovery rules converging in Hausdorff distance to `mu.support` for every admissible
measure with polynomial lower ball-mass growth. -/
theorem main :
    (∀ (n d : ℕ) (δ : ℝ≥0), 1 ≤ n → 0 < δ → (δ : ℝ) ≤ 1 / 4 →
      ¬ ∃ recover : (Index n (2 * d) → ℝ) → Finset (Space n),
        ∀ μ : Measure (Space n), Admissible μ →
          (2 ≤ n → ∀ x : Space n, μ {x} = 0) →
          Metric.hausdorffEDist μ.support (recover (moments (2 * d) μ) : Set (Space n)) < δ) ∧
    (∀ (n : ℕ), 1 ≤ n →
      ∃ recover : (d : ℕ) → (Index n (2 * d) → ℝ) → Finset (Space n),
        ∀ μ : Measure (Space n), Admissible μ → HasLowerBallGrowth μ →
          ∀ δ : ℝ≥0, 0 < δ →
            ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
              Metric.hausdorffEDist μ.support (recover d (moments (2 * d) μ) : Set (Space n)) < δ) := by
  sorry

end OMA.S_arxiv_2609_33420_c2
