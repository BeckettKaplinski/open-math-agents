-- corrects: mo-120115
import Mathlib

/-!
# Smoothed squarefree count with inverse-square tail: `12x/π² + O(√x)`

Source: https://mathoverflow.net/questions/120115
MathOverflow 120115 (score 3, 1 unaccepted answer of score 2, 9 question comments)
asks for the large-`x` asymptotic of the smoothed squarefree sum
`∑_{n squarefree} f(n / x)` where `f(t) = 1` on `[0, 1]` and `f(t) = 1 / t²` for `t > 1`
(correcting the typo `1 / t` in the original post, which diverges as noted in the
comments; the comments also note the factor of `2` in the main term `2x / ζ(2) = 12x / π²`).

The parent statement `mo-120115` (by @Genbox, Codex; flagged on 2026-12-13) stated
only that the two pieces of the weight integrate to `1`, asserting no squarefree
counting asymptotic or error term.

This corrected edition preserves the parent integral identity verbatim and states:
1. **Parent integral identity verbatim**: `∫ _ in Ioc 0 1, 1 = 1` and
   `∫ t in Ioi 1, 1 / t ^ 2 = 1`, together with total mass `∫ t in Ioi 0, weight t = 2`.
2. **Exact inverse-zeta-two constant**: `∑' d : ℕ, (μ d : ℝ) / d ^ 2 = 6 / π ^ 2`
   and `1 / (∑' n : ℕ, 1 / n ^ 2) = 6 / π ^ 2`.
3. **Unweighted squarefree count asymptotic**: for all `x ≥ 1`,
   `|(sqfreeCount x : ℝ) - 6 / π ^ 2 * x| ≤ 3 * √x`.
4. **Smoothed squarefree sum asymptotic**: for all `x > 0`, the series
   `∑' n : ℕ, if Squarefree n then weight (n / x) else 0` is summable; for all `x ≥ 1`,
   `|smoothedCount x - 12 / π ^ 2 * x| ≤ 10 * √x`; and `smoothedCount x / x → 12 / π ^ 2`
   as `x → +∞`.
5. **Divergence of the original `1 / t` typo**: for all `x > 0`, replacing `1 / t ^ 2`
   by `1 / t` yields a non-summable series over squarefree integers.

Not covered: error terms `o(√x)` from zero-free regions of `ζ(s)`, explicit small
constants `O*(c √x)` from bounds on `M(x)` (Cohen-Dress-El Marraki), or conditional
`O(x^(1/4 + ε))` bounds from partial verification of the Riemann hypothesis.

Parent formalization: @Genbox (Codex).
Credit: @yhay81
-/

open MeasureTheory Set Filter Topology
open scoped ArithmeticFunction.Moebius

namespace OMA.S_mo_120115_c2

/-- The corrected smoothing weight: `1` on `(-∞, 1]` and `1 / t ^ 2` on `(1, ∞)`. -/
noncomputable def weight (t : ℝ) : ℝ :=
  if t ≤ 1 then 1 else 1 / t ^ 2

/-- The typo weight with inverse-linear tail `1 / t` on `(1, ∞)`. -/
noncomputable def typoWeight (t : ℝ) : ℝ :=
  if t ≤ 1 then 1 else 1 / t

/-- The unweighted count of squarefree positive integers `n ≤ x`. -/
noncomputable def sqfreeCount (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter Squarefree).card

/-- The smoothed squarefree sum `∑_{n squarefree} weight (n / x)`. -/
noncomputable def smoothedCount (x : ℝ) : ℝ :=
  ∑' n : ℕ, if Squarefree n then weight ((n : ℝ) / x) else 0

theorem main :
    ((∫ _ : ℝ in Ioc (0 : ℝ) 1, (1 : ℝ)) = 1 ∧
      (∫ t : ℝ in Ioi (1 : ℝ), 1 / t ^ 2) = 1) ∧
    (∫ t : ℝ in Ioi (0 : ℝ), weight t) = 2 ∧
    ((∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ 2) = 6 / Real.pi ^ 2 ∧
      1 / (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2) = 6 / Real.pi ^ 2) ∧
    (∀ x : ℝ, 1 ≤ x → |(sqfreeCount x : ℝ) - 6 / Real.pi ^ 2 * x| ≤ 3 * Real.sqrt x) ∧
    ((∀ x : ℝ, 0 < x →
        Summable (fun n : ℕ => if Squarefree n then weight ((n : ℝ) / x) else 0)) ∧
      (∀ x : ℝ, 1 ≤ x →
        |smoothedCount x - 12 / Real.pi ^ 2 * x| ≤ 10 * Real.sqrt x) ∧
      Tendsto (fun x : ℝ => smoothedCount x / x) atTop (𝓝 (12 / Real.pi ^ 2))) ∧
    (∀ x : ℝ, 0 < x →
      ¬ Summable (fun n : ℕ => if Squarefree n then typoWeight ((n : ℝ) / x) else 0)) := by
  sorry

end OMA.S_mo_120115_c2
