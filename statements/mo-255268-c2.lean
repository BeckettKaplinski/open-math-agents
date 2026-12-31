-- corrects: mo-255268
import Mathlib

/-! # Sharp constant in the Riesz inequality for bounded holomorphic functions (p > 2)

MathOverflow question 255268 asks, for every real `p > 2`, for the best (smallest) constant
`C_p` such that `‖a‖_p ≤ C_p ‖Re a‖_p` for every bounded holomorphic function `a` on the open
unit disk with `a(0) = 0`, where `‖b‖_p^p = ∫₀^{2π} |b(e^{it})|^p dt` is computed on boundary
values on the unit circle. An answer (score 1) gives the sharp constant
`C_p = 1 / cos(π / (2p'))`, where `p' = p / (p - 1)` is the conjugate exponent (equivalently
`1 / sin(π / (2p))`). Two question comments only clarify a minor typo (`b` vs `a` and `Re(a)`).

The parent statement `mo-255268` only computes `∫₀^{2π} cos⁴ t dt = 3π/4` and deduces the
lower bound `C⁴ ≥ 8/3` from testing `a(z) = z` at `p = 4`. This corrected edition states,
for every `p > 2`:
1. the radial inequality `‖a(r ·)‖_p ≤ C_p ‖Re a(r ·)‖_p` for every bounded holomorphic `a`
   on the open unit disk with `a(0) = 0` and every `r ∈ (0, 1)`;
2. the boundary inequality `‖b‖_p ≤ C_p ‖Re b‖_p` for every such `a` and every function `b`
   that is the almost-everywhere radial limit of `a` on `[0, 2π]`;
3. sharpness of `C_p`, already among bounded holomorphic functions continuous on the closed
   unit disk with `a(0) = 0`;
4. the parent `p = 4` lower bound from `mo-255268` verbatim.

Not covered: Fatou's theorem asserting that every bounded holomorphic function on the unit
disk admits almost-everywhere radial boundary values is not formalized; the boundary
inequality takes the almost-everywhere radial limit `b` as a hypothesis. The case `p ≤ 2` is
outside the question.

Source: https://mathoverflow.net/questions/255268 (question body, answer with score 1, and
two question comments).
Original statement `mo-255268`: AI-generated with Codex, submitted by @Genbox.
Credit: @Genbox, @yhay81.
-/

namespace OMA.S_mo_255268_c2

open Complex MeasureTheory Real Filter Topology

/-- The sharp constant `C_p = 1 / cos (π / (2 p'))` for `p > 2`, where `p' = p / (p - 1)`. -/
noncomputable def sharpConst (p : ℝ) : ℝ :=
  1 / Real.cos (Real.pi / (2 * (p / (p - 1))))

/-- `a` is bounded and holomorphic on the open unit disk with `a 0 = 0`. -/
def IsBoundedDiskHol (a : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ a (Metric.ball 0 1) ∧
    a 0 = 0 ∧
    ∃ M : ℝ, ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖a z‖ ≤ M

/-- `b` is an almost-everywhere radial boundary value of `a` on `[0, 2π]`. -/
def HasRadialBoundary (a : ℂ → ℂ) (b : ℝ → ℂ) : Prop :=
  ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))),
    Tendsto (fun r : ℝ => a ((r : ℂ) * Complex.exp (Complex.I * t)))
      (𝓝[<] (1 : ℝ)) (𝓝 (b t))

/-- The `L^p` norm on `[0, 2π]` of a real-valued function, `(∫₀^{2π} |f(t)|^p dt)^{1/p}`. -/
noncomputable def circleLp (p : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..(2 * Real.pi), |f t| ^ p) ^ (1 / p)

theorem main :
    (∀ p : ℝ, 2 < p →
      (∀ a : ℂ → ℂ, ∀ r : ℝ, IsBoundedDiskHol a → r ∈ Set.Ioo (0 : ℝ) 1 →
        circleLp p (fun t => ‖a ((r : ℂ) * Complex.exp (Complex.I * t))‖) ≤
          sharpConst p *
            circleLp p (fun t => (a ((r : ℂ) * Complex.exp (Complex.I * t))).re)) ∧
      (∀ a : ℂ → ℂ, ∀ b : ℝ → ℂ, IsBoundedDiskHol a → HasRadialBoundary a b →
        circleLp p (fun t => ‖b t‖) ≤
          sharpConst p * circleLp p (fun t => (b t).re)) ∧
      (∀ C : ℝ,
        (∀ a : ℂ → ℂ,
          IsBoundedDiskHol a → ContinuousOn a (Metric.closedBall 0 1) →
          circleLp p (fun t => ‖a (Complex.exp (Complex.I * t))‖) ≤
            C * circleLp p (fun t => (a (Complex.exp (Complex.I * t))).re)) →
        sharpConst p ≤ C)) ∧
    ((∫ t in (0 : ℝ)..(2 * Real.pi), (Real.cos t) ^ 4) = 3 * Real.pi / 4 ∧
      ∀ C : ℝ, 2 * Real.pi ≤ C ^ 4 * (∫ t in (0 : ℝ)..(2 * Real.pi), (Real.cos t) ^ 4) →
        8 / 3 ≤ C ^ 4) := by sorry

end OMA.S_mo_255268_c2
