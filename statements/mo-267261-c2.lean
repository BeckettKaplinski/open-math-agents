-- corrects: mo-267261
import Mathlib

/-! # Meromorphic continuation of `g(t) = ∑_{n ≥ 0} exp(-√n t)` and properties of `f(t)`
Source: https://mathoverflow.net/questions/267261

This corrects `mo-267261`, which formalized only the elementary geometric-series identities
for `f(t) = ∑_{n ≥ 0} exp(-n t)` and omitted the actual question concerning the analytic
continuation of `g(t) = ∑_{n ≥ 0} exp(-√n t)`. The question (score 3, 1 answer, 3 question
comments) asks whether `g(t)` admits a continuation analogous to `f(t)` with singularities
roughly like `n^2` on the imaginary axis.

The answer (score 1, not accepted) states that `g(t) - 2 / t^2` extends to an entire function
on `ℂ`, so `g(t)` continues meromorphically to all of `ℂ` with only a pole of order 2 at
`t = 0` and no poles on the punctured imaginary axis `i ℝ \ {0}`.

Using Poisson summation on `x ↦ exp(-t √|x|)` with a 45-degree contour rotation gives the
explicit entire continuation:
`GEntire t = 1 / 2 + 8 * ∫_{r > 0} r * exp(-t r) * sin(t r) / (exp(4 π r^2) - 1) dr`.

What is stated here:
1. **`GEntire` is entire on `ℂ`** (`Differentiable ℂ GEntire`) with `GEntire 0 = 1 / 2`.
2. **Meromorphic continuation of `g(t)`:** `gCont t = 2 / t^2 + GEntire t` is holomorphic on
   `ℂ \ {0}`, agrees with `gSeries t = ∑' n : ℕ, exp(-√n * t)` for every real `t > 0`, has a
   pole of exact order 2 at `t = 0` (`Tendsto (fun t => t^2 * gCont t) (𝓝[≠] 0) (𝓝 2)`), and
   in particular is holomorphic at every nonzero purely imaginary point `I * y` (`y ≠ 0`).
3. **Meromorphic continuation of `f(t)` (question remark):** `t ↦ 1 / (1 - exp(-t))` is
   holomorphic on `{z : ℂ | ∀ k : ℤ, z ≠ 2 * π * I * k}`, and its denominator vanishes at
   every `2 * π * I * k` (`k : ℤ`).
4. **Parent assertion verbatim:** For all `t : ℝ` with `0 < t`,
   `HasSum (fun n : ℕ => exp(-(n * t))) (1 / (1 - exp(-t)))`,
   `1 / (1 - exp(-t)) = exp(t / 2) / (exp(t / 2) - exp(-(t / 2)))`, and
   `1 / (1 - exp(-t)) = exp(t / 2) / (2 * sinh(t / 2))`.

Not covered: the Mellin-transform Taylor-coefficient formula `(-1)^n ζ(-n/2) / n!` of
`GEntire t - 1` (for `n >= 0`), and the distribution of zeros (as opposed to poles) of `gCont` on `i ℝ`.
(As noted in the parent statement, the question's final display carries an extra factor `4`
which is not formalized.)

Formalization notes: parent `mo-267261` was AI-generated with Claude Code (model claude-sonnet-5-5)
and submitted by @Genbox.
Credit: @Genbox, @yhay81
-/

namespace OMA.S_mo_267261_c2

/-- The Dirichlet-like series `g(t) = ∑' n : ℕ, exp(-√n * t)`. -/
noncomputable def gSeries (t : ℝ) : ℝ :=
  ∑' n : ℕ, Real.exp (-(Real.sqrt (n : ℝ) * t))

/-- Explicit entire continuation of `g(t) - 2 / t^2` obtained via Poisson summation. -/
noncomputable def GEntire (t : ℂ) : ℂ :=
  (1 / 2 : ℂ) + 8 * ∫ r in Set.Ioi (0 : ℝ),
    (r : ℂ) * Complex.exp (-t * (r : ℂ)) * Complex.sin (t * (r : ℂ)) /
      ((Real.exp (4 * Real.pi * r ^ 2) - 1 : ℝ) : ℂ)

/-- The meromorphic continuation `2 / t^2 + GEntire t` of `gSeries`. -/
noncomputable def gCont (t : ℂ) : ℂ :=
  2 / t ^ 2 + GEntire t

/-- Entire continuation `GEntire`, meromorphic continuation `gCont` with only a double pole
at `0` and no poles on `i ℝ \ {0}`, meromorphic continuation of `f`, and the parent `f(t)`
identities verbatim. -/
theorem main :
    (Differentiable ℂ GEntire ∧ GEntire 0 = 1 / 2) ∧
    (DifferentiableOn ℂ gCont {0}ᶜ ∧
      (∀ t : ℝ, 0 < t → (gSeries t : ℂ) = gCont (t : ℂ)) ∧
      Filter.Tendsto (fun t : ℂ => t ^ 2 * gCont t) (nhdsWithin 0 {0}ᶜ) (nhds 2) ∧
      (∀ y : ℝ, y ≠ 0 → DifferentiableAt ℂ gCont (Complex.I * (y : ℂ)))) ∧
    (DifferentiableOn ℂ (fun z : ℂ => 1 / (1 - Complex.exp (-z)))
        {z : ℂ | ∀ k : ℤ, z ≠ 2 * Real.pi * Complex.I * (k : ℂ)} ∧
      (∀ k : ℤ, 1 - Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ))) = 0)) ∧
    (∀ t : ℝ, 0 < t →
      HasSum (fun n : ℕ => Real.exp (-((n : ℝ) * t))) (1 / (1 - Real.exp (-t))) ∧
      1 / (1 - Real.exp (-t)) = Real.exp (t / 2) / (Real.exp (t / 2) - Real.exp (-(t / 2))) ∧
      1 / (1 - Real.exp (-t)) = Real.exp (t / 2) / (2 * Real.sinh (t / 2))) := by
  sorry

end OMA.S_mo_267261_c2
