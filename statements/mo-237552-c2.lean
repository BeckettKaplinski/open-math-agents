-- corrects: mo-237552
import Mathlib

/-!
# Functional equation of the modified Jacobi theta series `T(t) = ∑_{k=1}^∞ k e^{-π k² t}`

Source: https://mathoverflow.net/questions/237552
Parent formalization: `statements/mo-237552.lean` (AI-generated with Claude Code, model
`claude-sonnet-5-5`, submitted by `@Genbox`).
Thread status: question (score 3, 0 answers, 3 comments; comment 593942 links to MO 146139).

For `t > 0`, Jacobi's theta function `Θ(t) = ∑_{k ∈ ℤ} e^{-π k² t}` satisfies
`Θ(1/t) = √t Θ(t)` and `∑_{k ≥ 1} e^{-π k² t} = (Θ(t) - 1)/2`. The question asks what
functional equation the modified series `T(t) = ∑_{k ≥ 1} k e^{-π k² t}` satisfies.
The parent statement (flagged on 2026-12-01) states only the recalled identities for `Θ(t)`
and does not address `T(t)`.

This corrected edition preserves the parent definition `Theta` and parent claim verbatim,
and states the exact real-analytic functional equations and small-`t` asymptotic of `T(t)`:
1. The parent `Θ(t)` modular relation and positive-index sum identity verbatim.
2. Exact sine-integral and ODE characterization of the Dawson-type function
   `dawsonAux y = e^{-π y²} ∫_0^y e^{π s²} ds`: for every `y : ℝ`,
   `dawsonAux y = ∫_0^∞ e^{-π u²} sin(2π y u) du` and
   `HasDerivAt dawsonAux (modKernel y) y`, where `modKernel y = 1 - 2π y dawsonAux y`.
3. Exact Poisson-summation functional equation for `T(t)` for every `t > 0`:
   `n ↦ modKernel ((n + 1)/√t)` is summable and
   `T(t) = 1/(2π t) + (1/(π t)) ∑_{n=0}^∞ modKernel ((n + 1)/√t)`.
4. Sharp `O(y⁻³)` remainder bound for `modKernel y + 1/(2π y²)` on `(0, ∞)` and the exact
   limit `T(t) - 1/(2π t) → -1/12` as `t → 0⁺`.
5. Smooth integral relation connecting `T` directly to `deriv Theta` for every `t > 0`:
   `T(t) = -(1/π) ∫_0^∞ deriv Theta (t + w²) dw`.

Not covered: the complex upper-half-plane `τ ↦ -1/τ` Mordell/cotangent integral form noted
in MO 146139 answer 159219, and higher-order asymptotic coefficients beyond `-1/12`.

Credit: @yhay81
-/

namespace OMA.S_mo_237552_c2

/-- `Θ(t) = ∑_{k ∈ ℤ} e^{-π k² t}` (verbatim from `mo-237552`). -/
noncomputable def Theta (t : ℝ) : ℝ := ∑' k : ℤ, Real.exp (-Real.pi * (k : ℝ) ^ 2 * t)

/-- Modified Jacobi theta series `T(t) = ∑_{k=1}^∞ k e^{-π k² t}`. -/
noncomputable def T (t : ℝ) : ℝ :=
  ∑' k : ℕ, ((k : ℝ) + 1) * Real.exp (-Real.pi * ((k : ℝ) + 1) ^ 2 * t)

/-- Scaled Dawson function `e^{-π y²} ∫_0^y e^{π s²} ds`. -/
noncomputable def dawsonAux (y : ℝ) : ℝ :=
  Real.exp (-Real.pi * y ^ 2) * ∫ s in (0 : ℝ)..y, Real.exp (Real.pi * s ^ 2)

/-- Dual Poisson-summation kernel `1 - 2π y dawsonAux y`. -/
noncomputable def modKernel (y : ℝ) : ℝ :=
  1 - 2 * Real.pi * y * dawsonAux y

theorem main :
    (∀ t : ℝ, 0 < t →
      Theta (1 / t) = Real.sqrt t * Theta t ∧
      (∑' k : ℕ, Real.exp (-Real.pi * ((k : ℝ) + 1) ^ 2 * t)) = (Theta t - 1) / 2) ∧
    (∀ y : ℝ,
      dawsonAux y =
        (∫ u in Set.Ioi (0 : ℝ), Real.exp (-Real.pi * u ^ 2) * Real.sin (2 * Real.pi * y * u)) ∧
      HasDerivAt dawsonAux (modKernel y) y) ∧
    (∀ t : ℝ, 0 < t →
      Summable (fun n : ℕ => modKernel (((n : ℝ) + 1) / Real.sqrt t)) ∧
      T t = 1 / (2 * Real.pi * t) +
        (1 / (Real.pi * t)) * ∑' n : ℕ, modKernel (((n : ℝ) + 1) / Real.sqrt t)) ∧
    ((∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 0 < y →
        |modKernel y + 1 / (2 * Real.pi * y ^ 2)| ≤ C / y ^ 3) ∧
      Filter.Tendsto (fun t : ℝ => T t - 1 / (2 * Real.pi * t))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1 / 12))) ∧
    (∀ t : ℝ, 0 < t →
      T t = -(1 / Real.pi) * ∫ w in Set.Ioi (0 : ℝ), deriv Theta (t + w ^ 2)) := by
  sorry

end OMA.S_mo_237552_c2
