-- corrects: arxiv-2309.07879
import Mathlib

/-!
# Convergence rate and phase transition of the Silver Stepsize Schedule

Source: https://arxiv.org/abs/2309.07879
Jason M. Altschuler and Pablo A. Parrilo, *Acceleration by Stepsize Hedging I:
Multi-Step Descent and the Silver Stepsize Schedule*.
Parent formalization: `statements/arxiv-2309.07879.lean`.

The parent statement (flagged on 2026-12-13) formalized only Corollary 4.4
(the scalar inequality `rate κ (i + 1) ≤ (rate κ i)^2`), omitting the main
convergence theorem (Theorem 1), the Silver Stepsize Schedule itself, and the
two-sided acceleration-to-saturation phase transition bounds (Theorem 4.1).

This corrected edition preserves the parent definitions and Corollary 4.4
verbatim and states:
1. **Parent Corollary 4.4 verbatim**: for all `κ ≥ 1` and `i : ℕ`,
   `rate κ (i + 1) ≤ (rate κ i) ^ 2`.
2. **Basic properties of the normalized and Silver stepsizes** (Lemmas 3.1 and 3.2):
   length `2^i`, monotonicity of `silver κ i` in `[1/κ, 1]` (strictly `< 1` for
   `κ > 1`), `silverY κ (i + 1) < silver κ (i + 1)` for `κ > 1`, and stepsize
   bounds `1 ≤ α ≤ (1 + κ) / 2` for every entry `α` of `silverSched κ i`.
3. **Main Theorem 1 (multi-step descent on any real inner product space `E`)**:
   for every `κ ≥ 1`, every dyadic horizon `n = 2^i`, every real inner product
   space `E`, every `κ`-conditioned function `f : E → ℝ` with gradient `g : E → E`
   and critical point `xstar : E` (meaning `g xstar = 0` and
   `½ ‖v‖² ≤ f (x + v) - f x - ⟪v, g x⟫ ≤ (κ / 2) ‖v‖²` for all `x, v : E`),
   `xstar` is the unique minimizer of `f` and running gradient descent with
   stepsizes `α / κ` for `α ∈ silverSched κ i` satisfies
   `‖x_n - xstar‖² ≤ rate κ i * ‖x₀ - xstar‖²` for every initialization `x₀ : E`.
   (Proved via recursive gluing of non-negative co-coercivity certificates with
   an exact vector invariant that works for all `κ > 1` without invoking the
   paper's Section 3.3 Remark and Appendix B claim `a₂ = κ / (κ - 1)`, where the schedule actually uses
   `a₂ = ψ(y₂)`.)
4. **Two-sided phase transition bounds (Theorem 4.1)**: for every `κ ≥ 3`,
   setting `ρ = 1 + √2`, `iStar = ⌊log (κ / 3) / log ρ⌋₊`, and `nStar = 2 ^ iStar`:
   - Acceleration regime (`i ≤ iStar`):
     `exp (-8 ρ^i / κ) ≤ rate κ i ≤ exp (-ρ^i / κ)`.
   - Saturation regime (`i > iStar`, `n = 2^i`):
     `exp (-8 n / nStar) ≤ rate κ i ≤ exp (-(n / nStar) / (3 ρ))`.
5. **Iteration-complexity corollary**: for every `κ ≥ 3`, `ε ∈ (0, 1)`, and
   `i > iStar` with `2^i / nStar ≥ 3 ρ log (1 / ε)`, we have `rate κ i ≤ ε`,
   and hence `‖x_{2^i} - xstar‖² ≤ ε ‖x₀ - xstar‖²`.

Not covered: non-power-of-two horizons, general non-strongly-convex objectives,
or optimality lower bounds against arbitrary stepsize schedules.

Credit: @yhay81
-/

open scoped RealInnerProductSpace

namespace OMA.S_arxiv_2309_07879_c2

/-- Parent update map sending `z_{n/2}` to `z_n`. -/
noncomputable def nextSilver (z : ℝ) : ℝ :=
  z * (1 - z + Real.sqrt (1 + (1 - z) ^ 2))

/-- Parent normalized Silver sequence `z_{2^i}`, initialized at `z₁ = 1 / κ`. -/
noncomputable def silver (κ : ℝ) : ℕ → ℝ
  | 0 => 1 / κ
  | i + 1 => nextSilver (silver κ i)

/-- Companion normalized Silver sequence `y_{2^i}` (`y₁ = 1 / κ`,
`y_{2n} = z_n / ((1 - z_n) + √(1 + (1 - z_n)²))`). -/
noncomputable def silverY (κ : ℝ) : ℕ → ℝ
  | 0 => 1 / κ
  | i + 1 =>
    let z := silver κ i
    let ξ := 1 - z
    z / (ξ + Real.sqrt (1 + ξ ^ 2))

/-- Möbius map `ψ(t) = (1 + κ t) / (1 + t)` converting normalized stepsizes to Silver stepsizes. -/
noncomputable def psi (κ t : ℝ) : ℝ := (1 + κ * t) / (1 + t)

/-- The Silver Stepsize Schedule `h^{(2^i)}` of length `2^i` (scaled for `m = 1/κ, M = 1`).
For a `1`-strongly convex, `κ`-smooth objective, step `t` uses stepsize `h^{(2^i)}_t / κ`. -/
noncomputable def silverSched (κ : ℝ) : ℕ → List ℝ
  | 0 => [psi κ (1 / κ)]
  | i + 1 =>
    let prev := (silverSched κ i).dropLast
    prev ++ [psi κ (silverY κ (i + 1))] ++ prev ++ [psi κ (silver κ (i + 1))]

/-- Parent `2^i`-step Silver Convergence Rate `τ_{2^i} = ((1 - z_{2^i}) / (1 + z_{2^i}))²`. -/
noncomputable def rate (κ : ℝ) (i : ℕ) : ℝ :=
  ((1 - silver κ i) / (1 + silver κ i)) ^ 2

/-- Gradient descent iterate obtained by applying stepsizes `s` sequentially from `x₀`. -/
noncomputable def gdRun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : List ℝ) (g : E → E) (x₀ : E) : E :=
  s.foldl (fun x η => x - η • g x) x₀

/-- A function `f : E → ℝ` is `κ`-conditioned with gradient `g` if it is `1`-strongly
convex and `κ`-smooth (`½ ‖v‖² ≤ f (x + v) - f x - ⟪v, g x⟫ ≤ (κ / 2) ‖v‖²`). -/
def IsKappaConditioned {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (κ : ℝ) (f : E → ℝ) (g : E → E) : Prop :=
  ∀ x v : E,
    (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ f (x + v) - f x - inner ℝ v (g x) ∧
    f (x + v) - f x - inner ℝ v (g x) ≤ (κ / 2) * ‖v‖ ^ 2

theorem main :
    (∀ κ : ℝ, 1 ≤ κ → ∀ i : ℕ, rate κ (i + 1) ≤ (rate κ i) ^ 2) ∧
    (∀ κ : ℝ, 1 ≤ κ → ∀ i : ℕ,
      (silverSched κ i).length = 2 ^ i ∧
      1 / κ ≤ silver κ i ∧ silver κ i ≤ 1 ∧ silver κ i ≤ silver κ (i + 1) ∧
      (1 < κ → silver κ i < 1 ∧ silverY κ (i + 1) < silver κ (i + 1)) ∧
      (∀ α ∈ silverSched κ i, 1 ≤ α ∧ α ≤ (1 + κ) / 2)) ∧
    (∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (κ : ℝ) (i : ℕ) (f : E → ℝ) (g : E → E) (xstar x₀ : E),
      1 ≤ κ → IsKappaConditioned κ f g → g xstar = 0 →
      (∀ x : E, f xstar ≤ f x ∧ (f x = f xstar → x = xstar)) ∧
      ‖gdRun ((silverSched κ i).map (fun α => α / κ)) g x₀ - xstar‖ ^ 2 ≤
        rate κ i * ‖x₀ - xstar‖ ^ 2) ∧
    (∀ κ : ℝ, 3 ≤ κ →
      let ρ : ℝ := 1 + Real.sqrt 2;
      let iStar : ℕ := ⌊Real.log (κ / 3) / Real.log ρ⌋₊;
      let nStar : ℕ := 2 ^ iStar;
      (∀ i : ℕ, i ≤ iStar →
        Real.exp (-8 * ρ ^ i / κ) ≤ rate κ i ∧
        rate κ i ≤ Real.exp (-ρ ^ i / κ)) ∧
      (∀ i : ℕ, iStar < i →
        Real.exp (-8 * (((2 ^ i : ℕ) : ℝ) / (nStar : ℝ))) ≤ rate κ i ∧
        rate κ i ≤ Real.exp (-(((2 ^ i : ℕ) : ℝ) / (nStar : ℝ)) / (3 * ρ))) ∧
      (∀ (ε : ℝ) (i : ℕ), 0 < ε → ε < 1 → iStar < i →
        3 * ρ * Real.log (1 / ε) ≤ ((2 ^ i : ℕ) : ℝ) / (nStar : ℝ) →
        rate κ i ≤ ε)) := by
  sorry

end OMA.S_arxiv_2309_07879_c2
