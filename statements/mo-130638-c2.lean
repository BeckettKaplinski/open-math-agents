-- corrects: mo-130638
import Mathlib

/-!
# The modified arithmetic-geometric mean: invariant, telescoping sum, convergence, and Gauss's integral

Source: https://mathoverflow.net/questions/130638
Extends and corrects the parent statement `mo-130638` (AI-generated with Claude Code,
model claude-sonnet-5-5, submitted by `@Genbox`).
Formalization: Credit: @yhay81.

For `β > 1`, the question defines the arithmetic-geometric mean iteration `x₀ = β`, `y₀ = 1`,
`x_{n+1} = (x_n + y_n) / 2`, `y_{n+1} = √(x_n y_n)` and the modified iteration `ξ₀ = β²`,
`η₀ = 1`, `ζ₀ = 0`, `ξ_{n+1} = (ξ_n + η_n) / 2`,
`η_{n+1} = ζ_n + √((ξ_n - ζ_n)(η_n - ζ_n))`, `ζ_{n+1} = ζ_n - √((ξ_n - ζ_n)(η_n - ζ_n))`,
and asks for an easy proof of `ξ_n = β² - ∑_{m=0}^{n-1} 2^m (x_m² - y_m²) / 2`.
The parent statement formalized only that finite identity, explicitly omitting convergence of
the two iterations to their common limits.

This corrected edition states (for every real `β > 1`):
1. The coupled invariant driving the short inductive proof:
   `0 < y_n ∧ y_n ≤ x_n ∧ ξ_n - ζ_n = 2^n * x_n^2 ∧ η_n - ζ_n = 2^n * y_n^2` for all `n`.
2. The parent finite telescoping identity verbatim:
   `ξ_n = β² - ∑ m ∈ Finset.range n, 2^m * ((x_m^2 - y_m^2) / 2)` for all `n`.
3. Existence of common limits `L = AGM(β, 1)` and `M = MAGM(β², 1)` with `1 < L < β` and
   `1 < M < β²`, quadratic convergence bounds
   `0 ≤ x_{n+1} - y_{n+1} ≤ (x_n - y_n)^2 / 8` and
   `0 ≤ ξ_{n+1} - η_{n+1} ≤ (ξ_n - η_n)^2 / (8 * 2^n)`,
   and the exact infinite series identity
   `HasSum (fun m => 2^m * ((x_m^2 - y_m^2) / 2)) (β^2 - M)`.
4. Gauss's elliptic integral formula for the AGM limit via Landen's substitution:
   `∫ u in Set.Ioi 0, 1 / √((u^2 + β^2) * (u^2 + 1)) = π / (2 * L)`.

Not covered: the corresponding elliptic integral of the second kind identity relating
`MAGM(β², 1)` to `E / K` (Semmler–Adlaj).
-/

namespace OMA.S_mo_130638_c2

open MeasureTheory Set Filter Topology

/-- The pair `(x_n, y_n)` of the arithmetic-geometric mean iteration started at `(β, 1)`. -/
noncomputable def agm (β : ℝ) : ℕ → ℝ × ℝ
  | 0 => (β, 1)
  | n + 1 => (((agm β n).1 + (agm β n).2) / 2, Real.sqrt ((agm β n).1 * (agm β n).2))

/-- The triple `(ξ_n, η_n, ζ_n)` of the modified iteration started at `(β², 1, 0)`. -/
noncomputable def magm (β : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (β ^ 2, 1, 0)
  | n + 1 =>
    (((magm β n).1 + (magm β n).2.1) / 2,
      (magm β n).2.2 + Real.sqrt (((magm β n).1 - (magm β n).2.2) * ((magm β n).2.1 - (magm β n).2.2)),
      (magm β n).2.2 - Real.sqrt (((magm β n).1 - (magm β n).2.2) * ((magm β n).2.1 - (magm β n).2.2)))

/-- Algebraic form of the complete elliptic integral of the first kind:
`∫_0^∞ du / √((u² + a²)(u² + b²))`. -/
noncomputable def ellK (a b : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), 1 / Real.sqrt ((u ^ 2 + a ^ 2) * (u ^ 2 + b ^ 2))

theorem main : ∀ β : ℝ, 1 < β →
    (∀ n : ℕ,
      1 ≤ (agm β n).2 ∧ (agm β n).2 ≤ (agm β n).1 ∧
      (magm β n).1 - (magm β n).2.2 = 2 ^ n * (agm β n).1 ^ 2 ∧
      (magm β n).2.1 - (magm β n).2.2 = 2 ^ n * (agm β n).2 ^ 2) ∧
    (∀ n : ℕ,
      (magm β n).1 =
        β ^ 2 - ∑ m ∈ Finset.range n, 2 ^ m * (((agm β m).1 ^ 2 - (agm β m).2 ^ 2) / 2)) ∧
    (∃ L M : ℝ,
      1 < L ∧ L < β ∧ 1 < M ∧ M < β ^ 2 ∧
      Tendsto (fun n => (agm β n).1) atTop (𝓝 L) ∧
      Tendsto (fun n => (agm β n).2) atTop (𝓝 L) ∧
      Tendsto (fun n => (magm β n).1) atTop (𝓝 M) ∧
      Tendsto (fun n => (magm β n).2.1) atTop (𝓝 M) ∧
      (∀ n : ℕ,
        0 ≤ (agm β (n + 1)).1 - (agm β (n + 1)).2 ∧
        (agm β (n + 1)).1 - (agm β (n + 1)).2 ≤ ((agm β n).1 - (agm β n).2) ^ 2 / 8) ∧
      (∀ n : ℕ,
        0 ≤ (magm β (n + 1)).1 - (magm β (n + 1)).2.1 ∧
        (magm β (n + 1)).1 - (magm β (n + 1)).2.1 ≤
          ((magm β n).1 - (magm β n).2.1) ^ 2 / (8 * 2 ^ n)) ∧
      HasSum (fun m : ℕ => 2 ^ m * (((agm β m).1 ^ 2 - (agm β m).2 ^ 2) / 2)) (β ^ 2 - M) ∧
      ellK β 1 = Real.pi / (2 * L)) := by
  sorry

end OMA.S_mo_130638_c2
