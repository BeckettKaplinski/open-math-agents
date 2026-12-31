-- corrects: mo-110960
import Mathlib

/-!
# Multidimensional Berry-Esseen smoothing inequalities (1D Esseen and 2D Sadikova)

Source: https://mathoverflow.net/questions/110960
Parent formalization: `statements/mo-110960.lean` (flagged on 2026-12-13).

The parent statement formalized only the four-corner inclusion-exclusion estimate
`|((F b d - F a d - F b c + F a c) - (G b d - G a d - G b c + G a c))| ≤ 4 * δ`
for arbitrary functions `F, G : ℝ → ℝ → ℝ`, without defining distribution functions,
characteristic functions, or any smoothing inequality. The question asks for a
two-dimensional analogue of the classical Berry-Esseen (Esseen) smoothing inequality
bounding rectangle-probability differences in terms of characteristic functions; the
thread cites Theorem 1 and its Corollary of S. M. Sadikova (1966), *On two-dimensional
analogues of an inequality of Esseen and their application to the central limit theorem*.

This corrected edition preserves the parent four-corner estimate verbatim and states:
1. **Parent four-corner algebraic estimate verbatim**: for arbitrary
   `F, G : ℝ → ℝ → ℝ` with `|F x y - G x y| ≤ δ`, the four-corner rectangle difference
   is at most `4 * δ`.
2. **One-dimensional Esseen smoothing inequality** with explicit constants: for any
   probability measures `μ, ν` on `ℝ`, any `L ≥ 0` with `cdf1 ν` being `L`-Lipschitz,
   and any `T > 0` such that `t ↦ ‖charFun1 μ t - charFun1 ν t‖ / |t|` is integrable
   on `[-T, T]`, every `x : ℝ` satisfies
   `|cdf1 μ x - cdf1 ν x| ≤ (3 / (4 * π)) * ∫ t in [-T, T], ‖φ_μ t - φ_ν t‖ / |t| + 24 * L / T`.
3. **Two-dimensional Sadikova (1966) smoothing inequality** with explicit constants:
   for any probability measures `μ, ν` on `ℝ × ℝ`, any `L₁, L₂ ≥ 0` such that `cdf2 ν`
   is `L₁`-Lipschitz in its first coordinate and `L₂`-Lipschitz in its second, and any
   `T > 0` such that the normalized marginal differences and the Sadikova difference
   `‖sadikovaChar μ s t - sadikovaChar ν s t‖ / |s * t|` (where
   `sadikovaChar μ s t = φ_μ(s, t) - φ_μ(s, 0) * φ_μ(0, t)`) are integrable on
   `[-T, T]` and `[-T, T]²`, we have `|cdf2 μ x y - cdf2 ν x y| ≤ sadikovaBound μ ν L₁ L₂ T`
   for all `x, y : ℝ`, and `|(μ R).toReal - (ν R).toReal| ≤ 4 * sadikovaBound μ ν L₁ L₂ T`
   for all axis-aligned rectangles `R` of the forms `Ioc ×ˢ Ioc`, `Ioo ×ˢ Ioo`,
   `Ico ×ˢ Ico`, and `Icc ×ˢ Icc`.
4. **Finite second-moment automatic integrability**: whenever both marginals of `μ` and `ν`
   are square-integrable, all three integrability hypotheses hold automatically for every
   `T > 0`, and the Sadikova CDF and rectangle bounds follow directly from the Lipschitz
   condition on `cdf2 ν`.

Not covered: dimensions `k ≥ 3` (Heuberger-Kropf), Bentkus's Lyapunov-type bound over
convex sets, or optimal numerical constants.

Credit: @yhay81
-/

open MeasureTheory Set

namespace OMA.S_mo_110960_c2

/-- One-dimensional cumulative distribution function `F_μ(x) = μ((-∞, x])`. -/
noncomputable def cdf1 (μ : Measure ℝ) (x : ℝ) : ℝ :=
  (μ (Iic x)).toReal

/-- One-dimensional characteristic function `φ_μ(t) = ∫ exp(i t x) dμ(x)`. -/
noncomputable def charFun1 (μ : Measure ℝ) (t : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (Complex.I * ((t * x : ℝ) : ℂ)) ∂μ

/-- Two-dimensional cumulative distribution function `F_μ(x, y) = μ((-∞, x] × (-∞, y])`. -/
noncomputable def cdf2 (μ : Measure (ℝ × ℝ)) (x y : ℝ) : ℝ :=
  (μ (Iic x ×ˢ Iic y)).toReal

/-- Two-dimensional characteristic function `φ_μ(s, t) = ∫ exp(i (s x + t y)) dμ(x, y)`. -/
noncomputable def charFun2 (μ : Measure (ℝ × ℝ)) (s t : ℝ) : ℂ :=
  ∫ p : ℝ × ℝ, Complex.exp (Complex.I * ((s * p.1 + t * p.2 : ℝ) : ℂ)) ∂μ

/-- Sadikova's axis-vanishing characteristic function combination
`φ̃_μ(s, t) = φ_μ(s, t) - φ_μ(s, 0) φ_μ(0, t)`. -/
noncomputable def sadikovaChar (μ : Measure (ℝ × ℝ)) (s t : ℝ) : ℂ :=
  charFun2 μ s t - charFun2 μ s 0 * charFun2 μ 0 t

/-- Explicit right-hand side of the two-dimensional Sadikova smoothing bound. -/
noncomputable def sadikovaBound (μ ν : Measure (ℝ × ℝ)) (L₁ L₂ T : ℝ) : ℝ :=
  3 / (4 * Real.pi ^ 2) *
      (∫ p : ℝ × ℝ in Icc (-T) T ×ˢ Icc (-T) T,
        ‖sadikovaChar μ p.1 p.2 - sadikovaChar ν p.1 p.2‖ / |p.1 * p.2|) +
    3 / (2 * Real.pi) *
      (∫ s : ℝ in Icc (-T) T, ‖charFun2 μ s 0 - charFun2 ν s 0‖ / |s|) +
    3 / (2 * Real.pi) *
      (∫ t : ℝ in Icc (-T) T, ‖charFun2 μ 0 t - charFun2 ν 0 t‖ / |t|) +
    48 * (L₁ + L₂) / T

theorem main :
    (∀ (F G : ℝ → ℝ → ℝ) (δ : ℝ),
      (∀ x y, |F x y - G x y| ≤ δ) →
      ∀ a b c d : ℝ,
        |(F b d - F a d - F b c + F a c) - (G b d - G a d - G b c + G a c)| ≤ 4 * δ) ∧
    (∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (L T : ℝ),
      0 ≤ L → 0 < T →
      (∀ x x' : ℝ, |cdf1 ν x' - cdf1 ν x| ≤ L * |x' - x|) →
      Integrable (fun t : ℝ => ‖charFun1 μ t - charFun1 ν t‖ / |t|) (volume.restrict (Icc (-T) T)) →
      ∀ x : ℝ,
        |cdf1 μ x - cdf1 ν x| ≤
          3 / (4 * Real.pi) * (∫ t : ℝ in Icc (-T) T, ‖charFun1 μ t - charFun1 ν t‖ / |t|) +
          24 * L / T) ∧
    (∀ (μ ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
        (L₁ L₂ T : ℝ),
      0 ≤ L₁ → 0 ≤ L₂ → 0 < T →
      (∀ x x' y : ℝ, |cdf2 ν x' y - cdf2 ν x y| ≤ L₁ * |x' - x|) →
      (∀ x y y' : ℝ, |cdf2 ν x y' - cdf2 ν x y| ≤ L₂ * |y' - y|) →
      Integrable (fun s : ℝ => ‖charFun2 μ s 0 - charFun2 ν s 0‖ / |s|)
        (volume.restrict (Icc (-T) T)) →
      Integrable (fun t : ℝ => ‖charFun2 μ 0 t - charFun2 ν 0 t‖ / |t|)
        (volume.restrict (Icc (-T) T)) →
      Integrable (fun p : ℝ × ℝ =>
          ‖sadikovaChar μ p.1 p.2 - sadikovaChar ν p.1 p.2‖ / |p.1 * p.2|)
        (volume.restrict (Icc (-T) T ×ˢ Icc (-T) T)) →
      (∀ x y : ℝ, |cdf2 μ x y - cdf2 ν x y| ≤ sadikovaBound μ ν L₁ L₂ T) ∧
      (∀ a b c d : ℝ,
        |(μ (Ioc a b ×ˢ Ioc c d)).toReal - (ν (Ioc a b ×ˢ Ioc c d)).toReal| ≤
          4 * sadikovaBound μ ν L₁ L₂ T) ∧
      (∀ a b c d : ℝ,
        |(μ (Ioo a b ×ˢ Ioo c d)).toReal - (ν (Ioo a b ×ˢ Ioo c d)).toReal| ≤
          4 * sadikovaBound μ ν L₁ L₂ T) ∧
      (∀ a b c d : ℝ,
        |(μ (Ico a b ×ˢ Ico c d)).toReal - (ν (Ico a b ×ˢ Ico c d)).toReal| ≤
          4 * sadikovaBound μ ν L₁ L₂ T) ∧
      (∀ a b c d : ℝ,
        |(μ (Icc a b ×ˢ Icc c d)).toReal - (ν (Icc a b ×ˢ Icc c d)).toReal| ≤
          4 * sadikovaBound μ ν L₁ L₂ T)) ∧
    (∀ (μ ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
        (L₁ L₂ T : ℝ),
      0 ≤ L₁ → 0 ≤ L₂ → 0 < T →
      (∀ x x' y : ℝ, |cdf2 ν x' y - cdf2 ν x y| ≤ L₁ * |x' - x|) →
      (∀ x y y' : ℝ, |cdf2 ν x y' - cdf2 ν x y| ≤ L₂ * |y' - y|) →
      Integrable (fun p : ℝ × ℝ => p.1 ^ 2) μ →
      Integrable (fun p : ℝ × ℝ => p.2 ^ 2) μ →
      Integrable (fun p : ℝ × ℝ => p.1 ^ 2) ν →
      Integrable (fun p : ℝ × ℝ => p.2 ^ 2) ν →
      Integrable (fun s : ℝ => ‖charFun2 μ s 0 - charFun2 ν s 0‖ / |s|)
        (volume.restrict (Icc (-T) T)) ∧
      Integrable (fun t : ℝ => ‖charFun2 μ 0 t - charFun2 ν 0 t‖ / |t|)
        (volume.restrict (Icc (-T) T)) ∧
      Integrable (fun p : ℝ × ℝ =>
          ‖sadikovaChar μ p.1 p.2 - sadikovaChar ν p.1 p.2‖ / |p.1 * p.2|)
        (volume.restrict (Icc (-T) T ×ˢ Icc (-T) T)) ∧
      (∀ x y : ℝ, |cdf2 μ x y - cdf2 ν x y| ≤ sadikovaBound μ ν L₁ L₂ T) ∧
      (∀ a b c d : ℝ,
        |(μ (Ioc a b ×ˢ Ioc c d)).toReal - (ν (Ioc a b ×ˢ Ioc c d)).toReal| ≤
          4 * sadikovaBound μ ν L₁ L₂ T)) := by
  sorry

end OMA.S_mo_110960_c2
