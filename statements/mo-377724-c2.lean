-- corrects: mo-377724
import Mathlib

/-! # Gradient flows preserving log-concavity must have quadratic potentials
Source: https://mathoverflow.net/questions/377724

This corrects `mo-377724`, which formalized only a single one-dimensional counterexample
(`d = 1`, `f(x) = x^4 / 4`, standard Gaussian start, time `t = 1/2`), whereas the question
(score 6, 1 answer (id 512981, score 1, not accepted), 2 comments) asks in general dimension
`d` under what conditions on a `C^2` potential `f : ℝ^d → ℝ` its gradient flow
`x' = -∇f(x)`, `x(0) = x_0` sends a strongly log-concave initial law `μ_0` (density
`p_0(x) = exp(-U(x))` with `U ∈ C^2` and `Hess U ⪰ c I_d`, `c > 0`) to a log-concave law
`μ_t = (X_t)_# μ_0`.

As noted in MO answer 512981 (citing Kolesnikov, *On Diffusion Semigroups Preserving the
Log-Concavity*), for deterministic gradient flows preservation forces `∇f` to be affine, i.e.,
`f` quadratic. Answer 512981 remarks that whether restricting to strongly log-concave starts
makes a difference is not immediate.

What is stated here for every dimension `d : ℕ` (on `EuclideanSpace ℝ (Fin d)`):
1. Every unit-covariance Gaussian `gaussianMeasure a` (`N(a, I_d)`) has a `1`-strongly
   log-concave density.
2. For every quadratic potential `f(x) = c_0 + ⟨b, x⟩ + (1/2) ⟨L x, x⟩` (with `L` symmetric
   continuous linear, not required to be positive semidefinite), there exists a global flow `X`
   satisfying `IsForwardGradFlow f T X` for every `T > 0`, and for every `t : ℝ` the map `X t`
   preserves Borell log-concavity of every measure `ν` and sends every `c`-strongly log-concave
   density to a `c'`-strongly log-concave density for some `c' > 0`.
3. For every `C^2` potential `f`, every `T > 0`, and every forward `C^1` gradient flow `X` of
   `f` on `[0, T)` (with `X t` injective and nonsingular Jacobian for `t ∈ [0, T)`):
   - `f` is quadratic if and only if for every `t ∈ (0, T)`, every `c > 0`, and every
     `c`-strongly log-concave density `p`, the pushforward `(X t)_# (p dx)` is a Borell
     log-concave measure.
   - Indeed, even requiring Borell log-concavity of `(X t)_# N(a, I_d)` for all `a ∈ ℝ^d` and
     all `t ∈ (0, T)` already forces `f` to be quadratic (settling the strong log-concavity
     question in MO answer 512981 for deterministic gradient flows).

Not stated: stochastic diffusion semigroups with nonzero diffusion, or general Riemannian
manifolds.

Credit: @yhay81
-/
namespace OMA.S_mo_377724_c2

open scoped Pointwise

/-- Borell's notion of a log-concave measure on `ℝ^d`. -/
def IsLogConcaveMeasure {d : ℕ}
    (ν : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ A B : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A → MeasurableSet B →
    ∀ θ : ℝ, 0 < θ → θ < 1 →
      ν A ^ (1 - θ) * ν B ^ θ ≤ ν ((1 - θ) • A + θ • B)

/-- A probability density `p(x) = exp(-U(x))` on `ℝ^d` that is `c`-strongly log-concave
(`c > 0`, `U ∈ C^2`, and `Hess U(x) ⪰ c I_d` everywhere). -/
def IsStronglyLogConcaveDensity {d : ℕ} (c : ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < c ∧ ∃ U : EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiff ℝ 2 U ∧
    (∀ x, p x = Real.exp (-U x)) ∧
    (∀ x v, c * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v) ∧
    MeasureTheory.Integrable p ∧
    ∫ x, p x = 1

/-- The unit-covariance Gaussian probability measure `N(a, I_d)` on `ℝ^d`. -/
noncomputable def gaussianMeasure {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) :
    MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)) :=
  MeasureTheory.volume.withDensity (fun x =>
    ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 2) * ‖x - a‖ ^ 2)))

/-- A real-valued quadratic function `f(x) = c_0 + ⟨b, x⟩ + (1/2) ⟨L x, x⟩` on `ℝ^d`
with `L` symmetric continuous linear (equivalently, `∇f` is affine). -/
def IsQuadratic {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ (c0 : ℝ) (b : EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
    (∀ x y, inner ℝ (L x) y = inner ℝ x (L y)) ∧
    ∀ x, f x = c0 + inner ℝ b x + (1 / 2) * inner ℝ (L x) x

/-- A forward `C^1` gradient flow `X` of `f` on `[0, T)` (`T > 0`):
`X 0 = id`, each `X t` is `C^1`, injective, and has nonsingular Jacobian, and
`t ↦ X t x` solves `x'(t) = -∇f(x(t))` on `[0, T)`. -/
def IsForwardGradFlow {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 < T ∧
  (∀ x, X 0 x = x) ∧
  (∀ t ∈ Set.Ico 0 T, ContDiff ℝ 1 (X t)) ∧
  (∀ t ∈ Set.Ico 0 T, Function.Injective (X t)) ∧
  (∀ t ∈ Set.Ico 0 T, ∀ x, (fderiv ℝ (X t) x).toLinearMap.det ≠ 0) ∧
  (∀ x, ∀ t ∈ Set.Ioo 0 T, HasDerivAt (fun s => X s x) (-gradient f (X t x)) t) ∧
  (∀ x, HasDerivWithinAt (fun s => X s x) (-gradient f x) (Set.Ico 0 T) 0)

/-- Complete characterization of `C^2` potentials on `ℝ^d` whose gradient flow preserves
log-concavity of strongly log-concave initial laws: they are precisely the quadratic
potentials (even if only unit-covariance Gaussian starts are tested). -/
theorem main :
    (∀ (d : ℕ) (a : EuclideanSpace ℝ (Fin d)),
      ∃ p : EuclideanSpace ℝ (Fin d) → ℝ,
        IsStronglyLogConcaveDensity 1 p ∧
        gaussianMeasure a =
          MeasureTheory.volume.withDensity (fun x => ENNReal.ofReal (p x))) ∧
    (∀ (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ),
      ContDiff ℝ 2 f →
      (IsQuadratic f →
        ∃ X : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
          (∀ T : ℝ, 0 < T → IsForwardGradFlow f T X) ∧
          (∀ t : ℝ, ∀ ν : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)),
            IsLogConcaveMeasure ν →
            IsLogConcaveMeasure (MeasureTheory.Measure.map (X t) ν)) ∧
          (∀ t : ℝ, ∀ c : ℝ, ∀ p : EuclideanSpace ℝ (Fin d) → ℝ,
            IsStronglyLogConcaveDensity c p →
            ∃ c' : ℝ, ∃ pt : EuclideanSpace ℝ (Fin d) → ℝ,
              IsStronglyLogConcaveDensity c' pt ∧
              MeasureTheory.Measure.map (X t)
                (MeasureTheory.volume.withDensity (fun x => ENNReal.ofReal (p x))) =
              MeasureTheory.volume.withDensity (fun y => ENNReal.ofReal (pt y)))) ∧
      (∀ (T : ℝ) (X : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        IsForwardGradFlow f T X →
        (IsQuadratic f ↔
          ∀ t ∈ Set.Ioo 0 T, ∀ c : ℝ, ∀ p : EuclideanSpace ℝ (Fin d) → ℝ,
            IsStronglyLogConcaveDensity c p →
            IsLogConcaveMeasure
              (MeasureTheory.Measure.map (X t)
                (MeasureTheory.volume.withDensity (fun x => ENNReal.ofReal (p x))))) ∧
        ((∀ t ∈ Set.Ioo 0 T, ∀ a : EuclideanSpace ℝ (Fin d),
            IsLogConcaveMeasure (MeasureTheory.Measure.map (X t) (gaussianMeasure a))) →
          IsQuadratic f))) := by
  sorry

end OMA.S_mo_377724_c2
