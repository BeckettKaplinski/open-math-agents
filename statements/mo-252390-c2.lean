-- corrects: mo-252390
import Mathlib

/-!
# Sensitivity of a function of independent random variables (data processing bounds)

Source: https://mathoverflow.net/questions/252390
Question body and comment 620982.
Extends and corrects the parent statement `mo-252390` (AI-generated with Codex,
submitted by `@Genbox`).
Formalization: Credit: @yhay81.

The question asks, for a deterministic function `g : ℝ^{n+m} → ℝ` of independent random
variables `X₁, ..., Xₙ` and deterministic parameters `z₁, ..., zₘ`, and a replacement random
variable `Yᵢ` (with the same support as `Xᵢ`), how a distribution distance
`D(law(g(X₁, ..., Xᵢ, ..., Xₙ, z)), law(g(X₁, ..., Yᵢ, ..., Xₙ, z)))` can be bounded in terms
of `D(law(Xᵢ), law(Yᵢ)) < ε`, inviting reasonable assumptions on the laws, `g`, and `D`.
Comment 620982 notes that `L¹` distance (twice total variation distance) contracts under this
operation.

This corrected statement retains the parent finite binary counterexample (showing that without
independence between `Yᵢ` and the remaining inputs `(Xⱼ)_{j ≠ i}`, even identical input laws
with identical support can yield output total variation distance `1/2` and output KL divergence
`⊤`) and states general data processing bounds when `X₁, ..., Xₙ` are mutually independent,
`Yᵢ` is independent of `(Xⱼ)_{j ≠ i}`, and `x ↦ g x z` is measurable:
1. Total variation distance `tvDist μ ν = sup_s |μ(s) - ν(s)|` satisfies
   `tvDist (law(g(X, z))) (law(g(X', z))) ≤ tvDist (law(Xᵢ)) (law(Yᵢ))`
   (in particular `< ε` whenever the input distance is `< ε`).
2. For any two probability distributions with densities `p, q ≥ 0` relative to a `σ`-finite
   measure `λ`, the `L¹` distance `∫ |p - q| dλ` equals `2 * tvDist`, so whenever the input and
   output laws admit densities w.r.t. `σ`-finite measures,
   `∫ |p_out - q_out| ≤ ∫ |p_in - q_in|`.
3. Kullback-Leibler divergence `InformationTheory.klDiv` satisfies
   `klDiv (law(g(X, z))) (law(g(X', z))) ≤ klDiv (law(Xᵢ)) (law(Yᵢ))` (allowing `⊤`).
4. Every Csiszar `f`-divergence `fDiv f μ ν = ∫ f(dμ/dν) dν` with `f : ℝ → ℝ` strongly
   measurable, convex on `[0, ∞)`, continuous within `[0, ∞)` at `0`, `law(Xᵢ) ≪ law(Yᵢ)`, and
   `f(d law(Xᵢ) / d law(Yᵢ))` integrable w.r.t. `law(Yᵢ)` satisfies
   `fDiv f (law(g(X, z))) (law(g(X', z))) ≤ fDiv f (law(Xᵢ)) (law(Yᵢ))`.
   (Taking `f(t) = (t - 1)^2` gives `χ²`-divergence and `f(t) = (√t - 1)^2` gives squared
   Hellinger distance.)
5. Sharpness: for every `n, m, i, z` and inputs `X, Y`, the coordinate projection
   `g x _ = x i` achieves equality simultaneously for `tvDist`, `klDiv`, and every `fDiv f`.
6. Parent binary counterexample (`outcomes`, `diff`) and its measure-theoretic lift on the
   uniform measure on `Fin 2 × Fin 2` with `Y₁ = X₂`, showing `law(X₁) = law(Y₁)` (hence
   identical support, `tvDist = 0`, `klDiv = 0`) while output `tvDist = 1/2` and output
   `klDiv = ⊤`.

Not covered: metrics without a data-processing inequality (such as Wasserstein distances under
Lipschitz assumptions on `g`), and `f`-divergence cases where `law(Xᵢ)` is not absolutely
continuous with respect to `law(Yᵢ)` or the integrand fails to be integrable. The bounds in
(1), (3), (4), and (5) do not require assuming identical supports, so they apply in particular
when `Xᵢ` and `Yᵢ` share the same support.
-/

namespace OMA.S_mo_252390_c2

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal

/-- Total variation distance `sup_s |μ(s) - ν(s)|` over measurable sets. -/
noncomputable def tvDist {α : Type*} [MeasurableSpace α] (μ ν : Measure α) : ℝ :=
  ⨆ s : {s : Set α // MeasurableSet s}, |(μ s.1).toReal - (ν s.1).toReal|

/-- Csiszar `f`-divergence `∫ f(dμ/dν) dν`. -/
noncomputable def fDiv {α : Type*} [MeasurableSpace α] (f : ℝ → ℝ) (μ ν : Measure α) : ℝ :=
  ∫ x, f (μ.rnDeriv ν x).toReal ∂ν

/-- Replace coordinate `i` of a family of real random variables `X` with `Y`. -/
def replaceCoord {n : ℕ} {Ω : Type} (X : Fin n → Ω → ℝ) (i : Fin n) (Y : Ω → ℝ)
    (ω : Ω) (j : Fin n) : ℝ :=
  if j = i then Y ω else X j ω

/-- Parent binary sample space from `mo-252390`. -/
def outcomes : Finset (Fin 2 × Fin 2) := Finset.univ

/-- Parent XOR indicator from `mo-252390`. -/
def diff (a b : Fin 2) : ℕ := if a = b then 0 else 1

/-- Uniform probability measure on `Fin 2 × Fin 2`. -/
noncomputable def unifPair : Measure (Fin 2 × Fin 2) :=
  ((4 : ℝ≥0∞)⁻¹) • Measure.count

/-- First coordinate as a real random variable on `Fin 2 × Fin 2`. -/
def binX₁ (ω : Fin 2 × Fin 2) : ℝ := ω.1.val

/-- Second coordinate as a real random variable on `Fin 2 × Fin 2`. -/
def binX₂ (ω : Fin 2 × Fin 2) : ℝ := ω.2.val

/-- Binary inequality indicator on `ℝ`. -/
noncomputable def binDiff (a b : ℝ) : ℝ := by
  classical
  exact if a = b then 0 else 1

theorem main :
    (∀ (n m : ℕ) (i : Fin n) (z : Fin m → ℝ) (Ω : Type) [MeasurableSpace Ω]
        (P : Measure Ω) [IsProbabilityMeasure P] (X : Fin n → Ω → ℝ) (Y : Ω → ℝ)
        (_hX : ∀ j, Measurable (X j)) (_hY : Measurable Y)
        (_hindX : iIndepFun X P)
        (_hindY : IndepFun Y (fun ω (j : {j : Fin n // j ≠ i}) => X j.1 ω) P)
        (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (_hg : Measurable (fun x => g x z)),
        tvDist (P.map (fun ω => g (fun j => X j ω) z)) (P.map (fun ω => g (replaceCoord X i Y ω) z)) ≤
          tvDist (P.map (X i)) (P.map Y) ∧
        klDiv (P.map (fun ω => g (fun j => X j ω) z)) (P.map (fun ω => g (replaceCoord X i Y ω) z)) ≤
          klDiv (P.map (X i)) (P.map Y) ∧
        (∀ (f : ℝ → ℝ) (_hf : StronglyMeasurable f) (_hf_cvx : ConvexOn ℝ (Ici 0) f)
            (_hf_cont : ContinuousWithinAt f (Ici 0) 0)
            (_hac : P.map (X i) ≪ P.map Y)
            (_hint : Integrable (fun x => f ((P.map (X i)).rnDeriv (P.map Y) x).toReal) (P.map Y)),
          fDiv f (P.map (fun ω => g (fun j => X j ω) z))
              (P.map (fun ω => g (replaceCoord X i Y ω) z)) ≤
            fDiv f (P.map (X i)) (P.map Y))) ∧
    (∀ (α : Type) [MeasurableSpace α] (lam : Measure α) [SigmaFinite lam] (p q : α → ℝ)
        (_hp0 : ∀ x, 0 ≤ p x) (_hq0 : ∀ x, 0 ≤ q x)
        (_hp : Integrable p lam) (_hq : Integrable q lam)
        (_hμ : IsProbabilityMeasure (lam.withDensity (fun x => ENNReal.ofReal (p x))))
        (_hν : IsProbabilityMeasure (lam.withDensity (fun x => ENNReal.ofReal (q x)))),
        ∫ x, |p x - q x| ∂lam =
          2 * tvDist (lam.withDensity (fun x => ENNReal.ofReal (p x)))
            (lam.withDensity (fun x => ENNReal.ofReal (q x)))) ∧
    (∀ (n m : ℕ) (i : Fin n) (z : Fin m → ℝ) (Ω : Type) [MeasurableSpace Ω]
        (P : Measure Ω) [IsProbabilityMeasure P] (X : Fin n → Ω → ℝ) (Y : Ω → ℝ)
        (_hX : ∀ j, Measurable (X j)) (_hY : Measurable Y)
        (_hindX : iIndepFun X P)
        (_hindY : IndepFun Y (fun ω (j : {j : Fin n // j ≠ i}) => X j.1 ω) P)
        (p q : ℝ → ℝ) (p_out q_out : ℝ → ℝ)
        (lam_in lam_out : Measure ℝ) [SigmaFinite lam_in] [SigmaFinite lam_out]
        (_hp0 : ∀ x, 0 ≤ p x) (_hq0 : ∀ x, 0 ≤ q x)
        (_hp : Integrable p lam_in) (_hq : Integrable q lam_in)
        (_hpo0 : ∀ x, 0 ≤ p_out x) (_hqo0 : ∀ x, 0 ≤ q_out x)
        (_hpo : Integrable p_out lam_out) (_hqo : Integrable q_out lam_out)
        (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (_hg : Measurable (fun x => g x z))
        (_hmi : P.map (X i) = lam_in.withDensity (fun x => ENNReal.ofReal (p x)))
        (_hni : P.map Y = lam_in.withDensity (fun x => ENNReal.ofReal (q x)))
        (_hmo : P.map (fun ω => g (fun j => X j ω) z) =
          lam_out.withDensity (fun x => ENNReal.ofReal (p_out x)))
        (_hno : P.map (fun ω => g (replaceCoord X i Y ω) z) =
          lam_out.withDensity (fun x => ENNReal.ofReal (q_out x))),
        ∫ x, |p_out x - q_out x| ∂lam_out ≤ ∫ x, |p x - q x| ∂lam_in) ∧
    (∀ (n m : ℕ) (i : Fin n) (z : Fin m → ℝ) (Ω : Type) [MeasurableSpace Ω]
        (P : Measure Ω) [IsProbabilityMeasure P] (X : Fin n → Ω → ℝ) (Y : Ω → ℝ)
        (_hX : ∀ j, Measurable (X j)) (_hY : Measurable Y),
        ∃ g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ, Measurable (fun x => g x z) ∧
          tvDist (P.map (fun ω => g (fun j => X j ω) z))
              (P.map (fun ω => g (replaceCoord X i Y ω) z)) =
            tvDist (P.map (X i)) (P.map Y) ∧
          klDiv (P.map (fun ω => g (fun j => X j ω) z))
              (P.map (fun ω => g (replaceCoord X i Y ω) z)) =
            klDiv (P.map (X i)) (P.map Y) ∧
          ∀ f : ℝ → ℝ,
            fDiv f (P.map (fun ω => g (fun j => X j ω) z))
                (P.map (fun ω => g (replaceCoord X i Y ω) z)) =
              fDiv f (P.map (X i)) (P.map Y)) ∧
    ((∀ a b : Fin 2, (outcomes.filter fun ω => ω.1 = a ∧ ω.2 = b).card = 1) ∧
      (∀ a : Fin 2, (outcomes.filter fun ω => ω.1 = a).card =
                      (outcomes.filter fun ω => ω.2 = a).card) ∧
      (outcomes.filter fun ω => diff ω.1 ω.2 = 1).card = 2 ∧
      (outcomes.filter fun ω => diff ω.2 ω.2 = 1).card = 0) ∧
    (IsProbabilityMeasure unifPair ∧
      IndepFun binX₁ binX₂ unifPair ∧
      unifPair.map binX₁ = unifPair.map binX₂ ∧
      tvDist (unifPair.map binX₁) (unifPair.map binX₂) = 0 ∧
      klDiv (unifPair.map binX₁) (unifPair.map binX₂) = 0 ∧
      tvDist (unifPair.map (fun ω => binDiff (binX₁ ω) (binX₂ ω)))
        (unifPair.map (fun ω => binDiff (binX₂ ω) (binX₂ ω))) = 1 / 2 ∧
      klDiv (unifPair.map (fun ω => binDiff (binX₁ ω) (binX₂ ω)))
        (unifPair.map (fun ω => binDiff (binX₂ ω) (binX₂ ω))) = ⊤) := by
  sorry

end OMA.S_mo_252390_c2
