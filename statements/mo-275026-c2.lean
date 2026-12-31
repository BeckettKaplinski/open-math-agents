-- corrects: mo-275026
import Mathlib

/-!
# Optimal threshold rule for the score-based secretary problem

MathOverflow 275026 asks for the threshold theta maximizing the probability
that the first sample among m independent draws from D on [0, 1] (with
P[X <= a] = a^2) satisfying U(X) >= theta, where U(x) = (x - 1/2)^2, achieves
the maximum score among all m samples.

The earlier statement mo-275026 (by @Genbox with Codex) stated only that the
two-sample expression (integral_u^1 z dz) + u * (1 - u) attains its maximum
2/3 at u = 1/3, without formalizing the sample distribution, score CDF,
probabilistic event, general sample size m, uniqueness of the maximizer,
or large-m limit.

This corrected edition states all six parts together:
1. Measure-theoretic law of X (probability measure with CDF a^2 on [0, 1]) and
   exact CDF 2 * sqrt(theta) of U(X) on [0, 1/4].
2. Exact m-sample success probability formula (for all m and all theta in
   [0, 1/4]) equals successPoly m (2 * sqrt(theta)) = binomialForm m (2 * sqrt(theta)),
   together with the distribution-invariance identity for any atomless
   probability measure on R.
3. Exact optimal threshold characterization for all m >= 1: for m = 1 the
   unique maximizer on [0, 1/4] is theta = 0 with probability 1; for every
   m >= 2 there is a unique maximizer theta in [0, 1/4], lying in (0, 1/4),
   whose CDF value q = 2 * sqrt(theta) in (0, 1) is the unique root in (0, 1)
   of sum_{r=1}^{m-1} ((m - r)/r) * q^(m - 1 - r) = m * H_m * q^(m - 1).
4. Explicit exact maximizers for m = 2 (theta = 1/36, max 2/3) and m = 3
   (q = (2 + sqrt 15) / 11, theta = q^2 / 4).
5. Large-m asymptotics: m * (1 - 2 * sqrt(theta_m)) converges to the unique
   positive root lamStar in (1, 2) of
   (exp(lamStar) - 1) / lamStar = sum_{k>=1} lamStar^k / (k * k!), and the
   optimal success probability converges to (1 - exp(-lamStar)) / lamStar.
6. The parent mo-275026 two-sample assertion verbatim.

Not covered: fallback selection when no sample meets the threshold (the prompt
specifies choosing the first x with U(x) >= theta), and optimal stopping rules
beyond fixed single-threshold policies.

Source: https://mathoverflow.net/questions/275026 (question body and score-2
comment on distribution independence; 0 answers, 3 comments)
Parent formalization: mo-275026 by @Genbox (Codex).
Credit: @yhay81
-/

open MeasureTheory Filter Topology

namespace OMA.S_mo_275026_c2

noncomputable def score (x : ℝ) : ℝ := (x - 1 / 2) ^ 2

noncomputable def sampleMeasure : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (if x ∈ Set.Icc (0 : ℝ) 1 then 2 * x else 0)

def thresholdWins (m : ℕ) (θ : ℝ) (x : Fin m → ℝ) : Prop :=
  ∃ i : Fin m, (∀ j : Fin m, j < i → score (x j) < θ) ∧ θ ≤ score (x i) ∧
    ∀ j : Fin m, score (x j) ≤ score (x i)

def rawThresholdWins (m : ℕ) (θ : ℝ) (u : Fin m → ℝ) : Prop :=
  ∃ i : Fin m, (∀ j : Fin m, j < i → u j < θ) ∧ θ ≤ u i ∧
    ∀ j : Fin m, u j ≤ u i

noncomputable def successPoly (m : ℕ) (q : ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 m, (q ^ (m - r) - q ^ m) / (r : ℝ)

noncomputable def binomialForm (m : ℕ) (q : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 m, (Nat.choose m k : ℝ) * (1 - q) ^ k * q ^ (m - k) / (k : ℝ)

noncomputable def harmonicNum (m : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 m, 1 / (r : ℝ)

def isOptEquation (m : ℕ) (q : ℝ) : Prop :=
  ∑ r ∈ Finset.Icc 1 (m - 1), ((m - r : ℕ) : ℝ) / (r : ℝ) * q ^ (m - 1 - r) =
    (m : ℝ) * harmonicNum m * q ^ (m - 1)

theorem main :
    (IsProbabilityMeasure sampleMeasure ∧
      (∀ a ∈ Set.Icc (0 : ℝ) 1, sampleMeasure (Set.Iic a) = ENNReal.ofReal (a ^ 2)) ∧
      (∀ θ ∈ Set.Icc (0 : ℝ) (1 / 4),
        sampleMeasure {x | score x ≤ θ} = ENNReal.ofReal (2 * Real.sqrt θ))) ∧
    ((∀ (m : ℕ) (θ : ℝ), θ ∈ Set.Icc (0 : ℝ) (1 / 4) →
        (Measure.pi fun _ : Fin m => sampleMeasure) {x | thresholdWins m θ x} =
          ENNReal.ofReal (successPoly m (2 * Real.sqrt θ))) ∧
      (∀ (m : ℕ) (q : ℝ), successPoly m q = binomialForm m q) ∧
      (∀ (m : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] (θ : ℝ),
        (Measure.pi fun _ : Fin m => ν) {u | rawThresholdWins m θ u} =
          ENNReal.ofReal (successPoly m (ν (Set.Iio θ)).toReal))) ∧
    ((IsGreatest (Set.image (fun θ => successPoly 1 (2 * Real.sqrt θ)) (Set.Icc 0 (1 / 4))) 1 ∧
        ∀ θ ∈ Set.Icc (0 : ℝ) (1 / 4), successPoly 1 (2 * Real.sqrt θ) = 1 ↔ θ = 0) ∧
      (∀ m : ℕ, 2 ≤ m →
        ∃! θ : ℝ, θ ∈ Set.Icc (0 : ℝ) (1 / 4) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) (1 / 4),
            successPoly m (2 * Real.sqrt t) ≤ successPoly m (2 * Real.sqrt θ))) ∧
      (∀ m : ℕ, 2 ≤ m → ∀ θ ∈ Set.Icc (0 : ℝ) (1 / 4),
        (∀ t ∈ Set.Icc (0 : ℝ) (1 / 4),
            successPoly m (2 * Real.sqrt t) ≤ successPoly m (2 * Real.sqrt θ)) ↔
          θ ∈ Set.Ioo (0 : ℝ) (1 / 4) ∧ isOptEquation m (2 * Real.sqrt θ)) ∧
      (∀ m : ℕ, 2 ≤ m → ∃! q : ℝ, q ∈ Set.Ioo (0 : ℝ) 1 ∧ isOptEquation m q)) ∧
    ((∀ θ ∈ Set.Icc (0 : ℝ) (1 / 4),
        (∀ t ∈ Set.Icc (0 : ℝ) (1 / 4),
            successPoly 2 (2 * Real.sqrt t) ≤ successPoly 2 (2 * Real.sqrt θ)) ↔
          θ = 1 / 36) ∧
      successPoly 2 (2 * Real.sqrt (1 / 36)) = 2 / 3 ∧
      (∀ θ ∈ Set.Icc (0 : ℝ) (1 / 4),
        (∀ t ∈ Set.Icc (0 : ℝ) (1 / 4),
            successPoly 3 (2 * Real.sqrt t) ≤ successPoly 3 (2 * Real.sqrt θ)) ↔
          θ = ((2 + Real.sqrt 15) / 11) ^ 2 / 4)) ∧
    (∃ lamStar : ℝ, 0 < lamStar ∧ lamStar ∈ Set.Ioo (1 : ℝ) 2 ∧
      (Real.exp lamStar - 1) / lamStar =
        (∑' k : ℕ, lamStar ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (Nat.factorial (k + 1) : ℝ))) ∧
      (∀ l : ℝ, 0 < l →
        (Real.exp l - 1) / l =
          (∑' k : ℕ, l ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (Nat.factorial (k + 1) : ℝ))) →
        l = lamStar) ∧
      ∀ θOpt : ℕ → ℝ,
        (∀ m : ℕ, 2 ≤ m → θOpt m ∈ Set.Icc (0 : ℝ) (1 / 4) ∧
          ∀ t ∈ Set.Icc (0 : ℝ) (1 / 4),
            successPoly m (2 * Real.sqrt t) ≤ successPoly m (2 * Real.sqrt (θOpt m))) →
        Tendsto (fun m : ℕ => (m : ℝ) * (1 - 2 * Real.sqrt (θOpt m))) atTop (nhds lamStar) ∧
        Tendsto (fun m : ℕ => successPoly m (2 * Real.sqrt (θOpt m))) atTop
          (nhds ((1 - Real.exp (-lamStar)) / lamStar))) ∧
    ((∀ u : ℝ, 0 ≤ u → u ≤ 1 →
        (∫ z in u..(1 : ℝ), z) + u * (1 - u) ≤ 2 / 3) ∧
      ((∫ z in (1 / 3 : ℝ)..(1 : ℝ), z) + (1 / 3 : ℝ) * (1 - 1 / 3) = 2 / 3)) := by
  sorry

end OMA.S_mo_275026_c2
