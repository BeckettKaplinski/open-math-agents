-- corrects: mo-109384
import Mathlib

/-!
# Wald's equation for a stopped sum of variables of two types

Source: https://mathoverflow.net/questions/109384 (cubic lettuce, 2012): "Extending Wald's equation to
two classes of i.d. random variables?"
Credit: @Qnia28 (correcting `mo-109384` by @NicholasWierenga, whose encoding is kept).

`X_1, X_2, ...` are random variables with values in `[-c, c]`, neither independent nor identically
distributed. Each `X_i` is of type `A` or `B`; the type may depend on the whole realization. `T` is a
stopping time: `{T ≥ j}` depends only on `X_1, ..., X_j` and is independent of `X_{j+1}, X_{j+2}, ...`.
With `|B_T| ≤ |A_T|`, `E(X | X ∈ A) < -2` and `E(X | X ∈ B) < 1` the question conjectures

`E(∑_{i ≤ T} X_i) < E|A_T| E(X | X ∈ A) + E|B_T| E(X | X ∈ B)`,

wants the bound `E(∑_{i ≤ T} X_i) < -E(T)/2`, and asks whether the numbers of terms are independent of
the terms, as one step of its sketch needs.

## What changed relative to `mo-109384`

The parent states the two strict bounds under the hypotheses of the question, and its accepted
disproof takes the stopping time `T = 0`, where all sides vanish. That is no answer. Here:

1. there is a genuine counterexample, with `1 ≤ T ≤ 2`, on a finite probability space, that satisfies
   all the hypotheses of the parent and of the question. As the question demands, the types are not
   fixed in advance: the second variable has either type with positive probability, and every type
   is a function of the realization `(X_1, X_2, ...)`. The stopped sum even has positive expectation,
   so both bounds fail, also in the form with `≤`. In it the event `T ≥ 2` is not independent of the
   event `X_2 > 0`: this is where the sketch breaks;
2. there is a correct version. If, given that the sum has not stopped before `X_i` and given the type
   of `X_i`, the variable `X_i` still has the law of its type, then the conjectured formula holds with
   equality, and the bound `-E(T)/2` holds as soon as `E(T) > 0`. No independence among the variables
   and no stopping-time property is needed.

The question allows the counterexample because it asks `{T ≥ j}` to be independent of
`X_{j+1}, X_{j+2}, ...` but not of `X_j`.

## What is known

The post has one answer, by the asker: Wald's equation for one type alone would need the number of
terms of that type to be independent of the later variables of that type, this fails because the
number also depends on the rest of the path up to `T`, and so the conjecture is doubtful without
further assumptions. That answer points out the gap in the sketch; it gives neither a counterexample
nor a corrected formula. The explicit counterexample and the corrected theorem are the contribution of
this edition. The corrected theorem is close to a term-by-term identity: what matters is its
hypothesis on the laws given `T ≥ i`. The comments under the post were not available to me.

## Conventions

Indices start at 0, so `X i` is `X_{i+1}`, the terms of the stopped sum are those with `i < T`, and time
`j` means that the variables with indices less than `j` have been seen. The label `true` is type `A`.
A common law within a class is expressed by multiplying it by the probability of the class event.
-/

namespace OMA.S_mo_109384_c2

open MeasureTheory ProbabilityTheory

/-- The number of terms of type `b` in the stopped sum. -/
def labeledCount {Ω : Type} (label : ℕ → Ω → Bool) (T : Ω → ℕ) (b : Bool) (ω : Ω) : ℕ :=
  ((Finset.range (T ω)).filter fun i => label i ω = b).card

/-- The stopped sum. -/
def stoppedSum {Ω : Type} (X : ℕ → Ω → ℝ) (T : Ω → ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (T ω), X i ω

/-- What is seen at time `j`: nothing at time 0, and `X j` at time `j + 1`. -/
def observed {Ω : Type} (X : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => 0
  | j + 1 => X j

/-- At time `j` the variables `X 0, ..., X (j - 1)` are known. -/
def past {Ω : Type} [m : MeasurableSpace Ω] (X : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) : Filtration ℕ m :=
  Filtration.natural (observed X) (by
    intro i
    cases i with
    | zero => exact stronglyMeasurable_const
    | succ j => exact (hX j).stronglyMeasurable)

/-- The variables of type `b` have the law `ν`. -/
def ClassLaw {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ℝ)
    (label : ℕ → Ω → Bool) (b : Bool) (ν : Measure ℝ) : Prop :=
  ∀ i (s : Set ℝ), MeasurableSet s →
    μ {ω | label i ω = b ∧ X i ω ∈ s} = μ {ω | label i ω = b} * ν s

/-- The variables of type `b` have the law `ν`, even given that the sum has not stopped before. -/
def RunningClassLaw {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ℝ)
    (label : ℕ → Ω → Bool) (T : Ω → ℕ) (b : Bool) (ν : Measure ℝ) : Prop :=
  ∀ i (s : Set ℝ), MeasurableSet s →
    μ {ω | (i < T ω ∧ label i ω = b) ∧ X i ω ∈ s} = μ {ω | i < T ω ∧ label i ω = b} * ν s

/-- `{T ≥ j}` is independent of the variables that come after the first `j`. -/
def SurvivalIndependentOfFuture {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (T : Ω → ℕ) : Prop :=
  ∀ j (s : Set (ℕ → ℝ)), MeasurableSet s →
    μ ({ω | j ≤ T ω} ∩ (fun ω k => X (j + k) ω) ⁻¹' s) =
      μ {ω | j ≤ T ω} * μ ((fun ω k => X (j + k) ω) ⁻¹' s)

/-- All the hypotheses of the question. -/
structure Setting {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ℝ)
    (label : ℕ → Ω → Bool) (T : Ω → ℕ) (lawA lawB : Measure ℝ) (c : ℝ) : Prop where
  measurable_X : ∀ i, Measurable (X i)
  measurable_label : ∀ i, Measurable (label i)
  bounded : ∀ i ω, |X i ω| ≤ c
  dependent : ¬ iIndepFun X μ
  different_marginals : ∃ i j, μ.map (X i) ≠ μ.map (X j)
  stopping : IsStoppingTime (past X measurable_X) (fun ω => (T ω : WithTop ℕ))
  integrable_T : Integrable (fun ω => (T ω : ℝ)) μ
  future : SurvivalIndependentOfFuture μ X T
  different_laws : lawA ≠ lawB
  law_A : ClassLaw μ X label true lawA
  law_B : ClassLaw μ X label false lawB
  mean_A : ∫ x, x ∂lawA < -2
  mean_B : ∫ x, x ∂lawB < 1
  balance : ∀ ω, labeledCount label T false ω ≤ labeledCount label T true ω

theorem main :
    -- a counterexample to both bounds, with `1 ≤ T ≤ 2`
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : ℕ → Ω → ℝ) (label : ℕ → Ω → Bool) (T : Ω → ℕ) (lawA lawB : Measure ℝ)
      (_ : IsProbabilityMeasure lawA) (_ : IsProbabilityMeasure lawB) (c : ℝ),
      Setting μ X label T lawA lawB c ∧ (∀ ω, 1 ≤ T ω ∧ T ω ≤ 2) ∧
      0 < ∫ ω, stoppedSum X T ω ∂μ ∧
      -(∫ ω, (T ω : ℝ) ∂μ) / 2 < 0 ∧
      (∫ ω, (labeledCount label T true ω : ℝ) ∂μ) * (∫ x, x ∂lawA) +
        (∫ ω, (labeledCount label T false ω : ℝ) ∂μ) * (∫ x, x ∂lawB) < 0 ∧
      (∃ i, 0 < μ {ω | label i ω = true} ∧ 0 < μ {ω | label i ω = false}) ∧
      (∀ i, ∃ g : (ℕ → ℝ) → Bool, Measurable g ∧ ∀ ω, label i ω = g (fun k => X k ω)) ∧
      ¬ IndepSet {ω | 2 ≤ T ω} {ω | 0 < X 1 ω} μ) ∧
    -- the correct version
    (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : ℕ → Ω → ℝ) (label : ℕ → Ω → Bool) (T : Ω → ℕ) (lawA lawB : Measure ℝ) (c : ℝ),
      (∀ i, Measurable (X i)) → (∀ i, Measurable (label i)) → Measurable T →
      (∀ i ω, |X i ω| ≤ c) → Integrable (fun ω => (T ω : ℝ)) μ →
      RunningClassLaw μ X label T true lawA → RunningClassLaw μ X label T false lawB →
      (∫ ω, stoppedSum X T ω ∂μ =
        (∫ ω, (labeledCount label T true ω : ℝ) ∂μ) * (∫ x, x ∂lawA) +
          (∫ ω, (labeledCount label T false ω : ℝ) ∂μ) * (∫ x, x ∂lawB)) ∧
      (∫ x, x ∂lawA < -2 → ∫ x, x ∂lawB < 1 →
        (∀ᵐ ω ∂μ, labeledCount label T false ω ≤ labeledCount label T true ω) →
        0 < ∫ ω, (T ω : ℝ) ∂μ →
        ∫ ω, stoppedSum X T ω ∂μ < -(∫ ω, (T ω : ℝ) ∂μ) / 2)) := by
  sorry

end OMA.S_mo_109384_c2
