-- corrects: mo-270707
import Mathlib

/-!
# Anti-concentration of sums of pairwise independent uniform variables (corrected edition)

Source: https://mathoverflow.net/questions/270707

X₁, …, Xₙ are uniform on {0, …, D − 1} and S is their sum. For independent variables the question recalls the small-ball bound
Pr[|S − nD/2| ≤ ε] ≤ C (ε + D³)/√n, and asks: if the variables are only t-wise independent ("the smaller t is the better"),
"Can I hope to achieve a similar claim? For which power of n?"

What was wrong with the former edition: it kept the printed centre nD/2. That is a misprint for the mean n(D − 1)/2, and at
distance n/2 from the mean a bound of order 1/n is just Chebyshev's inequality (site review, issue 223265).

What changed in this edition: the centre is the mean n(D − 1)/2, and `main` states the answer there for the smallest case t = 2,
the case of the former edition. The answer is no, for every power of n: there are no constants C, a and b > 0 such that pairwise
independence gives Pr[|S − n(D − 1)/2| ≤ ε] ≤ C (ε + D^a)/n^b. The power D³ of the source is included, since a is arbitrary.
The former second clause (variables with no independence at all) is dropped, as `main` covers more.

Not stated here: what happens for larger t, in particular for t growing with n.
-/

namespace OMA.S_mo_270707_c2

open MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem main :
    ¬ ∃ C a b : ℝ, 0 < b ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (n D : ℕ), 0 < n → 0 < D →
        ∀ (X : Fin n → Ω → Fin D) (ε : ℝ), 0 ≤ ε →
          (∀ i, HasLaw (X i) (uniformOn Set.univ) P) →
          (∀ i j, i ≠ j → IndepFun (X i) (X j) P) →
          P {ω | |(∑ i, ((X i ω).val : ℝ)) - (n : ℝ) * ((D : ℝ) - 1) / 2| ≤ ε} ≤
            ENNReal.ofReal (C * (ε + (D : ℝ) ^ a) / (n : ℝ) ^ b) := by
  sorry

end OMA.S_mo_270707_c2
