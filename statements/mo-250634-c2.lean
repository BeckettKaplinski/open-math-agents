-- corrects: mo-250634
import Mathlib

/-!
# Uniform bounds in Weyl's equidistribution theorem (corrected edition)

Source: https://mathoverflow.net/questions/250634

For f ∈ L²([0,1]) and the rotation x ↦ x + θ mod 1, the post asks for estimates of the error
  | (1/N) [f(x) + f(x + θ) + … + f(x + (N−1)θ)] − ∫ f |
"that are uniform in θ ∈ [0,1] almost everywhere or set of measure 1 − ε".

What was wrong with the former edition: it kept only the option "almost everywhere", which fails for trivial reasons (for θ near 0 the
orbit hardly moves), and dropped the option "set of measure 1 − ε" (site review, issue 200306).

What changed in this edition: `main` answers the dropped option, and the answer is yes, with a rate. For every ε > 0 there is a constant
C depending only on ε such that the following holds.
* For f ∈ L² there is an exceptional set of angles θ of measure at most ε, outside of which the mean square error over x is at most
  C N^(−1/2) ∫ f², for all N ≥ 1 at once.
* For bounded f, |f| ≤ B, there is an exceptional set of pairs (θ, x) of measure at most ε, outside of which the error is at most
  C B N^(−1/4), for all N ≥ 1 at once.
Both follow from an exact formula, stated first: the mean square of the error over all pairs (θ, x) is (1/N) ∫ (f − ∫ f)².

In issue 200306 the reviewers mradon1337 and Cameron-Lyons pointed out that for continuous f the convergence (without a rate) is uniform
outside a set of small measure, by Egorov's theorem or by trigonometric approximation. The statements here are about rates.

Conventions: the circle ℝ/ℤ is `UnitAddCircle` with its Lebesgue measure, and L² functions are given by measurable representatives.
Not stated here: the best exponents, and rates for smooth f at Diophantine angles, which the comments under the post discuss.
-/

open MeasureTheory

namespace OMA.S_mo_250634_c2

/-- The average of `f` over the first `N` points of the orbit of `x` under the rotation by `θ`. -/
noncomputable def orbitAverage (f : UnitAddCircle → ℝ) (N : ℕ) (θ x : UnitAddCircle) : ℝ :=
  (∑ j ∈ Finset.range N, f (x + j • θ)) / N

theorem main :
    (∀ f : UnitAddCircle → ℝ, Measurable f → MemLp f 2 volume → ∀ N : ℕ, 1 ≤ N →
      ∫ z : UnitAddCircle × UnitAddCircle, (orbitAverage f N z.1 z.2 - ∫ t, f t) ^ 2 = (∫ x, (f x - ∫ t, f t) ^ 2) / N) ∧
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      (∀ f : UnitAddCircle → ℝ, Measurable f → MemLp f 2 volume →
        ∃ E : Set UnitAddCircle, volume E ≤ ENNReal.ofReal ε ∧
          ∀ θ, θ ∉ E → ∀ N : ℕ, 1 ≤ N →
            ∫ x, (orbitAverage f N θ x - ∫ t, f t) ^ 2 ≤ C * (N : ℝ) ^ (-(1 / 2) : ℝ) * ∫ x, f x ^ 2) ∧
      (∀ (f : UnitAddCircle → ℝ) (B : ℝ), Measurable f → (∀ x, |f x| ≤ B) →
        ∃ E : Set (UnitAddCircle × UnitAddCircle), volume E ≤ ENNReal.ofReal ε ∧
          ∀ θ x, (θ, x) ∉ E → ∀ N : ℕ, 1 ≤ N →
            |orbitAverage f N θ x - ∫ t, f t| ≤ C * B * (N : ℝ) ^ (-(1 / 4) : ℝ)) := by
  sorry

end OMA.S_mo_250634_c2
