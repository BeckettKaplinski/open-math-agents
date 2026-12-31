-- corrects: mo-376909
import Mathlib

/-!
Source: https://mathoverflow.net/questions/376909 (Iosif Pinelis's answer).

The binomial–Poisson convolution is also the one-step conditional law of a
Poisson INAR(1) model given a previous count of n. See Thyregod et al.,
Integer Valued Autoregressive Models for Tipping Bucket Rainfall Measurements
(1999). We express ease of evaluation by a finite recurrence: starting with
the Poisson probabilities through k, each of n passes uses just two adjacent
entries per update. There is no infinite normalizing sum to evaluate.
-/

namespace OMA.S_mo_376909_c2

/-- Probability mass after adding one independent Bernoulli(p) count. -/
noncomputable def addTrial (p : ℝ) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => (1 - p) * f 0
  | k + 1 => (1 - p) * f (k + 1) + p * f k

/-- Mass function of Poisson(r) plus n independent Bernoulli(p) trials. -/
noncomputable def mass (p r : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun k => Real.exp (-r) * (r ^ k / (Nat.factorial k : ℝ))
  | n + 1 => addTrial p (mass p r n)

/-- For every admissible parameter triple, the explicit law has full support
and the stated first and second moments, with variance strictly below mean.
The variance can even be less than any prescribed positive fraction of the mean. -/
theorem main :
    (∀ (n : ℕ) (p r : ℝ), 0 < n → 0 < p → p < 1 → 0 < r →
      let f := mass p r n
      let μ := n * p + r
      let v := n * p * (1 - p) + r
      (∀ k, 0 < f k) ∧ HasSum f 1 ∧
      HasSum (fun k : ℕ => (k : ℝ) * f k) μ ∧
      HasSum (fun k : ℕ => (k : ℝ)^2 * f k) (v + μ^2) ∧ v < μ) ∧
    (∀ ε : ℝ, 0 < ε → ∃ p r : ℝ, 0 < p ∧ p < 1 ∧ 0 < r ∧
      p * (1 - p) + r < ε * (p + r)) := by sorry

end OMA.S_mo_376909_c2
