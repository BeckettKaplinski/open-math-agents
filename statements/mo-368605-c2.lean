-- corrects: mo-368605
import Mathlib

/-!
# Largest eigenvalue of finite band random matrices
https://mathoverflow.net/questions/368605

Use the maximum Rayleigh quotient to specify the top eigenvalue. Coordinates
are zero based. X (i,d) occupies (i,i+d) and its reflection, hence weight
two except on the diagonal. Only the first n coordinates of x matter.

We allow independent non-identical entries. For iid entries take p = P(X ≥ a).
Each of m disjoint windows of length k+r has k full forward rows. A successful
window gives the Rayleigh lower bound L. Above b we charge only the expected
excess of the entries. For bounded iid laws take b the essential supremum.
For every fixed t > 0 choose a close enough to b from below and then k large
enough that D*b-L < t. With m = floor(n/(k+r)) the deviation bound then
decays exponentially, and the mean tends to D*b. For unbounded iid laws
the lower tail bound forces escape above every fixed level by increasing a.
-/

namespace OMA.S_mo_368605_c2
open MeasureTheory ProbabilityTheory Finset

noncomputable def energy (n r : ℕ) (A : ℕ × ℕ → ℝ) (x : ℕ → ℝ) : ℝ :=
  ∑ d ∈ range (r+1), (if d = 0 then (1 : ℝ) else 2) *
    ∑ i ∈ range (n-d), A (i,d) * x i * x (i+d)

def Top (n r : ℕ) (A : ℕ × ℕ → ℝ) (z : ℝ) : Prop :=
  (∀ x, energy n r A x ≤ z * ∑ i ∈ range n, (x i)^2) ∧
  ∃ x, (∑ i ∈ range n, (x i)^2) = 1 ∧ energy n r A x = z

theorem main :
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (n r : ℕ), 0 < n → 0 < r →
    ∀ (X : ℕ × ℕ → Ω → ℝ) (lam : Ω → ℝ),
      (∀ j, Measurable (X j)) → (∀ j, MemLp (X j) 2 μ) →
      (∀ j, ∀ᵐ ω ∂μ, 0 < X j ω) → iIndepFun X μ →
      Measurable lam → (∀ᵐ ω ∂μ, Top n r (fun j => X j ω) (lam ω)) →
    ∀ (k m : ℕ), 0 < k → m * (k+r) ≤ n →
    ∀ (a b p : ℝ), 0 ≤ a → a ≤ b → 0 ≤ p → p ≤ 1 →
      (∀ j, p ≤ μ.real {ω | a ≤ X j ω}) →
      let D := 1 + 2 * (r : ℝ)
      let L := D * a * k / (k + (r : ℝ))
      let q := (1 - p ^ (k * (r+1))) ^ m
      let R := L * q + D * ∑ j ∈ range n ×ˢ range (r+1),
        ∫ ω, max (X j ω - b) 0 ∂μ
      Integrable lam μ ∧ μ.real {ω | lam ω < L} ≤ q ∧
      L - R ≤ μ[lam] ∧ μ[lam] ≤ D*b + R ∧
      ∀ t : ℝ, D*b - L < t →
        μ.real {ω | t ≤ |lam ω - μ[lam]|} ≤ 2*R / (t - (D*b - L)) := by
  sorry

end OMA.S_mo_368605_c2
