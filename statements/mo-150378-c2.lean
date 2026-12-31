-- corrects: mo-150378
import Mathlib

namespace OMA.S_mo_150378_c2

open MeasureTheory Set

/-- The signed binomial coefficient (-1)^j binom(α+m,m-j) divided by j!. -/
noncomputable def A (α : ℝ) (m j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j * (∏ t ∈ Finset.range (m - j), (α + m - t)) /
    ((m - j).factorial * (j.factorial : ℝ))

noncomputable def laguerre (α : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), A α m j * x ^ j

/-- Explicit fourfold finite sum for the weighted Laguerre integral. -/
theorem main : ∀ (α δ : ℝ) (k n : ℕ), 0 < δ → δ < α + 1 →
    (∫ x : ℝ in Ioi 0, laguerre α k x ^ 3 * laguerre α n x *
      x ^ (α - δ) * Real.exp (-x)) =
    let K := Finset.range (k + 1)
    let N := Finset.range (n + 1)
    ∑ p ∈ (K ×ˢ K) ×ˢ (K ×ˢ N),
      A α k p.1.1 * A α k p.1.2 * A α k p.2.1 * A α n p.2.2 *
        Real.Gamma (α - δ + ↑(p.1.1 + p.1.2 + p.2.1 + p.2.2) + 1) := by
  sorry

end OMA.S_mo_150378_c2
