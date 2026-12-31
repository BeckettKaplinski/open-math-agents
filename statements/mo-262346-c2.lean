-- corrects: mo-262346
import Mathlib

namespace OMA.S_mo_262346_c2

/-- MathOverflow 262346. For any desired separation factor K, take m copies
of q uncorrelated standardized variables. The dimension p = m*q is at least
K times the exact rank. Each row has nonzero fraction 1/q at most 1/K,
and its absolute power sum is m for every exponent strictly between 0 and 1.
The support count deals separately with the sparsity exponent zero. -/
theorem main : ∀ (K m q : ℕ), 2 ≤ K → K ≤ m → K ≤ q →
    let p := m * q
    ∃ R : Matrix (Fin m × Fin q) (Fin m × Fin q) ℝ,
      R.PosSemidef ∧ (∀ i, R i i = 1) ∧ R.rank = q ∧ K * R.rank ≤ p ∧
      ∀ i, (Finset.univ.filter fun j => R i j ≠ 0).card = m ∧ K * m ≤ p ∧
        ∀ a : ℝ, 0 < a → a < 1 → (∑ j, |R i j| ^ a) = (m : ℝ) := by
  sorry

end OMA.S_mo_262346_c2
