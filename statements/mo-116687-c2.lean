-- corrects: mo-116687
import Mathlib

/-!
For the nontrivial bound requested in MathOverflow 116687, count incidences
with nonzero kernel vectors. The bound is uniform in both centers and is
written with the positive denominator p^k - 1 cleared. Taking k = 1 in
the first inequality gives the simultaneous singularity problem.
-/

namespace OMA.S_mo_116687_c2

theorem main : ∀ (p n k : ℕ) [Fact p.Prime], 1 ≤ k → k ≤ n →
    ∀ A₁ A₂ : Matrix (Fin n) (Fin n) (ZMod p),
    (Finset.univ.filter fun B =>
      (A₁ - B).rank ≤ n - k ∧ (A₂ - B).rank ≤ n - k).card * (p ^ k - 1)
        ≤ (p ^ n - 1) * p ^ (n * n - n) ∧
    (Finset.univ.filter fun B =>
      (A₁ - B).rank = n - k ∧ (A₂ - B).rank = n - k).card * (p ^ k - 1)
        ≤ (p ^ n - 1) * p ^ (n * n - n) := by sorry

end OMA.S_mo_116687_c2
