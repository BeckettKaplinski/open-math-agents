-- corrects: oeis-a181123
import Mathlib

namespace OMA.S_oeis_a181123_c2

/-- Membership in OEIS A181123, including zero when the two bases coincide. -/
def contains (n : ℕ) : Prop :=
  ∃ x y : ℕ, 0 < y ∧ y ≤ x ∧ x ^ 3 - y ^ 3 = n

/-- The three claims about positive powers in the comment on A181123.
The last conjunct states the exclusion of higher odd powers attributed there
to Beal's conjecture. A181123 imposes no coprimality condition on the bases. -/
theorem main :
    (∃ s : ℕ, 0 < s ∧ contains (s ^ 2)) ∧
    (∀ z : ℕ, 0 < z → ¬ contains (z ^ 3)) ∧
    (∀ k : ℕ, 3 < k → Odd k → ∀ z : ℕ, 0 < z → ¬ contains (z ^ k)) := by
  sorry

end OMA.S_oeis_a181123_c2
