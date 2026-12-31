-- corrects: oeis-a215719
import Mathlib

namespace OMA.S_oeis_a215719_c2

/-- 与 30 互素的自然数从 7 起，相邻两项之差按此周期重复。 -/
def wheel (i : ℕ) : ℕ := ([4, 2, 4, 2, 4, 6, 2, 6] : List ℕ)[i % 8]!

def consecutivePrimes (p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p < q ∧ ∀ r, p < r → r < q → ¬r.Prime

/-- OEIS A215719（V. J. Pohjola）中的连续素数间隔猜想。
依照社区评审 #145524，排除仅在起点为 2 或 3 时出现的退化间隔，
保留起点为 5 的情形。三个间隔依次是同一周期序列中三个首尾相接的非空段的和。 -/
theorem main :
    ∀ p q r s : ℕ, 3 < p →
      consecutivePrimes p q → consecutivePrimes q r → consecutivePrimes r s →
      ∃ i a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
        (∑ j ∈ Finset.range a, wheel (i + j)) = q - p ∧
        (∑ j ∈ Finset.range b, wheel (i + a + j)) = r - q ∧
        (∑ j ∈ Finset.range c, wheel (i + a + b + j)) = s - r := by
  sorry

end OMA.S_oeis_a215719_c2
