-- corrects: oeis-a343144
import Mathlib

/-!
# OEIS A343144

Jon E. Schoenfield 在 2021 年 4 月 21 日提出猜想，前 1000 个下标中，
满足 a(n) = 0 的比例严格大于 95%，即零项个数严格大于 950。
本修订直接陈述该猜想。原条目见 https://oeis.org/A343144 。
-/

namespace OMA.S_oeis_a343144_c2

/-- 正因数的个数。 -/
def tau (m : ℕ) : ℕ := m.divisors.card

/-- 满足两个约数个数条件的最小正整数。集合为空时，ℕ 中的 sInf 取 0。 -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ tau m = n ∧ tau (m + 1) = n + 1}

theorem main :
    950 < ((Finset.Icc 1 1000).filter (fun n : ℕ => a n = 0)).card := by sorry

end OMA.S_oeis_a343144_c2
