-- corrects: oeis-a386430
import Mathlib

/-!
# OEIS A386430 的整除猜想

根据 https://oeis.org/A386430 的 PARI 程序和 A351555 的定义，
只对 σ(k) 的奇素因子检查赋值。猜想排除 1 和可能存在的奇完全数。
-/

namespace OMA.S_oeis_a386430_c2

/-- 严格大于 p 的最小素数。 -/
noncomputable def nextPrime (p : ℕ) : ℕ := sInf {q : ℕ | p < q ∧ q.Prime}

/-- A003961 将每个素因子换成下一个素数，保留其指数。 -/
noncomputable def A003961 (n : ℕ) : ℕ :=
  n.factorization.prod (fun p e => (nextPrime p) ^ e)

/-- A386430 中的奇数只需在不整除 A003961(k) 的奇素因子处满足赋值条件。 -/
def InA386430 (k : ℕ) : Prop :=
  Odd k ∧ ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ ArithmeticFunction.sigma 1 k →
    ¬ p ∣ A003961 k → k.factorization p = (ArithmeticFunction.sigma 1 k).factorization p

theorem main : ∀ k : ℕ, InA386430 k → k ≠ 1 → ArithmeticFunction.sigma 1 k ≠ 2 * k →
    4 ∣ ArithmeticFunction.sigma 1 k := by
  sorry

end OMA.S_oeis_a386430_c2
