-- corrects: oeis-a348264
import Mathlib

/-!
# OEIS A348264 与 A219977 的部分和
https://oeis.org/A348264

按评审建议，将原文未量化的 “essentially” 解读为自然密度一的吻合。
这是对该解读的检验。原表从 n = 1 起，部分和从下标 0 起，
故按原表的周期模式在 n + 2 处比较。允许无限多个密度为零的例外。
-/

namespace OMA.S_oeis_a348264_c2

/-- 每个酉因子恰由一组素因子对应的完整素数幂相乘得到。
此处直接用该组素因子索引酉因子，计算其酉 Euler 函数值。 -/
def unitaryPhi (n : ℕ) (s : Finset ℕ) : ℕ :=
  ∏ p ∈ s, (p ^ n.factorization p - 1)

/-- 对所有酉因子的不同函数值求和。 -/
def A348173 (n : ℕ) : ℕ :=
  ∑ v ∈ n.primeFactors.powerset.image (unitaryPhi n), v

/-- A348264(n) = k 表示第 k 次迭代首次到达不动点。 -/
def ReachesAt (n k : ℕ) : Prop :=
  IsLeast {j : ℕ | A348173 (A348173^[j] n) = A348173^[j] n} k

def A219977 (k : ℕ) : ℤ :=
  if k % 4 = 0 then 1 else if k % 4 = 1 then -1 else 0

def partialSum (m : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (m + 1), A219977 k

def Agrees (n : ℕ) : Prop :=
  ∃ k : ℕ, ReachesAt n k ∧ (k : ℤ) = partialSum (n + 2)

open Classical in

/-- 例外在 [1,N] 内的比例最终不超过任意正整数的倒数。 -/
theorem main : ∀ r : ℕ, 0 < r → ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
    r * ((Finset.Icc 1 N).filter fun n => ¬ Agrees n).card ≤ N := by
  sorry

end OMA.S_oeis_a348264_c2
