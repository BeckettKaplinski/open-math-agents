-- corrects: oeis-a255348
import Mathlib

/-!
# OEIS A255348 的正整数排列猜想

原题见 https://oeis.org/A255348，作者为 Vladimir Shevelev。原形式化由 @jarrettbranch 编写。
这里将两种素因子集包含关系括在一起，使正性和未使用条件在两个方向上都成立。
序列从 1, 2, 4, 6, 3, 9, 12, 8, 10, 5 开始，采用从 0 开始的下标。
-/

namespace OMA.S_oeis_a255348_c2

/-- 前两项固定为 1 和 2，此后取与末项的素因子集可比较的最小未用正整数。 -/
noncomputable def next (l : List ℕ) : ℕ :=
  if l.length < 2 then l.length + 1 else
    sInf {m : ℕ | 0 < m ∧ m ∉ l ∧
      (m.primeFactors ⊆ (l.getLastD 0).primeFactors ∨
       (l.getLastD 0).primeFactors ⊆ m.primeFactors)}

/-- 按顺序记录前 n 项。 -/
noncomputable def pre : ℕ → List ℕ
  | 0 => []
  | n + 1 => pre n ++ [next (pre n)]

/-- a n 对应 OEIS 中的第 n + 1 项。 -/
noncomputable def a (n : ℕ) : ℕ := next (pre n)

/-- 序列是正整数的排列。 -/
theorem main : (∀ n, 0 < a n) ∧ Function.Injective a ∧ ∀ m, 0 < m → ∃ n, a n = m := by
  sorry

end OMA.S_oeis_a255348_c2
