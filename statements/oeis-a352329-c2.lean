-- corrects: oeis-a352329
import Mathlib

/-!
# OEIS A352329 · A030299 中的完全平方数

依据 https://oeis.org/A352329 和 https://oeis.org/A030299 中 M. F. Hasler 的定义，
将 1 到 m 的排列从左到右按十进制位权求和。每个系数占一个位置，即使它大于 9，
也使用其完整数值，允许进位。例如 [1,2,3,4,5,10,8,7,6,9] 的值为 35137²。
-/

namespace OMA.S_oeis_a352329_c2

/-- 对长度为 m 的列表 s，计算 ∑ᵢ s(i) · 10^(m-i)，其中 i 从 1 到 m。 -/
def weightedSum : List ℕ → ℕ
  | [] => 0
  | a :: s => a * 10 ^ s.length + weightedSum s

/-- A030299 的值域，排列的长度可取任意正整数。 -/
def IsPermutationNumber (n : ℕ) : Prop :=
  ∃ (m : ℕ) (s : List ℕ), 1 ≤ m ∧ s.Perm (List.range' 1 m) ∧ weightedSum s = n

/-- A352329 猜想，A030299 中有无穷多个不同的完全平方数。 -/
theorem main :
    Set.Infinite {n : ℕ | IsPermutationNumber n ∧ IsSquare n} := by
  sorry

end OMA.S_oeis_a352329_c2
