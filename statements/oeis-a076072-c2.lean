-- corrects: oeis-a076072
import Mathlib

/-!
# OEIS A076072

原题见 https://oeis.org/A076072 ，分块方式另见 https://oeis.org/A080480 。
本版修正了 @Dugongue 所署名的原陈述中的取数区间。正整数依次分成
长度为 1, 2, 3, … 的块，第四块为 {7, 8, 9, 10}。
-/

namespace OMA.S_oeis_a076072_c2

/-- 第 `n` 个三角分块中所有整数的十进制数字，保留每个数字的出现次数。 -/
def nextDigits (n : ℕ) : Multiset ℕ :=
  (Finset.Icc (n * (n - 1) / 2 + 1) (n * (n + 1) / 2)).sum
    (fun k => (Nat.digits 10 k : Multiset ℕ))

/-- 恰好用完这些数字所能组成的最大正 `n` 倍数，无解时取 0。 -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {m : ℕ | 0 < m ∧ n ∣ m ∧ (Nat.digits 10 m : Multiset ℕ) = nextDigits n}

/-- A076072 的每一项都非零。 -/
theorem main : ∀ n : ℕ, 0 < n → a n ≠ 0 := by sorry

end OMA.S_oeis_a076072_c2
