-- corrects: oeis-a145050
import Mathlib

/-!
# OEIS A145050 与 A145047 中的最小乘数猜想

来源为 Vladimir Shevelev 的 https://oeis.org/A145050 和 https://oeis.org/A145047
以及 https://oeis.org/A008784 和 https://oeis.org/A145017 （OEIS Foundation，CC BY-SA 4.0）。

A145050 记录最小乘数为 26 的素数。其评注给出截至 10000 的计算，
并指向 A145047 的一般猜想。第一项对所有形如 4k+1 的素数断言最小乘数
存在且唯一，并且它属于 A008784。其余三项保留原版的有限结论。
只有有限结论涉及 A145017。A008784 也包含有平方因子的正整数，例如 25。
-/

namespace OMA.S_oeis_a145050_c2

/-- 余数为完全平方数，允许为零。 -/
def Good (p s : ℕ) : Prop := IsSquare (s * p - Nat.sqrt (s * p) ^ 2)

/-- 满足平方条件的最小正乘数。 -/
def LeastGood (p s : ℕ) : Prop :=
  0 < s ∧ Good p s ∧ ∀ t, 0 < t → t < s → ¬ Good p t

/-- A008784 的正整数判据为模 s 存在 −1 的平方根。 -/
def InA008784 (s : ℕ) : Prop := 0 < s ∧ IsSquare (-1 : ZMod s)

/-- A145017 中的数为满足平方条件的无平方因子正整数。 -/
def InA145017 (k : ℕ) : Prop :=
  0 < k ∧ Squarefree k ∧ IsSquare (k - Nat.sqrt k ^ 2)

/-- A145050 评注中列出的七个值。 -/
def vals : Finset ℕ := {1, 2, 5, 10, 13, 17, 26}

theorem main :
    (∀ p : ℕ, p.Prime → p % 4 = 1 →
      (∃! s : ℕ, LeastGood p s) ∧ (∀ s : ℕ, LeastGood p s → InA008784 s)) ∧
    (∀ p s : ℕ, p.Prime → p % 4 = 1 → p ≤ 10000 → LeastGood p s → s ∈ vals) ∧
    (∀ s ∈ vals, ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ p ≤ 10000 ∧ LeastGood p s) ∧
    (∀ k : ℕ, k ≤ 26 → (InA145017 k ↔ k ∈ vals)) := by
  sorry

end OMA.S_oeis_a145050_c2
