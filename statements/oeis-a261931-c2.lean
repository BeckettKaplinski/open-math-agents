-- corrects: oeis-a261931
import Mathlib

/-!
# OEIS A261931

原条目 https://oeis.org/A261931 的偶数项公式是递推定义的一部分。
这里证明三种奇数下标的通式、排列性质和简化的最小值规则，
并给出条目中 Collatz 例子所用的相邻项关系。
-/

namespace OMA.S_oeis_a261931_c2

/-- 选择第 2n+1 项时，刚写入的第 2n 项也属于已出现的项。 -/
def admissible (a : ℕ → ℕ) (n x : ℕ) : Prop :=
  x % 3 ≠ 0 ∧ x % 6 ≠ 4 ∧ ∀ i ≤ 2 * n, a i ≠ x

def shortCandidates (a : ℕ → ℕ) (n : ℕ) : Set ℕ :=
  {x | admissible a n x ∧ (x = (a (2 * n) - 1) / 3 ∨ x = 2 * a (2 * n - 1))}

def candidates (a : ℕ → ℕ) (n : ℕ) : Set ℕ :=
  shortCandidates a n ∪ {x | admissible a n x ∧ x = 2 * a (2 * n)}

/-- 用最小元表达选择规则，同时要求每一步确有可选项。 -/
def IsA261931 (a : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ a 1 = 2 ∧ ∀ n : ℕ, 1 ≤ n →
    a (2 * n) = 6 * n - 2 ∧ IsLeast (candidates a n) (a (2 * n + 1))

theorem main :
    ∃ a : ℕ → ℕ, IsA261931 a ∧ (∀ b, IsA261931 b → b = a) ∧
      (∀ t : ℕ, 1 ≤ t →
        a (6 * t + 1) = 6 * t - 1 ∧ a (6 * t + 3) = 6 * t + 1 ∧
        a (6 * t + 5) = 12 * t + 2) ∧
      Function.Injective a ∧
      (∀ m : ℕ, (∃ i, a i = m) ↔
        0 < m ∧ m % 3 ≠ 0 ∧ ¬ ∃ s : ℕ, 2 ≤ s ∧ m = 12 * s + 8) ∧
      (∀ n : ℕ, 3 ≤ n → IsLeast (shortCandidates a n) (a (2 * n + 1))) ∧
      (∀ m : ℕ, 5 ≤ m → m % 2 = 1 → m % 3 ≠ 0 →
        a (m + 2) = m ∧ a (m + 1) = 3 * m + 1) := by
  sorry

end OMA.S_oeis_a261931_c2
