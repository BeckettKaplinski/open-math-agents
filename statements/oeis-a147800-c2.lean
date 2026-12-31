-- corrects: oeis-a147800
import Mathlib

/-!
# A147800 与 abc 猜想

来源为 M. F. Hasler 的 https://oeis.org/A147800 及其配套条目
https://oeis.org/A147803 。后者说明，补上和 5^n 后，根基恰好乘以 5。
这里把前者的关联说明精确化为极值公式和增长率判据。

`abcOn Set.univ` 是 abc 猜想的有限例外表述。对和为 5 的正整数次幂的
全部本原三元组，abc 估计等价于 A147800 的对数增长率趋于 log 5。
另外，即使只考虑这些和，指数 1 也无法给出带统一常数的上界。
原条目没有提出独立的开放猜想，本定理不声称证明一般 abc 猜想。
-/

namespace OMA.S_oeis_a147800_c2

open UniqueFactorizationMonoid Filter
open scoped Topology

/-- A147800，序号从 1 开始，A007947 为不同素因子的乘积。 -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {r : ℕ | ∃ m : ℕ, 0 < m ∧ m < 5 ^ n ∧ m.Coprime 5 ∧
    radical (m * (5 ^ n - m)) = r}

/-- 固定和 c 的所有本原正整数分解所对应的完整 abc 根基。 -/
def abcRadicals (c : ℕ) : Set ℕ :=
  {r | ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x.Coprime y ∧ x + y = c ∧ radical (x * y * c) = r}

/-- 每个正 ε 仅允许有限多个和 c ∈ S 出现违反 abc 不等式的本原三元组。 -/
def abcOn (S : Set ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ c : ℕ in atTop, c ∈ S →
    ∀ x y : ℕ, 0 < x → 0 < y → x.Coprime y → x + y = c →
      (c : ℝ) ≤ ((radical (x * y * c) : ℕ) : ℝ) ^ (1 + ε)

theorem main :
    (∀ n : ℕ, 1 ≤ n →
      (∀ m : ℕ, 0 < m → m < 5 ^ n → m.Coprime 5 →
        m.Coprime (5 ^ n - m) ∧
        radical (m * (5 ^ n - m) * 5 ^ n) = 5 * radical (m * (5 ^ n - m))) ∧
      IsLeast (abcRadicals (5 ^ n)) (5 * a n)) ∧
    (abcOn (Set.range (fun n : ℕ => (5 : ℕ) ^ n)) ↔
      Tendsto (fun n : ℕ => Real.log (a n) / n) atTop (𝓝 (Real.log 5))) ∧
    (abcOn Set.univ →
      Tendsto (fun n : ℕ => Real.log (a n) / n) atTop (𝓝 (Real.log 5))) ∧
    (∀ K N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧ K * (5 * a n) < 5 ^ n) := by sorry

end OMA.S_oeis_a147800_c2
