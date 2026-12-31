-- corrects: oeis-a288798
import Mathlib

/-!
OEIS A288798 (Rémy Sigrist), https://oeis.org/A288798
从 1 开始，每步选未出现的最小正整数，使相邻两项之差的绝对值
至少有五个不同的素因子。任意前缀都可用足够大的 2310 的倍数
加上末项来延长，故此贪心规则给出字典序最小的序列。
下标从 1 开始。原猜想同时要求正整数的排列性和渐近等价。
-/
namespace OMA.S_oeis_a288798_c2

noncomputable def pre : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | n + 2 => pre (n + 1) ++
      [sInf {k : ℕ | 1 ≤ k ∧ k ∉ pre (n + 1) ∧
        5 ≤ (Nat.dist ((pre (n + 1)).getLastD 0) k).primeFactors.card}]

noncomputable def a (n : ℕ) : ℕ := (pre n).getLastD 0

theorem main :
    (∀ n : ℕ, 1 ≤ n → 1 ≤ a n) ∧
    (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i = a j → i = j) ∧
    (∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m) ∧
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a288798_c2
