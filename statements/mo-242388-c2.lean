-- corrects: mo-242388
import Mathlib

/-!
MathOverflow 242388, Collecting stones in n buckets
https://mathoverflow.net/questions/242388/collecting-stones-in-n-buckets/242462

石子对的计数思路来自 Douglas Zare 的回答。这里将它推广到两个阈值，
再用非空桶数的期望变化估计长时间下的分布。
-/

namespace OMA.S_mo_242388_c2

open Filter
open scoped BigOperators Topology

abbrev Assignment (n : ℕ) := Fin n → Fin n

/-- 从每桶一颗石子开始。最后一步的映射排在历史的首位。 -/
def destination {n : ℕ} : (i : ℕ) → (Fin i → Assignment n) → Assignment n
  | 0, _ => id
  | i + 1, s => s 0 ∘ destination i (fun j => s j.succ)

def load {n : ℕ} (g : Assignment n) (j : Fin n) : ℕ :=
  (Finset.univ.filter fun x => g x = j).card

/-- 即使 k = 0 也只计非空桶。 -/
def heavy {n : ℕ} (g : Assignment n) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j => max 1 k ≤ load g j

noncomputable def hit {n : ℕ} (g : Assignment n) (b k : ℕ) : ℝ :=
  if b ≤ (heavy g k).card then 1 else 0

/-- 在所有映射历史上取均匀平均，每一步各桶独立均匀地选择新桶。 -/
noncomputable def tailProb (n i b k : ℕ) : ℝ :=
  𝔼 s : Fin i → Assignment n, hit (destination i s) b k

/-- 同桶和异桶石子对分别给出两个二维尾界。第三个不等式控制最大桶的下尾。
两个指定石子仍分开给出未完全合并概率的下界。非空桶数的漂移给出统一指数误差界。
只要步数与 n 之比趋于无穷，任意随 n 变化的两个阈值下，尾概率都趋近于
所有石子聚在同一桶时的事件指示值。 -/
theorem main :
    (∀ n i b k : ℕ, 0 < n → 0 < b → 0 < k →
      let p := tailProb n i b k
      let q := (1 - 1 / (n : ℝ)) ^ i
      (n < b * k → p = 0) ∧
      (b : ℝ) * k * (k - 1 : ℝ) * p ≤ (n : ℝ) * (n - 1 : ℝ) * (1 - q) ∧
      ((b : ℝ) - 1) * k * (2 * n - (b : ℝ) * k) * p ≤ (n : ℝ) * (n - 1 : ℝ) * q ∧
      (b = 1 → ((n : ℝ) - k + 1) * (1 - p) ≤ ((n : ℝ) - 1) * q)) ∧
    (∀ n i : ℕ, 2 ≤ n → (1 - 1 / (n : ℝ)) ^ i ≤ tailProb n i 2 1) ∧
    (∀ n i b k : ℕ, 0 < n →
      |tailProb n i b k - (if b = 0 ∨ (b = 1 ∧ k ≤ n) then 1 else 0)| ≤
        2 * Real.exp (-((i : ℝ) / n / 3))) ∧
    (∀ i b k : ℕ → ℕ,
      Tendsto (fun n => (i n : ℝ) / n) atTop atTop →
      Tendsto (fun n => tailProb n (i n) (b n) (k n) -
        (if b n = 0 ∨ (b n = 1 ∧ k n ≤ n) then 1 else 0)) atTop (𝓝 0)) := by sorry

end OMA.S_mo_242388_c2
