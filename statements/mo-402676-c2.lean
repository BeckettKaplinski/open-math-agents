-- corrects: mo-402676
import Mathlib

/-!
# 单位正方形中第 k 小点对距离的期望和集中界

原题见 https://mathoverflow.net/questions/402676 。
按照 Sangchul Lee 在回答中提出的思路，用两个独立均匀点的距离分布 F 的
k / N 分位数 q 来估计第 k 小距离的期望，其中 N 为无序点对总数。
所有坐标独立，服从单位区间上的 Lebesgue 概率测度。距离使用欧氏度量。

g 取 q 两侧半径 r 处的较小概率差。若某侧已到达或超出支撑端点，
该侧严格尾事件为空，相应的差记作 1。

定理同时给出使用实际概率差的 B 和只依赖 n、r 的显式上界。
取 r = n^(-1/9) 可得期望与 q 的绝对误差为 O(n^(-1/9))。
固定正半径时，偏离期望的尾概率为 O(1/n)。这两项估计对所有 k 一致成立。
-/

namespace OMA.S_mo_402676_c2

open MeasureTheory
open scoped unitInterval

abbrev Point := I × I
abbrev Sample (n : ℕ) := Fin n → Point

noncomputable def square : Measure Point :=
  (volume : Measure I).prod (volume : Measure I)

noncomputable def sampleLaw (n : ℕ) : Measure (Sample n) :=
  Measure.pi (fun _ : Fin n => square)

noncomputable def separation (z : Point × Point) : ℝ :=
  Real.sqrt (((z.1.1 : ℝ) - z.2.1) ^ 2 + ((z.1.2 : ℝ) - z.2.2) ^ 2)

noncomputable def F (t : ℝ) : ℝ :=
  (square.prod square).real {z | separation z ≤ t}

noncomputable def quantile (p : ℝ) : ℝ := sInf {t | p ≤ F t}

def edges (n : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun e => e.1 < e.2)

/-- 每对不同编号只计一次，距离相等时保留重数。 -/
noncomputable def count {n : ℕ} (t : ℝ) (x : Sample n) : ℝ :=
  ∑ e ∈ edges n, if separation (x e.1, x e.2) ≤ t then (1 : ℝ) else 0

noncomputable def distanceOrder {n : ℕ} (k : ℕ) (x : Sample n) : ℝ :=
  sInf {t | (k : ℝ) ≤ count t x}

noncomputable def gap (p q r : ℝ) : ℝ :=
  min (if q ≤ r then 1 else p - F (q - r))
      (if Real.sqrt 2 ≤ q + r then 1 else F (q + r) - p)

/-- 排名从 1 开始。最后两个不等式均以实际期望 m 为中心。 -/
theorem main :
    ∀ (n k : ℕ), 2 ≤ n → 1 ≤ k → k ≤ n.choose 2 →
    ∀ r : ℝ, 0 < r → r ≤ Real.sqrt 2 →
    let N : ℝ := n.choose 2
    let p := (k : ℝ) / N
    let q := quantile p
    let g := gap p q r
    let B := (n : ℝ) / (N * g ^ 2)
    let μ := sampleLaw n
    let D := distanceOrder (n := n) k
    let m := ∫ x, D x ∂μ
    (r / (2 * Real.sqrt 2)) ^ 4 ≤ g ∧
    B ≤ 8192 / (((n : ℝ) - 1) * r ^ 8) ∧
    |m - q| ≤ r + Real.sqrt 2 * B ∧
    μ.real {x | r < |D x - q|} ≤ 2 * B ∧
    μ.real {x | 2 * r + Real.sqrt 2 * B < |D x - m|} ≤ 2 * B ∧
    μ.real {x | 3 * r < |D x - m|} ≤ max 2 (Real.sqrt 2 / r) * B := by
  sorry

end OMA.S_mo_402676_c2
