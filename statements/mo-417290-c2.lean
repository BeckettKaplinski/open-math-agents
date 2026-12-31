-- corrects: mo-417290
import Mathlib

/-!
# 球面独立均匀样本的直径分布
https://mathoverflow.net/questions/417290/tightly-placed-sphere-caps

取 M = k + 1。枚举各项在 -M-1 到 M-1 之间的 n × (d+1) 整数矩阵 a。
令 zᵢⱼ = (aᵢⱼ + 1)/M。每一行 zᵢ 是边长 1/M 的半开立方体的右上顶点。
将径向投影后的弦长不等式乘以两行的范数，避免除以零。
检验中的误差项补偿顶点与球内样本之间至多 √(d+1)/M 的偏差。
通过检验的矩阵数乘以单元体积，再除以单位球体积的 n 次方，
给出有限计算的上界。所有上界的下确界和极限都等于所求概率。

还可直接用第一个样本点及其对径点附近的球冠给出显式双边估计。
-/

namespace OMA.S_mo_417290_c2

open MeasureTheory Filter
open scoped ENNReal Topology

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))
abbrev S (d : ℕ) := Metric.sphere (0 : E d) 1

noncomputable def uniform (d : ℕ) : Measure (S d) :=
  ProbabilityTheory.cond (volume : Measure (E d)).toSphere Set.univ

noncomputable def probability (d n : ℕ) (r : ℝ) : ℝ≥0∞ :=
  (Measure.pi fun _ : Fin n => uniform d) {x | ∀ i j, dist (x i) (x j) ≤ r}

abbrev Index (d n : ℕ) := Fin n → Fin (d + 1) → ℤ

noncomputable def vertex {d n : ℕ} (k : ℕ) (a : Index d n) : Fin n → E d :=
  fun i => WithLp.toLp 2 (fun j => ((a i j : ℝ) + 1) / (↑(k + 1 : ℕ) : ℝ))

noncomputable def tolerance (d k : ℕ) : ℝ :=
  Real.sqrt (↑(d + 1 : ℕ) : ℝ) * (1 / (↑(k + 1 : ℕ) : ℝ))

def fits {d n : ℕ} (r e : ℝ) (z : Fin n → E d) : Prop :=
  (∀ i, ‖z i‖ ≤ 1 + e) ∧
  ∀ i j, dist (‖z j‖ • z i) (‖z i‖ • z j) ≤
    ‖z i‖ * ‖z j‖ * r + 2 * e * (‖z i‖ + ‖z j‖)

open Classical in
noncomputable def hits (d n : ℕ) (r : ℝ) (k : ℕ) : Finset (Index d n) :=
  (Finset.Icc (fun _ _ => -(k : ℤ) - 2) (fun _ _ => (k : ℤ)) : Finset (Index d n)).filter
    fun a => fits r (tolerance d k) (vertex k a)

noncomputable def ballVolume (d : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt Real.pi ^ (d + 1) / Real.Gamma ((↑(d + 1 : ℕ) : ℝ) / 2 + 1))

noncomputable def upper (d n : ℕ) (r : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ((hits d n r k).card * (1 / (↑(k + 1 : ℕ) : ℝ≥0∞) ^ (d + 1)) ^ n) / ballVolume d ^ n

theorem main : ∀ (d n : ℕ), 0 < n → ∀ r : ℝ, 0 < r →
    probability d n r = (⨅ k : ℕ, upper d n r k) ∧
    Tendsto (upper d n r) atTop (𝓝 (probability d n r)) ∧
    (2 ≤ r → probability d n r = 1) ∧
    (r < 2 →
      (ENNReal.ofReal (r / 8) ^ (d + 1)) ^ (n - 1) ≤ probability d n r ∧
      probability d n r ≤ (1 - ENNReal.ofReal ((2 - r) / 4) ^ (d + 1)) ^ (n - 1)) := by sorry

end OMA.S_mo_417290_c2
