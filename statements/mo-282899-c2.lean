-- corrects: mo-282899
import Mathlib

/-!
# 欧氏闭球族交集的最小包围球

MathOverflow 282899, https://mathoverflow.net/questions/282899

沿每个单位方向 v 解直线 t ↦ t • v 与各球的交。各判别式非负且任一左端点
不超过任一右端点时，公共区间的两端由左端点的上确界和右端点的下确界给出。
保留所有这些端点，以及满足所有约束的原点（这也处理了零维情形）。

固定中心的半径在上述点集上取最大距离。将这些点提升为 (x, ‖x‖²)，
在其闭凸包上最大化二阶矩减去均值的模平方，即可同时确定最小半径的
平方和唯一中心。这两个公式都直接使用输入球的数据，允许无限指标集。
-/

namespace OMA.S_mo_282899_c2

open Metric Set
open scoped RealInnerProductSpace

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def g {n : ℕ} (S : Set (Space n)) (c : Space n) : ℝ :=
  sInf {R : ℝ | S ⊆ closedBall c R}

noncomputable def discr {n : ℕ} (v u : Space n) (r : ℝ) : ℝ :=
  ⟪v, u⟫ ^ 2 + r ^ 2 - ‖u‖ ^ 2

noncomputable def lo {n : ℕ} (v u : Space n) (r : ℝ) : ℝ :=
  ⟪v, u⟫ - Real.sqrt (discr v u r)

noncomputable def hi {n : ℕ} (v u : Space n) (r : ℝ) : ℝ :=
  ⟪v, u⟫ + Real.sqrt (discr v u r)

def endpoints {n : ℕ} {ι : Type} (u : ι → Space n) (r : ι → ℝ) : Set (Space n) :=
  {x | (x = 0 ∧ ∀ i, ‖u i‖ ≤ r i) ∨
    ∃ v : Space n, ‖v‖ = 1 ∧
      (∀ i, 0 ≤ discr v (u i) (r i)) ∧
      (∀ i j, lo v (u i) (r i) ≤ hi v (u j) (r j)) ∧
      (x = (⨆ i, lo v (u i) (r i)) • v ∨ x = (⨅ i, hi v (u i) (r i)) • v)}

def momentHull {n : ℕ} (P : Set (Space n)) : Set (Space n × ℝ) :=
  closure (convexHull ℝ ((fun x => (x, ‖x‖ ^ 2)) '' P))

noncomputable def variance {n : ℕ} (z : Space n × ℝ) : ℝ :=
  z.2 - ‖z.1‖ ^ 2

theorem main :
    ∀ (n : ℕ) (ι : Type) [Nonempty ι] (u : ι → Space n) (r : ι → ℝ),
      let S := ⋂ i, closedBall (u i) (r i)
      let P := endpoints u r
      let H := momentHull P
      let V := sSup (variance '' H)
      S.Nonempty →
        convexHull ℝ P = S ∧
        (∀ c, g S c = sSup ((fun x => dist x c) '' P) ∧
          (∃ x ∈ P, g S c = dist x c) ∧
          ∀ R, S ⊆ closedBall c R ↔ g S c ≤ R) ∧
        LipschitzWith 1 (g S) ∧
        sInf (range (g S)) = Real.sqrt V ∧
        (∃ z ∈ H, variance z = V) ∧
        (∀ z ∈ H, variance z = V →
          (∀ c, V + dist z.1 c ^ 2 ≤ g S c ^ 2) ∧
          (∀ c, g S c = Real.sqrt V ↔ c = z.1)) := by
  sorry

end OMA.S_mo_282899_c2
