-- corrects: mo-107992
import Mathlib

/-!
# 有限线性规划在目标与点集同时扰动下的最优点位移

原题见 [MathOverflow 107992](https://mathoverflow.net/questions/107992)。
固定原点集、目标向量和一个最优顶点。若原目标下某点 i 领先 j 的幅度
达到下方阈值，则允许的扰动无法使 j 最优。对每个 j 检查所有 i，
再取保留下来的点到原最优顶点的最大距离 R，就得到位移上界 R + ε。

R 只依赖原问题和两个扰动限额，允许并列最优。若所有与原最优顶点
位置不同的点都被排除，则 R = 0，此时位移小于 ε。
-/

namespace OMA.S_mo_107992_c2

theorem main : ∀ (n m : ℕ) (x : Fin m → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n)) (j₁ : Fin m),
    x j₁ ∈ Set.extremePoints ℝ (convexHull ℝ (Set.range x)) →
    (∀ j, inner ℝ c (x j) ≤ inner ℝ c (x j₁)) →
    ∀ (δ ε : ℝ), 0 < δ → 0 < ε →
    let candidates : Set (Fin m) := {j | ∀ i : Fin m,
      inner ℝ c (x i - x j) < δ * ‖x i - x j‖ + 2 * (‖c‖ + δ) * ε}
    ∃ R : ℝ, IsGreatest ((fun j => ‖x j₁ - x j‖) '' candidates) R ∧
      ∀ (d : EuclideanSpace ℝ (Fin n)) (y : Fin m → EuclideanSpace ℝ (Fin n))
        (j₂ : Fin m), ‖c - d‖ < δ → (∀ j, ‖x j - y j‖ < ε) →
        (∀ j, inner ℝ d (y j) ≤ inner ℝ d (y j₂)) →
        j₂ ∈ candidates ∧ ‖x j₁ - y j₂‖ < R + ε := by
  sorry

end OMA.S_mo_107992_c2
