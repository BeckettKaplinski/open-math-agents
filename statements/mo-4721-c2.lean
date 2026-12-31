-- corrects: mo-4721
import Mathlib

/-!
# Hermitian 子空间的正负特征值个数

原题 https://mathoverflow.net/questions/4721

按原帖评论排除零矩阵，按重数计特征值。对任意 k，所求子空间恰好满足
如下唯一性条件：每个秩小于 k 的半正定矩阵 X 都是陪集 X + H 中唯一
的半正定矩阵。与 X 比较的矩阵 Y 没有秩限制。
-/

namespace OMA.S_mo_4721_c2

open Matrix
open scoped ComplexOrder

theorem main : ∀ (n k : ℕ) (H : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ))
    (hH : ∀ A ∈ H, A.IsHermitian),
    (∀ A, ∀ hA : A ∈ H, A ≠ 0 →
      k ≤ Fintype.card {i : Fin n // 0 < (hH A hA).eigenvalues i} ∧
      k ≤ Fintype.card {i : Fin n // (hH A hA).eigenvalues i < 0}) ↔
    (∀ X Y : Matrix (Fin n) (Fin n) ℂ,
      X.PosSemidef → X.rank < k → Y.PosSemidef → X - Y ∈ H → X = Y) := by
  sorry

end OMA.S_mo_4721_c2
