-- corrects: mo-93337
import Mathlib

/-!
# 多个矩阵在同一合同变换下的带宽

原题 https://mathoverflow.net/questions/93337/bandwidth-reduction-of-multiple-matrices

用所有矩阵的最大半带宽衡量共同带宽，允许任意实可逆换基。
半带宽至多 1 即三对角。任意有限族都能达到不超过 ⌊n/2⌋ 的最小共同半带宽。
从四阶起，即使对稠密正定的 A 和正定对角矩阵，也有最小共同半带宽恰为 2 的例子。
-/

namespace OMA.S_mo_93337_c2

open Matrix

/-- 主对角线两侧距离超过 b 的所有元素都为零。 -/
def Banded {n : ℕ} (b : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, i.val + b < j.val ∨ j.val + b < i.val → M i j = 0

/-- 用 d k 表示第 k 个对角矩阵的对角线。所有矩阵共用同一个可逆矩阵 P。 -/
def Attainable {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (d : Fin m → Fin n → ℝ) (b : ℕ) : Prop :=
  ∃ P : Matrix (Fin n) (Fin n) ℝ, IsUnit P ∧
    Banded b (Pᵀ * A * P) ∧ ∀ k, Banded b (Pᵀ * diagonal (d k) * P)

theorem main :
    (∀ (n m : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (d : Fin m → Fin n → ℝ),
      A.IsSymm → ∃ b ≤ n / 2, IsLeast {w | Attainable A d w} b) ∧
    (∀ n : ℕ, 4 ≤ n →
      ∃ (A : Matrix (Fin n) (Fin n) ℝ) (d : Fin (n + 1) → Fin n → ℝ),
        A.IsSymm ∧ A.PosDef ∧ (∀ i j, 0 < A i j) ∧ (∀ k i, 0 < d k i) ∧
        IsLeast {w | Attainable A d w} 2) := by sorry

end OMA.S_mo_93337_c2
