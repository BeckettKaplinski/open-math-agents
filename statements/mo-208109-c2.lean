-- corrects: mo-208109
import Mathlib

/-!
原题 https://mathoverflow.net/questions/208109
这里用 J 表示中心化矩阵，原帖回答记作 P，回答中的全 1 矩阵记作 allOnes。
经典多维尺度分析对逐项平方的 H 做双中心化，得到去均值点集的 Gram 矩阵。
-/

namespace OMA.S_mo_208109_c2

open Matrix

noncomputable def D {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin n) (Fin n) ℝ := of fun i j => dist (x i) (x j)

noncomputable def H {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin n) (Fin n) ℝ := D x ⊙ D x

def allOnes (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := of fun _ _ => 1

noncomputable def J (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (n : ℝ)⁻¹ • allOnes n

noncomputable def centered {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :=
  (-(1 : ℝ) / 2) • (J n * A * J n)

/-- 对任意有限欧氏点集，D 和 H 双中心化并乘以 -1/2 后都半正定。
点互异时，处理后的 D 的核恰为常向量。只要点不全重合，两个原矩阵
各有一个正特征值（计重数），且满足下述上界。点互异时 D 的其余特征值严格为负。 -/
theorem main : ∀ (n d : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)),
    centered (H x) = gram ℝ (fun i => x i - (n : ℝ)⁻¹ • ∑ j, x j) ∧
    (centered (H x)).PosSemidef ∧ (centered (D x)).PosSemidef ∧
    (Function.Injective x → ∀ v : Fin n → ℝ,
      (centered (D x)) *ᵥ v = 0 ↔ ∃ c : ℝ, ∀ i, v i = c) ∧
    ∃ (hD : (D x).IsHermitian) (hH : (H x).IsHermitian),
      (∃ a b, x a ≠ x b) →
      ∃ i j : Fin n, 0 < hD.eigenvalues i ∧ 0 < hH.eigenvalues j ∧
        (∀ k, k ≠ i → hD.eigenvalues k ≤ 0) ∧
        (∀ k, k ≠ j → hH.eigenvalues k ≤ 0) ∧
        (Function.Injective x → ∀ k, k ≠ i → hD.eigenvalues k < 0) ∧
        (hD.eigenvalues i) ^ 2 ≤ ((n : ℝ) - 1) * hH.eigenvalues j := by sorry

end OMA.S_mo_208109_c2
