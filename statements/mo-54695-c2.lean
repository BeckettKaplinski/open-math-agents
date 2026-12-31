-- corrects: mo-54695
import Mathlib

namespace OMA.S_mo_54695_c2

open Matrix
open scoped RealInnerProductSpace

/-!
MathOverflow 54695 问怎样对点组成的数组做 PCA。这里给出一种明确的模型。
每个样本含 p 个 d 维点。每个载荷给每个点一个实权重，所有坐标共用，
所以一个分量的得分仍为 d 维点。特征值度量这个分量的总方差，
并不与原始点一一对应。采用经验分布，分母为 n。

我们比较所有具有 k 个正交归一载荷的模型，允许任意点值编码，误差用
欧氏距离平方衡量。还比较交错展开后的普通协方差与此模型的协方差。
最后的例子说明展开后的特征方向可以无法分解为点权重与坐标方向的乘积。
-/

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {n p d k : ℕ}

noncomputable def centered (X : Fin n → Fin p → Vec d) (i : Fin n) (j : Fin p) : Vec d :=
  X i j - (n : ℝ)⁻¹ • ∑ r, X r j

noncomputable def score (X : Fin n → Fin p → Vec d) (a : Vec p) (i : Fin n) : Vec d :=
  ∑ j, a j • centered X i j

noncomputable def variance (X : Fin n → Fin p → Vec d) (a : Vec p) : ℝ :=
  (∑ i, ‖score X a i‖ ^ 2) / n

noncomputable def total (X : Fin n → Fin p → Vec d) : ℝ :=
  (∑ i, ∑ j, ‖centered X i j‖ ^ 2) / n

noncomputable def pointCov (X : Fin n → Fin p → Vec d) : Matrix (Fin p) (Fin p) ℝ :=
  fun j l => (∑ i, ⟪centered X i j, centered X i l⟫) / n

noncomputable def flatCov (X : Fin n → Fin p → Vec d) :
    Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ :=
  fun s t => (∑ i, centered X i s.1 s.2 * centered X i t.1 t.2) / n

noncomputable def loss (X : Fin n → Fin p → Vec d) (w : Fin k → Vec p)
    (Y : Fin k → Fin n → Vec d) : ℝ :=
  (∑ i, ∑ j, ‖centered X i j - ∑ r, w r j • Y r i‖ ^ 2) / n

theorem main :
    (∀ (n p d : ℕ), 0 < n → 0 < p → 0 < d → ∀ X : Fin n → Fin p → Vec d,
      (∀ j l, pointCov X j l = ∑ t, flatCov X (j, t) (l, t)) ∧
      (∀ Q : Vec d ≃ₗᵢ[ℝ] Vec d, let X' := fun i j => Q (X i j)
        pointCov X' = pointCov X ∧ ∀ a i, score X' a i = Q (score X a i)) ∧
      ∃ (b : OrthonormalBasis (Fin p) ℝ (Vec p)) (v : Fin p → ℝ),
        Antitone v ∧ (∀ r, 0 ≤ v r) ∧
        (∀ r, (pointCov X).toEuclideanLin (b r) = v r • b r) ∧
        (∀ r, variance X (b r) = v r) ∧
        (∀ r s, r ≠ s → (∑ i, ⟪score X (b r) i, score X (b s) i⟫) / n = 0) ∧
        (∑ r, v r) = total X ∧
        ∀ k (hk : k ≤ p),
          let top := fun r : Fin k => b (Fin.castLE hk r)
          Orthonormal ℝ top ∧
          loss X top (score X ∘ top) = total X - (∑ r, variance X (top r)) ∧
          ∀ w : Fin k → Vec p, Orthonormal ℝ w →
            (∑ r, variance X (w r)) ≤ (∑ r, variance X (top r)) ∧
            ∀ Y, loss X top (score X ∘ top) ≤ loss X w Y) ∧
    (∃ (X : Fin 2 → Fin 2 → Vec 2) (u : Fin 2 × Fin 2 → ℝ),
      pointCov X = 1 ∧ u ≠ 0 ∧ flatCov X *ᵥ u = (2 : ℝ) • u ∧
      ¬ ∃ a c : Fin 2 → ℝ, ∀ j t, u (j, t) = a j * c t) := by sorry

end OMA.S_mo_54695_c2
