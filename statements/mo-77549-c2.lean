-- corrects: mo-77549
import Mathlib

/-!
# 非负半正定矩阵的伪逆元素和

原题 https://mathoverflow.net/questions/77549

右侧仅检验 A 的非负性、对角线上界和两个矩阵的半正定性。
第二个矩阵由 A 的三次幂和行和向量的外积构成，奇异情形同样适用。
-/

namespace OMA.S_mo_77549_c2

open Matrix

def IsMoorePenrose {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A * B * A = A ∧ B * A * B = B ∧
  (A * B).transpose = A * B ∧ (B * A).transpose = B * A

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ),
    IsMoorePenrose A B →
    let e : Fin n → ℝ := fun _ => 1
    (A.PosSemidef ∧ (∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1) ∧
      e ⬝ᵥ (B *ᵥ e) ≤ (n : ℝ)) ↔
    (A.PosSemidef ∧ (∀ i j, 0 ≤ A i j) ∧ (∀ i, A i i ≤ 1) ∧
      ((n : ℝ) • (A * A * A) - vecMulVec (A *ᵥ e) (A *ᵥ e)).PosSemidef) := by
  sorry

end OMA.S_mo_77549_c2
