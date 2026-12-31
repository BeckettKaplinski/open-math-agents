-- corrects: mo-459818
import Mathlib

namespace OMA.S_mo_459818_c2

open Matrix
open scoped Matrix.Norms.Elementwise ContDiff

abbrev E (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-! MO 459818 的可积性问题。采用列向量约定，偏导数沿固定的标准基计算。
逆矩阵场的全局 Hessian 刻画与原方程的局部可解性分别给出结构和存在性结论。
局部解允许任意常矩阵 M，包括奇异矩阵。 -/

def Compatibility {n : ℕ} (g : E n → Mat n) : Prop :=
  ∀ (x : E n) (i j k : Fin n),
    (∑ s, (g x s i * (fderiv ℝ g x (Pi.single s 1)) j k -
            g x s k * (fderiv ℝ g x (Pi.single s 1)) j i)) = 0

/-- H 是 φ 的欧氏梯度，其 Jacobian 等于 g 的逐点逆矩阵。 -/
def InverseHessian {n : ℕ} (g : E n → Mat n) : Prop :=
  ∃ (φ : E n → ℝ) (H : E n → E n),
    ContDiff ℝ ∞ φ ∧ StrictConvexOn ℝ Set.univ φ ∧ ContDiff ℝ ∞ H ∧
    (∀ x v, fderiv ℝ φ x v = H x ⬝ᵥ v) ∧
    (∀ x v, fderiv ℝ H x v = (g x)⁻¹ *ᵥ v)

/-- 以任意 p 为初值，在原点的某个开邻域上解 DF = g(F) M。 -/
def LocallySolvable {n : ℕ} (g : E n → Mat n) : Prop :=
  ∀ (p : E n) (M : Mat n), ∃ (U : Set (E n)) (F : E n → E n),
    IsOpen U ∧ 0 ∈ U ∧ F 0 = p ∧ ContDiffOn ℝ ∞ F U ∧
    ∀ y ∈ U, ∀ v, fderiv ℝ F y v = g (F y) *ᵥ (M *ᵥ v)

theorem main : ∀ (n : ℕ) (g : E n → Mat n), ContDiff ℝ ∞ g → (∀ x, (g x).PosDef) →
    (Compatibility g ↔ InverseHessian g) ∧
    (Compatibility g ↔ LocallySolvable g) := by
  sorry

end OMA.S_mo_459818_c2
