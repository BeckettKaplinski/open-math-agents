-- corrects: mo-419060
import Mathlib

/-!
# 局部域上线性群中正则半单元的存在判据

原题 https://mathoverflow.net/questions/419060

对任意子群 Γ 和它的任意拓扑生成集 S，给出只依赖于 n 的字长界。
取两组独立变量组成矩阵 X 和 Y，令 D 为 XY 的特征多项式与其导数的结式。
只需检查 S 及其逆元组成的长度严格小于 D 的非零单项式数的字。
当 S 有限时，这是有限次在 L 上的多项式互素性检验。

由于 L 是 ℚ_[p] 的有限扩张，L 的代数闭包也是 ℚ_[p] 的代数闭包。
左边按重数列举特征值，右边用特征多项式的可分性作检验。
-/

namespace OMA.S_mo_419060_c2

noncomputable def testPolynomial (n : ℕ) : MvPolynomial (Bool × Fin n × Fin n) ℤ :=
  let M (b : Bool) : Matrix (Fin n) (Fin n) (MvPolynomial (Bool × Fin n × Fin n) ℤ) :=
    Matrix.of fun i j => MvPolynomial.X (b, i, j)
  let f := (M false * M true).charpoly
  Polynomial.resultant f f.derivative n (n - 1)

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (L : Type) [NormedField L] [NormedAlgebra ℚ_[p] L]
      [FiniteDimensional ℚ_[p] L] (n : ℕ)
      (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) L)) (S : Set Γ),
      Dense (Subgroup.closure S : Set Γ) →
      ((∃ g : Γ, (g.val.val.charpoly.aroots (AlgebraicClosure L)).Nodup) ↔
        ∃ w : List Γ, w.length < (testPolynomial n).support.card ∧
          (∀ x ∈ w, x ∈ S ∨ x⁻¹ ∈ S) ∧ w.prod.val.val.charpoly.Separable) := by sorry

end OMA.S_mo_419060_c2
