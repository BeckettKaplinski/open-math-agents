-- corrects: mo-306041
import Mathlib

/-!
# Relation between coefficients of expansions
https://mathoverflow.net/questions/306041/relation-between-coefficients-of-expansions

对每个次数上界 n 给出一个秩判据。矩阵有 n+1 列，两组行均由整数编号。
第一组控制分母与 A 的卷积在 [0,n] 外的系数。区间内的系数已经确定了分子，
所以第二组可直接比较变换后的分子和 B 乘以变换后的分母。取 a=d=1、c=0、
b 为平移量的相反数就包含了平移问题。允许两处有极点。
-/

namespace OMA.S_mo_306041_c2

open Polynomial

noncomputable def t (F : Type) [Field F] : LaurentSeries F :=
  HahnSeries.single 1 1

variable {F : Type} [Field F]

noncomputable def arg (a b c d : F) : LaurentSeries F :=
  (algebraMap F (LaurentSeries F) a * t F + algebraMap F (LaurentSeries F) b) /
  (algebraMap F (LaurentSeries F) c * t F + algebraMap F (LaurentSeries F) d)

/-- 清除公共分母 (cX+d)^n 后，第 i 个单项式的像。 -/
noncomputable def imageMonomial (a b c d : F) (n : ℕ) (i : Fin (n + 1)) : F[X] :=
  (C a * X + C b) ^ i.val * (C c * X + C d) ^ (n - i.val)

/-- 有限卷积，只使用 S 的系数。取 S = 1 时得到 P 在整数指标上的系数。 -/
noncomputable def convCoeff (P : F[X]) (S : LaurentSeries F) (j : ℤ) : F :=
  ∑ m ∈ Finset.range (P.natDegree + 1), P.coeff m * S.coeff (j - (m : ℤ))

noncomputable def relationMatrix (a b c d : F) (A B : LaurentSeries F) (n : ℕ) :
    Matrix (ℤ ⊕ ℤ) (Fin (n + 1)) F :=
  Matrix.of fun r i =>
    match r with
    | .inl j => if 0 ≤ j ∧ j ≤ (n : ℤ) then 0 else A.coeff (j - i.val)
    | .inr j =>
        (∑ k : Fin (n + 1), A.coeff ((k.val : ℤ) - i.val) *
          convCoeff (imageMonomial a b c d n k) 1 j) -
        convCoeff (imageMonomial a b c d n i) B j

/-- 同一有理函数在 t 和 (at+b)/(ct+d) 处的展开，恰由一族逐渐放宽的秩条件刻画。 -/
theorem main : ∀ (F : Type) [Field F] (a b c d : F), a * d - b * c ≠ 0 →
    ∀ (A B : LaurentSeries F) (n : ℕ),
    (∃ p q : F[X], p.natDegree ≤ n ∧ q.natDegree ≤ n ∧ q ≠ 0 ∧
      A = aeval (t F) p / aeval (t F) q ∧
      B = aeval (arg a b c d) p / aeval (arg a b c d) q) ↔
    (relationMatrix a b c d A B n).rank ≤ n := by sorry

end OMA.S_mo_306041_c2
