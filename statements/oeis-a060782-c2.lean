-- corrects: oeis-a060782
import Mathlib

/-!
# OEIS A060782 一般三角形的曲线 C(n) 的次数

原题见 https://oeis.org/A060782 及 Hatzipolakis、van Lamoen、Wolk、Yiu 的
《Concurrency of four Euler lines》第 9 节。取任意非共线、三边互异的实平面三角形。
这给出一般情形，排除等腰时的特殊降次与等边时的恒等式。用直角坐标计算顶点距离，
tripolar 等于原方程左边减右边，各参数已取 n 次幂。

按代数方程的次数计。偶数次幂直接给出多项式，奇数次幂对三个距离根式分别取
正负共轭并相乘，得到消根的直角坐标方程（保留重数）。结论要求在全平面上
存在表示该式的二元多项式，给出其总次数，并证明零集恰为平方距离方程组
与原三极坐标方程的投影。非负距离给出的原曲线包含于这个代数曲线中。
-/

namespace OMA.S_oeis_a060782_c2

abbrev Point := Bool → ℝ

noncomputable def sqDist (P Q : Point) : ℝ :=
  (P false - Q false)^2 + (P true - Q true)^2

noncomputable def length (P Q : Point) : ℝ := Real.sqrt (sqDist P Q)

def General (A B C : Point) : Prop :=
  (B false - A false) * (C true - A true) ≠ (C false - A false) * (B true - A true) ∧
  length B C ≠ length C A ∧ length C A ≠ length A B ∧ length A B ≠ length B C

def tripolar {R : Type} [CommRing R] (a b c x y z : R) : R :=
  (x - b) * (y - c) * (z - a) - (x - c) * (y - a) * (z - b)

def incidence (n : ℕ) (A B C : Point) (x y z : ℝ) : Prop :=
  tripolar (length B C ^ n) (length C A ^ n) (length A B ^ n) (x^n) (y^n) (z^n) = 0

def onCurve (n : ℕ) (A B C P : Point) : Prop :=
  incidence n A B C (length P A) (length P B) (length P C)

def projected (n : ℕ) (A B C P : Point) : Prop :=
  ∃ x : ℝ, x^2 = sqDist P A ∧
  ∃ y : ℝ, y^2 = sqDist P B ∧
  ∃ z : ℝ, z^2 = sqDist P C ∧ incidence n A B C x y z

noncomputable def signed (i : Bool) (x : ℝ) : ℝ := if i then x else -x

noncomputable def conjugates (f : Bool → Bool → Bool → ℝ) : ℝ :=
  ((f true true true * f true true false) * (f true false true * f true false false)) *
  ((f false true true * f false true false) * (f false false true * f false false false))

noncomputable def equation (n : ℕ) (A B C P : Point) : ℝ :=
  let F := tripolar (length B C ^ n) (length C A ^ n) (length A B ^ n)
  let x := length P A ^ n
  let y := length P B ^ n
  let z := length P C ^ n
  if Even n then F x y z
  else conjugates (fun i j k => F (signed i x) (signed j y) (signed k z))

theorem main : ∀ (A B C : Point), General A B C → ∀ n : ℕ, 1 ≤ n →
    ∃ p : MvPolynomial Bool ℝ, (∀ P : Point, MvPolynomial.eval P p = equation n A B C P) ∧
      (∀ P, onCurve n A B C P → MvPolynomial.eval P p = 0) ∧
      (∀ P, MvPolynomial.eval P p = 0 ↔ projected n A B C P) ∧
      (Even n → p.totalDegree = 2 * n - 1) ∧ (Odd n → p.totalDegree = 16 * n - 2) := by
  sorry

end OMA.S_oeis_a060782_c2
