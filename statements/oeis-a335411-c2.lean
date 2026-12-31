-- corrects: oeis-a335411
import Mathlib

/-!
# 等边三角形三个内角各作 n 等分后的顶点数（OEIS A335411）

https://oeis.org/A335411 中 Colin Barker 的递推与生成函数猜想。

按 A、B、C 的循环顺序，分别从 AB、BC、CA 向内量取角 iπ/(3n)、jπ/(3n)、
kπ/(3n)。编号从 1 到 n-1。由三角形式的 Ceva 定理，三条线段在三角形内部
共点当且仅当这三个角的正弦之积等于各自在 π/3 内所余角的正弦之积。

三个原顶点和每条内部射线在对边的端点共 3n 个。来自不同顶点的两条内部
射线总在内部相交，故按射线对计有 3(n-1)² 个交点。每个三线共点被数了三次，
应扣除两次。来自同一顶点的不同射线在内部不相交，故没有更高重数。
-/

namespace OMA.S_oeis_a335411_c2

open PowerSeries

noncomputable def angle (n i : ℕ) : ℝ := Real.pi * i / (3*n)

def concurrent (n i j k : ℕ) : Prop :=
  Real.sin (angle n i) * Real.sin (angle n j) * Real.sin (angle n k) =
    Real.sin (Real.pi/3 - angle n i) * Real.sin (Real.pi/3 - angle n j) *
      Real.sin (Real.pi/3 - angle n k)

open scoped Classical in
noncomputable def triples (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  let s := Finset.Ioo 0 n
  (s ×ˢ s ×ˢ s).filter fun t =>
    concurrent n t.1 t.2.1 t.2.2

noncomputable def a (n : ℕ) : ℤ :=
  if n = 0 then 0 else 3 * (n : ℤ) + 3 * ((n : ℤ) - 1)^2 - 2 * (triples n).card

theorem main :
    (∀ n : ℕ, 13 < n →
      a n = a (n-1) + a (n-2) - a (n-3) + a (n-10) - a (n-11) - a (n-12) + a (n-13)) ∧
    PowerSeries.mk a * ((1 - X)^3 * (1 + X)^2 * (1 - X + X^2 - X^3 + X^4) *
      (1 + X + X^2 + X^3 + X^4)) =
    (X * (3 + 4*X + 11*X^2 + 24*X^4 + 24*X^6 + 24*X^8 - 24*X^9 +
      45*X^10 + 20*X^11 - 11*X^12) : PowerSeries ℤ) := by sorry

end OMA.S_oeis_a335411_c2
