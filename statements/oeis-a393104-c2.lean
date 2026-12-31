-- corrects: oeis-a393104
import Mathlib

namespace OMA.S_oeis_a393104_c2

/-!
OEIS A393104 的前三项是例外。这里从 n = 6 起，求用五个互不全等的
整数边长长方体铺满正方体时的最小总表面积。每块按实际摆放的方向
给出三个半开区间，比较形状时则忽略三条边的次序。
-/

structure Span where
  lo : ℕ
  hi : ℕ

def Span.valid (I : Span) (n : ℕ) : Prop := I.lo < I.hi ∧ I.hi ≤ n

def Span.contains (I : Span) (p : ℕ) : Prop := I.lo ≤ p ∧ p < I.hi

def Span.len (I : Span) : ℤ := (I.hi : ℤ) - I.lo

abbrev Axis := Fin 5 → Span

/-- 每个单位格恰好由一块覆盖，所有区间均非空且落在立方体内。 -/
structure Tiling (n : ℕ) (X Y Z : Axis) : Prop where
  x : ∀ i, (X i).valid n
  y : ∀ i, (Y i).valid n
  z : ∀ i, (Z i).valid n
  fill : ∀ p < n, ∀ q < n, ∀ r < n, ∃! i,
    (X i).contains p ∧ (Y i).contains q ∧ (Z i).contains r

def shape (X Y Z : Axis) (i : Fin 5) : Multiset ℤ :=
  {(X i).len, (Y i).len, (Z i).len}

def halfArea (X Y Z : Axis) : ℤ :=
  ∑ i, ((Y i).len * (Z i).len + (X i).len * ((Y i).len + (Z i).len))

def attainable (n : ℕ) (s : ℤ) : Prop :=
  ∃ X Y Z : Axis, Tiling n X Y Z ∧ Function.Injective (shape X Y Z) ∧
    s = 2 * halfArea X Y Z

/-- A054567 的多项式公式。 -/
def spiral (k : ℤ) : ℤ := 4 * k ^ 2 - 7 * k + 4

/-- 同时断言该表面积可达，且任何合规铺法都不能使它更小。 -/
theorem main : ∀ n : ℕ, 6 ≤ n →
    IsLeast {s : ℤ | attainable n s} (2 * (spiral ((n : ℤ) + 1) + 1)) := by sorry

end OMA.S_oeis_a393104_c2
