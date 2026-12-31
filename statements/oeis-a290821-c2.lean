-- corrects: oeis-a290821
import Mathlib

namespace OMA.S_oeis_a290821_c2

/-!
在平面 x+y+z=0 上取距离为三维欧氏距离除以 √2。
三条直线 x=a, y=b, z=c 围出的等边三角形边长为 |a+b+c|。
两种朝向分别对应三个坐标全在下界以上或全在上界以下。
边相接的等边三角形有相同的三组边方向，故可统一选取坐标轴。

用每个点周围的六个开扇区精确记录剖分。三个符号表示沿扇区
进入时各坐标的增减方向，只在点恰好位于分界线上时才用到。
逐扇区计数保证闭三角形的并恰好覆盖目标，且内部互不重叠，
同时允许多个小三角形共用边界。
-/

abbrev Tile := ℤ × ℤ × ℤ

def side (t : Tile) : ℕ := (t.1 + t.2.1 + t.2.2).natAbs

def above (x : ℝ) (up : Bool) (a : ℤ) : Prop :=
  (a : ℝ) < x ∨ ((a : ℝ) = x ∧ up = true)

noncomputable def sector (x y z : ℝ) (i j k : Bool) (t : Tile) : ℤ := by
  classical
  exact if (above x i t.1 ∧ above y j t.2.1 ∧ above z k t.2.2) ∨
    (¬ above x i t.1 ∧ ¬ above y j t.2.1 ∧ ¬ above z k t.2.2) then 1 else 0

def HasPrimitiveDissection (n s : ℕ) : Prop :=
  ∃ (outer : Tile) (tiles : List Tile),
    side outer = s ∧ 0 < s ∧ tiles.length ≤ n ∧
    (∀ t ∈ tiles, 0 < side t) ∧ (tiles.map side).foldr Nat.gcd 0 = 1 ∧
    ∀ (x y z : ℝ), x + y + z = 0 → ∀ i j k : Bool, ¬ (i = j ∧ j = k) →
      (tiles.map (sector x y z i j k)).sum = sector x y z i j k outer

def padovan : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | n + 3 => padovan (n + 1) + padovan n

/-- OEIS A290821 的严格下界。按 a(15) 对应 A000931(19) 修正下标。 -/
theorem main :
    ∀ k : ℕ, 20 < k → ∃ s : ℕ, padovan (k + 4) < s ∧
      HasPrimitiveDissection k s := by sorry

end OMA.S_oeis_a290821_c2
