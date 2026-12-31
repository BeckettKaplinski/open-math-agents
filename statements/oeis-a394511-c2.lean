-- corrects: oeis-a394511
import Mathlib

/-!
# OEIS A394511，截角正方形铺砌上的最小连通围壳

来源 https://oeis.org/A394511 ，Peter Exley 的猜想。
把正方格的每个顶点截成一个正方形，原来的面成为八边形。
用整数格点标记八边形的中心，正方形 `sq i j` 的中心在
`(i + 1/2, j + 1/2)`。每个八边形与四个轴向八边形及四个正方形共边，
每个正方形只与围绕它的四个八边形共边。
-/

namespace OMA.S_oeis_a394511_c2

inductive Cell where
  | oct (x y : ℤ)
  | sq (i j : ℤ)
  deriving DecidableEq

/-- 4.8.8 铺砌中的共边关系。 -/
def Adj : Cell → Cell → Prop
  | .oct x y, .oct u v =>
      (x = u ∧ (y + 1 = v ∨ v + 1 = y)) ∨
      (y = v ∧ (x + 1 = u ∨ u + 1 = x))
  | .sq i j, .oct x y | .oct x y, .sq i j =>
      (x = i ∨ x = i + 1) ∧ (y = j ∨ y = j + 1)
  | .sq _ _, .sq _ _ => False

def Step (D : Set Cell) (u v : Cell) : Prop :=
  u ∈ D ∧ v ∈ D ∧ Adj u v

/-- 任意两格之间都存在完全位于 D 内的有限共边路径。 -/
def CellConnected (D : Set Cell) : Prop :=
  D.Nonempty ∧ ∀ u ∈ D, ∀ v ∈ D, Relation.ReflTransGen (Step D) u v

def corona (H : Finset Cell) : Set Cell :=
  {v | v ∉ H ∧ ∃ u ∈ H, Adj u v}

def exterior (H S : Finset Cell) : Set Cell :=
  {v | v ∉ H ∧ v ∉ S}

/-- 洞和围壳均有限，外部连通性在整张无限铺砌上判断。 -/
def Encloses (n : ℕ) (H S : Finset Cell) : Prop :=
  H.card = n ∧ CellConnected ↑H ∧ Disjoint H S ∧ corona H ⊆ (S : Set Cell) ∧
  CellConnected ↑S ∧ CellConnected (exterior H S)

def shellSizes (n : ℕ) : Set ℕ :=
  {k | ∃ H S : Finset Cell, Encloses n H S ∧ S.card = k}

noncomputable def a (n : ℕ) : ℕ := sInf (shellSizes n)

/-- 每个正整数 n 都有最小围壳恰为洞的 corona 的最优构形。
从 n = 6 起，猜想的最小值为 2 倍的 ⌈(n + 17) / 5⌉。 -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → ∃ H S : Finset Cell,
      Encloses n H S ∧ S.card = a n ∧ (S : Set Cell) = corona H) ∧
    (∀ n : ℕ, 6 ≤ n → a n = 2 * ((n + 21) / 5)) := by sorry

end OMA.S_oeis_a394511_c2
