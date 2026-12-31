-- corrects: oeis-a253062
import Mathlib

/-!
# A253062 的递推式和普通生成函数

原题见 https://oeis.org/A253062 ，猜想由 Colin Barker 于 2015 年提出。
这里直接在有限有根树上取极值。子树保留原根，毛毛虫的脊从根向下延伸，
脊外的顶点都是直接接在脊上的叶子。
-/

namespace OMA.S_oeis_a253062_c2

/-- 每个根有任意有限多个孩子。编号只用来区分孩子，即使子树同构也分别计数。 -/
inductive RTree where
  | node (d : ℕ) (child : Fin d → RTree) : RTree

/-- 树的阶，即顶点总数。 -/
def RTree.order : RTree → ℕ
  | .node d child => (∑ i : Fin d, (child i).order) + 1

/--
存在恰有指定顶点数的有根毛毛虫子树。选取根的孩子集合 s 后，
可以全部作为叶子，也可沿其中一个孩子 i 继续脊。后一种情况下，
根和其余的叶子共贡献 |s| 个顶点，i 已计入下方子树。
-/
inductive HasCaterpillar : RTree → ℕ → Prop where
  | star {d : ℕ} {child : Fin d → RTree} (s : Finset (Fin d)) :
      HasCaterpillar (.node d child) (s.card + 1)
  | extend {d m : ℕ} {child : Fin d → RTree} (s : Finset (Fin d)) (i : Fin d)
      (hi : i ∈ s) (tail : HasCaterpillar (child i) m) :
      HasCaterpillar (.node d child) (m + s.card)

/-- 不含 n 阶有根毛毛虫子树的所有有根树的阶。 -/
def orders (n : ℕ) : Set ℕ :=
  {k | ∃ t : RTree, t.order = k ∧ ¬ HasCaterpillar t n}

/-- OEIS 从 n = 1 开始。此时没有可行树，空集在自然数中的上确界为 0。 -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else sSup (orders n)

open PowerSeries in
/-- 从 n = 2 起最大值确实可达。生成函数在整数形式幂级数环中清除分母。 -/
theorem main :
    (∀ n : ℕ, 2 ≤ n → IsGreatest (orders n) (a n)) ∧
    (∀ n : ℕ, 11 ≤ n → (a n : ℤ) = a (n - 1) + 3 * a (n - 3) - 3 * a (n - 4)) ∧
    (PowerSeries.mk (fun n => (a n : ℤ)) * ((X - 1) * (3 * X ^ 3 - 1)) =
      (-X ^ 2 * (X ^ 8 - X ^ 7 + X ^ 6 - X ^ 5 + X ^ 4 + X ^ 3 - X ^ 2 - X - 1) : ℤ⟦X⟧)) := by
  sorry

end OMA.S_oeis_a253062_c2
