-- corrects: oeis-a226917
import Mathlib

/-!
# OEIS A226917 的递推式与普通生成函数

原题见 https://oeis.org/A226917 （Colin Barker，2014）。按顶点在书脊上的顺序重新编号后，完全图的
两页画法由各边所在的页描述。同页两条边的端点交错时贡献一个交叉。

这里使用 Ábrego 等人《The 2-page crossing number of K_n》推论 22 (arXiv:1206.5669) 和
Philipp Hungerländer《The k-page crossing number of the complete graph》
(arXiv:2612.44632) 第 7.3 节对这项计数的组合表述。将书脊闭合为圆，
允许旋转、反射及整页互换。圆周相邻点的连边不参与交叉，其页别不计。
这正是文献计算 A226917 所用的球面等价类。定义改编自 Hungerländer
的 KPageCrossing 项目 v14 (Apache-2.0)，此处单独列出等价关系与代表系条件。
-/

namespace OMA.S_oeis_a226917_c2

/-- 位置互异，边无向。对角项 `page i i` 不参与任何计数。 -/
structure BookDrawing (n k : ℕ) where
  pos : Fin n → ℕ
  pos_inj : ∀ i j, pos i = pos j → i = j
  page : Fin n → Fin n → Fin k
  page_symm : ∀ i j, page i j = page j i

def sumFin (n : ℕ) (f : Fin n → ℕ) : ℕ := ((List.finRange n).map f).sum

def crossings {n k : ℕ} (D : BookDrawing n k) : ℕ :=
  sumFin n fun a => sumFin n fun b => sumFin n fun c => sumFin n fun d =>
    if (D.pos a < D.pos b ∧ D.pos b < D.pos c ∧ D.pos c < D.pos d) ∧
        D.page a c = D.page b d then 1 else 0

/-- 在所有顶点次序与分页方案中取最少交叉数。 -/
def IsCrossingNumber (n k c : ℕ) : Prop :=
  (∃ D : BookDrawing n k, crossings D = c) ∧ ∀ D : BookDrawing n k, c ≤ crossings D

/-- 按圆周顺序编号的两页画法在二面体对称与换页下等价。 -/
def SameDrawing {n : ℕ} (D D' : BookDrawing n 2) : Prop :=
  ∃ (σ : Fin n → Fin n) (π : Fin 2 → Fin 2),
    ((∃ s, ∀ i, (σ i).val = (i.val + s) % n) ∨
     (∃ s, ∀ i, ((σ i).val + i.val) % n = s)) ∧
    (∀ p q, π p = π q → p = q) ∧
    ∀ i j, i.val + 2 ≤ j.val → j.val + 2 ≤ i.val + n →
      D'.page (σ i) (σ j) = π (D.page i j)

/-- 恰有 `N` 类。给出一个由最优画法组成、两两不等价且覆盖所有类的代表系。 -/
def HasCount (n N : ℕ) : Prop :=
  ∃ f : Fin N → BookDrawing n 2,
    (∀ a, (∀ i, (f a).pos i = i.val) ∧ IsCrossingNumber n 2 (crossings (f a))) ∧
    (∀ a b, SameDrawing (f a) (f b) → a = b) ∧
    ∀ D : BookDrawing n 2, (∀ i, D.pos i = i.val) → IsCrossingNumber n 2 (crossings D) →
      ∃ a, SameDrawing (f a) D

open PowerSeries

/-- 从 `n = 2` 起，`a n` 是 `K_(2n+1)` 的最优两页画法类数。两项猜想同时成立。
生成函数等式已乘去分母，递推式在自然数上移项书写。 -/
theorem main :
    ∃ a : ℕ → ℕ, a 0 = 0 ∧ a 1 = 0 ∧
      (∀ n ≥ 2, HasCount (2 * n + 1) (a n)) ∧
      (∀ n : ℕ, a (n+6) + 2 * a (n+4) + 8 * a (n+3) =
        4 * a (n+5) + 8 * a (n+2)) ∧
      PowerSeries.mk (fun n => (a n : ℤ)) * ((2 * X - 1) ^ 2 * (2 * X ^ 2 - 1)) =
        (-(X ^ 2 * (5 * X ^ 3 - 5 * X ^ 2 + 1)) : PowerSeries ℤ) := by sorry

end OMA.S_oeis_a226917_c2
