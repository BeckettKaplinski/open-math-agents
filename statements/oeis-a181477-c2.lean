-- corrects: oeis-a181477
import Mathlib

/-!
# OEIS A181477，五变量 Schur 多项式的项数

原题 https://oeis.org/A181477 （Wouter Meeussen）。
按评审 https://github.com/lefttosolve2/open-math-agents/issues/182276 的更正，
次数 n 对应 a(n)，相同单项式按系数计重。这里用半标准杨表定义 Schur 多项式，
每张表贡献一项。因此总数是各形状的 s_λ(1,1,1,1,1) 之和。
-/

namespace OMA.S_oeis_a181477_c2

/-- 展开 (1-x)⁻⁵ (1-x²)⁻¹⁰。每个几何级数独立选一项，
五个一次因子和十个二次因子的选项编号都不超过 n。 -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {p : (Fin 5 → Fin (n+1)) × (Fin 10 → Fin (n+1)) //
    (∑ i, (p.1 i).val) + 2 * (∑ j, (p.2 j).val) = n}

/-- 从第 0 行起记录行长，末尾补零。 -/
abbrev Rows := ℕ → ℕ

/-- 从 μ 扩到 ν，每列至多新增一个格子。 -/
def Strip (μ ν : Rows) : Prop :=
  ∀ i, ν (i+1) ≤ μ i ∧ μ i ≤ ν i

/-- 一族表以及每张表的最终形状。 -/
structure Family where
  Tab : Type
  shape : Tab → Rows

/-- 在最外层增加一条水平带，所有新格填入同一个新字母。允许空带。 -/
def extend (F : Family) : Family :=
  ⟨{p : F.Tab × Rows // Strip (F.shape p.1) p.2}, fun t => t.val.2⟩

/-- 半标准杨表的水平带链表示。从空形状出发，第 i 步加入恰好填 i 的格子。
嵌套保证行弱增，水平带保证列严格增。反向取所有填数 ≤ i 的格子就还原链。
每步至多多出一行，所以第 k 步的形状遍历至多 k 行的所有分拆。 -/
def tableaux : ℕ → Family
  | 0 => ⟨Unit, fun _ => fun _ => 0⟩
  | k+1 => extend (tableaux k)

def boxes (k : ℕ) (μ : Rows) : ℕ :=
  ∑ i ∈ Finset.range k, μ i

/-- 按最终形状汇总所有次数为 n、字母为 1 到 5 的表，不合并内容相同的表。 -/
noncomputable def monomials (n : ℕ) : ℕ :=
  Nat.card {t : (tableaux 5).Tab // boxes 5 ((tableaux 5).shape t) = n}

theorem main : ∀ n : ℕ, a n = monomials n := by sorry

end OMA.S_oeis_a181477_c2
