-- corrects: arxiv-2409.07565
import Mathlib

/-!
# 对称四次双矩阵模型的平方根临界行为

Khalkhali, Pagliaroli, Parfeni and Smith, “Bootstrapping the critical behavior of
multi-matrix models”, https://arxiv.org/abs/2409.07565, 式 (7) 与 §4.1 的 Conjecture 2。

沿 α = β = g 取 §2.1 的形式矩阵积分，用平面图生成函数定义亏格零的自由能。
边界词代表归一化迹，A 和 B 是边的两种颜色。把四次作用量按循环对称性写成
八个各以 g/4 加权的词，每个词中两种颜色出现的次数均为偶数。取迹后正好得到
(g/4) Tr(A⁴ + B⁴ + 2 ABAB + 4 A²B²)。

在一个有根边界上，首边可以与同色边配对，将盘面分成两块，也可以接到一个
权为 -g 的四次顶点，产生其余三条边。这给出平面 Schwinger-Dyson 递推。
消去顶点时 g 的次数降低，配对时边界变短，递推由此唯一确定 Gaussian 分支。

F₀ 取零点归一化。给连通真空图标记一个顶点及其四个位置之一，打开该顶点，
便得到带四条边界边的盘面。除以 4(n+1) 去掉标记。解析分支由全部系数指定。

猜想中的 γ = 1/2 对应于导数中非零的平方根项。写 g = gc + h，原文给出的
常数为 c = 2 和 d = -2/√(-gc)。这里允许任意 c 和非零 d，以检验指数本身。
-/

namespace OMA.S_arxiv_2409_07565_c2

open Filter PowerSeries
open scoped Topology
noncomputable section

inductive Letter where
  | A | B
  deriving DecidableEq

open Letter
abbrev Moments := List Letter → PowerSeries ℝ

/-- 首边颜色为 i、另一种颜色为 j 时，四次顶点上剩余的四种有序三元组。 -/
def vertex (M : Moments) (i j : Letter) (w : List Letter) : PowerSeries ℝ :=
  M (i :: i :: i :: w) + M (i :: j :: j :: w) +
  M (j :: i :: j :: w) + M (j :: j :: i :: w)

def other : Letter → Letter
  | A => B
  | B => A

/-- 有指定边界和 n 个内部四次顶点的带符号平面图系数。切分边界后，两块盘面分配这 n 个顶点。 -/
def diskCoeff (n : ℕ) (w : List Letter) : ℝ :=
  match w with
  | [] => if n = 0 then 1 else 0
  | i :: r =>
    let j := other i
    (∑ k ∈ Finset.range r.length,
      if r[k]? = some i then
        ∑ t : Fin (n+1), diskCoeff t.val (r.take k) * diskCoeff (n - t.val) (r.drop (k+1))
      else 0) -
    match n with
    | 0 => 0
    | m+1 => diskCoeff m (i :: i :: i :: r) + diskCoeff m (i :: j :: j :: r) +
        diskCoeff m (j :: i :: j :: r) + diskCoeff m (j :: j :: i :: r)
termination_by 4*n + w.length
decreasing_by all_goals (simp; omega)

def moment : Moments := fun w => mk (fun n => diskCoeff n w)

/-- 扣除 Gaussian 常数的连通平面真空图生成函数。 -/
def F₀ : PowerSeries ℝ :=
  mk fun n => match n with
    | 0 => 0
    | k+1 => -coeff k (vertex moment A B [A] + vertex moment B A [B]) / (4 * (k + 1 : ℝ))

/-- 从 Gaussian 点沿负实轴延拓自由能的解析芽，端点 gc 待定。 -/
def Branch (f : ℝ → ℝ) (gc : ℝ) : Prop :=
  AnalyticOnNhd ℝ f (Set.Ioc gc 0) ∧
  HasFPowerSeriesAt f (.ofScalars ℝ (fun n => coeff n F₀)) 0

theorem main :
    ∃ (f : ℝ → ℝ) (gc c d : ℝ), gc < 0 ∧ Branch f gc ∧
      d ≠ 0 ∧ Tendsto (fun h : ℝ => (deriv f (gc + h) - c) / Real.sqrt h)
        (𝓝[>] 0) (𝓝 d) := by sorry

end
end OMA.S_arxiv_2409_07565_c2
