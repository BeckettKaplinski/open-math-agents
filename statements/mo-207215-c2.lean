-- corrects: mo-207215
import Mathlib

namespace OMA.S_mo_207215_c2

/-!
MathOverflow 207215，弱相关 Bernoulli 场。

给出与相同边缘分布的独立场的比较。将各点的指数因子写成最小值加上
振幅乘以取最大值的事件指示函数。原题的协方差界是单侧的，因此它直接
控制异号权重对应的损失。同号时可以使用协方差负部，也可只用边缘概率。

对展开式中的每个非空子集 A，固定其中一点 i，用并集界估计 i 处事件
发生且其他点至少有一个事件失败的概率，再取所有 i 中最好的界。
单点损失为零。三点及以上保留额外误差，因为两两独立不能推出联合独立。

例如只有两个点且 f₁ > 0 > f₂ 时，Δ 至多为
|exp(f₁) - 1| |exp(f₂) - 1| c exp(-C d₁₂)。
若两点取同一个公平随机位，真实缺口为两个振幅之积的四分之一，
因此在 c exp(-C d₁₂) < 1/4 时，删去协方差假设就会使结论失效。
反之，两个互补的公平随机位在任意距离都可有协方差 -1/4，
这解释了同号情形为何需要单独处理。
-/

abbrev Sites (d : ℕ) := Fin d → ℤ

noncomputable def separation {d : ℕ} (u v : Sites d) : ℝ :=
  Real.sqrt (∑ j, ((u j : ℝ) - v j) ^ 2)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Law (ι : Type) := (ι → Bool) → ℝ

noncomputable def mean (p : Law ι) (F : (ι → Bool) → ℝ) : ℝ :=
  ∑ x, p x * F x

def bit (x : ι → Bool) (i : ι) : ℝ := if x i then 1 else 0

noncomputable def cov (p : Law ι) (i j : ι) : ℝ :=
  mean p (fun x => bit x i * bit x j) -
    mean p (fun x => bit x i) * mean p (fun x => bit x j)

noncomputable def hit (f : ι → ℝ) (x : ι → Bool) (i : ι) : ℝ :=
  if 0 ≤ f i then bit x i else 1 - bit x i

noncomputable def marginal (p : Law ι) (f : ι → ℝ) (i : ι) : ℝ :=
  mean p (fun x => hit f x i)

/-- 只用边缘概率时，两个事件的概率乘积与交集概率之差的最优上界。 -/
noncomputable def frechet (q : ι → ℝ) (i j : ι) : ℝ :=
  min (q i * q j) ((1 - q i) * (1 - q j))

/-- r 是距离估计，b 用来控制同号项的损失。 -/
noncomputable def pairCost (f q : ι → ℝ) (c C : ℝ) (r b : ι → ι → ℝ) (i j : ι) : ℝ :=
  min (frechet q i j)
    (if (0 ≤ f i ↔ 0 ≤ f j) then b i j else c * Real.exp (-C * r i j))

noncomputable def loss (q : ι → ℝ) (B : ι → ι → ℝ) (A : Finset ι) : ℝ :=
  if h : A.Nonempty then
    min (∏ i ∈ A, q i) (A.inf' h fun i =>
      q i * ((∏ j ∈ A.erase i, q j) - 1 + ∑ j ∈ A.erase i, (1 - q j)) +
        ∑ j ∈ A.erase i, B i j)
  else 0

noncomputable def weight (f : ι → ℝ) (A : Finset ι) : ℝ :=
  (∏ i ∈ A, |Real.exp (f i) - 1|) * ∏ i ∈ Finset.univ \ A, Real.exp (min 0 (f i))

noncomputable def errorTerm (f q : ι → ℝ) (B : ι → ι → ℝ) : ℝ :=
  ∑ A ∈ (Finset.univ : Finset ι).powerset, weight f A * loss q B A

/-- 最后一项给出仅依赖边缘概率和距离下界的误差上界，可直接取 r 为欧氏距离。 -/
theorem main : ∀ (d : ℕ) (Λ : Finset (Sites d)) (p : Law Λ) (c C : ℝ),
    (∀ x, 0 ≤ p x) → (∑ x, p x) = 1 → 0 < c → 0 < C →
    (∀ i j : Λ, cov p i j ≤ c * Real.exp (-C * separation i.val j.val)) →
    ∀ f : Λ → ℝ,
      let q := marginal p f
      let Δ := errorTerm f q (pairCost f q c C (fun i j => separation i.val j.val)
        (fun i j => max 0 (-cov p i j)))
      0 ≤ Δ ∧
      (∏ i, mean p (fun x => Real.exp (f i * bit x i))) - Δ ≤
        mean p (fun x => Real.exp (∑ i, f i * bit x i)) ∧
      ∀ r : Λ → Λ → ℝ, (∀ i j, r i j ≤ separation i.val j.val) →
        Δ ≤ errorTerm f q (pairCost f q c C r (frechet q)) := by
  sorry

end OMA.S_mo_207215_c2
