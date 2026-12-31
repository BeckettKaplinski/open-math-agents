-- corrects: mo-348553
import Mathlib

/-!
# 分割能否改变非齐次 Poisson 过程的最大似然估计量的期望？

https://mathoverflow.net/questions/348553#comment875268_348553

可以。对任意正样本量和 0 < s < T，存在同一个连续正强度族，参数为
非负标量 β（单坐标情形），对参数光滑。只要首个分点 u 落在 [s,T]，
唯一 MLE 的期望就是 E β u，且关于 u 严格递增。这里允许只有一段，此时 u = T。
因此从单段出发，在 [s,T) 中插入一个分点会降低期望。在这个范围内移动该点
也会改变期望，而固定首个分点、只细分其后的区间则保持期望不变。

证明取 r = 1/(nT)，f(z,β) = r + (2β/s²) max(s-z,0)。首段包含整个信号，
背景均值为 d = ur。若首段的总计数为 K，则 MLE 为 max(0,K/n-d)，
其期望为 β + d exp(-n(β+d))。这里 n d ≤ 1，截断只在 K = 0 时改变估计值。

各列为独立样本，各行为互不相交时间段的正向增量。因 N(0) = 0，增量和
分割点处的观测可互相恢复。独立 Poisson 增量的联合质量恰好是下方的乘积。
对所有计数矩阵求和给出无条件期望，两个 HasSum 同时要求归一化和期望收敛。
-/

namespace OMA.S_mo_348553_c2

open scoped ContDiff

noncomputable def likelihood {m n : ℕ} (f : ℝ → ℝ → ℝ) (t : Fin (m+1) → ℝ)
    (x : Fin m → Fin n → ℕ) (b : ℝ) : ℝ :=
  ∏ i : Fin m, ∏ j : Fin n,
    let μ := ∫ z in t i.castSucc..t i.succ, f z b
    Real.exp (-μ) * μ ^ (x i j) / (x i j).factorial

theorem main : ∀ n : ℕ, 0 < n → ∀ s T : ℝ, 0 < s → s < T →
    ∃ (f E : ℝ → ℝ → ℝ),
      (∀ b : ℝ, 0 ≤ b → Continuous (fun z => f z b) ∧ ∀ z, 0 < f z b) ∧
      (∀ z, ContDiff ℝ ∞ (f z)) ∧
      (∀ b : ℝ, 0 < b → f s b < f 0 b) ∧
      (∀ b : ℝ, 0 ≤ b → StrictMonoOn (E b) (Set.Icc s T)) ∧
      ∀ (k : ℕ) (t : Fin (k+2) → ℝ), StrictMono t → t 0 = 0 →
        t (Fin.last (k+1)) = T → s ≤ t (Fin.succ 0) →
        ∃ est : (Fin (k+1) → Fin n → ℕ) → ℝ,
          (∀ x, 0 ≤ est x ∧ ∀ c : ℝ, 0 ≤ c → c ≠ est x →
            likelihood f t x c < likelihood f t x (est x)) ∧
          ∀ b : ℝ, 0 ≤ b →
            HasSum (fun x : Fin (k+1) → Fin n → ℕ => likelihood f t x b) 1 ∧
            HasSum (fun x => est x * likelihood f t x b) (E b (t (Fin.succ 0))) := by sorry

end OMA.S_mo_348553_c2
