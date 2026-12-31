-- corrects: mo-156515
import Mathlib

/-!
原题 https://mathoverflow.net/questions/156515

有限无向图的每条边任选一个参考方向。正负流量表示两个方向，所有顶点均满足
流量守恒。每条边的两端对应一次独立的单位流实验，可在整个网络上分流。

以最小费用查询为基本操作。第 n 轮在每个坐标上搜索 1/N, 2/N, …, N，
其中 N = n+1。最小化拟合误差加上系数为 1/N 的惩罚项，防止存在最优拟合时
估计值逃向零或无穷大。候选数随边数指数增长。最后一项说明，即使是平方费用，
也无法要求任何算法对所有正观测都返回真正的最优拟合。绝对值费用只用于说明
一般凸费用下的精确数据可以有多个解。
-/

namespace OMA.S_mo_156515_c2

open Filter Topology

abbrev Network (v m : ℕ) := Fin m → Fin v × Fin v
abbrev VectorR (m : ℕ) := Fin m → ℝ

variable {v m : ℕ}

def Simple (G : Network v m) : Prop :=
  (∀ e, (G e).1 ≠ (G e).2) ∧
  ∀ i j, G i = G j ∨ G i = (G j).swap → i = j

def Positive (w : VectorR m) : Prop := ∀ i, 0 < w i

noncomputable def incidence (G : Network v m) (e : Fin m) (u : Fin v) : ℝ :=
  (if (G e).1 = u then 1 else 0) - (if (G e).2 = u then 1 else 0)

def UnitFlow (G : Network v m) (e : Fin m) (x : VectorR m) : Prop :=
  ∀ u, ∑ i, x i * incidence G i u = incidence G e u

noncomputable def energy (F : ℝ → ℝ) (w x : VectorR m) : ℝ := ∑ i, w i * F (x i)

noncomputable def costs (G : Network v m) (F : ℝ → ℝ) (w : VectorR m) : VectorR m :=
  fun e => sInf (energy F w '' {x | UnitFlow G e x})

noncomputable def power (k : ℝ) (x : ℝ) : ℝ := |x| ^ k

/-- false 表示 L¹，true 表示 L² 的平方，两者分别与相应范数有相同的极小点。 -/
noncomputable def edgeError (sq : Bool) (x : ℝ) : ℝ := if sq then x ^ 2 else |x|

noncomputable def loss (G : Network v m) (F : ℝ → ℝ) (C : VectorR m)
    (sq : Bool) (w : VectorR m) : ℝ :=
  ∑ e, edgeError sq (costs G F w e - C e)

noncomputable def penalty (w : VectorR m) : ℝ := ∑ i, (w i + (w i)⁻¹)

abbrev Grid (m n : ℕ) := Fin m → Fin ((n + 1) ^ 2)

noncomputable def decode (n : ℕ) (q : Grid m n) : VectorR m :=
  fun i => ((q i).val + 1 : ℝ) / (n + 1 : ℝ)

noncomputable def score (L : VectorR m → ℝ) (n : ℕ) (w : VectorR m) : ℝ :=
  (n + 1 : ℝ) * L w + penalty w

def Estimate (L : VectorR m → ℝ) (n : ℕ) (w : VectorR m) : Prop :=
  (∃ q : Grid m n, w = decode n q) ∧
  ∀ q : Grid m n, score L n w ≤ score L n (decode n q)

/-- 比较对象的各权重及其倒数不超过 B 时，直接流的费用至多为 M。
在 N > B 的轮次，拟合误差超出该对象误差的部分至多为 errorBudget / N。
B 只用于计算保证，不参与搜索。 -/
noncomputable def errorBudget (F : ℝ → ℝ) (C : VectorR m) (B : ℝ) : ℝ :=
  let M := B * (F 1 + (m : ℝ) * F 0)
  let D := B * M
  ∑ e, ((B + 1 + B) + D * (1 + 2 * (M + |C e|) + D))

def BestFit (L : VectorR m → ℝ) (w : VectorR m) : Prop :=
  Positive w ∧ ∀ z, Positive z → L w ≤ L z

/-- 给定数据 C 之后，估计只使用图、已知费用函数、观测和选定的误差准则。
对噪声数据，比较对象是整个正权空间。对精确数据，每个子序列都能再取子序列
收敛到一组实现观测的正权。若数据能唯一确定权重，则整个序列收敛到真值。 -/
def Estimation (G : Network v m) (F : ℝ → ℝ) : Prop :=
  ∀ (C : VectorR m) (sq : Bool),
    (∀ n, Fintype.card (Grid m n) = ((n + 1) ^ 2) ^ m ∧
      ∃ w, Estimate (loss G F C sq) n w) ∧
    ∀ W : ℕ → VectorR m, (∀ n, Estimate (loss G F C sq) n (W n)) →
      (∀ n, Positive (W n)) ∧
      (∀ (B : ℝ) (n : ℕ), 0 < B → B < (n : ℝ) + 1 →
        ∀ w, Positive w → (∀ i, w i ≤ B ∧ (w i)⁻¹ ≤ B) →
          loss G F C sq (W n) ≤ loss G F C sq w + errorBudget F C B / (n + 1 : ℝ)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ w, Positive w →
        loss G F C sq (W n) < loss G F C sq w + ε) ∧
      ((∃ w, BestFit (loss G F C sq) w) →
        ∀ s : ℕ → ℕ, StrictMono s →
          ∃ (t : ℕ → ℕ) (z : VectorR m), StrictMono t ∧ BestFit (loss G F C sq) z ∧
            Tendsto (W ∘ s ∘ t) atTop (𝓝 z)) ∧
      ((∃ w, Positive w ∧ costs G F w = C) →
        ∀ s : ℕ → ℕ, StrictMono s →
          ∃ (t : ℕ → ℕ) (z : VectorR m), StrictMono t ∧ Positive z ∧
            costs G F z = C ∧ Tendsto (W ∘ s ∘ t) atTop (𝓝 z)) ∧
      (∀ w, Positive w → costs G F w = C →
        (∀ z, Positive z → costs G F z = C → z = w) → Tendsto W atTop (𝓝 w))

/-- 估计定理对一般非负凸费用成立，对任意实数 k > 1 的幂费用还保证每个
正向查询确实取得最小值。存在简单图和严格为正的观测，在绝对值费用下有
不同的精确解，在平方费用下两种拟合误差都可任意逼近零且都没有极小值。 -/
theorem main :
    (∀ (v m : ℕ) (G : Network v m) (F : ℝ → ℝ),
      ConvexOn ℝ Set.univ F → (∀ x, 0 ≤ F x) → Estimation G F) ∧
    (∀ (v m : ℕ) (G : Network v m) (k : ℝ), 1 < k →
      Estimation G (power k) ∧
      ∀ w, Positive w → ∀ e, ∃ x, UnitFlow G e x ∧
        energy (power k) w x = costs G (power k) w e) ∧
    (∃ (v m : ℕ) (G : Network v m) (C : VectorR m), Simple G ∧ Positive C ∧
      (∃ a b, Positive a ∧ Positive b ∧ a ≠ b ∧
        costs G abs a = C ∧ costs G abs b = C) ∧
      ∀ (sq : Bool) (w : VectorR m), Positive w → ∀ ε : ℝ, 0 < ε →
        ∃ u, Positive u ∧ loss G (power 2) C sq u < ε ∧
          loss G (power 2) C sq u < loss G (power 2) C sq w) := by sorry

end OMA.S_mo_156515_c2
