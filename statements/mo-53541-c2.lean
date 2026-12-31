-- corrects: mo-53541
import Mathlib

namespace OMA.S_mo_53541_c2

/-!
MathOverflow 53541，Or Zuk 的回答 54498。以整个有限总体的均方误差为拟合目标。
三组人数为 N、2N、5N（原例 N = 100）。抽样时各组独立地均匀随机排列，
取前 50、20、100 人，即分层简单随机不放回抽样。回归只使用样本和已知的组别比例。

无偏性针对每个事先固定的系数向量。它不主张拟合系数本身无偏。
-/

def sampleSize : Fin 3 → ℕ := ![50, 20, 100]

def ratio : Fin 3 → ℕ := ![1, 2, 5]

def popSize (N : ℕ) (g : Fin 3) : ℕ := ratio g * N

abbrev Person (N : ℕ) := (g : Fin 3) × Fin (popSize N g)

abbrev Draw (N : ℕ) := (g : Fin 3) → Equiv.Perm (Fin (popSize N g))

abbrev Obs := (g : Fin 3) × Fin (sampleSize g)

abbrev Row (p : ℕ) := (Fin p → ℝ) →ₗ[ℝ] ℝ

def pick {N : ℕ} (h : ∀ g, sampleSize g ≤ popSize N g) (s : Draw N) (i : Obs) :
    Person N := ⟨i.1, s i.1 (Fin.castLE (h i.1) i.2)⟩

noncomputable def weight (g : Fin 3) : ℝ := (ratio g : ℝ) / 8 / sampleSize g

noncomputable def loss {p : ℕ} (w : Fin 3 → ℝ) (x : Obs → Row p)
    (y : Obs → ℝ) (b : Fin p → ℝ) : ℝ :=
  ∑ i : Obs, w i.1 * (y i - x i b) ^ 2

noncomputable def populationMSE {N p : ℕ} (x : Person N → Row p)
    (y : Person N → ℝ) (b : Fin p → ℝ) : ℝ :=
  (∑ j : Person N, (y j - x j b) ^ 2) / (8 * (N : ℝ))

noncomputable def expectedLoss {N p : ℕ} (h : ∀ g, sampleSize g ≤ popSize N g)
    (w : Fin 3 → ℝ) (x : Person N → Row p) (y : Person N → ℝ) (b : Fin p → ℝ) : ℝ :=
  (∑ s : Draw N, loss w (x ∘ pick h s) (y ∘ pick h s) b) / Fintype.card (Draw N)

def normal {p : ℕ} (x : Obs → Row p) (y : Obs → ℝ) (b : Fin p → ℝ) : Prop :=
  ∀ d : Fin p → ℝ, (∑ i : Obs, weight i.1 * (y i - x i b) * x i d) = 0

/-- 对任意可抽样的总体，要求对所有响应无偏，恰好确定每组的单人权重。
给定样本设计，可构造关于响应的线性拟合规则。正规方程刻画所有最优解，
即使设计矩阵不满秩，所有最优解的样本预测也相同。 -/
theorem main :
    (∀ (N : ℕ) (h : ∀ g, sampleSize g ≤ popSize N g) (p : ℕ)
        (x : Person N → Row p) (w : Fin 3 → ℝ),
      (∀ (y : Person N → ℝ) (b : Fin p → ℝ),
        expectedLoss h w x y b = populationMSE x y b) ↔ w = weight) ∧
    (∀ (p : ℕ) (x : Obs → Row p),
      ∃ fit : (Obs → ℝ) →ₗ[ℝ] (Fin p → ℝ), ∀ y : Obs → ℝ,
        normal x y (fit y) ∧
        (∀ b, (∀ c, loss weight x y b ≤ loss weight x y c) ↔ normal x y b) ∧
        (∀ b, (∀ c, loss weight x y b ≤ loss weight x y c) ↔
          ∀ i, x i b = x i (fit y))) := by
  sorry

end OMA.S_mo_53541_c2
