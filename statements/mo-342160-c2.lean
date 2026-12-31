-- corrects: mo-342160
import Mathlib

namespace OMA.S_mo_342160_c2

open MeasureTheory Filter
open scoped ENNReal Topology

/-!
MathOverflow 342160. 可行族固定，每个元素独立抽取一个实数扰动，边缘分布可不同，
也可有原子。严格失去最优性与存在另一最优解的概率之差来自并列最优。
下列两个有限和只使用原始成本差、解的集合差和一维半开区间的概率。
-/

variable {n : ℕ}

def cost (c : Fin n → ℝ) (s : Finset (Fin n)) : ℝ := ∑ i ∈ s, c i

def optimal (F : Finset (Finset (Fin n))) (s : Finset (Fin n)) (c : Fin n → ℝ) : Prop :=
  s ∈ F ∧ ∀ t ∈ F, cost c s ≤ cost c t

/-- 在逐坐标区间 [a,b] 内，s 相对 t 的成本增量之差的下界。交换 a、b 得上界。 -/
def swing (s t : Finset (Fin n)) (a b : Fin n → ℝ) : ℝ :=
  cost a (s \ t) - cost b (t \ s)

noncomputable def grid (n m : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ : Fin n => Finset.Icc (-((m : ℤ) + 1)^2) (((m : ℤ) + 1)^2)

noncomputable def lo (m : ℕ) (k : Fin n → ℤ) (i : Fin n) : ℝ :=
  (k i : ℝ) / ((m : ℝ) + 1)

noncomputable def hi (m : ℕ) (k : Fin n → ℤ) (i : Fin n) : ℝ :=
  ((k i : ℝ) + 1) / ((m : ℝ) + 1)

/-- 在不断扩大的网格中，累加通过检验的格子的独立乘积概率。 -/
noncomputable def gridMass (μ : Fin n → Measure ℝ)
    (test : (Fin n → ℝ) → (Fin n → ℝ) → Prop) (m : ℕ) : ℝ≥0∞ := by
  classical
  exact ∑ k ∈ (grid n m).filter (fun k => test (lo m k) (hi m k)),
    ∏ i, μ i (Set.Ico (lo m k i) (hi m k i))

noncomputable def lossLower (F : Finset (Finset (Fin n))) (s : Finset (Fin n))
    (c : Fin n → ℝ) (μ : Fin n → Measure ℝ) (m : ℕ) : ℝ≥0∞ :=
  gridMass μ (fun a b => ∃ t ∈ F.erase s, cost c t - cost c s < swing s t a b) m

noncomputable def changeUpper (F : Finset (Finset (Fin n))) (s : Finset (Fin n))
    (c : Fin n → ℝ) (μ : Fin n → Measure ℝ) (m : ℕ) : ℝ≥0∞ :=
  1 - gridMass μ (fun a b => ∀ t ∈ F.erase s, swing s t b a < cost c t - cost c s) m

/-- 两个有限界分别收敛到严格失优和允许并列的换解概率。
若每个分布有界且两个端点附近均有正概率，则另给出严格失优概率为零的充要条件。 -/
theorem main : ∀ (n : ℕ) (F : Finset (Finset (Fin n))) (s : Finset (Fin n))
    (c : Fin n → ℝ) (μ : Fin n → Measure ℝ), (∀ i, IsProbabilityMeasure (μ i)) →
    optimal F s c →
    let loss := Measure.pi μ {z | ¬ optimal F s (c + z)}
    let change := Measure.pi μ {z | ∃ t ∈ F, t ≠ s ∧ optimal F t (c + z)}
    (∀ m, lossLower F s c μ m ≤ loss ∧ loss ≤ change ∧ change ≤ changeUpper F s c μ m) ∧
    Tendsto (lossLower F s c μ) atTop (𝓝 loss) ∧
    Tendsto (changeUpper F s c μ) atTop (𝓝 change) ∧
    ∀ a b : Fin n → ℝ,
      (∀ i, μ i (Set.Icc (a i) (b i)) = 1 ∧
        ∀ ε : ℝ, 0 < ε → 0 < μ i (Set.Icc (a i) (a i + ε)) ∧
          0 < μ i (Set.Icc (b i - ε) (b i))) →
      (loss = 0 ↔ ∀ t ∈ F.erase s, swing s t b a ≤ cost c t - cost c s) := by
  sorry

end OMA.S_mo_342160_c2
