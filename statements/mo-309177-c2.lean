-- corrects: mo-309177
import Mathlib

/-!
MathOverflow 309177, Multiple Wiener-Ito integral distribution
https://mathoverflow.net/questions/309177

采用整个立方体上的 Wiener–Itô 积分约定。先在不重复使用同一时间格的阶梯核上
取 Brownian 增量的乘积并线性组合，再作 L² 连续延拓。核无须预先对称化。
下述分布公式只用确定性核的近似系数和有限维独立高斯积分，适用于任意阶数。
-/

namespace OMA.S_mo_309177_c2

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

noncomputable def cube (n : ℕ) (T : ℝ≥0) : Measure (Fin n → ℝ) :=
  volume.restrict (Set.Icc 0 (fun _ => (T : ℝ)))

/-- 等分为 m + 1 个时间格。系数表按有序多重指标编号。 -/
structure Grid (n : ℕ) where
  m : ℕ
  coeff : (Fin n → Fin (m + 1)) → ℝ

noncomputable def cell (T : ℝ≥0) (m : ℕ) (x : ℝ) : Fin (m + 1) :=
  ⟨min ⌊x / (T : ℝ) * ((m : ℝ) + 1)⌋₊ m, Nat.lt_succ_of_le (min_le_right _ _)⟩

open Classical in
noncomputable def Grid.weight {n : ℕ} (a : Grid n) (j : Fin n → Fin (a.m + 1)) : ℝ :=
  if Function.Injective j then a.coeff j else 0

noncomputable def Grid.kernel {n : ℕ} (a : Grid n) (T : ℝ≥0) (x : Fin n → ℝ) : ℝ :=
  a.weight (fun i => cell T a.m (x i))

noncomputable def Grid.poly {n : ℕ} (a : Grid n) (z : Fin (a.m + 1) → ℝ) : ℝ :=
  ∑ j : Fin n → Fin (a.m + 1), a.weight j * ∏ i : Fin n, z (j i)

noncomputable def mesh (T : ℝ≥0) (m : ℕ) : ℝ≥0 := T / ((m : ℝ≥0) + 1)

noncomputable def increments {Ω : Type} (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (m : ℕ)
    (ω : Ω) (i : Fin (m + 1)) : ℝ :=
  B (((i.val : ℝ≥0) + 1) * mesh T m) ω - B ((i.val : ℝ≥0) * mesh T m) ω

/-- 由非对角阶梯核上的规则刻画 n 重 Wiener–Itô 积分算子。 -/
def IsWienerIto {Ω : Type} [MeasurableSpace Ω] {n : ℕ} {T : ℝ≥0}
    (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (I : Lp ℝ 2 (cube n T) →L[ℝ] Lp ℝ 2 P) : Prop :=
  ∀ (a : Grid n) (g : Lp ℝ 2 (cube n T)), ⇑g =ᵐ[cube n T] a.kernel T →
    ⇑(I g) =ᵐ[P] fun ω => a.poly (increments B T a.m ω)

/-- 多重指标 j 对应的网格区域，积分时由 cube 限制在 [0,T]ⁿ 内。 -/
def block {n m : ℕ} (T : ℝ≥0) (j : Fin n → Fin (m + 1)) : Set (Fin n → ℝ) :=
  {x | (fun i => cell T m (x i)) = j}

/-- 每格取 f 在该格的平均值。Grid.weight 在使用这些系数时去掉重复指标。 -/
noncomputable def meanGrid {n : ℕ} {T : ℝ≥0} (f : Lp ℝ 2 (cube n T)) (m : ℕ) : Grid n :=
  ⟨m, fun j => ⨍ x in block T j, f x ∂cube n T⟩

/-- 在独立 N(0, Δt) 坐标上计算的有限维积分。 -/
noncomputable def Grid.fourier {n : ℕ} (a : Grid n) (T : ℝ≥0) (t : ℝ) : ℂ :=
  ∫ z, Complex.exp ((t : ℂ) * (a.poly z : ℂ) * Complex.I)
    ∂Measure.pi (fun _ : Fin (a.m + 1) => gaussianReal 0 (mesh T a.m))

/-- 对任意阶数和平方可积核，由网格平均值与独立高斯积分给出 Iₙ(f) 的分布。
候选概率律 ν 恰为该分布当且仅当各频率上的极限等于 ν 的特征函数。 -/
theorem main : ∀ (n : ℕ) (T : ℝ≥0)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P →
    ∀ (I : Lp ℝ 2 (cube n T) →L[ℝ] Lp ℝ 2 P), IsWienerIto B P I →
    ∀ (f : Lp ℝ 2 (cube n T)) (ν : Measure ℝ) [IsProbabilityMeasure ν],
      HasLaw (⇑(I f)) ν P ↔
      ∀ t : ℝ, Tendsto (fun m => (meanGrid f m).fourier T t) atTop (𝓝 (charFun ν t)) := by sorry

end OMA.S_mo_309177_c2
