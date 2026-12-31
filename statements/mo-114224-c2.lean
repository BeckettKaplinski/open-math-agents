-- corrects: mo-114224
import Mathlib

/-!
MathOverflow 114224. 两个协方差估计量的凸组合。

采用已知零均值的实向量模型，损失为 Frobenius 范数平方除以维数。
先给出基于两个矩阵本身的可行规则。充分条件是两个可观测的迹统计量集中，
且真实协方差在两估计量之差方向上的归一化投影在 L¹ 中消失。
这允许相关估计量和不同样本量。权重的一致性另外要求平均曲率远离零。

再回答无条件推广的问题。即使两组各自独立同分布且组间独立，使用真正的
样本协方差，任意总体上也不可能通用。给出两个四点分布实验的逐维下界。
这里没有对所有总体施加统一矩界，反例不涉及否定有额外矩条件的结论。
-/

namespace OMA.S_mo_114224_c2

open MeasureTheory Filter
open scoped Topology
noncomputable section

abbrev Mat (p : ℕ) := Matrix (Fin p) (Fin p) ℝ
abbrev Vec (p : ℕ) := Fin p → ℝ
abbrev DataSet (p n : ℕ) := Fin n → Vec p

variable {p n : ℕ}

def pairing (A B : Mat p) : ℝ :=
  (∑ i, ∑ j, A i j * B i j) / p

def blend (A B : Mat p) (t : ℝ) : Mat p := (1 - t) • A + t • B

def loss (A B R : Mat p) (t : ℝ) : ℝ :=
  pairing (blend A B t - R) (blend A B t - R)

def clipRatio (d b : ℝ) : ℝ :=
  if b ≤ 0 then 0 else if d ≤ b then 1 else b / d

/-- 两组数据和两个估计程序均可随维数改变。 -/
structure Study (Ω : Type) where
  p : ℕ
  n : ℕ
  m : ℕ
  R : Mat p
  X : Ω → DataSet p n
  Y : Ω → DataSet p m
  first : DataSet p n → Mat p
  second : DataSet p m → Mat p

variable {Ω : Type} [MeasurableSpace Ω]

def centered (μ : Measure Ω) (X : Ω → DataSet p n) (R : Mat p) : Prop :=
  (∀ a i, Integrable (fun ω => X ω a i) μ ∧ (∫ ω, X ω a i ∂μ) = 0) ∧
  ∀ a i j, Integrable (fun ω => X ω a i * X ω a j) μ ∧
    (∫ ω, X ω a i * X ω a j ∂μ) = R i j

namespace Study

variable (s : Study Ω)

def A (ω : Ω) := s.first (s.X ω)
def B (ω : Ω) := s.second (s.Y ω)
def gap (ω : Ω) := pairing (s.A ω - s.B ω) (s.A ω - s.B ω)
def score (ω : Ω) := pairing (s.A ω) (s.A ω - s.B ω)
def proj (ω : Ω) := pairing s.R (s.A ω - s.B ω)
def base (ω : Ω) := loss (s.A ω) (s.B ω) s.R 0

/-- 只用观测矩阵，等于使组合的 Frobenius 范数最小的凸权重。 -/
def estimate (ω : Ω) := clipRatio (s.gap ω) (s.score ω)

def oracle (μ : Measure Ω) :=
  clipRatio (∫ ω, s.gap ω ∂μ) ((∫ ω, s.score ω ∂μ) - (∫ ω, s.proj ω ∂μ))

def risk (μ : Measure Ω) (w : Ω → ℝ) :=
  ∫ ω, loss (s.A ω) (s.B ω) s.R (w ω) ∂μ

def valid (μ : Measure Ω) : Prop :=
  0 < s.p ∧ 0 < s.n ∧ 0 < s.m ∧ s.R.PosSemidef ∧
  centered μ s.X s.R ∧ centered μ s.Y s.R ∧
  (∀ i j, Measurable (fun x => s.first x i j) ∧ Measurable (fun y => s.second y i j)) ∧
  (∀ ω, (s.A ω).PosSemidef ∧ (s.B ω).PosSemidef) ∧
  Integrable s.base μ ∧ Integrable s.gap μ ∧ Integrable s.score μ ∧ Integrable s.proj μ

end Study

def deviation (μ : Measure Ω) (Z : Ω → ℝ) :=
  ∫ ω, |Z ω - ∫ u, Z u ∂μ| ∂μ

/-- 风险差和加权均方误差的共同上界。 -/
def bound (s : Study Ω) (μ : Measure Ω) : ℝ :=
  deviation μ s.gap + 2 * deviation μ s.score + 4 * ∫ x, |s.proj x| ∂μ

/-- 有限样本下的可行性、最佳固定权重和误差控制。 -/
def oracleInequality : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Study Ω), s.valid μ →
    s.oracle μ ∈ Set.Icc (0 : ℝ) 1 ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, s.risk μ (fun _ => s.oracle μ) ≤ s.risk μ (fun _ => t)) ∧
    AEStronglyMeasurable s.estimate μ ∧
    (∀ ω, s.estimate ω ∈ Set.Icc (0 : ℝ) 1 ∧
      (blend (s.A ω) (s.B ω) (s.estimate ω)).PosSemidef) ∧
    |s.risk μ s.estimate - s.risk μ (fun _ => s.oracle μ)| ≤ bound s μ ∧
    (∫ ω, s.gap ω ∂μ) * (∫ ω, (s.estimate ω - s.oracle μ) ^ 2 ∂μ) ≤ bound s μ

/-- 高维序列中两个样本量和维数一起增长。 -/
def consistentCombination : Prop :=
  ∀ (Ω : ℕ → Type) [∀ k, MeasurableSpace (Ω k)] (μ : ∀ k, Measure (Ω k))
    [∀ k, IsProbabilityMeasure (μ k)] (s : ∀ k, Study (Ω k)),
    (∀ k, (s k).valid (μ k)) →
    Tendsto (fun k => (s k).p) atTop atTop →
    Tendsto (fun k => (s k).n) atTop atTop →
    Tendsto (fun k => (s k).m) atTop atTop →
    Tendsto (fun k => deviation (μ k) (s k).gap) atTop (𝓝 0) →
    Tendsto (fun k => deviation (μ k) (s k).score) atTop (𝓝 0) →
    Tendsto (fun k => ∫ ω, |(s k).proj ω| ∂μ k) atTop (𝓝 0) →
    Tendsto (fun k => (s k).risk (μ k) (s k).estimate -
      (s k).risk (μ k) (fun _ => (s k).oracle (μ k))) atTop (𝓝 0) ∧
    ((∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, c ≤ ∫ ω, (s k).gap ω ∂μ k) →
      Tendsto (fun k => ∫ ω, ((s k).estimate ω - (s k).oracle (μ k)) ^ 2 ∂μ k)
        atTop (𝓝 0))

/-- 已知均值为零时的样本协方差。 -/
def sampleCov (x : DataSet p n) : Mat p :=
  Matrix.of fun i j => (∑ a, x a i * x a j) / n

abbrev Atom := Bool × Bool

/-- 两组独立样本分别由四点空间上的向量值函数产生。 -/
structure Model (p : ℕ) where
  mass : Atom → ℝ
  left : Atom → Vec p
  right : Atom → Vec p
  R : Mat p

def Model.valid (D : Model p) : Prop :=
  (∀ a, 0 ≤ D.mass a) ∧ (∑ a, D.mass a) = 1 ∧ D.R.PosSemidef ∧
  (∀ i, (∑ a, D.mass a * D.left a i) = 0 ∧ (∑ a, D.mass a * D.right a i) = 0) ∧
  ∀ i j, (∑ a, D.mass a * (D.left a i * D.left a j)) = D.R i j ∧
    (∑ a, D.mass a * (D.right a i * D.right a j)) = D.R i j

abbrev Rule (p : ℕ) := DataSet p (2 * p) → DataSet p p → ℝ

def Model.expect (D : Model p) (f : Rule p) : ℝ :=
  ∑ x : Fin (2 * p) → Atom, ∑ y : Fin p → Atom,
    ((∏ i, D.mass (x i)) * (∏ j, D.mass (y j))) * f (D.left ∘ x) (D.right ∘ y)

def Model.risk (D : Model p) (w : Rule p) :=
  D.expect fun x y => loss (sampleCov x) (sampleCov y) D.R (w x y)

def Model.mse (D : Model p) (w : Rule p) (t : ℝ) :=
  D.expect fun x y => (w x y - t) ^ 2

/-- 两个实验有相反的零风险最优权重。即使权重可以读取全部原始数据，
权重误差之和与超额风险之和也都具有与维数无关的正下界。 -/
def obstruction : Prop :=
  ∀ p : ℕ, 0 < p → ∃ D E : Model p,
    D.valid ∧ E.valid ∧
    D.risk (fun _ _ => 0) = 0 ∧ E.risk (fun _ _ => 1) = 0 ∧
    ∀ w : Rule p, 1 / 4 ≤ D.mse w 0 + E.mse w 1 ∧ 1 / 4 ≤ D.risk w + E.risk w

theorem main : oracleInequality ∧ consistentCombination ∧ obstruction := by sorry

end
end OMA.S_mo_114224_c2
