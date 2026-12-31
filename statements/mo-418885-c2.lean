-- corrects: mo-418885
import Mathlib

namespace OMA.S_mo_418885_c2

open Set MeasureTheory InnerProductSpace Laplacian
open scoped ContDiff RealInnerProductSpace

noncomputable section

/-!
原题 https://mathoverflow.net/questions/418885

把欧氏平面视为实内积空间 ℂ，实线性算子对应于 2 × 2 实矩阵。
用经典和弱两种形式描述零 Dirichlet 边界条件下 −Δ 的 Green 核。
每项定义只涉及一个固定区域，没有对不同参数下的核施加相容性或正则性条件。
-/

abbrev PlaneMap := ℂ →L[ℝ] ℂ

/-- 边界在每一点附近都由光滑函数的正则零水平集给出。 -/
def SmoothDomain (Ω : Set ℂ) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
    ∀ p ∈ frontier Ω, ∃ (U : Set ℂ) (f : ℂ → ℝ), IsOpen U ∧ p ∈ U ∧
      ContDiffOn ℝ ∞ f U ∧ f p = 0 ∧ fderiv ℝ f p ≠ 0 ∧
      ∀ q ∈ U, (q ∈ Ω ↔ f q < 0)

def fundamental (p : ℂ) : ℂ → ℝ :=
  (-(2 * Real.pi)⁻¹ : ℝ) • (fun q : ℂ => Real.log ‖q - p‖)

def poisson (D : Set ℂ) (G : ℂ → ℂ → ℝ) (φ : ℂ → ℝ) (p : ℂ) : ℝ :=
  ∫ q in D, G p q * (-(Δ φ) q)

/-- 对数奇点、调和正则部、零边界值及经典 Green 表示公式。
若 h 为 φ 的边界值的调和延拓，则 φ − h 正是源项 −Δφ 对应的零边界解。 -/
def ClassicalGreen (D : Set ℂ) (G : ℂ → ℂ → ℝ) : Prop :=
  (∀ p ∈ D, ∃ h : ℂ → ℝ, HarmonicContOnCl h D ∧ EqOn h (fundamental p) (frontier D) ∧
    (∀ q ∈ D, q ≠ p → G p q = fundamental p q - h q) ∧
    (∀ q ∈ frontier D, G p q = 0)) ∧
  (∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → ∀ h : ℂ → ℝ, HarmonicContOnCl h D →
    EqOn φ h (frontier D) → ∀ p ∈ D, poisson D G φ p = φ p - h p)

/-- 在紧闭包上使用限制到 Ω 的平面 Lebesgue 测度。 -/
def area (Ω : Set ℂ) : Measure (closure Ω) :=
  (volume.restrict Ω).comap (fun q : closure Ω => (q : ℂ))

/-- 参考区域上的 L² 向量场。 -/
abbrev Fields (Ω : Set ℂ) : Type := Lp ℂ 2 (area Ω)

/-- 用 Ω 中光滑紧支撑函数的梯度在 L² 中的闭包实现 Dirichlet 能量空间 H₀¹(Ω)。 -/
def energy (Ω : Set ℂ) : Submodule ℝ (Fields Ω) :=
  (Submodule.span ℝ {v : Fields Ω | ∃ f : ℂ → ℝ, ContDiff ℝ ∞ f ∧
    HasCompactSupport f ∧ tsupport f ⊆ Ω ∧
    ∀ᵐ q : closure Ω ∂area Ω, v q = gradient f (q : ℂ)}).topologicalClosure

/-- 由链式法则，物理坐标 A q 处的梯度为参考梯度乘以逆转置矩阵。 -/
def physical (Ω : Set ℂ) (A : PlaneMap) : energy Ω →L[ℝ] Fields Ω :=
  ((ContinuousLinearMap.adjoint A.inverse).compLpL 2 (area Ω)).comp
    (energy Ω).subtypeL

def jac (A : PlaneMap) : ℝ :=
  |(A 1).re * (A Complex.I).im - (A 1).im * (A Complex.I).re|

/-- Green 核也是弱 Dirichlet 逆算子的积分核。设 u 在物理区域 AΩ 上满足
−Δu = −Δφ 且边界值为零。弱方程拉回 Ω 后两端消去相同的 Jacobian。
将积分核给出的解与任意光滑源项 −Δψ 配对，结果应等于 ∫_{AΩ} ∇u · ∇ψ。
这里 u 用参考区域上的梯度表示，F 和 H 分别是物理梯度 ∇φ、∇ψ 与 A 的复合。 -/
def WeakGreen (Ω : Set ℂ) (A : PlaneMap) (G : ℂ → ℂ → ℝ) : Prop :=
  ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → ∀ F : Fields Ω,
    (∀ᵐ q : closure Ω ∂area Ω, F q = gradient φ (A q)) →
    ∀ u : energy Ω, (∀ v : energy Ω,
      ⟪physical Ω A u, physical Ω A v⟫_ℝ = ⟪F, physical Ω A v⟫_ℝ) →
    ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → ∀ H : Fields Ω,
      (∀ᵐ q : closure Ω ∂area Ω, H q = gradient ψ (A q)) →
      (∫ p in A '' Ω, poisson (A '' Ω) G φ p * (-(Δ ψ) p)) =
        jac A * ⟪physical Ω A u, H⟫_ℝ

def IsDirichletGreen (Ω : Set ℂ) (A : PlaneMap) (G : ℂ → ℂ → ℝ) : Prop :=
  ClassicalGreen (A '' Ω) G ∧ WeakGreen Ω A G

/-- 固定两个不同的物理点，在使它们都位于 L(z)Ω 内的参数集上，
Dirichlet Green 函数关于 z 为 C∞，因而连续。 -/
theorem main :
    ∀ (Ω : Set ℂ), SmoothDomain Ω →
    ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))),
    ∀ (L : EuclideanSpace ℝ (Fin n) → PlaneMap), ContDiffOn ℝ ∞ L X →
    (∃ c : ℝ, 0 < c ∧ ∀ z ∈ X, ∀ v : ℂ, c * ‖v‖ ^ 2 ≤ ⟪v, L z v⟫_ℝ) →
    ∀ G : EuclideanSpace ℝ (Fin n) → ℂ → ℂ → ℝ,
    (∀ z ∈ X, IsDirichletGreen Ω (L z) (G z)) →
    ∀ x y : ℂ, x ≠ y →
      ContDiffOn ℝ ∞ (fun z => G z x y) {z | z ∈ X ∧ x ∈ L z '' Ω ∧ y ∈ L z '' Ω} := by
  sorry

end

end OMA.S_mo_418885_c2
