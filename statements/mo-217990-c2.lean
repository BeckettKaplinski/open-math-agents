-- corrects: mo-217990
import Mathlib

namespace OMA.S_mo_217990_c2

/-!
MathOverflow 217990, https://mathoverflow.net/questions/217990

采用正号约定 −Δₚ = −div (Jₚ ∇) 和右端 λ Jₚ(u)。原题没有固定边界条件。
这里研究标量 Dirichlet 问题及其 Hodge 对偶的自然边界问题。后者在
(n−1) 形式上使用 δ J_q(dα)，即外微分能量的 Euler–Lagrange 算子。
高维的对偶对象是系统。区间上的对偶则是标量 Neumann q-Laplacian。
特征方程均取弱意义，谱指相应非线性特征方程的点谱。
另外直接比较同一开集上两个标量 Dirichlet 问题的第一变分谱值。
-/

open MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- 在一形式基 dxᵢ 和省去 dxᵢ 的递增楔积基之间的 Hodge 星。
坐标从 0 开始，故第 i 个系数的符号为 (−1)^i。-/
def hodge (n : ℕ) : Space n ≃ₗᵢ[ℝ] Space n :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun i : Fin n =>
    if Even i.val then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ)

/-- 标量和微分形式共用的非线性通量，在零点也取零。-/
def J {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ) (z : E) : E :=
  (‖z‖ ^ (r - 2) : ℝ) • z

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [MeasureSpace X]

def InL {E : Type} [NormedAddCommGroup E] (r : ℝ) (Ω : Set X) (f : X → E) : Prop :=
  AEStronglyMeasurable f (volume.restrict Ω) ∧
    IntegrableOn (fun x => ‖f x‖ ^ r) Ω

def mass {E : Type} [NormedAddCommGroup E] (r : ℝ) (Ω : Set X) (f : X → E) : ℝ :=
  ∫ x in Ω, ‖f x‖ ^ r

/-- div F = g，分布意义下以紧支撑光滑函数检验。-/
def WeakDiv (Ω : Set X) (F : X → X) (g : X → ℝ) : Prop :=
  ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ x in Ω, fderiv ℝ φ x (F x)) = -(∫ x in Ω, φ x * g x)

/-- div 的最大 Lʳ 定义域，连同其弱散度。-/
def DivGraph (r : ℝ) (Ω : Set X) (F : X → X) (g : X → ℝ) : Prop :=
  InL r Ω F ∧ InL r Ω g ∧ WeakDiv Ω F g

/-- dα = w vol，由 d(⋆F) = (div F) vol 得到。H 是一形式上的 Hodge 星。-/
def WeakD (H : X ≃ₗᵢ[ℝ] X) (r : ℝ) (Ω : Set X) (α : X → X) (w : X → ℝ) : Prop :=
  DivGraph r Ω (fun x => H.symm (α x)) w

def dualFlux (H : X ≃ₗᵢ[ℝ] X) (p : ℝ) (G : X → X) : X → X :=
  fun x => H (J p (G x))

/-- 用紧支撑的散度测试场刻画内部弱梯度 G = du，不施加边界条件。-/
def InteriorGrad (p : ℝ) (Ω : Set X) (u : X → ℝ) (G : X → X) : Prop :=
  InL p Ω u ∧ InL p Ω G ∧
  ∀ F g, DivGraph (Real.conjExponent p) Ω F g →
    HasCompactSupport F → tsupport F ⊆ Ω →
    (∫ x in Ω, ⟪G x, F x⟫) = -(∫ x in Ω, u x * g x)

/-- 零迹弱梯度，按最大散度的负伴随定义。测试场可接触边界。-/
def DirichletGrad (p : ℝ) (Ω : Set X) (u : X → ℝ) (G : X → X) : Prop :=
  InL p Ω u ∧ InL p Ω G ∧
  ∀ F g, DivGraph (Real.conjExponent p) Ω F g →
    (∫ x in Ω, ⟪G x, F x⟫) = -(∫ x in Ω, u x * g x)

/-- 齐次 Dirichlet 问题 −div Jₚ(du) = λ Jₚ(u)，排除几乎处处零解。-/
def ScalarEigen (p : ℝ) (Ω : Set X) (lam : ℝ) (u : X → ℝ) (G : X → X) : Prop :=
  DirichletGrad p Ω u G ∧ 0 < mass p Ω u ∧
  WeakDiv Ω (fun x => J p (G x)) (fun x => -lam * J p (u x))

/-- δ J_q(dα) = μ J_q(α)。在 d 的整个最大定义域上取变分，包含自然边界条件。-/
def FormEigen (H : X ≃ₗᵢ[ℝ] X) (q : ℝ) (Ω : Set X) (mu : ℝ)
    (α : X → X) (w : X → ℝ) : Prop :=
  WeakD H q Ω α w ∧ 0 < mass q Ω α ∧
  ∀ η z, WeakD H q Ω η z →
    (∫ x in Ω, J q (w x) * z x) = mu * (∫ x in Ω, ⟪J q (α x), η x⟫)

def dirichletSpectrum (p : ℝ) (Ω : Set X) : Set ℝ :=
  {lam | ∃ u G, ScalarEigen p Ω lam u G}

def formSpectrum (H : X ≃ₗᵢ[ℝ] X) (q : ℝ) (Ω : Set X) : Set ℝ :=
  {mu | ∃ α w, FormEigen H q Ω mu α w}

/-- 区间上 w = v' 的弱导数定义。-/
def SobolevPair (q : ℝ) (I : Set ℝ) (v w : ℝ → ℝ) : Prop :=
  InL q I v ∧ InL q I w ∧
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ I →
    (∫ x in I, deriv φ x * v x) = -(∫ x in I, φ x * w x)

/-- 标量 Neumann q-Laplacian 的变分特征方程，检验函数无零迹限制。-/
def neumannSpectrum (q : ℝ) (I : Set ℝ) : Set ℝ :=
  {mu | ∃ v w, SobolevPair q I v w ∧ 0 < mass q I v ∧
    ∀ ψ z, SobolevPair q I ψ z →
      (∫ x in I, J q (w x) * z x) = mu * (∫ x in I, J q (v x) * ψ x)}

/-- 标量 Dirichlet Rayleigh 商的 r 次方根。紧支撑于 Ω 的 C¹ 函数
在 Ω 外连同导数为零，因此可在全空间积分。-/
def rayleighRoots (r : ℝ) (Ω : Set X) : Set ℝ :=
  {c | ∃ u : X → ℝ, ContDiff ℝ 1 u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ω ∧
    0 < (∫ x, ‖u x‖ ^ r) ∧
    c = (∫ x, ‖fderiv ℝ u x‖ ^ r) ^ (1 / r) / (∫ x, ‖u x‖ ^ r) ^ (1 / r)}

/-- 第一变分谱值的 r 次方根 λ₁,r(Ω)^(1/r)，不要求下确界在测试类中取到。-/
def firstDirichletRoot (r : ℝ) (Ω : Set X) : ℝ :=
  sInf (rayleighRoots r Ω)

/-- 共轭指数下的 Hodge 对偶。调和情形中，α = ⋆Jₚ(du) 闭，且 J_q(α)
与每个紧支撑闭测试形式正交，因而满足弱余闭方程。正谱情形给出
特征对和谱的双向对应。相同 Dirichlet 边界条件下，p ≤ q 时还有
p λ₁,p^(1/p) ≤ q λ₁,q^(1/q)。最后一项将区间上的对偶双方都写成标量问题。-/
theorem main :
    ∀ p q : ℝ, Real.HolderConjugate p q →
    (∀ n : ℕ, 0 < n → ∀ Ω : Set (Space n), IsOpen Ω → Ω.Nonempty →
      (∀ u G, InteriorGrad p Ω u G →
        (WeakDiv Ω (fun x => J p (G x)) 0 ↔
          let α := dualFlux (hodge n) p G
          WeakD (hodge n) q Ω α 0 ∧
          ∀ η, WeakD (hodge n) q Ω η 0 → HasCompactSupport η → tsupport η ⊆ Ω →
            (∫ x in Ω, ⟪J q (α x), η x⟫) = 0)) ∧
      (∀ lam : ℝ, 0 < lam →
        (∀ u G, ScalarEigen p Ω lam u G ↔
          FormEigen (hodge n) q Ω (lam ^ (q - 1)) (dualFlux (hodge n) p G)
            (fun x => -lam * J p (u x))) ∧
        (lam ∈ dirichletSpectrum p Ω ↔ lam ^ (q - 1) ∈ formSpectrum (hodge n) q Ω)) ∧
      (p ≤ q → p * firstDirichletRoot p Ω ≤ q * firstDirichletRoot q Ω)) ∧
    (∀ a b : ℝ, a < b → ∀ lam : ℝ, 0 < lam →
      (lam ∈ dirichletSpectrum p (Set.Ioo a b) ↔
        lam ^ (q - 1) ∈ neumannSpectrum q (Set.Ioo a b))) := by
  sorry

end
end OMA.S_mo_217990_c2
