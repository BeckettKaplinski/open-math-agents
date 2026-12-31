-- corrects: mo-406914
import Mathlib

/-!
MathOverflow 406914, https://mathoverflow.net/questions/406914

给出适用于任意平面紧集 K 的有限点配置判据。固定一族正尺度 δ 后，每次只需
在 K 内给有限个点选标签，且不同测试的标签无须相容。标签须保持邻近关系，
把足够密的子网送到 K 的网，并满足下面的三角形条件。

把有向边等分，在每小段的起点取标签。将这些标签的重心按整条边的长度缩放、
按边的方向旋转，得到一个新向量。三角形的两条连续边所得向量之和与直达边
所得向量的距离至多为 ε 乘周长。允许退化三角形，各边独立选等分数。
每次测试只涉及有限个精度和有上界的等分数。判据不要求 K 的洞数有限。
-/

namespace OMA.S_mo_406914_c2
open Set Metric
noncomputable section

def stepVec (x y : ℂ) (n : ℕ) : ℂ := (y - x) / (n : ℂ)

def mark (x y : ℂ) (n i : ℕ) : ℂ := x + i * stepVec x y n

def edgeVec (p : ℂ → ℂ) (x y : ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ Finset.range n, stepVec x y n * p (mark x y n i)

def sampled (S : Finset ℂ) (r : ℝ) (N : ℕ) (x y : ℂ) (n : ℕ) : Prop :=
  0 < n ∧ n ≤ N ∧ ‖stepVec x y n‖ < r ∧ ∀ i ≤ n, mark x y n i ∈ S

def balanced (p : ℂ → ℂ) (ε : ℝ) (x y z : ℂ) (l m n : ℕ) : Prop :=
  ‖edgeVec p x y l + edgeVec p y z m - edgeVec p x z n‖ ≤
    ε * (dist x y + dist y z + dist x z)

/-- 在一个有限点集上检验给定精度的三个几何条件。 -/
def test (K : Set ℂ) (S : Finset ℂ) (p : ℂ → ℂ) (r ε : ℝ) (N : ℕ) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, dist x y < r → dist (p x) (p y) ≤ ε) ∧
  (∀ T : Finset ℂ, T ⊆ S →
    (∀ z ∈ closedBall (0 : ℂ) 1, ∃ t ∈ T, dist z t < r) →
    ∀ w ∈ K, ∃ t ∈ T, dist w (p t) ≤ ε) ∧
  (∀ x ∈ ball (0 : ℂ) 1, ∀ y ∈ ball (0 : ℂ) 1, ∀ z ∈ ball (0 : ℂ) 1,
    ∀ l m n : ℕ, sampled S r N x y l → sampled S r N y z m → sampled S r N x z n →
      balanced p ε x y z l m n)

/-- 每个有限测试独立选点。有限支撑函数仅用来存储 S 上的标签。 -/
def admitsConfigurations (K : Set ℂ) : Prop :=
  ∃ δ : ℝ → ℝ, (∀ ε > 0, 0 < δ ε) ∧
    ∀ S : Finset ℂ, (↑S : Set ℂ) ⊆ closedBall (0 : ℂ) 1 →
      ∀ (E : Finset ℝ) (N : ℕ), ∃ p : ℂ →₀ ℂ, p.support ⊆ S ∧
        (∀ x ∈ S, p x ∈ K) ∧ ∀ ε ∈ E, 0 < ε → test K S p (δ ε) ε N

theorem main : ∀ K : Set ℂ, IsCompact K →
    ((∃ f : ℂ → ℂ, ContinuousOn f (closedBall 0 1) ∧
      DifferentiableOn ℂ f (ball 0 1) ∧ f '' closedBall 0 1 = K) ↔
    admitsConfigurations K) := by
  sorry

end
end OMA.S_mo_406914_c2
