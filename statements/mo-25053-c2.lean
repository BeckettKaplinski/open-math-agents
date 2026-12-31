-- corrects: mo-25053
import Mathlib

/-!
# 两个圆周旋转的平均算子何时逐点几乎处处收敛

原题 https://mathoverflow.net/questions/25053

取单位圆周的 Haar 概率测度和实值 L^p。证明中通过实部和虚部验证复值版本与之等价。
用可测代表元描述算子，平移保持零测集。指数 p 是任意正整数，包括 1。

给出所有参数对的充要条件。若 a-b 具有有限阶 m（即差为有理数），
收敛当且仅当 m • a = 0。特别地 a = b 时，恰好只有恒等旋转给出收敛。
若 a-b 为无理数，Mathlib 约定 addOrderOf (a-b) = 0。此时使用有限
Fourier 系数的不等式判据。每个检验中，参数只通过有限多个
(e^{2πika} + e^{2πikb}) / 2 出现。实三角多项式的均值就是常数项，
所以可用常数项小的上界多项式同时控制输入大小和有限多个输出的超水平集。
判据中的 δ 必须独立于频率、系数和截断长度 N。
-/

open MeasureTheory Filter Topology

namespace OMA.S_mo_25053_c2

abbrev X := AddCircle (1 : ℝ)

noncomputable def T {K : Type} [RCLike K] (a b : X) (f : X → K) (x : X) : K :=
  (f (x + a) + f (x + b)) / 2

/-- 有限三角多项式。 -/
noncomputable def poly (c : ℤ →₀ ℂ) : C(X, ℂ) :=
  c.sum fun k z => z • fourier k

/-- 存在均值严格小于 t 的实三角多项式逐点控制 g。 -/
def Majorized (g : X → ℝ) (t : ℝ) : Prop :=
  ∃ (u : ℤ →₀ ℂ) (d : ℝ), (u 0).re + d < t ∧ ∀ x, g x ≤ (poly u x).re + d

noncomputable def phase (a b : X) (k : ℤ) : ℂ :=
  (fourier k a + fourier k b) / 2

noncomputable def wave (a b : X) (c : ℤ →₀ ℂ) (n : ℕ) (x : X) : ℂ :=
  c.sum fun k z => z * phase a b k ^ n * fourier k x

/-- 只对有限数组和圆周上的标量作检验。 -/
def FourierTest (p : ℕ) (a b : X) : Prop :=
  ∀ r ε : ℝ, 0 < r → 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (c : ℤ →₀ ℂ) (N : ℕ),
      Majorized (fun x => ‖poly c x‖ ^ p) (δ ^ p) →
      Majorized ({x | ∃ n : ℕ, n ≤ N ∧ r ≤ ‖wave a b c n x‖}.indicator (fun _ => 1)) ε

theorem main :
    ∀ p : ℕ, 1 ≤ p → ∀ a b : X,
      (∀ f : X → ℝ, MemLp f p AddCircle.haarAddCircle →
        ∀ᵐ x ∂AddCircle.haarAddCircle, ∃ L : ℝ,
          Tendsto (fun n : ℕ => (T (K := ℝ) a b)^[n] f x) atTop (𝓝 L)) ↔
      (0 < addOrderOf (a - b) ∧ addOrderOf (a - b) • a = 0) ∨
      (addOrderOf (a - b) = 0 ∧ FourierTest p a b) := by
  sorry

end OMA.S_mo_25053_c2
