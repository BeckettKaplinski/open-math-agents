-- corrects: mo-89325
import Mathlib

/-!
# 含平方根分母的 Gaussian 积分

原题 https://mathoverflow.net/questions/89325 询问任意实参数下的解析求值。
令 z = a²/4，w = iab/2。代换 x = a sinh(t/2) 后，振荡因子分解为
exp(w exp(t/2)) exp(-w exp(-t/2))。分别展开两个指数，得到下面的
绝对收敛双级数。b = 0 时只留下 (0, 0) 项，即原帖回答中的 K₀ 公式。
-/

namespace OMA.S_mo_89325_c2

open MeasureTheory

noncomputable def integrand (a b x : ℝ) : ℂ :=
  ((Real.sqrt (x ^ 2 + a ^ 2))⁻¹ : ℝ) *
    Complex.exp (((-(x ^ 2) / 2 : ℝ) : ℂ) + Complex.I * ↑(x * b))

/-- 第二类修正 Bessel 函数 K_ν(z) 在 z > 0 时的全实轴积分表示。
将正、负半轴配对即得 https://dlmf.nist.gov/10.32.E9 的 cosh 表示。 -/
noncomputable def besselK (ν z : ℝ) : ℝ :=
  (∫ t : ℝ, Real.exp (-z * Real.cosh t + ν * t)) / 2

/-- 双级数中指标为 (m, n) 的项，Bessel 函数的阶为 (m - n)/2。 -/
noncomputable def besselTerm (z : ℝ) (w : ℂ) (p : ℕ × ℕ) : ℂ :=
  (Real.exp z : ℂ) * (w ^ p.1 / p.1.factorial * ((-w) ^ p.2 / p.2.factorial)) *
    (besselK (((p.1 : ℝ) - p.2) / 2) z : ℂ)

/-- 恰在 a ≠ 0 时可积。此时所有 K 积分收敛，且双级数绝对收敛到原积分。 -/
theorem main : ∀ a b : ℝ,
    (Integrable (integrand a b) ↔ a ≠ 0) ∧
    (a ≠ 0 →
      let z := a ^ 2 / 4
      let w := Complex.I * (a : ℂ) * b / 2
      (∀ ν : ℝ, Integrable (fun t : ℝ => Real.exp (-z * Real.cosh t + ν * t))) ∧
      Summable (fun p => ‖besselTerm z w p‖) ∧
      HasSum (besselTerm z w) (∫ x : ℝ, integrand a b x) ∧
      (b = 0 → (∫ x : ℝ, integrand a b x) = (Real.exp z * besselK 0 z : ℝ))) := by
  sorry

end OMA.S_mo_89325_c2
