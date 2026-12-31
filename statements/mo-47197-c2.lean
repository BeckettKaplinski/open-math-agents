-- corrects: mo-47197
import Mathlib

/-!
# MathOverflow 47197 的振荡积分显式级数

令 s = 1 + x²。将 √(h/(exp(hs) - 1)) 按 exp(-hs) 作二项展开，
系数为广义二项式系数 (n - 1/2 choose n)。逐项计算高斯函数的 Fourier 变换，
得到 term。取 h = 2^(-k)，对相邻层的差求和，恢复原权重 1/√s。
内层级数和外层差分级数均绝对收敛。
-/

namespace OMA.S_mo_47197_c2

open Complex MeasureTheory

noncomputable def integrand (α β x : ℝ) : ℂ :=
  ((1 / Real.sqrt (1 + x ^ 2) : ℝ) : ℂ) *
    cexp (-(α : ℂ) * (x : ℂ) ^ 2 - I * β * x)

noncomputable def term (α β h : ℝ) (n : ℕ) : ℂ :=
  let t := h * (n + 1 / 2 : ℝ)
  let a : ℂ := ↑(α + t)
  (↑(Real.sqrt h * Ring.choose (1 / 2 + n - 1 : ℝ) n) : ℂ) *
    (((Real.pi : ℂ) / a) ^ (1 / 2 : ℂ) *
      cexp (-(t : ℂ) - (β : ℂ) ^ 2 / (4 * a)))

noncomputable def level (α β : ℝ) (k : ℕ) : ℂ :=
  ∑' n, term α β ((1 / 2 : ℝ) ^ k) n

theorem main : ∀ α β : ℝ, 0 < α →
    Integrable (integrand α β) ∧
    (∀ h : ℝ, 0 < h → Summable (term α β h)) ∧
    Summable (fun k => level α β (k + 1) - level α β k) ∧
    (∫ x : ℝ, integrand α β x) =
      level α β 0 + ∑' k, (level α β (k + 1) - level α β k) := by
  sorry

end OMA.S_mo_47197_c2
