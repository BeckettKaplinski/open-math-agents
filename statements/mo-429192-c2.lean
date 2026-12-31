-- corrects: mo-429192
import Mathlib

/-!
# Dan Romik 关于 H 的直接函数方程与零点问题

原题 https://mathoverflow.net/questions/429192 第 2、4 问。
在临界带内给出 H 自身的 Mellin 积分。加权 theta 级数的系数
分别是 n/(n+1) 和 1/(n+1)。核 K 的倒数变换给出 H 的函数方程，
无需引用 ζ 的函数方程。另给出 F 和 H 在实区间 (0,1) 的无零点结论。
整数处可能有极点，函数方程在非整数处逐点陈述，两边均亚纯。
-/

namespace OMA.S_mo_429192_c2

noncomputable section

/-- 原题的辅助函数，Gammaℝ s = π^(-s/2) Γ(s/2)。 -/
def H (F : ℂ → ℂ) (s : ℂ) : ℂ :=
  Complex.Gammaℝ s * F s - Complex.Gammaℝ (1 - s) * F (2 - s)

/-- 正整数 n 的高斯项，指标从 n = 1 开始。 -/
def gaussian (x : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * x)

/-- 与 F 的 Dirichlet 系数对应的 theta 级数。 -/
def A (x : ℝ) : ℝ :=
  ∑' n : ℕ, (((n : ℝ) + 1) / (n + 2)) * gaussian x n

/-- 与移位 F(s+1) 对应的 theta 级数。 -/
def Q (x : ℝ) : ℝ :=
  ∑' n : ℕ, (1 / ((n : ℝ) + 2)) * gaussian x n

/-- H 的积分核。 -/
def K (x : ℝ) : ℝ :=
  A x - x ^ (-(1 / 2 : ℝ)) * (1 / 2 + Q x⁻¹)

theorem main :
    ∃ F : ℂ → ℂ, Meromorphic F ∧
      (∀ s : ℂ, (∀ n : ℕ, s ≠ 1 - (n : ℂ)) → AnalyticAt ℂ F s) ∧
      (∀ s : ℂ, 1 < s.re →
        HasSum (fun n : ℕ ↦ 1 / (((n : ℂ) + 2) * ((n : ℂ) + 1) ^ (s - 1))) (F s)) ∧
      Meromorphic (H F) ∧
      (∀ x : ℝ, 0 < x → K x = x ^ (-(1 / 2 : ℝ)) * K x⁻¹) ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 →
        HasMellin (fun x : ℝ ↦ (K x : ℂ)) (s / 2) (H F s)) ∧
      (∀ s : ℂ, (∀ m : ℤ, s ≠ (m : ℂ)) → H F (1 - s) = H F s) ∧
      (∀ t : ℝ, 0 < t → t < 1 → (F t).re < 0 ∧ (H F t).re < 0) := by
  sorry

end

end OMA.S_mo_429192_c2
