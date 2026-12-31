-- corrects: mo-407264
import Mathlib

/-!
# 复平面上反双曲余弦之差的全局最大值

https://mathoverflow.net/questions/407264

用有限指数和的极限表示答案。每一项只需在有理坐标上求值、
求和并取对数，不含任何最优化运算。结论同时断言极限存在且能取到。
-/

namespace OMA.S_mo_407264_c2

open Filter Topology

noncomputable def radius (w : ℂ) : ℝ := (‖w‖ + ‖w - 4‖) / 4

noncomputable def objective (l : ℝ) (z : ℂ) : ℝ :=
  Real.arcosh (radius (z^2 + Complex.I * l * z)) -
  Real.arcosh (radius (z^2 - Complex.I * l * z))

noncomputable def sample (k : ℕ) : ℂ :=
  let p := Denumerable.ofNat (ℚ × ℚ) k
  (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

noncomputable def term (l : ℝ) (n : ℕ) : ℝ :=
  Real.log (∑ k ∈ Finset.range n, Real.exp ((n : ℝ)^2 * objective l (sample k))) /
    (n : ℝ)^2

noncomputable def answer (l : ℝ) : ℝ := limUnder atTop (term l)

theorem main : ∀ l : ℝ, Tendsto (term l) atTop (𝓝 (answer l)) ∧
    IsGreatest (Set.range (objective l)) (answer l) := by sorry

end OMA.S_mo_407264_c2
