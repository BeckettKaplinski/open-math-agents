-- corrects: mo-408565
import Mathlib

/-!
# 解析变形下次水平集的体积

MathOverflow 408565 询问怎样排除随阈值变化而有区域进入或退出的情形。
这里给出一个局部几何充分条件。要求参考区域的闭包附近存在关于参数和空间
联合实解析的变形，初始时为恒等映射，并把参考区域双射到每个邻近的次水平集。
双射要求覆盖整个新区域，允许边界移动，也允许多个约束同时起作用。

例如当 n = d，fᵢ(x) = xᵢ 且 0 < a < 1 时，变形 (r,x) ↦ (r/a) x
把 (0,a)^d 送到 (0,r)^d，体积随 r 按 r^d 变化。

https://mathoverflow.net/questions/408565
-/

namespace OMA.S_mo_408565_c2

open Set MeasureTheory Filter
open scoped Topology

def cube (d : ℕ) : Set (Fin d → ℝ) :=
  {x | ∀ j, x j ∈ Ioo (0 : ℝ) 1}

def sublevel {d n : ℕ} (f : Fin n → (Fin d → ℝ) → ℝ) (r : ℝ) : Set (Fin d → ℝ) :=
  {x | x ∈ cube d ∧ ∀ i, f i x < r}

noncomputable def V {d n : ℕ} (f : Fin n → (Fin d → ℝ) → ℝ) (r : ℝ) : ℝ :=
  (volume (sublevel f r)).toReal

theorem main :
    ∀ (d n : ℕ) (f : Fin n → (Fin d → ℝ) → ℝ),
      (∀ i, AnalyticOnNhd ℝ (f i) (cube d)) →
      ∀ (a : ℝ) (Φ : ℝ × (Fin d → ℝ) → (Fin d → ℝ)),
        (∀ x, Φ (a, x) = x) →
        (∀ x ∈ closure (sublevel f a), AnalyticAt ℝ Φ (a, x)) →
        (∀ᶠ r in 𝓝 a, BijOn (fun x => Φ (r, x)) (sublevel f a) (sublevel f r)) →
        AnalyticAt ℝ (V f) a := by sorry

end OMA.S_mo_408565_c2
