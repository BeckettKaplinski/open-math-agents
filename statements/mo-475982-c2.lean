-- corrects: mo-475982
import Mathlib

/-!
依据 Joseph Van Name 在 https://mathoverflow.net/a/476017 给出的超幂判据。
取可数不完备的超滤子，用沿它趋向无穷的自然数值函数表述这一条件。
右侧在代表族上表达超幂中的精确距离，因而无需选取商空间的代表元。
即使原空间无界，三个有限的距离极限也保证三点在同一有限距离分支中。
-/

namespace OMA.S_mo_475982_c2

open Filter Topology

theorem main : ∀ (X : Type) [MetricSpace X] (I : Type) (U : Ultrafilter I),
    (∃ n : I → ℕ, Tendsto n (U : Filter I) atTop) →
    ((∀ (x : X) (r : ℝ), 0 < r → Metric.diam (Metric.ball x r) = 2 * r) ↔
      ∀ (x : I → X) (r : ℝ), 0 < r → ∃ y z : I → X,
        Tendsto (fun i => dist (x i) (y i)) (U : Filter I) (𝓝 r) ∧
        Tendsto (fun i => dist (x i) (z i)) (U : Filter I) (𝓝 r) ∧
        Tendsto (fun i => dist (y i) (z i)) (U : Filter I) (𝓝 (2 * r))) := by
  sorry

end OMA.S_mo_475982_c2
