-- corrects: mo-473112
import Mathlib

/-!
# Lipschitz 映射的色散点集的 Hausdorff 维数上确界

Nate River 的原题 https://mathoverflow.net/questions/473112

对固定的 m < n，在所有从实欧氏 n 维空间到实欧氏 m 维空间的 Lipschitz
映射中取上确界。目标维数至少为 2 时，这个上确界恰为 m。目标维数为
1 时为 0，也包含目标空间为单点的情形。这里不要求上确界由单个映射达到。
-/

namespace OMA.S_mo_473112_c2

open Filter
open scoped Topology

noncomputable def dispersionPoints {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | 0 < Filter.liminf (fun y => ‖f y - f x‖ / ‖y - x‖) (𝓝[≠] x)}

theorem main :
    ∀ m n : ℕ, m < n →
      (⨆ (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
          (_ : ∃ K : NNReal, LipschitzWith K f), dimH (dispersionPoints f)) =
        if 2 ≤ m then (m : ENNReal) else 0 := by sorry

end OMA.S_mo_473112_c2
