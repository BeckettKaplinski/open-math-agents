-- corrects: oeis-a060164
import Mathlib

/-!
# A060164 — 正割数的动力系统实现

https://oeis.org/A060164 所猜测的映射须同时实现所有正整数 n 的计数。
A000364(n) 是 sec(x) 在 0 处的 2n 阶导数，见 https://oeis.org/A000364 。
这里计数的是 f 的 n 次迭代的不动点，包括最小周期为 n 的真因子的点。
-/

namespace OMA.S_oeis_a060164_c2

theorem main : ∃ (X : Type) (f : X → X), ∀ n : ℕ, 0 < n →
    (Function.ptsOfPeriod f n).Finite ∧
    ((Function.ptsOfPeriod f n).ncard : ℝ) =
      iteratedDeriv (2 * n) (fun x : ℝ => (Real.cos x)⁻¹) 0 := by
  sorry

end OMA.S_oeis_a060164_c2
