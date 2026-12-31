-- corrects: mo-492531
import Mathlib

/-!
固定 p 与 b/a = r/d 时，系数前缀和为 exp(a I + O(log a))。
第一部分给出相差至多 ap+1 倍的双边估计。
第二部分用一元函数的下确界确定指数增长率 I。
原题 https://mathoverflow.net/questions/492531
-/

open scoped Topology
open Filter Finset Real
namespace OMA.S_mo_492531_c2

noncomputable def partialSum (a p b : ℕ) : ℝ :=
  ∑ i ∈ range (b + 1), ((∑ j ∈ range p, (Polynomial.X : Polynomial ℝ) ^ j) ^ a).coeff i

noncomputable def rate (p d r : ℕ) (x : ℝ) : ℝ :=
  log (∑ j ∈ range p, x ^ j) - (r : ℝ) / d * log x

theorem main :
    ∀ p : ℕ, 0 < p →
      (∀ a b : ℕ,
        (∀ x : ℝ, 0 < x → x ≤ 1 →
          partialSum a p b * x ^ b ≤ (∑ j ∈ range p, x ^ j) ^ a) ∧
        (∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧
          (∑ j ∈ range p, x ^ j) ^ a ≤
            ((a : ℝ) * p + 1) * (partialSum a p b * x ^ b))) ∧
      (∀ d r : ℕ, 0 < d →
        Tendsto (fun n : ℕ => log (partialSum (d * n) p (r * n)) / (↑(d * n) : ℝ))
          atTop (𝓝 (sInf (rate p d r '' Set.Ioc 0 1)))) := by sorry

end OMA.S_mo_492531_c2
