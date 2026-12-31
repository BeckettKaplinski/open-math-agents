-- corrects: mo-285932
import Mathlib

/-!
# 循环 Bernoulli 乘积和的上尾

原题 https://mathoverflow.net/questions/285932

给出可调的有限样本上界与稠密小区间产生的下界。记 μ = n/k。固定 ε > 0 且
k 与 √n 同阶时，两界给出相同的指数阶 exp(-Θ(√μ log μ))。例如取 b 为
√(εμ)/2 向下取整，r 为 √μ log μ 向下取整，L = εμ/(12r)，对充分大的 n
满足上界条件，括号内的比值有小于 1 的固定上界。下界取 a 为 √t 向上取整。
-/

namespace OMA.S_mo_285932_c2

theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (n k : ℕ) [NeZero n], 0 < k → k ≤ n →
    ∀ (X Y : ZMod n → Ω → ℝ),
    (∀ i, Measurable (X i)) → (∀ i, Measurable (Y i)) →
    (∀ i ω, X i ω = 0 ∨ X i ω = 1) → (∀ i ω, Y i ω = 0 ∨ Y i ω = 1) →
    (∀ i, P (X i ⁻¹' {1}) = ENNReal.ofReal (1 / k)) →
    (∀ i, P (Y i ⁻¹' {1}) = ENNReal.ofReal (1 / k)) →
    ProbabilityTheory.iIndepFun (fun a : ZMod n ⊕ ZMod n => Sum.elim X Y a) P →
    ∀ ε : ℝ, 0 < ε →
    let μ := (n : ℝ) / k
    let t := (1 + ε) * μ
    let tail := P.real {ω | t ≤
      ∑ i : ZMod n, X i ω * ∑ j ∈ Finset.range k, Y (i + (j : ZMod n)) ω}
    (∀ (r b : ℕ) (L : ℝ), 1 ≤ L →
      μ + 2 * r + (b : ℝ)^2 + 6 * r * L ≤ t →
      tail ≤ ((μ + 8 * r + (b : ℝ)^2) / t)^r + (1 / L)^b) ∧
    (∀ a : ℕ, 2 * a ≤ k → t ≤ (a : ℝ)^2 → (1 / (k : ℝ))^(2 * a) ≤ tail) := by sorry

end OMA.S_mo_285932_c2
