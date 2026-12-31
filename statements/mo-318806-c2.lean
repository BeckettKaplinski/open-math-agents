-- corrects: mo-318806
import Mathlib

/-!
# 停等式 ARQ 中的确认时间
https://mathoverflow.net/questions/318806
协议背景见 https://mews.sv.cmu.edu/teaching/565-w08/files/topic03notes.pdf

发送端从时刻 0 起发送同一帧，直到收到确认。采用固定时隙模型，每轮耗时 d，
在轮末处理确认或超时。各轮独立，成功率为 p。样本 n 是首次确认前的失败次数，
故其概率为 (1-p)^n p。只记录这一帧，确认后状态保持为 true。
在第一轮末仍未确认的条件下，考察到时刻 t 已确认的概率。
-/

open MeasureTheory ProbabilityTheory Set

namespace OMA.S_mo_318806_c2

noncomputable def frameAck (d t : ℝ) (n : ℕ) : Bool :=
  decide (((n : ℝ) + 1) * d ≤ t)

def pending (d : ℝ) : Set ℕ := {n | frameAck d d n = false}

noncomputable def transition (μ : Measure ℕ) (d t : ℝ) : ℝ :=
  μ.real (pending d ∩ {n | frameAck d t n = true}) / μ.real (pending d)

theorem main :
    ∀ (p : unitInterval), p ≠ 0 → p ≠ 1 → ∀ d : ℝ, 0 < d →
      let μ := geometricMeasure p
      IsProbabilityMeasure μ ∧
      (∀ t : ℝ, Measurable (frameAck d t)) ∧
      (∀ n, frameAck d 0 n = false) ∧
      μ.real (pending d) = 1 - (p : ℝ) ∧
      0 < μ.real (pending d) ∧
      ∀ n : ℕ, 1 ≤ n →
        ¬ ContinuousWithinAt (transition μ d) (Ici d) (((n : ℝ) + 1) * d) := by sorry

end OMA.S_mo_318806_c2
