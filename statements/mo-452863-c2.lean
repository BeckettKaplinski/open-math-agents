-- corrects: mo-452863
import Mathlib

/-!
MathOverflow 452863, https://mathoverflow.net/questions/452863

原帖询问无界光滑凸函数的期望差上界。这里给出两条可直接计算的界，
并刻画在指定全变差距离和任意多项中心凸矩约束下，哪些常数恰为有效上界。
这一刻画对每个固定的非恒定光滑凸函数都成立，包括实数上的平方函数。
方差特例参见 T. Nishiyama, arXiv:2212.05820。原帖已有解答，此处不主张原题未解。
-/

namespace OMA.S_mo_452863_c2

open MeasureTheory Set
open scoped ContDiff

variable {Ω : Type} [MeasurableSpace Ω]

/-- 概率测度的全变差距离，按最大公共子测度的质量定义。 -/
noncomputable def tv (P Q : Measure Ω) : ℝ := 1 - (P ⊓ Q).real univ

noncomputable def gap (P Q : Measure Ω) (f : Ω → ℝ) : ℝ :=
  |(∫ x, f x ∂P) - ∫ x, f x ∂Q|

noncomputable def centered (P : Measure Ω) (f : Ω → ℝ) (x : Ω) : ℝ :=
  f x - ∫ y, f y ∂P

/-- 每个约束指定一个凸函数 φ 和 E[φ(f − E[f])] 的上限。 -/
abbrev Penalty := {φ : ℝ → ℝ // ConvexOn ℝ univ φ}

def meets (P : Measure Ω) (f : Ω → ℝ) (B : Set (Penalty × ℝ)) : Prop :=
  ∀ (φ : Penalty) (c : ℝ), (φ, c) ∈ B →
    Integrable (fun x => φ.val (centered P f x)) P ∧
    (∫ x, φ.val (centered P f x) ∂P) ≤ c

/-- 质量为 1 − d 和 d、函数值相差 a 的两点分布的中心凸矩。 -/
noncomputable def cost (d a : ℝ) (φ : ℝ → ℝ) : ℝ :=
  (1 - d) * φ (-(d * a)) + d * φ ((1 - d) * a)

def feasible (d a : ℝ) (B : Set (Penalty × ℝ)) : Prop :=
  ∀ (φ : Penalty) (c : ℝ), (φ, c) ∈ B → cost d a φ.val ≤ c

/-- 第一条界仅需期望存在，第二条使用标准差。最后的等价式将最优上界问题
精确化为两个实变量的优化，允许两侧使用不同的约束。空约束时任何正的
全变差距离都允许任意大的期望差。 -/
theorem main :
    (∀ {X : Type} [MeasurableSpace X] (P Q : Measure X) [IsProbabilityMeasure P]
        [IsProbabilityMeasure Q] (f : X → ℝ), Integrable f P → Integrable f Q →
      let d := tv P Q
      2 * (1 - d) * gap P Q f ≤
        (∫ x, |centered P f x| ∂P) + (∫ x, |centered Q f x| ∂Q) ∧
      (Integrable (fun x => (centered P f x) ^ 2) P →
       Integrable (fun x => (centered Q f x) ^ 2) Q →
       Real.sqrt (1 - d) * gap P Q f ≤ Real.sqrt d *
         (Real.sqrt (∫ x, (centered P f x) ^ 2 ∂P) +
          Real.sqrt (∫ x, (centered Q f x) ^ 2 ∂Q)))) ∧
    (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
        [MeasurableSingletonClass E] (f : E → ℝ), ContDiff ℝ ∞ f →
      ConvexOn ℝ univ f → (∃ x y, f x < f y) →
      ∀ d : ℝ, 0 ≤ d → d ≤ 1 →
        (∀ (B C : Set (Penalty × ℝ)) (K : ℝ), 0 ≤ K →
          ((∀ (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
            tv P Q = d → Integrable f P → Integrable f Q →
            meets P f B → meets Q f C → gap P Q f ≤ K) ↔
           ∀ a b : ℝ, feasible d a B → feasible d b C → d * |a - b| ≤ K)) ∧
        (0 < d → ∀ K : ℝ, ∃ P Q : Measure E, IsProbabilityMeasure P ∧
          IsProbabilityMeasure Q ∧ tv P Q = d ∧ Integrable f P ∧
          Integrable f Q ∧ K < gap P Q f)) := by sorry

end OMA.S_mo_452863_c2
