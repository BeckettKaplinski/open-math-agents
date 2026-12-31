-- corrects: mo-508014
import Mathlib

/-!
MathOverflow 508014，局部共轭类的弱闭包。
https://mathoverflow.net/questions/508014

采用标准无原子概率空间的 Borel 模型，给出到单位周长圆的保测坐标。
自同构用双可测保测双射代表。弱拓扑是对每个可测集取原像的逐点收敛
拓扑，集合间的伪距离为对称差的测度。因此几乎处处相等的代表不可区分，
开集和闭包均自动按这种等价关系饱和。原像与像给出同一弱拓扑。

沿用题中给定的 Halmos 弱稠密性定理。对每个指定的 V，若 V 稠密则
局部闭包为全群。对所有 V 都给出迭代位移的约束和无处稠密的充分条件。
将原作者评论中的“足够小”精确化为每个 V 内都有一个开单位邻域 W，
对 W 内的所有更小邻域，局部闭包均无处稠密。
-/

namespace OMA.S_mo_508014_c2

open Set MeasureTheory

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

structure Aut (μ : Measure X) where
  map : X ≃ᵐ X
  mp : MeasurePreserving map μ μ

def identity (μ : Measure X) : Aut μ :=
  ⟨MeasurableEquiv.refl X, MeasurePreserving.id μ⟩

def pull (T : Aut μ) (A : MeasuredSets μ) : MeasuredSets μ :=
  ⟨T.map ⁻¹' (A : Set X), T.mp.measurable A.2⟩

noncomputable instance weak : TopologicalSpace (Aut μ) :=
  TopologicalSpace.induced (fun T : Aut μ => pull T) inferInstance

def aperiodic (T : Aut μ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ᵐ x ∂μ, (T.map : X → X)^[n] x ≠ x

def conjugate (T H : Aut μ) : Aut μ :=
  ⟨(H.map.symm.trans T.map).trans H.map,
    H.mp.comp (T.mp.comp (MeasurePreserving.symm H.map H.mp))⟩

def localClass (T : Aut μ) (V : Set (Aut μ)) : Set (Aut μ) :=
  conjugate T '' V

def Halmos (μ : Measure X) : Prop :=
  ∀ R : Aut μ, aperiodic R → Dense (localClass R univ)

noncomputable def displacement [IsProbabilityMeasure μ] (T : Aut μ)
    (A : MeasuredSets μ) (n : ℕ) : ℝ :=
  dist ((pull T)^[n] A) A

theorem main :
    ∀ {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
      (μ : Measure X) [IsProbabilityMeasure μ] [NullSingletonClass μ]
      (e : X ≃ᵐ AddCircle (1 : ℝ)), MeasurePreserving e μ volume →
      Halmos μ → ∀ T : Aut μ, aperiodic T →
      ∀ V : Set (Aut μ), IsOpen V → identity μ ∈ V →
        (Dense V → closure (localClass T V) = univ) ∧
        (∀ (A : MeasuredSets μ) (ε : ℝ), (∀ H ∈ V, dist (pull H A) A ≤ ε) →
          (∀ S ∈ closure (localClass T V), ∀ n : ℕ,
            |displacement S A n - displacement T A n| ≤ 2 * ε) ∧
          ((∃ k : ℕ, 4 * ε < displacement T A k) →
            IsNowhereDense (closure (localClass T V)))) ∧
        (∃ W ⊆ V, IsOpen W ∧ identity μ ∈ W ∧
          ∀ U ⊆ W, IsNowhereDense (closure (localClass T U))) := by sorry

end OMA.S_mo_508014_c2
