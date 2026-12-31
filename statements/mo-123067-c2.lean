-- corrects: mo-123067
import Mathlib

/-!
原题 https://mathoverflow.net/questions/123067/is-every-bornological-space-measurable

原题没有进一步限定非平凡性。除非零测度外，这里还讨论两种更强的要求，
即概率测度在有界集上为零，或在单点集上为零。后一要求不排除非单点的原子。
σ-理想取在有界集生成的 σ-代数中，向下封闭只针对可测子集。
-/

namespace OMA.S_mo_123067_c2

open Set MeasureTheory Bornology

abbrev bornSigma (X : Type) [Bornology X] : MeasurableSpace X :=
  MeasurableSpace.generateFrom {s | IsBounded s}

/-- 称能被可数个有界集覆盖的集合为 σ-有界集。 -/
def SigmaBounded {X : Type} [Bornology X] (s : Set X) : Prop :=
  ∃ u : ℕ → Set X, (∀ n, IsBounded (u n)) ∧ s ⊆ ⋃ n, u n

def HasPointNullProbability (X : Type) [MeasurableSpace X] : Prop :=
  ∃ μ : Measure X, μ univ = 1 ∧ ∀ x : X, μ {x} = 0

def IsSigmaIdeal {X : Type} [MeasurableSpace X] (I : Set (Set X)) : Prop :=
  ∅ ∈ I ∧
  (∀ s ∈ I, MeasurableSet s) ∧
  (∀ s ∈ I, ∀ t ⊆ s, MeasurableSet t → t ∈ I) ∧
  (∀ u : ℕ → Set X, (∀ n, u n ∈ I) → (⋃ n, u n) ∈ I)

/-- 有界部分的参数。可数并的每个有界子集都必须属于该族。 -/
def IsBoundedTrace {X : Type} [Bornology X] (D : Set (Set X)) : Prop :=
  ∅ ∈ D ∧ (∀ b ∈ D, IsBounded b) ∧
  ∀ u : ℕ → Set X, (∀ n, u n ∈ D) → ∀ b, IsBounded b → b ⊆ ⋃ n, u n → b ∈ D

/-- 用 s 的所有有界子集检验它是否满足迹 D 给出的局部条件。 -/
def LocallyIn {X : Type} [Bornology X] (D : Set (Set X)) (s : Set X) : Prop :=
  ∀ b ⊆ s, IsBounded b → b ∈ D

/-- 非零测度存在当且仅当空间非空。使所有有界集为零集的测度由总质量决定。
其中概率测度存在且唯一，当且仅当全空间不能被可数个有界集覆盖。
若只要求单点集为零集，还可从有界子集的幂集上取得此类概率测度。
每个 σ-理想在有界集上的迹唯一。同一迹只有两种可能的扩张，
分别取满足局部条件的所有 σ-有界集或所有可测集，两者允许重合。 -/
theorem main : ∀ (X : Type) [Bornology X],
    letI : MeasurableSpace X := bornSigma X
    ((∃ μ : Measure X, μ ≠ 0) ↔ Nonempty X) ∧
    (∀ μ : Measure X, (∀ b, IsBounded b → μ b = 0) →
      ∀ s, MeasurableSet s →
        (SigmaBounded s → μ s = 0) ∧ (¬ SigmaBounded s → μ s = μ univ)) ∧
    ((∃! μ : Measure X, μ univ = 1 ∧ ∀ b, IsBounded b → μ b = 0) ↔
      ¬ SigmaBounded (univ : Set X)) ∧
    (HasPointNullProbability X ↔
      ¬ SigmaBounded (univ : Set X) ∨
      ∃ b : Set X, IsBounded b ∧ @HasPointNullProbability (↥b) ⊤) ∧
    (∀ I : Set (Set X), IsSigmaIdeal I ↔
      ∃! D : Set (Set X), IsBoundedTrace D ∧
        (I = {s | SigmaBounded s ∧ LocallyIn D s} ∨
         I = {s | MeasurableSet s ∧ LocallyIn D s})) := by sorry

end OMA.S_mo_123067_c2
