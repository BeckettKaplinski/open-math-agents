-- corrects: mo-348574
import Mathlib

/-!
MathOverflow 348574 的两个问题。局部紧性是紧性之外的必要限制。
条件 (3) 对应双拓扑空间中 τ 关于 σ 的正则性，以下用点与闭集的分离来表述。
Mathlib 中 σ ≤ τ 表示 σ 更细。
-/
namespace OMA.S_mo_348574_c2

def Shrinking {X : Type} (τ σ : TopologicalSpace X) : Prop :=
  ∀ x : X, ∀ U : Set X, @IsOpen X τ U → x ∈ U →
    ∃ V : Set X, @IsOpen X τ V ∧ x ∈ V ∧ @closure X σ V ⊆ U

def IsBetaStructure {X : Type} (τ σ : TopologicalSpace X) : Prop :=
  @CompactSpace X σ ∧ @T2Space X σ ∧ σ ≤ τ ∧ Shrinking τ σ

def RegularWithRespectTo {X : Type} (τ σ : TopologicalSpace X) : Prop :=
  ∀ x : X, ∀ F : Set X, @IsClosed X τ F → x ∉ F →
    ∃ V W : Set X, @IsOpen X τ V ∧ @IsOpen X σ W ∧ x ∈ V ∧ F ⊆ W ∧ Disjoint V W

theorem main :
    (∀ (X : Type) (τ σ : TopologicalSpace X), IsBetaStructure τ σ →
      @CompactSpace X τ ∧ @LocallyCompactSpace X τ) ∧
    (∃ (X : Type) (τ : TopologicalSpace X), @CompactSpace X τ ∧
      ¬ @LocallyCompactSpace X τ ∧ ¬ ∃ σ, IsBetaStructure τ σ) ∧
    (∀ (X : Type) (τ σ : TopologicalSpace X),
      Shrinking τ σ ↔ RegularWithRespectTo τ σ) := by sorry

end OMA.S_mo_348574_c2
