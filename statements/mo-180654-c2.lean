-- corrects: mo-180654
import Mathlib

/-!
# 全体闭集上的拓扑格
https://mathoverflow.net/questions/180654

上 Vietoris 条件要求闭集包含于给定开集。下 Vietoris 条件要求闭集与给定开集相交。
取 refined = true 时允许与任意集合相交的测试，等价于加入所有单点命中条件。
两种拓扑都以空开集的上条件孤立空闭集。交与并为格运算。
-/

namespace OMA.S_mo_180654_c2
open TopologicalSpace

variable {X : Type} [TopologicalSpace X]

def upper (U : Set X) : Set (Closeds X) := {F | (F : Set X) ⊆ U}

def hit (U : Set X) : Set (Closeds X) := {F | ∃ x ∈ (F : Set X), x ∈ U}

abbrev hyperspace (X : Type) [TopologicalSpace X] (refined : Bool) :
    TopologicalSpace (Closeds X) :=
  generateFrom {S | (∃ U : Set X, IsOpen U ∧ S = upper U) ∨
    (∃ U : Set X, (IsOpen U ∨ refined = true) ∧ S = hit U)}

def unionConditions (X : Type) [TopologicalSpace X] (refined : Bool) : Prop :=
  letI : TopologicalSpace (Closeds X) := hyperspace X refined
  IsOpen ({⊥} : Set (Closeds X)) ∧
  Continuous (fun p : Closeds X × Closeds X => p.1 ⊔ p.2)

def meetContinuous (X : Type) [TopologicalSpace X] (refined : Bool) : Prop :=
  letI : TopologicalSpace (Closeds X) := hyperspace X refined
  Continuous (fun p : Closeds X × Closeds X => p.1 ⊓ p.2)

theorem main :
    ∀ (X : Type) [TopologicalSpace X],
      (∀ b, unionConditions X b) ∧
      (NormalSpace X → meetContinuous X true) ∧
      (T1Space X → (meetContinuous X false ↔ DiscreteTopology X)) := by
  sorry

end OMA.S_mo_180654_c2
