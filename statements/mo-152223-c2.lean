-- corrects: mo-152223
import Mathlib

namespace OMA.S_mo_152223_c2

abbrev Disk := Metric.closedBall (0 : ℂ) 1

/-! 闭圆盘的内在刻画。每族分割由有理数编号，同一编号的两个开集互不相交。
若 p < q，较早分割的上侧和较晚分割的下侧覆盖全空间。两族合起来须以严格间隔
分离任意两点，且单位区间内来自不同族的任意两个分界均相交。 -/
structure Cuts (X : Type) [TopologicalSpace X] where
  lower : ℚ → Set X
  upper : ℚ → Set X
  open_lower : ∀ q, IsOpen (lower q)
  open_upper : ∀ q, IsOpen (upper q)
  apart : ∀ q x, x ∈ lower q → x ∈ upper q → False
  cover : ∀ p q : ℚ, p < q → ∀ x, x ∈ upper p ∨ x ∈ lower q
  below : ∀ p : ℚ, p < 0 → ∀ x, x ∈ upper p
  above : ∀ q : ℚ, 1 < q → ∀ x, x ∈ lower q

variable {X : Type} [TopologicalSpace X]

def Cuts.separates (C : Cuts X) (x y : X) : Prop :=
  ∃ p q, p < q ∧ x ∈ C.lower p ∧ y ∈ C.upper q

def Cuts.wall (C : Cuts X) (q : ℚ) : Set X :=
  (C.lower q ∪ C.upper q)ᶜ

theorem main : ∀ (X : Type) [TopologicalSpace X],
    Nonempty (X ≃ₜ Disk) ↔
      CompactSpace X ∧ ∃ A B : Cuts X,
        (∀ x y : X, x ≠ y → A.separates x y ∨ A.separates y x ∨
          B.separates x y ∨ B.separates y x) ∧
        (∀ p q : ℚ, p ∈ Set.Icc 0 1 → q ∈ Set.Icc 0 1 →
          (A.wall p ∩ B.wall q).Nonempty) := by sorry

end OMA.S_mo_152223_c2
