-- corrects: mo-91331
import Mathlib

namespace OMA.S_mo_91331_c2

open Finset

/-!
The covering hypothesis and the packing use the same diameter convention.
The lower bound counts how many points of a test set can lie in a closed
ball of radius 2α. Taking the whole space gives a volume bound, and taking
a set with mutual distances greater than 4α allows b = 1.
For the upper bound, each block uses at least k - 1 points outside any
α-separated set T. Taking T empty recovers the usual counting bound.
-/

def admissible {X : Type} [MetricSpace X] (k : ℕ) (α : ℝ) (exactDiameter : Bool)
    (a : Finset X) : Prop :=
  a.card = k ∧ (∀ x ∈ a, ∀ y ∈ a, dist x y ≤ α) ∧
    (exactDiameter = true → Metric.diam (a : Set X) = α)

theorem main : ∀ (X : Type) [MetricSpace X] [Fintype X] (k : ℕ) (α : ℝ),
    0 < k → α < Metric.diam (Set.univ : Set X) →
    ∀ exactDiameter : Bool,
    (∀ x : X, ∃ a : Finset X, x ∈ a ∧ admissible k α exactDiameter a) →
    ∃ m : ℕ, IsGreatest {n : ℕ | ∃ P : Finset (Finset X), P.card = n ∧
        (∀ a ∈ P, admissible k α exactDiameter a) ∧
        (P : Set (Finset X)).PairwiseDisjoint id} m ∧
      (∀ (S : Finset X) (b : ℕ),
        (∀ x : X, Set.ncard ((S : Set X) ∩ Metric.closedBall x (2 * α)) ≤ b) →
        S.card ≤ m * b) ∧
      (∀ T : Finset X, (∀ x ∈ T, ∀ y ∈ T, x ≠ y → α < dist x y) →
        m * k + T.card ≤ Fintype.card X + m) := by sorry

end OMA.S_mo_91331_c2
