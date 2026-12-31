import OMAReductions.R_mo_249258_R1_H1_R1_H1_R1

/-!
Refine H2 at p = 300.
-/

namespace OMA.R_mo_249258_R1_H1_R1_H1_R1_H2_R1

open OMA.S_mo_249258 MulAction

def H1 : Prop :=
  ∀ p : ℕ, 150 < p → p ≤ 300 → p ≤ 300 → p.Prime → 2 < p →
    ∀ (X : Type) [MetricSpace X] [ProperSpace X] [Nonempty X],
      UniquelyGeodesic X → ∀ f : X → X, Isometry f → f^[p] = id → ∃ x, f x = x

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p ≤ 300 → p.Prime → 2 < p →
    ∀ (X : Type) [MetricSpace X] [ProperSpace X] [Nonempty X],
      UniquelyGeodesic X → ∀ f : X → X, Isometry f → f^[p] = id → ∃ x, f x = x

theorem main : H1 → H2 → OMA.R_mo_249258_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 300
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_mo_249258_R1_H1_R1_H1_R1_H2_R1
