import OMAReductions.R_arxiv_2103_13542_R1_H3_R1_H2_R1_H1_R1_H1_R1

/-!
Refine H2 at q = 300.
-/

namespace OMA.R_arxiv_2103_13542_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1

open MeasureTheory Filter Asymptotics
open scoped BigOperators
open OMA.R_arxiv_2103_13542_R1

def H1 : Prop :=
  ∀ q : ℕ, 150 < q → q ≤ 300 → q ≤ 300 → ∀ [NeZero q] (χ : DirichletCharacter ℂ q), ∃ c : ℝ, 0 < c ∧
    IsEquivalent atTop
      (fun T : ℝ => ∫ t in T..(2*T), ‖χ.LFunction (1/2+t*Complex.I)‖^4)
      (fun T : ℝ => c * (T * Real.log T ^ 4))

def H2 : Prop :=
  ∀ q : ℕ, 300 < q → q ≤ 300 → ∀ [NeZero q] (χ : DirichletCharacter ℂ q), ∃ c : ℝ, 0 < c ∧
    IsEquivalent atTop
      (fun T : ℝ => ∫ t in T..(2*T), ‖χ.LFunction (1/2+t*Complex.I)‖^4)
      (fun T : ℝ => c * (T * Real.log T ^ 4))

theorem main : H1 → H2 → OMA.R_arxiv_2103_13542_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 q hlo
  by_cases h : q ≤ 300
  · exact h1 q hlo h
  · exact h2 q (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2103_13542_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
