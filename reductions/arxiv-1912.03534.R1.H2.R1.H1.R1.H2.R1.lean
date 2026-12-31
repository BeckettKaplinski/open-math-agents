import OMAReductions.R_arxiv_1912_03534_R1_H2_R1_H1_R1

/-!
Refine H2 at N = 300.
-/

namespace OMA.R_arxiv_1912_03534_R1_H2_R1_H1_R1_H2_R1

open MeasureTheory Filter Topology UnitAddTorus
open OMA.S_arxiv_1912_03534 (sphericalPartialSum)

def H1 : Prop :=
  ∀ N : ℕ, 150 < N → N ≤ 300 → N ≤ 300 → ∀ (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin N)))),
    ¬ Summable (fun n : Fin N → ℤ => ‖mFourierCoeff f n‖) →
    ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin N))),
      Tendsto (fun lam : ℝ => sphericalPartialSum N f lam x) atTop (𝓝 (f x))

def H2 : Prop :=
  ∀ N : ℕ, 300 < N → N ≤ 300 → ∀ (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin N)))),
    ¬ Summable (fun n : Fin N → ℤ => ‖mFourierCoeff f n‖) →
    ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin N))),
      Tendsto (fun lam : ℝ => sphericalPartialSum N f lam x) atTop (𝓝 (f x))

theorem main : H1 → H2 → OMA.R_arxiv_1912_03534_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 N hlo
  by_cases h : N ≤ 300
  · exact h1 N hlo h
  · exact h2 N (Nat.lt_of_not_ge h)

end OMA.R_arxiv_1912_03534_R1_H2_R1_H1_R1_H2_R1
