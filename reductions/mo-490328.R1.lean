import OMAStatements.S_mo_490328

-- Reduction mo-490328.R1 of Projective dimension of analytic coherent sheaves
-- Credit: @adavidzh

namespace OMA.R_mo_490328_R1
open OMA.S_mo_490328
open scoped Manifold
open TopologicalSpace

/-- First half. -/
def H1 : Prop :=
  ∀ (d : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace (Model d) X] [IsManifold 𝓘(ℂ, Model d) 1 X] (F G : Coh d X), d % 2 = 0 → ∃ n : ℕ, 0 < n ∧ ∀ k : ℕ, n ≤ k + 1 → ∀ a b : Extension F k G,
        ∃ c : Extension F k G, Over F (identity G) c a ∧ Over F (identity G) c b

/-- Second half. -/
def H2 : Prop :=
  ∀ (d : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace (Model d) X] [IsManifold 𝓘(ℂ, Model d) 1 X] (F G : Coh d X), d % 2 ≠ 0 → ∃ n : ℕ, 0 < n ∧ ∀ k : ℕ, n ≤ k + 1 → ∀ a b : Extension F k G,
        ∃ c : Extension F k G, Over F (identity G) c a ∧ Over F (identity G) c b

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_490328.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d X _inst2 _inst3 _inst4 _inst5 _inst6 F G
  by_cases hc : d % 2 = 0
  · exact @h1 d X _inst2 _inst3 _inst4 _inst5 _inst6 F G hc
  · exact @h2 d X _inst2 _inst3 _inst4 _inst5 _inst6 F G hc

end OMA.R_mo_490328_R1
