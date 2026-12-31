import OMAReductions.R_arxiv_2412_01811_R1_H1_R1_H1_R1

/-!
Refine H2 at n = 300.
-/

namespace OMA.R_arxiv_2412_01811_R1_H1_R1_H1_R1_H2_R1

open Set OMA.S_arxiv_2412_01811
open scoped BigOperators ContDiff Manifold

def H1 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → n ≤ 300 → 2 ≤ n → ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ConnectedSpace X] [CompactSpace X]
    [ChartedSpace (Coordinates n) X] [IsManifold (ComplexModel n) ω X],
  ∀ (U : X → Set X) (L : Transition n X), IsTrivializingCover (n := n) U →
    IsLineBundleTransition U L →
    ∀ (m d : ℕ) (s : Fin d → LocalSection n X),
    0 < m → 0 < d → IsVeryAmpleSystem U L m s →
    ∃ (k : ℕ) (a : Fin k → LocalSection n X), 0 < k ∧
      IsSectionBasis U (fun b c z => canonicalTransition b c z * L b c z ^ (3 * n + 1)) a

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 300 → 2 ≤ n → ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ConnectedSpace X] [CompactSpace X]
    [ChartedSpace (Coordinates n) X] [IsManifold (ComplexModel n) ω X],
  ∀ (U : X → Set X) (L : Transition n X), IsTrivializingCover (n := n) U →
    IsLineBundleTransition U L →
    ∀ (m d : ℕ) (s : Fin d → LocalSection n X),
    0 < m → 0 < d → IsVeryAmpleSystem U L m s →
    ∃ (k : ℕ) (a : Fin k → LocalSection n X), 0 < k ∧
      IsSectionBasis U (fun b c z => canonicalTransition b c z * L b c z ^ (3 * n + 1)) a

theorem main : H1 → H2 → OMA.R_arxiv_2412_01811_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 300
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2412_01811_R1_H1_R1_H1_R1_H2_R1
