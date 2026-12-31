import OMAReductions.R_wp_hopf_conjecture_R2_H3_R1_H1_R1

/-!
Refine H2 at d = 300.
-/

namespace OMA.R_wp_hopf_conjecture_R2_H3_R1_H1_R1_H2_R1

open OMA.S_wp_hopf_conjecture
open scoped Manifold ContDiff

def H1 : Prop :=
  ∀ d : ℕ, 150 < d → d ≤ 300 → d ≤ 300 → ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Model (2 * d)) M]
    [IsManifold (𝓡 (2 * d)) ∞ M],
    3 ≤ d → ∀ g : SmoothMetric (2 * d) M,
      SectionalSign g (fun s => s < 0) → 0 < (-1 : ℤ) ^ d * eulerCharacteristic (2 * d) M

def H2 : Prop :=
  ∀ d : ℕ, 300 < d → d ≤ 300 → ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Model (2 * d)) M]
    [IsManifold (𝓡 (2 * d)) ∞ M],
    3 ≤ d → ∀ g : SmoothMetric (2 * d) M,
      SectionalSign g (fun s => s < 0) → 0 < (-1 : ℤ) ^ d * eulerCharacteristic (2 * d) M

theorem main : H1 → H2 → OMA.R_wp_hopf_conjecture_R2_H3_R1_H1_R1.H2 := by
  intro h1 h2 d hlo
  by_cases h : d ≤ 300
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h)

end OMA.R_wp_hopf_conjecture_R2_H3_R1_H1_R1_H2_R1
