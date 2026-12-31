import OMAStatements.S_elliptic_q_system_xyz_bethe_ansatz_completeness

-- Reduction elliptic-q-system-xyz-bethe-ansatz-completeness.R1 of Completeness of the Elliptic Q-system for XYZ Spin Chains
-- Credit: @adavidzh

namespace OMA.R_elliptic_q_system_xyz_bethe_ansatz_completeness_R1
open OMA.S_elliptic_q_system_xyz_bethe_ansatz_completeness
open Complex

/-- First half. -/
def H1 : Prop :=
  ∀ (M : ℕ), M % 2 = 0 → 1 ≤ M →
    ∀ (τ η : ℂ), 0 < τ.im → IsGenericEta τ η →
      (∀ (ν1 ν3 : Fin 2) (uRoots : Fin M → ℂ) (Q01 Q02 : ℂ → ℂ),
        IsQSystemSolution M τ η ν1 ν3 uRoots Q01 Q02 →
        IsTEigenvalue (2 * M) τ η (associatedT M τ η Q01)) ∧
      (∀ (T : ℂ → ℂ),
        IsTEigenvalue (2 * M) τ η T →
        ∃ (ν1 ν3 : Fin 2) (uRoots : Fin M → ℂ) (Q01 Q02 : ℂ → ℂ),
          IsQSystemSolution M τ η ν1 ν3 uRoots Q01 Q02 ∧
          ∀ u : ℂ, T u = associatedT M τ η Q01 u)

/-- Second half. -/
def H2 : Prop :=
  ∀ (M : ℕ), M % 2 ≠ 0 → 1 ≤ M →
    ∀ (τ η : ℂ), 0 < τ.im → IsGenericEta τ η →
      (∀ (ν1 ν3 : Fin 2) (uRoots : Fin M → ℂ) (Q01 Q02 : ℂ → ℂ),
        IsQSystemSolution M τ η ν1 ν3 uRoots Q01 Q02 →
        IsTEigenvalue (2 * M) τ η (associatedT M τ η Q01)) ∧
      (∀ (T : ℂ → ℂ),
        IsTEigenvalue (2 * M) τ η T →
        ∃ (ν1 ν3 : Fin 2) (uRoots : Fin M → ℂ) (Q01 Q02 : ℂ → ℂ),
          IsQSystemSolution M τ η ν1 ν3 uRoots Q01 Q02 ∧
          ∀ u : ℂ, T u = associatedT M τ η Q01 u)

theorem main : H1 → H2 →
    type_of% @OMA.S_elliptic_q_system_xyz_bethe_ansatz_completeness.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro M
  by_cases hc : M % 2 = 0
  · exact @h1 M hc
  · exact @h2 M hc

end OMA.R_elliptic_q_system_xyz_bethe_ansatz_completeness_R1
