import OMAStatements.S_mo_99276_c2

-- Reduction mo-99276-c2.R1 of Lipschitz constant of a homotopy
-- Credit: @adavidzh

namespace OMA.R_mo_99276_c2_R1
open OMA.S_mo_99276_c2
open Bundle Manifold
open scoped ContDiff ENNReal NNReal

/-- First half. -/
def H1 : Prop :=
  ∃ (n : ℕ), n % 2 = 0 ∧ 0 < n ∧
      ∃ (d : ℕ) (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
        (_ : SecondCountableTopology M) (_ : CompactSpace M)
        (_ : ChartedSpace (E d) M) (_ : IsManifold 𝓘(ℝ, E d) ∞ M),
        ∃ h : C(Sphere n × M, M),
          (∀ x : M, h (north n, x) = x) ∧
          ∀ (g : ContMDiffRiemannianMetric 𝓘(ℝ, E d) ∞ (E d)
            (fun x : M => TangentSpace 𝓘(ℝ, E d) x)) (h' : C(Sphere n × M, M)),
            h.Homotopic h' →
            ∃ z : Sphere n, HasLargeLipschitzConstant g (fun x => h' (z, x))

/-- Second half. -/
def H2 : Prop :=
  ∃ (n : ℕ), n % 2 ≠ 0 ∧ 0 < n ∧
      ∃ (d : ℕ) (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
        (_ : SecondCountableTopology M) (_ : CompactSpace M)
        (_ : ChartedSpace (E d) M) (_ : IsManifold 𝓘(ℝ, E d) ∞ M),
        ∃ h : C(Sphere n × M, M),
          (∀ x : M, h (north n, x) = x) ∧
          ∀ (g : ContMDiffRiemannianMetric 𝓘(ℝ, E d) ∞ (E d)
            (fun x : M => TangentSpace 𝓘(ℝ, E d) x)) (h' : C(Sphere n × M, M)),
            h.Homotopic h' →
            ∃ z : Sphere n, HasLargeLipschitzConstant g (fun x => h' (z, x))

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_99276_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨n, _hc, hrest⟩
  exact ⟨n, hrest⟩

end OMA.R_mo_99276_c2_R1
