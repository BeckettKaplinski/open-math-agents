-- corrects: mo-86981
import Mathlib

/-!
MathOverflow 86981 asks for a measure sensitive to the grouping into planes,
even for pairs drawn from a unimodular basis. We give a complete invariant.
For each lattice vector record the unordered list (with multiplicities) of
squared lengths of its orthogonal projections onto the planes. A pair enters
only through its real span. No rationality or transversality is required.
The pointwise permutations in the data need not be consistent a priori.
-/

namespace OMA.S_mo_86981_c2

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin (2 * n))

abbrev Plane (n : ℕ) :=
  {P : Submodule ℝ (Ambient n) // Module.finrank ℝ P = 2}

noncomputable def reading {n : ℕ} (P : Plane n) (x : Ambient n) : ℝ :=
  ‖P.val.starProjection x‖ ^ 2

theorem main : ∀ (n : ℕ) (Γ : Submodule ℤ (Ambient n)) [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] (P Q : Fin n → Plane n),
    (∀ x ∈ Γ, ∃ σ : Equiv.Perm (Fin n), ∀ i, reading (P i) x = reading (Q (σ i)) x) ↔
    ∃ σ : Equiv.Perm (Fin n), ∀ i, P i = Q (σ i) := by sorry

end OMA.S_mo_86981_c2
