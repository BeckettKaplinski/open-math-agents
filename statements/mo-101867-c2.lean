-- corrects: mo-101867
import Mathlib

/-!
https://mathoverflow.net/questions/101867

Classical interior Euler–Lagrange extremals for the integrals of L and L²,
with compactly supported variations. The domain dimension is d = n - 1.
The criterion tests the momentum matrix against the spatial gradient of
the density on every extremal of either action. It allows rank deficiency
and zeros of the nonnegative Lagrangian.
-/

namespace OMA.S_mo_101867_c2

abbrev X (d : ℕ) := Fin d → ℝ
abbrev Y (d : ℕ) := Fin (d + 1) → ℝ
abbrev Jet (d : ℕ) := Y d × (X d →L[ℝ] Y d)

variable {d : ℕ}

noncomputable def jet (r : X d → Y d) (x : X d) : Jet d := (r x, fderiv ℝ r x)

noncomputable def density (L : Jet d → ℝ) (r : X d → Y d) := fun x => L (jet r x)

/-- Matrix unit in row a and column i. -/
noncomputable def unitEntry (a : Fin (d + 1)) (i : Fin d) : X d →L[ℝ] Y d :=
  (ContinuousLinearMap.proj i).smulRight (Pi.single a (1 : ℝ))

noncomputable def momentum (L : Jet d → ℝ) (r : X d → Y d) (a : Fin (d + 1)) (i : Fin d)
    (x : X d) : ℝ :=
  fderiv ℝ L (jet r x) (0, unitEntry a i)

/-- Position derivative minus divergence of the momentum. -/
noncomputable def EL (L : Jet d → ℝ) (r : X d → Y d) (a : Fin (d + 1)) (x : X d) : ℝ :=
  fderiv ℝ L (jet r x) (Pi.single a 1, 0) -
    ∑ i, fderiv ℝ (momentum L r a i) x (Pi.single i 1)

noncomputable def Extremal (Ω : Set (X d)) (L : Jet d → ℝ) (r : X d → Y d) : Prop :=
  ∀ x ∈ Ω, ∀ a, EL L r a x = 0

/-- Regularity along an admissible map needed for classical equations. -/
noncomputable def Regular (Ω : Set (X d)) (L : Jet d → ℝ) (r : X d → Y d) : Prop :=
  (∀ x ∈ Ω, DifferentiableAt ℝ r x ∧ DifferentiableAt ℝ (density L r) x ∧
    ∀ a i, DifferentiableAt ℝ (momentum L r a i) x) ∧
  ∀ a, ContinuousOn (EL L r a) Ω

/-- The admissible class may encode fixed boundary data. -/
theorem main :
    ∀ (d : ℕ) (Ω : Set (X d)), IsOpen Ω →
    ∀ L : Jet d → ℝ, (∀ z, 0 ≤ L z) → Differentiable ℝ L →
    ∀ C : Set (X d → Y d), (∀ r ∈ C, Regular Ω L r) →
    ((∀ r ∈ C, Extremal Ω L r ↔ Extremal Ω (fun z => L z ^ 2) r) ↔
      ∀ r ∈ C, (Extremal Ω L r ∨ Extremal Ω (fun z => L z ^ 2) r) →
        ∀ x ∈ Ω, ∀ a, (∑ i, momentum L r a i x *
          fderiv ℝ (density L r) x (Pi.single i 1)) = 0) := by sorry

end OMA.S_mo_101867_c2
