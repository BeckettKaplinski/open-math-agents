-- corrects: mo-420726
import Mathlib

/-!
The covering step in Apostol's proof, https://mathoverflow.net/questions/420726.
We characterize normalized Klein J by the classical facts used here:
holomorphy, classification of modular orbits, the two elliptic values,
and divergence at the cusp. The covering assertion includes surjectivity.
-/
namespace OMA.S_mo_420726_c2

open UpperHalfPlane ModularGroup
open scoped MatrixGroups Manifold

def IsKleinJ (J : ℍ → ℂ) : Prop :=
  MDifferentiable 𝓘(ℂ) 𝓘(ℂ) J ∧
  (∀ z w : ℍ, J z = J w ↔ ∃ γ : SL(2, ℤ), γ • w = z) ∧
  J ρ = 0 ∧ J I = 1 ∧
  ∀ R : ℝ, ∃ Y : ℝ, ∀ z : ℍ, Y < z.im → R < ‖J z‖

theorem main : ∀ J : ℍ → ℂ, IsKleinJ J →
    Function.Surjective J ∧
    IsCoveringMap ({w : ℂ | w ≠ 0 ∧ w ≠ 1}.restrictPreimage J) := by sorry

end OMA.S_mo_420726_c2
