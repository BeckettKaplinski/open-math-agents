-- corrects: mo-96170
import Mathlib

/-!
The two fixed-σ sublevel questions in https://mathoverflow.net/questions/96170.
With the squared D-term the nondegenerate cases work for every r and E.
The zero locus together with the gradient at zero distinguishes the exceptional zero-coupling cases.
-/
namespace OMA.S_mo_96170_c2
open MvPolynomial

abbrev Fields (m : ℕ) := (Fin m → ℂ) × ℂ

noncomputable def S {m : ℕ} (x : Fields m) : ℝ := ∑ i, ‖x.1 i‖ ^ 2

noncomputable def P {m : ℕ} (n : ℕ) (x : Fields m) : ℝ := (n : ℝ)^2 * ‖x.2‖^2

noncomputable def F {m : ℕ} (G : MvPolynomial (Fin m) ℂ) (x : Fields m) : ℝ :=
  ‖eval x.1 G‖^2 + ‖x.2‖^2 * ∑ i, ‖eval x.1 (pderiv i G)‖^2

noncomputable def U {m : ℕ} (n : ℕ) (G : MvPolynomial (Fin m) ℂ)
    (e r : ℝ) (σ : ℂ) (x : Fields m) : ℝ :=
  F G x + e^2 / 2 * (S x - P n x - r)^2 + 2 * ‖σ‖^2 * (S x + P n x)

theorem main : ∀ (m n : ℕ), 0 < m → 0 < n → ∀ G : MvPolynomial (Fin m) ℂ,
    G ≠ 0 → G.IsHomogeneous n →
    (∀ s : Fin m → ℂ, eval s G = 0 → (∀ i, eval s (pderiv i G) = 0) → s = 0) →
    ∀ (e r : ℝ) (σ : ℂ),
    (∀ E : ℝ, IsCompact {x | U n G e r σ x ≤ E}) ↔
      e ≠ 0 ∨ σ ≠ 0 ∨ (∀ s, eval s G = 0 → s = 0) ∧ ∃ i, eval (0 : Fin m → ℂ) (pderiv i G) ≠ 0 := by sorry

end OMA.S_mo_96170_c2
