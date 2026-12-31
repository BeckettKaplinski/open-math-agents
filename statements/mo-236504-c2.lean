-- corrects: mo-236504
import Mathlib

/-!
# Measuring similarity between plane curves
MathOverflow 236504, An Hoa. We answer the rectangle approximation question.
Use the uniform displacement of a homeomorphic matching (the threshold
form of Fréchet distance for simple closed curves, allowing either orientation).
This rules out finite samples even when they are Hausdorff dense.
The plane carries the max norm, so the inverse affine image of its unit
sphere covers every nondegenerate rectangle, and even parallelograms.
-/

namespace OMA.S_mo_236504_c2

def closeCurves (A B : Set (ℝ × ℝ)) (ε : ℝ) : Prop :=
  ∃ f : A ≃ₜ B, ∀ p : A, dist p.val (f p).val < ε

/-- Approximate the boundary by the entire real locus of a nonzero
bivariate polynomial, with arbitrarily small matching displacement. -/
theorem main :
    ∀ (c : ℝ × ℝ) (L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) (ε : ℝ), 0 < ε →
      ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧
        closeCurves {p : ℝ × ℝ | MvPolynomial.eval ![p.1, p.2] P = 0}
          {p : ℝ × ℝ | ‖L (p - c)‖ = 1} ε := by
  sorry

end OMA.S_mo_236504_c2
