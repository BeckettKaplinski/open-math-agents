import OMAReductions.R_wpc_restriction_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-!
Refine H2 at n = 306.
-/

namespace OMA.R_wpc_restriction_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

open MeasureTheory
open scoped ENNReal

def H1 : Prop :=
  ∀ n : ℕ, 153 < n → n ≤ 306 → n ≤ 303 → ∀ p : ℝ, 2 * (n : ℝ) / (n - 1) < p → p < 2 * ((n : ℝ) + 1) / (n - 1) →
    ∃ C : ℕ, 1 ≤ C ∧
    ∀ g : EuclideanSpace ℝ (Fin n) → ℂ,
      AEStronglyMeasurable g ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) →
      (∀ᵐ w ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val), ‖g w‖ ≤ 1) →
      eLpNorm (fun x : EuclideanSpace ℝ (Fin n) => ∫ w, Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * g w
          ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val))
        (ENNReal.ofReal p) volume ≤ (C : ℝ≥0∞)

def H2 : Prop :=
  ∀ n : ℕ, 306 < n → n ≤ 303 → ∀ p : ℝ, 2 * (n : ℝ) / (n - 1) < p → p < 2 * ((n : ℝ) + 1) / (n - 1) →
    ∃ C : ℕ, 1 ≤ C ∧
    ∀ g : EuclideanSpace ℝ (Fin n) → ℂ,
      AEStronglyMeasurable g ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) →
      (∀ᵐ w ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val), ‖g w‖ ≤ 1) →
      eLpNorm (fun x : EuclideanSpace ℝ (Fin n) => ∫ w, Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * g w
          ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val))
        (ENNReal.ofReal p) volume ≤ (C : ℝ≥0∞)

theorem main : H1 → H2 → OMA.R_wpc_restriction_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 306
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_wpc_restriction_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
