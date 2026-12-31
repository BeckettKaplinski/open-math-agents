-- corrects: mo-135105
import Mathlib

namespace OMA.S_mo_135105_c2

open Polynomial

theorem main :
    ∀ (P Q A B : ℂ[X]), IsCoprime P Q → Q ≠ 0 → IsCoprime A B → A ≠ 0 → B ≠ 0 →
      A * Q ^ 2 = (derivative P * Q - P * derivative Q) * B →
      ∀ z : Fin (A.natDegree + 1) → ℂ, Function.Injective z →
        (∀ i, Q.eval (z i) ≠ 0) →
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ a : Fin (A.natDegree + 1) → ℂ,
            ∑ i, ‖a i - (derivative P * Q - P * derivative Q).eval (z i) / (Q.eval (z i)) ^ 2‖ < δ →
            ∃ P₁ Q₁ : ℂ[X], Q₁ ≠ 0 ∧ P₁.natDegree = P.natDegree ∧ Q₁.natDegree = Q.natDegree ∧
              (∀ j, ‖P₁.coeff j - P.coeff j‖ < ε) ∧ (∀ j, ‖Q₁.coeff j - Q.coeff j‖ < ε) ∧
              ∀ i, Q₁.eval (z i) ≠ 0 ∧
                (derivative P₁ * Q₁ - P₁ * derivative Q₁).eval (z i) / (Q₁.eval (z i)) ^ 2 = a i := by
  sorry

end OMA.S_mo_135105_c2

