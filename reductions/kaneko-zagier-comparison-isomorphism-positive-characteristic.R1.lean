import OMAStatements.S_kaneko_zagier_comparison_isomorphism_positive_characteristic

-- Reduction kaneko-zagier-comparison-isomorphism-positive-characteristic.R1 of Kaneko-Zagier-type conjecture: injectivity of the comparison map for multiple zeta values in positive characteristic
-- Credit: @adavidzh

namespace OMA.R_kaneko_zagier_comparison_isomorphism_positive_characteristic_R1
open OMA.S_kaneko_zagier_comparison_isomorphism_positive_characteristic
open Polynomial
open scoped BigOperators
open Classical in

/-- First half. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], Nonempty F → ∃ Φ : (ZInfty F ⧸ Ideal.span {zInfty F ![qMinusOne F]}) ≃ₐ[RatFunc F]
          (ZFinite F ⧸ Ideal.span {g F}),
        ∀ (r : ℕ) (s : Fin r → ℕ+),
          Φ (Ideal.Quotient.mk _ (zInfty F s)) = Ideal.Quotient.mk _ (zFinite F s)

/-- Second half. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], ¬ Nonempty F → ∃ Φ : (ZInfty F ⧸ Ideal.span {zInfty F ![qMinusOne F]}) ≃ₐ[RatFunc F]
          (ZFinite F ⧸ Ideal.span {g F}),
        ∀ (r : ℕ) (s : Fin r → ℕ+),
          Φ (Ideal.Quotient.mk _ (zInfty F s)) = Ideal.Quotient.mk _ (zFinite F s)

theorem main : H1 → H2 →
    type_of% @OMA.S_kaneko_zagier_comparison_isomorphism_positive_characteristic.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro F _inst1 _inst2
  by_cases hc : Nonempty F
  · exact @h1 F _inst1 _inst2 hc
  · exact @h2 F _inst1 _inst2 hc

end OMA.R_kaneko_zagier_comparison_isomorphism_positive_characteristic_R1
