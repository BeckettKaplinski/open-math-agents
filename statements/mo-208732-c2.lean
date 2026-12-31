-- corrects: mo-208732
import Mathlib

/-!
# Counting Roots of Unit (corrected edition)

Source: https://mathoverflow.net/questions/208732
Credit: @joaonevess (original statement).

The question defines p(X) = ∏ₖ (X^eₖ − ωₖ^eₖ), with real ωₖ and eₖ ≥ 2, and asks: is there any procedure to
determine the vector of exponents (e₁, …, eₘ), ordered e₁ ≤ e₂ ≤ ⋯ ≤ eₘ, without knowing any factorization of p?

What was wrong with the former edition: it let every ωₖ be 0, and its accepted disproof is X² · X⁴ = X³ · X³.

What changed in this edition: only the hypothesis `∀ i, 0 < w i` is added. This is the uniqueness convention of the
source page: a comment there says that uniqueness needs ωₖ ≥ 0, and the answer assumes that X⁶ − ω⁶ is not split as
(X³ − ω³)(X³ − (−ω)³).
* ωₖ ≠ 0 alone is not enough. @jswiergo's example in the site's review (issue 125825) is
  (X³ − 1)(X³ + 1)(X¹⁰ − 1) = (X⁵ − 1)(X⁵ + 1)(X⁶ − 1), with exponents (3, 3, 10) and (5, 5, 6).
* ωₖ ≥ 0 is not enough either, because of the all-zero case above. So the condition is ωₖ > 0.

Conventions, as before: polynomials over ℝ, `Fin m` indexes the factors, `Monotone` is the sorted order, and the
recovery map is an arbitrary function of m and the polynomial. `main` therefore says that p determines the exponents;
it makes no claim about the running time of a procedure.
-/

namespace OMA.S_mo_208732_c2

open Polynomial

noncomputable def factorProduct (m : ℕ) (e : Fin m → ℕ) (w : Fin m → ℝ) : ℝ[X] :=
  ∏ i, (X ^ e i - C (w i ^ e i))

theorem main :
    ∃ extract : (m : ℕ) → ℝ[X] → Fin m → ℕ,
      ∀ (m : ℕ) (e : Fin m → ℕ) (w : Fin m → ℝ),
        (∀ i, 2 ≤ e i) → (∀ i, 0 < w i) → Monotone e → extract m (factorProduct m e w) = e := by
  sorry

end OMA.S_mo_208732_c2
