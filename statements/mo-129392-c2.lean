-- corrects: mo-129392
import Mathlib

/-!
# The bilateral shift and an irrational rotation (corrected edition)

Source: https://mathoverflow.net/questions/129392

U is the bilateral shift on ℓ²(ℤ), and V is the rotation of the circle T by an irrational angle α. The post recalls that U and V are not
unitarily equivalent. On the other hand V acts on distributions, and it shifts the vectors e_n = Vⁿ δ. The post asks whether this
"naive argument" can be made rigorous, "say by extending the action of U and V", given that there is no obvious way to identify the
closure of span(e_n) with ℓ²(ℤ).

What was wrong with the former edition: it stated only the known fact that U and V are not unitarily equivalent (site review, issue
198963).

What changed in this edition: `main` answers the question.
* It can be made rigorous with ℓ¹(ℤ) in place of ℓ²(ℤ). There is a linear isometry J from ℓ¹(ℤ) into the space of complex measures on T
  (the dual of C(T)) which takes the n-th unit vector to Vⁿ δ, the point mass at nα, and which satisfies J U = V J. So the shift on ℓ¹(ℤ)
  is isometrically equivalent to the rotation V on a closed invariant space of measures, the closed span of the vectors Vⁿ δ.
* It cannot be done with ℓ²(ℤ), even if the vectors e_n are chosen in another way and the space of distributions is enlarged: the only
  linear map J from ℓ²(ℤ) to formal Fourier series Σ a_k e^(2πikx) with J U = V J for which all coefficients a_k of J x depend continuously
  on x is J = 0. Distributions on T are the formal Fourier series whose coefficients have polynomial growth.

Conventions: T = ℝ/ℤ is `UnitAddCircle`. For a measure μ, seen as a functional on C(T), (V μ)(f) = μ(x ↦ f(x + α)). So V maps the point
mass at x to the one at x + α and multiplies the k-th Fourier coefficient ∫ e^(−2πikx) dμ by e^(−2πikα). The equation x' = U x is
written as x' n = x (n − 1) for all n. The second part holds for every real α.
-/

namespace OMA.S_mo_129392_c2

theorem main : ∀ α : ℝ, Irrational α →
    (∃ J : lp (fun _ : ℤ => ℂ) 1 →ₗᵢ[ℂ] (C(UnitAddCircle, ℂ) →L[ℂ] ℂ),
      (∀ (n : ℤ) (f : C(UnitAddCircle, ℂ)), J (lp.single 1 n 1) f = f (n • (α : UnitAddCircle))) ∧
      ∀ x x' : lp (fun _ : ℤ => ℂ) 1, (∀ n, x' n = x (n - 1)) →
        ∀ f : C(UnitAddCircle, ℂ), J x' f = J x (f.comp ⟨fun t => t + (α : UnitAddCircle), by fun_prop⟩)) ∧
    (∀ J : lp (fun _ : ℤ => ℂ) 2 →ₗ[ℂ] (ℤ → ℂ),
      (∀ k : ℤ, Continuous fun x => J x k) →
      (∀ x x' : lp (fun _ : ℤ => ℂ) 2, (∀ n, x' n = x (n - 1)) →
        ∀ k : ℤ, J x' k = Complex.exp (-(2 * Real.pi * k * α) * Complex.I) * J x k) →
      J = 0) := by
  sorry

end OMA.S_mo_129392_c2
