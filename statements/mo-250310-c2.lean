-- corrects: mo-250310
import Mathlib

/-!
# Spectra of weighted Gaussian column outer products versus Wishart matrices

Source: https://mathoverflow.net/questions/250310

Let `H` be an `n × r` matrix with i.i.d. standard complex Gaussian entries
(real and imaginary parts independent `N(0, 1/2)`), `h_i` its columns, `r ≤ n`.
We show, as laws of the characteristic polynomial (coefficient vectors), that
`∑ α_i h_i h_i^*` has the same law as `X^(n-r) * charpoly (diag α * H^* H)`, i.e. its
nonzero spectrum is that of `diag α` times the `r × r` Wishart matrix `H^* H`, and that
for `α ≡ 1` the nonzero spectrum of the Wishart matrix `H H^*` is that of `H^* H`.
-/

namespace OMA.S_mo_250310_c2

open MeasureTheory ProbabilityTheory Matrix Polynomial

theorem main : ∀ (n r : ℕ), r ≤ n → ∀ (α : Fin r → ℂ),
    let γ : Measure ℂ := Measure.map (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ))
      ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2)))
    let μ : Measure (Fin n → Fin r → ℂ) := Measure.pi fun _ => Measure.pi fun _ => γ
    (μ.map (fun h : Fin n → Fin r → ℂ => fun k : ℕ =>
        (∑ i : Fin r, α i • Matrix.vecMulVec (fun j => h j i) (fun j => star (h j i))).charpoly.coeff k)
      = μ.map (fun h : Fin n → Fin r → ℂ => fun k : ℕ =>
        ((X : ℂ[X]) ^ (n - r) *
          (Matrix.diagonal α * ((Matrix.of h).conjTranspose * Matrix.of h)).charpoly).coeff k)) ∧
    (μ.map (fun h : Fin n → Fin r → ℂ => fun k : ℕ =>
        ((Matrix.of h) * (Matrix.of h).conjTranspose).charpoly.coeff k)
      = μ.map (fun h : Fin n → Fin r → ℂ => fun k : ℕ =>
        ((X : ℂ[X]) ^ (n - r) * ((Matrix.of h).conjTranspose * Matrix.of h).charpoly).coeff k)) := by
  sorry

end OMA.S_mo_250310_c2
