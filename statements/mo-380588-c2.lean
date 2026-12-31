-- corrects: mo-380588
import Mathlib

/-!
# Distribution, CDF, and Mellin transform of the complex Wishart determinant

MathOverflow 380588 asks, for b > 0 and an m x n complex matrix A with m <= n
whose entries are i.i.d. standard circularly symmetric complex Gaussians
CN(0, 1), how to obtain the CDF P[det(A A^H) < b].

The earlier statement mo-380588 (by @Genbox with Codex) stated only the
algebraic identity det(A A^H) = det(A) * star(det(A)) for square A, without
defining the complex Gaussian distribution, proving the Bartlett-Goodman
product decomposition into independent Gamma / scaled chi-squared variables,
giving the CDF representation or closed form for m = 1, or computing the
Mellin transform (moments).

Here CN(0, 1) denotes the standard circularly symmetric complex Gaussian
with density (1/pi) * exp(-|z|^2) on C (real and imaginary parts i.i.d.
N(0, 1/2), so |z|^2 ~ Exp(1) = Gamma(1, 1) = (1/2) chi^2_2).

This corrected edition states all six parts together:
1. Normalization of stdComplexGaussMeasure, normalization of gammaMeasure k
   and its exact identification with (1/2) * chi^2_{2k} for every k >= 1,
   and reality/nonnegativity of det(A A^H) for all complex m x n matrices A.
2. Exact Bartlett-Goodman law for all m <= n and b > 0: det(A A^H) has the
   exact distribution of prod_{k=0}^{m-1} G_k with independent G_k ~ Gamma(n - k, 1)
   (equivalently (1/2) chi^2_{2(n-k)}); for n < m and b > 0 the probability is 1.
3. Exact recursive CDF integral representation P[det(A A^H) < b] = wishartDetCDF m n b
   for all m <= n and b > 0 (with 0 <= wishartDetCDF m n b <= 1).
4. Exact closed-form CDF for m = 1 (incomplete gamma Poisson sum) and explicit
   single-integral CDF formula for m = 2 (all 2 <= n, b > 0).
5. Exact real Mellin transform E[det(A A^H)^s] = prod_{k=0}^{m-1} Gamma(n-k+s)/Gamma(n-k)
   for all s > -(n - m + 1), together with the polynomial formula for integer moments.
6. The parent mo-380588 square determinant identity verbatim.

Not covered: closed-form finite expressions of the CDF for general m >= 3
(which involve Meijer G-functions; the comments note no elementary closed
form exists for general moderate m, n) and large-(m, n) central limit
asymptotics referenced via MO answer 268156.

Source: https://mathoverflow.net/questions/380588 (question body and three
comments; 0 answers, 3 comments)
Parent formalization: mo-380588 by @Genbox (Codex).
Credit: @yhay81
-/

open MeasureTheory Matrix

namespace OMA.S_mo_380588_c2

noncomputable def stdComplexGauss (z : ℂ) : ℝ :=
  Real.pi⁻¹ * Real.exp (-Complex.normSq z)

noncomputable def stdComplexGaussMeasure : Measure ℂ :=
  volume.withDensity fun z => ENNReal.ofReal (stdComplexGauss z)

noncomputable def wishartMatrixMeasure (m n : ℕ) : Measure (Fin m → Fin n → ℂ) :=
  Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin n => stdComplexGaussMeasure

noncomputable def gammaPDF (k : ℕ) (x : ℝ) : ℝ :=
  if 0 < x then x ^ (k - 1) * Real.exp (-x) / (Nat.factorial (k - 1) : ℝ) else 0

noncomputable def gammaMeasure (k : ℕ) : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (gammaPDF k x)

noncomputable def stdRealGaussMeasure : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2))

noncomputable def chiSqHalfLaw (k : ℕ) : Measure ℝ :=
  (Measure.pi fun _ : Fin (2 * k) => stdRealGaussMeasure).map
    fun g => (1 / 2 : ℝ) * ∑ i : Fin (2 * k), (g i) ^ 2

noncomputable def wishartDetCDF : ℕ → ℕ → ℝ → ℝ
  | 0, _, b => if 1 < b then 1 else 0
  | m + 1, n, b => ∫ x in Set.Ioi (0 : ℝ), gammaPDF (n - m) x * wishartDetCDF m n (b / x)

theorem main :
    (IsProbabilityMeasure stdComplexGaussMeasure ∧
      (∀ k : ℕ, 1 ≤ k → IsProbabilityMeasure (gammaMeasure k) ∧ gammaMeasure k = chiSqHalfLaw k) ∧
      (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℂ),
        (A * A.conjTranspose).det.im = 0 ∧ 0 ≤ (A * A.conjTranspose).det.re)) ∧
    ((∀ (m n : ℕ), m ≤ n → ∀ b : ℝ, 0 < b →
        wishartMatrixMeasure m n {A | (Matrix.of A * (Matrix.of A).conjTranspose).det.re < b} =
          (Measure.pi fun k : Fin m => gammaMeasure (n - k.val)) {g | ∏ k : Fin m, g k < b}) ∧
      (∀ (m n : ℕ), n < m → ∀ b : ℝ, 0 < b →
        wishartMatrixMeasure m n {A | (Matrix.of A * (Matrix.of A).conjTranspose).det.re < b} = 1)) ∧
    (∀ (m n : ℕ), m ≤ n → ∀ b : ℝ, 0 < b →
      wishartMatrixMeasure m n {A | (Matrix.of A * (Matrix.of A).conjTranspose).det.re < b} =
        ENNReal.ofReal (wishartDetCDF m n b) ∧
      wishartDetCDF m n b ∈ Set.Icc (0 : ℝ) 1) ∧
    ((∀ n : ℕ, 1 ≤ n → ∀ b : ℝ, 0 < b →
        wishartDetCDF 1 n b =
          1 - Real.exp (-b) * ∑ j ∈ Finset.range n, b ^ j / (Nat.factorial j : ℝ)) ∧
      (∀ n : ℕ, 2 ≤ n → ∀ b : ℝ, 0 < b →
        wishartDetCDF 2 n b =
          ∫ x in Set.Ioi (0 : ℝ), gammaPDF (n - 1) x *
            (1 - Real.exp (-b / x) * ∑ j ∈ Finset.range n, (b / x) ^ j / (Nat.factorial j : ℝ)))) ∧
    ((∀ (m n : ℕ), m ≤ n → ∀ s : ℝ, -((n - m + 1 : ℕ) : ℝ) < s →
        ∫ A, ((Matrix.of A * (Matrix.of A).conjTranspose).det.re) ^ s ∂(wishartMatrixMeasure m n) =
          ∏ k : Fin m, Real.Gamma (((n - k.val : ℕ) : ℝ) + s) / Real.Gamma ((n - k.val : ℕ) : ℝ)) ∧
      (∀ (m n r : ℕ), m ≤ n →
        ∫ A, ((Matrix.of A * (Matrix.of A).conjTranspose).det.re) ^ r ∂(wishartMatrixMeasure m n) =
          ∏ k : Fin m, ∏ j ∈ Finset.range r, ((n - k.val + j : ℕ) : ℝ))) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
      (A * A.conjTranspose).det = A.det * star A.det) := by
  sorry

end OMA.S_mo_380588_c2
