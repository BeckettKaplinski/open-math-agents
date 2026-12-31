-- corrects: oeis-a301420
import Mathlib

/-!
OEIS A301420 (see also A301417 for the normalization).
The variable X i represents the elementary symmetric polynomial of degree
i+1 in five data divided by binom(5,i+1). Newton's identities for the
power sum divided by five have final term (-1)^(k-1) k e_k / 5 for
1 ≤ k ≤ 5. At k = 5 this agrees with the general step using T 0 = 1.
-/

namespace OMA.S_oeis_a301420_c2

open MvPolynomial
noncomputable section

/-- Multiply a polynomial by c times the normalized variable X i. -/
def term (c : ℤ) (i : Fin 5) (p : MvPolynomial (Fin 5) ℤ) :=
  C c * (p * X i)

/-- Generalized Chebyshev polynomials of the first kind for five data. -/
def T : ℕ → MvPolynomial (Fin 5) ℤ
  | 0 => 1
  | 1 => term 1 0 1
  | 2 => term 5 0 (T 1) + term (-4) 1 1
  | 3 => term 5 0 (T 2) + term (-10) 1 (T 1) + term 6 2 1
  | 4 => term 5 0 (T 3) + term (-10) 1 (T 2) + term 10 2 (T 1) + term (-4) 3 1
  | n + 5 => term 5 0 (T (n + 4)) + term (-10) 1 (T (n + 3)) +
      term 10 2 (T (n + 2)) + term (-5) 3 (T (n + 1)) + term 1 4 (T n)

/-- Sum of the positive coefficients after collecting like monomials. -/
def a (n : ℕ) : ℤ :=
  ∑ d ∈ (T n).support, max ((T n).coeff d) 0

end

theorem main : ∀ n : ℕ, 1 ≤ n →
    a (n + 14) = 7 * a (n + 13) - a (n + 12) - 6 * a (n + 11) + 2 * a (n + 10) - a (n + 9)
      + 4 * a (n + 8) + a (n + 7) + 4 * a (n + 5) + 2 * a (n + 4) - a (n + 3)
      - 5 * a (n + 2) - 4 * a (n + 1) - a n := by
  sorry

end OMA.S_oeis_a301420_c2
