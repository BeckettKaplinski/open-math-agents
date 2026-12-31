-- corrects: mo-286705
import Mathlib

namespace OMA.S_mo_286705_c2

open Polynomial

/-!
For a family through degree r, prescribe the coefficients on the whole grid,
including zero coefficients past the degree of the generating polynomial.
Taking r = d*n covers the entire generating function, and r = n covers the
usual Krawtchouk range. Orthogonality is in the classical moment sense.
Even signed moment functionals are allowed, with nonzero squared norms.
-/

noncomputable def generating (d n i : ℕ) : Polynomial ℝ :=
  (1 - X)^i * (∑ j ∈ Finset.range (d + 1), X^j)^(n - i)

theorem main :
    ∀ d n r : ℕ, 2 ≤ d → 2 ≤ n → 2 ≤ r →
      ¬ ∃ (P : ℕ → Polynomial ℝ) (L : Polynomial ℝ →ₗ[ℝ] ℝ),
        (∀ m ≤ r, (P m).natDegree = m) ∧
        (∀ i ≤ n, ∀ m ≤ r, (P m).eval (i : ℝ) = (generating d n i).coeff m) ∧
        (∀ j ≤ r, ∀ k ≤ r, j ≠ k → L (P j * P k) = 0) ∧
        (∀ m ≤ r, L (P m * P m) ≠ 0) := by sorry

end OMA.S_mo_286705_c2
