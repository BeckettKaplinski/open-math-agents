-- corrects: mo-363141
import Mathlib

/-!
Winter's proposed exact congruence test from https://mathoverflow.net/questions/363141.
Equality of characteristic polynomials compares the complete eigenvalue lists
with multiplicities since both covariance matrices are real symmetric.
The indexing represents a proposed correspondence. The determinant sign
refers to that correspondence. Centering removes translations.
-/

namespace OMA.S_mo_363141_c2

theorem main : ∀ (d n : ℕ) (p q : Fin n → Fin d → ℝ)
    (Sp Sq : Matrix (Fin d) (Fin d) ℝ),
    (∑ i, p i = 0) → (∑ i, q i = 0) →
    Submodule.span ℝ (Set.range p) = ⊤ →
    Submodule.span ℝ (Set.range q) = ⊤ →
    (∑ i, Matrix.vecMulVec (p i) (p i)).charpoly =
      (∑ i, Matrix.vecMulVec (q i) (q i)).charpoly →
    Sp.PosDef → Sq.PosDef →
    Sp * Sp * (∑ i, Matrix.vecMulVec (p i) (p i)) = 1 →
    Sq * Sq * (∑ i, Matrix.vecMulVec (q i) (q i)) = 1 →
    (((∑ i, Matrix.vecMulVec (Sp.mulVec (p i)) (Sq.mulVec (q i))).det = 1) ∨
     ((∑ i, Matrix.vecMulVec (Sp.mulVec (p i)) (Sq.mulVec (q i))).det = -1)) →
    ∃ X : Matrix (Fin d) (Fin d) ℝ,
      X.transpose * X = 1 ∧
      X.det = (∑ i, Matrix.vecMulVec (Sp.mulVec (p i)) (Sq.mulVec (q i))).det ∧
      ∀ i, p i = X.mulVec (q i) := by
  sorry

end OMA.S_mo_363141_c2
