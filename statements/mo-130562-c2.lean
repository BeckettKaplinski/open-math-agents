-- corrects: mo-130562
import Mathlib

/-! # Characterization of invertible real matrices with the same principal minors as their inverse
Source: https://mathoverflow.net/questions/130562

This corrects `mo-130562`, which formalized only the trivial sufficient conditions stated in the
question (`A⁻¹ = A` or `A⁻¹ = Aᵀ`), whereas the question (score 6, 1 answer (id 131576, score 2,
not accepted), 0 comments) asks for a characterization of all invertible `A ∈ ℝ^{n×n}` satisfying
`det A(α) = det A⁻¹(α)` for every index subset `α ⊆ {1, ..., n}`.

What is stated here for every `n : ℕ` and every invertible `A : Matrix (Fin n) (Fin n) ℝ`:
1. Jacobi's complementary minor identity: `det A⁻¹(α) = det A(αᶜ) / det A` for all `α`.
2. Exact characterization: `det A(α) = det A⁻¹(α)` for all `α` if and only if
   `det A ∈ {1, -1}` and `det A(α) = det A * det A(αᶜ)` for all `α`.
3. Spectral / characteristic-polynomial consequence: any such matrix satisfies
   `A.charpoly = A⁻¹.charpoly` and `A.charpoly.coeff k = (-1)^n * A.det * A.charpoly.coeff (n - k)`
   for all `k ≤ n`.
4. Complete `n = 2` classification: `det A(α) = det A⁻¹(α)` for all `α` if and only if
   `(det A = 1 ∧ A 0 0 = A 1 1) ∨ (det A = -1 ∧ A * A = 1)`.
5. Strictly broader sufficiency: every matrix diagonally similar to an involutory or orthogonal
   matrix satisfies `det A(α) = det A⁻¹(α)` for all `α`.
6. Non-exhaustiveness in `n = 3` (MO answer 131576): for all `a, b ∈ ℝ` with `b ≠ 0`, the matrix
   `![![0, 0, -b⁻¹], ![a, 1, 0], ![b, 0, 0]]` has determinant `1` and matches the principal minors
   of its inverse, yet whenever `a ≠ 0` it is not diagonally similar to any involutory or
   orthogonal matrix (in particular, neither involutory nor orthogonal).

Not stated: a parametrization of the irreducible components of this determinantal variety for
general `n ≥ 3` beyond the complementary-minor characterization.

Credit: @Genbox, @yhay81
-/
namespace OMA.S_mo_130562_c2

/-- The principal submatrix of `A` on the index subset `α`. -/
def principalSub {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (α : Finset (Fin n)) :
    Matrix α α ℝ :=
  A.submatrix Subtype.val Subtype.val

/-- All principal minors of `A` coincide with the corresponding principal minors of `A⁻¹`. -/
def SameInvPrincipalMinors {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ α : Finset (Fin n), (principalSub A α).det = (principalSub A⁻¹ α).det

/-- Diagonal similarity `A = D B D⁻¹` with all diagonal entries nonzero. -/
def IsDiagSimilar {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ d : Fin n → ℝ, (∀ i, d i ≠ 0) ∧
    A = Matrix.diagonal d * B * Matrix.diagonal (fun i => (d i)⁻¹)

/-- The `3 × 3` family from MO answer 131576 (`b ≠ 0`). -/
noncomputable def mo130562Family (a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![0, 0, -b⁻¹], ![a, 1, 0], ![b, 0, 0]]

/-- Jacobi complementary-minor characterization, characteristic-polynomial symmetry, complete
`n = 2` classification, diagonal-similarity sufficiency, and the `n = 3` non-involutory,
non-orthogonal family from MO answer 131576. -/
theorem main :
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsUnit A.det →
      ∀ α : Finset (Fin n),
        (principalSub A⁻¹ α).det = (principalSub A αᶜ).det / A.det) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsUnit A.det →
      (SameInvPrincipalMinors A ↔
        (A.det = 1 ∨ A.det = -1) ∧
        ∀ α : Finset (Fin n), (principalSub A α).det = A.det * (principalSub A αᶜ).det)) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsUnit A.det → SameInvPrincipalMinors A →
      A.charpoly = A⁻¹.charpoly ∧
      ∀ k : ℕ, k ≤ n →
        A.charpoly.coeff k = (-1 : ℝ) ^ n * A.det * A.charpoly.coeff (n - k)) ∧
    (∀ (A : Matrix (Fin 2) (Fin 2) ℝ), IsUnit A.det →
      (SameInvPrincipalMinors A ↔
        (A.det = 1 ∧ A 0 0 = A 1 1) ∨ (A.det = -1 ∧ A * A = 1))) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsUnit A.det →
      (∃ B : Matrix (Fin n) (Fin n) ℝ, IsUnit B.det ∧
        (B⁻¹ = B ∨ B⁻¹ = B.transpose) ∧ IsDiagSimilar A B) →
      SameInvPrincipalMinors A) ∧
    (∀ (a b : ℝ), b ≠ 0 →
      IsUnit (mo130562Family a b).det ∧
      SameInvPrincipalMinors (mo130562Family a b) ∧
      (a ≠ 0 → ∀ B : Matrix (Fin 3) (Fin 3) ℝ, IsUnit B.det →
        (B⁻¹ = B ∨ B⁻¹ = B.transpose) → ¬ IsDiagSimilar (mo130562Family a b) B)) := by
  sorry

end OMA.S_mo_130562_c2
