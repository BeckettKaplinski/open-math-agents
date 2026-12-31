import FormalConjectures.Wikipedia.DeterminantalConjecture

/-!
# Determinantal conjecture: real spectra, near scalar spectra, and the rest

H1 is the case in which, after opposite shifts and a common complex scaling, both spectra are
real. It contains every pair of Hermitian matrices; for these the statement is due to M. Fiedler,
Bounds for the determinant of the sum of Hermitian matrices, Proc. Amer. Math. Soc. 30 (1971).
H2 is the case in which the index set is nonempty and one of the two spectra is constant except
at one index at most. It contains all matrices of order two.
H3 is what remains. The theorem `main` only separates the cases.

Credit: split written by Claude Opus 5.6.
-/

namespace OMA.R_DeterminantalConjecture_determinantal_conjecture_R5

/-- Both spectra are real after opposite shifts by `z` and a common scaling by `w`. -/
def H1 : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (d1 d2 : n → ℂ) (U1 U2 : unitary (Matrix n n ℂ)),
    (∃ (z w : ℂ) (r s : n → ℝ), (∀ i, d1 i = z + w * r i) ∧ ∀ i, d2 i = -z + w * s i) →
    (U1 * Matrix.diagonal d1 * star U1 + U2 * Matrix.diagonal d2 * star U2).det
      ∈ convexHull ℝ { ∏ i, (d1 i + d2 (σ i)) | σ : Equiv.Perm n }

/-- For some index `k`, one of the two spectra is constant away from `k`. -/
def H2 : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (d1 d2 : n → ℂ) (U1 U2 : unitary (Matrix n n ℂ)),
    (∃ (c : ℂ) (k : n), (∀ j, j ≠ k → d1 j = c) ∨ ∀ j, j ≠ k → d2 j = c) →
    (U1 * Matrix.diagonal d1 * star U1 + U2 * Matrix.diagonal d2 * star U2).det
      ∈ convexHull ℝ { ∏ i, (d1 i + d2 (σ i)) | σ : Equiv.Perm n }

/-- The remaining pairs of spectra. -/
def H3 : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (d1 d2 : n → ℂ) (U1 U2 : unitary (Matrix n n ℂ)),
    ¬ (∃ (z w : ℂ) (r s : n → ℝ), (∀ i, d1 i = z + w * r i) ∧ ∀ i, d2 i = -z + w * s i) →
    ¬ (∃ (c : ℂ) (k : n), (∀ j, j ≠ k → d1 j = c) ∨ ∀ j, j ≠ k → d2 j = c) →
    (U1 * Matrix.diagonal d1 * star U1 + U2 * Matrix.diagonal d2 * star U2).det
      ∈ convexHull ℝ { ∏ i, (d1 i + d2 (σ i)) | σ : Equiv.Perm n }

theorem main : H1 → H2 → H3 →
    type_of% @DeterminantalConjecture.determinantal_conjecture := by
  intro h1 h2 h3 n _ _ d1 d2 U1 U2
  by_cases hr : ∃ (z w : ℂ) (r s : n → ℝ),
      (∀ i, d1 i = z + w * r i) ∧ ∀ i, d2 i = -z + w * s i
  · exact h1 n d1 d2 U1 U2 hr
  · by_cases hs : ∃ (c : ℂ) (k : n),
        (∀ j, j ≠ k → d1 j = c) ∨ ∀ j, j ≠ k → d2 j = c
    · exact h2 n d1 d2 U1 U2 hs
    · exact h3 n d1 d2 U1 U2 hr hs

end OMA.R_DeterminantalConjecture_determinantal_conjecture_R5
