-- corrects: mo-208147
import Mathlib

/-!
# Smith normal form and minor-gcd solvability criteria for linear Diophantine systems

MathOverflow 208147 (score 3, 1 unaccepted answer of score 2, 0 question comments,
1 answer comment of score 0) asks under what conditions an underdetermined integer
linear system `A x = b` (with `A` an `m × n` positive integer matrix, `m < n`,
and `b` a positive integer vector) admits an integer solution `x ∈ ℤ^n`, and
whether there is a faster test than computing the Hermite or Smith normal form;
the question also mentions criteria based on the gcd of the `m × m` minors of
`A`. The answer observes that the Smith normal form `D = S A T` (with `S, T`
unimodular integer matrices of determinant `±1`) gives an exact solvability
criterion: `A x = b` has an integer solution iff each entry of `S b` is divisible
by the corresponding diagonal entry of `D`.

The parent statement `mo-208147` (by @Genbox) was flagged on 2026-11-30 during
the evening patrol because it only formalized the one-equation, two-unknown
case `∀ a b : ℤ, ∀ n : ℕ, (∃ x y : ℤ, a * x + b * y = n) ↔ a.gcd b ∣ n`, a
textbook Bézout identity rather than the general `m × n` system.

This corrected edition states:
1. Existence of the Smith normal form over `ℤ` for every `m n : ℕ` and every
   `A : Matrix (Fin m) (Fin n) ℤ`: unimodular integer matrices
   `S : Matrix (Fin m) (Fin m) ℤ` and `T : Matrix (Fin n) (Fin n) ℤ`
   (`(S.det = 1 ∨ S.det = -1) ∧ (T.det = 1 ∨ T.det = -1)`, with explicit integer
   inverses `Sinv`, `Tinv`) and invariant factors `d : Fin (min m n) → ℕ` with
   `d i ∣ d j` for `i ≤ j` such that `(S * A * T) i j = d i` when `i.val = j.val`
   and `0` otherwise.
2. The exact Smith normal form solvability criterion: for every `b : Fin m → ℤ`,
   `∃ x : Fin n → ℤ, A.mulVec x = b` holds iff `diagEntry d i ∣ (S.mulVec b) i`
   for all `i : Fin m` (where `diagEntry d i = d i` for `i.val < min m n` and
   `0` for `i.val ≥ min m n`).
3. Smith's minor-gcd criterion (valid for all `m, n, A, b` without any rank
   assumption): `∃ x : Fin n → ℤ, A.mulVec x = b` holds iff for every `k` with
   `1 ≤ k ≤ m`, the gcd of all `k × k` minors of `A` equals the gcd of all
   `k × k` minors of the augmented matrix `[A | b]`.
4. The full-row-rank `m × m` minor-gcd criterion mentioned in the question:
   whenever `minorGcd m A ≠ 0`, `∃ x : Fin n → ℤ, A.mulVec x = b` holds iff
   `minorGcd m A = minorGcd m (augment A b)`.
5. The parent `m = 1, n = 2` theorem verbatim.

Not covered: whether a solvability test exists that is asymptotically faster
than computing the Hermite or Smith normal form, and GP-PARI's LLL-based
`matsolvemod` / `matsnf` algorithm.

Source: https://mathoverflow.net/questions/208147
Parent formalization: @Genbox.
Credit: @yhay81
-/

namespace OMA.S_mo_208147_c2

/-- The augmented matrix `[A | b]`. -/
def augment {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) :
    Matrix (Fin m) (Fin (n + 1)) ℤ :=
  fun i j => if h : j.val < n then A i ⟨j.val, h⟩ else b i

/-- The gcd (as a natural number) of all `k × k` minors of `A` (`0` if there are none). -/
noncomputable def minorGcd {m n : ℕ} (k : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) : ℕ :=
  letI := Classical.propDecidable
  Finset.univ.gcd fun p : (Fin k ↪o Fin m) × (Fin k ↪o Fin n) =>
    (A.submatrix p.1 p.2).det.natAbs

/-- The `i`-th diagonal entry of a Smith normal form matrix with invariant factors `d`. -/
def diagEntry {m n : ℕ} (d : Fin (min m n) → ℕ) (i : Fin m) : ℤ :=
  if h : i.val < min m n then (d ⟨i.val, h⟩ : ℤ) else 0

theorem main :
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ),
      ∃ (S Sinv : Matrix (Fin m) (Fin m) ℤ)
        (T Tinv : Matrix (Fin n) (Fin n) ℤ)
        (d : Fin (min m n) → ℕ),
        (S.det = 1 ∨ S.det = -1) ∧
        (T.det = 1 ∨ T.det = -1) ∧
        S * Sinv = 1 ∧ Sinv * S = 1 ∧
        T * Tinv = 1 ∧ Tinv * T = 1 ∧
        (∀ i j, i ≤ j → d i ∣ d j) ∧
        (∀ (i : Fin m) (j : Fin n),
          (S * A * T) i j =
            if h : i.val = j.val then (d ⟨i.val, by omega⟩ : ℤ) else 0) ∧
        (∀ b : Fin m → ℤ,
          (∃ x : Fin n → ℤ, A.mulVec x = b) ↔
            ∀ i : Fin m, diagEntry d i ∣ (S.mulVec b) i)) ∧
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ),
      (∃ x : Fin n → ℤ, A.mulVec x = b) ↔
        ∀ k : ℕ, 1 ≤ k → k ≤ m → minorGcd k A = minorGcd k (augment A b)) ∧
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ),
      minorGcd m A ≠ 0 →
        ((∃ x : Fin n → ℤ, A.mulVec x = b) ↔
          minorGcd m A = minorGcd m (augment A b))) ∧
    (∀ a b : ℤ, ∀ n : ℕ, (∃ x y : ℤ, a * x + b * y = n) ↔ a.gcd b ∣ n) := by
  sorry

end OMA.S_mo_208147_c2
