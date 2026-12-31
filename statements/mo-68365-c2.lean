-- corrects: mo-68365
import Mathlib

/-!
# Polynomial and real matrices preserving interlacing (Branden, arXiv:1410.6601)

MathOverflow 68365 (score 3, 1 unaccepted answer score 1, 0 question comments)
asks which polynomial matrices `M` with nonnegative coefficients map every
interlacing sequence of nonnegative real-rooted polynomials `v_0` to interlacing
sequences `M^j v_0` for all `j`, and asks for practical tests and examples.
The answer cites Petter Branden's survey (arXiv:1410.6601, Section 8; the
answer cites Corollary 8.6, which is the real-matrix `TP_2` case, while
Theorem 8.5 gives the general polynomial-matrix characterization and
Corollary 8.7 gives the `G_lambda` family).

The parent statement `mo-68365` (by @romechenko) defined `Interleaves` via the
two-parameter test of Lemma 8.4 rather than root interlacing and omitted
parentheses around `↔` in its first two conjuncts (so `2 ≤ m → 2 ≤ n → P ↔ Q`
parsed as `(2 ≤ m → 2 ≤ n → P) ↔ Q`); PR #217674 reported a refutation using a
`1 x 1` encoding defect (`G = -1`).

This corrected edition defines Branden's exact root-level interlacing relation
`f << g` (`Interleaves`) on real polynomials via sorted root lists and states:
1. Lemma 8.4 (arXiv:1410.6601): for nonnegative `f, g : R[X]`, root interlacing
   `Interleaves f g` holds iff `(a * X + b) * f + g` is real-rooted for all
   `a, b > 0` (so `Interleaves` agrees with the parent predicate on nonnegative
   polynomials).
2. Theorem 8.5 (arXiv:1410.6601): for all `m, n >= 2` and
   `G : Matrix (Fin m) (Fin n) R[X]`, `G` maps `F_n^+` into `F_m^+` iff
   `BrandenCriterion G` holds (nonnegative entries, and for all `k < l`,
   `i < j`, and `a, b > 0`,
   `(a * X + b) * G k j + G l j << (a * X + b) * G k i + G l i`).
3. All-iterate characterization: for all `n >= 2`, `G^j` preserves `F_n^+` for
   every `j : Nat` iff `BrandenCriterion G` holds; and for `n = 1`, iff
   `Nonnegative (G 0 0)` and `RealRooted (G 0 0)`.
4. Corollary 8.6 (real matrices): for all `m, n : Nat` and real matrices
   `A : Matrix (Fin m) (Fin n) R`, `A.map C` maps `F_n^+` into `F_m^+` iff `A`
   is totally positive of order 2 (all `1 x 1` and `2 x 2` minors nonnegative).
5. Corollary 8.7 (`G_lambda` family): for all `m, n : Nat` and monotone
   `lam : Fin m -> Nat` with `lam k <= n`, the matrix with entries `X` for
   `i < lam k` and `1` otherwise maps `F_n^+` into `F_m^+`. In particular, for
   `lam k = k`, the `n x n` matrix with `X` strictly below the diagonal and `1`
   on and above the diagonal preserves `F_n^+` (note the question text states
   the transposed placement, which fails for `n = 2` on `(1, X)` since
   `1 + X^2` is not real-rooted).

Not covered: the `k = 2` characterization without nonnegativity
(arXiv:math/0612833) and the follow-up edit asking about matrices preserving
real-rootedness alone rather than interlacing.

Source: https://mathoverflow.net/questions/68365
Reference: Petter Branden, Unimodality, log-concavity, real-rootedness and
beyond, arXiv:1410.6601, Sections 7 and 8 (Theorem 7.8, Lemmas 8.3 and 8.4,
Theorem 8.5, Corollaries 8.6 and 8.7).
Parent formalization: @romechenko.
Credit: @yhay81
-/

open Polynomial

namespace OMA.S_mo_68365_c2

/-- A real polynomial is real-rooted if it is zero or all its complex roots lie on `ℝ`. -/
def RealRooted (p : ℝ[X]) : Prop :=
  p = 0 ∨ ∀ z : ℂ, (p.map (algebraMap ℝ ℂ)).eval z = 0 → z.im = 0

/-- A real polynomial has nonnegative coefficients. -/
def Nonnegative (p : ℝ[X]) : Prop :=
  ∀ j : ℕ, 0 ≤ p.coeff j

/-- Roots of `p : ℝ[X]` counted with multiplicity, sorted in non-increasing order. -/
noncomputable def sortedRoots (p : ℝ[X]) : List ℝ :=
  p.roots.sort (· ≥ ·)

/-- Root-level interlacing `p ≪ q` (Branden, arXiv:1410.6601, Section 7):
    either one polynomial is zero and the other is real-rooted, or both are
    nonzero real-rooted with positive leading coefficients and their sorted
    roots `α₀ ≥ α₁ ≥ ...` and `β₀ ≥ β₁ ≥ ...` satisfy
    `α.length ≤ β.length ≤ α.length + 1`, `α k ≤ β k`, and `β (k + 1) ≤ α k`. -/
def Interleaves (p q : ℝ[X]) : Prop :=
  RealRooted p ∧ RealRooted q ∧
    (p = 0 ∨ q = 0 ∨
      (0 < p.leadingCoeff ∧ 0 < q.leadingCoeff ∧
        let α := sortedRoots p
        let β := sortedRoots q
        α.length ≤ β.length ∧ β.length ≤ α.length + 1 ∧
        (∀ (k : ℕ) (hα : k < α.length) (hβ : k < β.length), α[k] ≤ β[k]) ∧
        (∀ (k : ℕ) (hα : k < α.length) (hβ : k + 1 < β.length), β[k + 1] ≤ α[k])))

/-- Membership in Branden's family `F_n^+`: every entry is nonnegative and
    real-rooted, and `v i ≪ v j` for all `i < j`. -/
def Interlacing {n : ℕ} (v : Fin n → ℝ[X]) : Prop :=
  (∀ i, Nonnegative (v i) ∧ RealRooted (v i)) ∧
    ∀ i j, i < j → Interleaves (v i) (v j)

/-- Branden's Theorem 8.5 criterion (arXiv:1410.6601, eq. (8.1)). -/
def BrandenCriterion {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ[X]) : Prop :=
  (∀ k i, Nonnegative (G k i)) ∧
    ∀ (k l : Fin m) (i j : Fin n), k < l → i < j →
      ∀ a b : ℝ, 0 < a → 0 < b →
        Interleaves ((C a * X + C b) * G k j + G l j)
          ((C a * X + C b) * G k i + G l i)

/-- Real matrix total positivity of order 2 (`TP_2`). -/
def IsTP2 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  (∀ k i, 0 ≤ A k i) ∧
    ∀ (k l : Fin m) (i j : Fin n), k < l → i < j →
      0 ≤ A k i * A l j - A k j * A l i

/-- The matrix `G_lam` from Branden's Corollary 8.7: `X` for `i < lam k`, `1` otherwise. -/
noncomputable def gLamMatrix {m n : ℕ} (lam : Fin m → ℕ) : Matrix (Fin m) (Fin n) ℝ[X] :=
  Matrix.of fun k i => if i.1 < lam k then X else 1

theorem main :
    (∀ f g : ℝ[X], Nonnegative f → Nonnegative g →
      (Interleaves f g ↔
        ∀ a b : ℝ, 0 < a → 0 < b → RealRooted ((C a * X + C b) * f + g))) ∧
    (∀ (m n : ℕ) (G : Matrix (Fin m) (Fin n) ℝ[X]), 2 ≤ m → 2 ≤ n →
      ((∀ v : Fin n → ℝ[X], Interlacing v → Interlacing (G.mulVec v)) ↔
        BrandenCriterion G)) ∧
    (∀ (n : ℕ) (G : Matrix (Fin n) (Fin n) ℝ[X]), 2 ≤ n →
      ((∀ (j : ℕ) (v : Fin n → ℝ[X]), Interlacing v → Interlacing ((G ^ j).mulVec v)) ↔
        BrandenCriterion G)) ∧
    (∀ G : Matrix (Fin 1) (Fin 1) ℝ[X],
      (∀ (j : ℕ) (v : Fin 1 → ℝ[X]), Interlacing v → Interlacing ((G ^ j).mulVec v)) ↔
        Nonnegative (G 0 0) ∧ RealRooted (G 0 0)) ∧
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ),
      (∀ v : Fin n → ℝ[X], Interlacing v → Interlacing ((A.map C).mulVec v)) ↔
        IsTP2 A) ∧
    (∀ (m n : ℕ) (lam : Fin m → ℕ), Monotone lam → (∀ k, lam k ≤ n) →
      ∀ v : Fin n → ℝ[X], Interlacing v → Interlacing ((gLamMatrix lam).mulVec v)) := by
  sorry

end OMA.S_mo_68365_c2
