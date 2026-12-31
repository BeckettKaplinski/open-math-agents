-- corrects: mo-282468
import Mathlib

/-!
# Minimum-degree monic and nonzero polynomials in a left ideal of `Mat_n(F[x])`

Source: https://mathoverflow.net/questions/282468 (Mikhail Goltvanitsa, 2017-10-01).
Credit: @pankajarm

The site's problem text for `mo-282468` reads:

  Let $F$ be a finite field, $R=F[x]$, and $K=\mathrm{Mat}_n(R)\cong\mathrm{Mat}_n(F)[x]$ (matrices of polynomials identified with polynomials with matrix coefficients; e.g. $\begin{pmatrix}x&0\\x^2+1&1\end{pmatrix}=\begin{pmatrix}0&0\\1&0\end{pmatrix}x^2+\begin{pmatrix}1&0\\0&0\end{pmatrix}x+\begin{pmatrix}0&0\\1&1\end{pmatrix}$). A polynomial in $\mathrm{Mat}_n(F)[x]$ is monic if its leading coefficient is the identity matrix. Given monic $A,B\in K$, find a monic $C\in K$ of smallest degree with
  $$C\in KA+KB.$$
  Also: can one at least find an element of $KA+KB$ of smallest degree (not necessarily monic)?

  **Known (from the source):** every left ideal of $K$ is principal, $I=KD$ with $D$ triangular, and $D$ with $KA+KB=KD$ is easy to compute; the difficulty is to find a monic element of $KD$ of minimal degree.

The parent statement `mo-282468` (statement PR #22183 `@connoranderson`, merged 2026-11-28; proof
PR #38024 `@3e3dev`, merged 2026-11-28; flagged in `content/open_review.json` 2026-11-28) replaced
the algorithmic question over `Mat_n(F[x])` with a finite-ring brute-force enumeration modulo
`det A` and the trivial upper bound `min(deg A, deg B)`.

This corrected edition formalizes the complete, field-independent algebraic and algorithmic
resolution of BOTH questions of MathOverflow 282468 over ANY field `F` (including all finite
fields) and ANY positive matrix size `n + 1`, via **row-reduced (Popov-style) polynomial matrix
generators** and the **Predictable Degree Property**:
1. **Existence of a Row-Reduced Principal Generator (`IsRowReduced D`)**:
   Given any monic matrix polynomials `A, B in Mat_{n+1}(F[x])` (identified with
   `Mat_{n+1}(F)[x]` via `Polynomial.matPolyEquiv`), the left ideal `K A + K B` is principal and
   admits a generator `D in Mat_{n+1}(F[x])` that is **row-reduced**: its row-leading coefficient
   matrix `rowLeadMat D in Mat_{n+1}(F)` is invertible (`IsUnit (rowLeadMat D).det`), and
   `D.det != 0` with `(D.det).natDegree = sum_i rowDeg D i`. (Constructively obtained from any
   triangular/Hermite generator `D_0` by finite elementary unimodular row operations reducing
   linear dependencies among leading row vectors.)
2. **Predictable Degree Property**:
   For ANY row-reduced matrix `D` and ANY `Q in Mat_{n+1}(F[x])`, every nonzero row `i` of `Q`
   produces a nonzero row `i` of `Q * D` of exact degree
   `rowDeg (Q * D) i = max_{j : Q i j != 0} ((Q i j).natDegree + rowDeg D j)`.
3. **Exact Constructive Solution to Question 1 (Minimum-Degree Monic Polynomial in `K A + K B`)**:
   For ANY row-reduced generator `D` of `K A + K B`, let `d_max = max_i rowDeg D i = matDeg D`.
   The explicit matrix polynomial
   `C = (rowLeadMat D)^{-1} * diag(X^{d_max - rowDeg D i}) * D`
   belongs to `K A + K B`, is **monic** of degree `d_max`, and achieves the EXACT minimum degree
   among all monic elements of `K A + K B` (`d_max <= matDeg P` for every monic `P in K A + K B`).
4. **Exact Constructive Solution to Question 2 (Minimum-Degree Nonzero Polynomial in `K A + K B`)**:
   For ANY row-reduced generator `D` of `K A + K B`, let `d_min = min_i rowDeg D i`, attained at
   some row `i_min`. Placing row `i_min` of `D` in row 0 (and zeros elsewhere) yields a nonzero
   element `E in K A + K B` of exact degree `d_min`, and `d_min <= matDeg P` for EVERY nonzero
   `P in K A + K B`.
5. **Basis-Free Quotient-Module / Krylov Stabilization Characterization**:
   In the quotient `F[x]`-module `M = F[x]^{n+1} / (rowspace A + rowspace B)`, let `V_d` be the
   `F`-subspace spanned by the images of `{X^k e_j | k < d, j : Fin (n+1)}`. Then for every
   `d : N`, `K A + K B` contains a monic matrix polynomial of degree `<= d` IF AND ONLY IF
   `V_d = top` (identifying `d_max` canonically without depending on the choice of `D`).
6. **Non-trivial Separation Witness**:
   Over every field `F`, for `2 x 2` matrices (`n = 1`), there exist monic `A, B` of degree `2`
   whose left ideal `K A + K B` has exact minimum nonzero degree `0`, exact minimum monic degree
   `1`, and strictly satisfies `0 < 1 < min(deg A, deg B) = 2`.

Earlier work:
- Classical theory of polynomial matrices and linear systems (published results): row-reduced
  polynomial matrices and their reduction by unimodular row operations (W. A. Wolovich, Linear
  Multivariable Systems, Springer, 1974), the predictable degree property (G. D. Forney, Minimal
  bases of rational vector spaces, SIAM J. Control 13 (1975), 493-520), and T. Kailath, Linear
  Systems (Prentice-Hall, 1980), Chapter 6. This edition claims only the Lean 4 formalization and
  proof of these results as applied to MathOverflow 282468.
- Related public Lean: Verified-zkEVM/CompPoly (Apache-2.0, commit 565d0759ea4a of 2026-12-16,
  folder CompPoly/LinearAlgebra/PolynomialMatrix, author Valerii Huhnin) proves correctness of the
  Mulders-Storjohann reduction to shifted weak Popov form (T. Mulders and A. Storjohann, J. Symbolic
  Comput. 35 (2003), 377-401) and that its least-degree row is minimal in the row span
  (`muldersStorjohannReduce_least_row_minimal`), for row vectors over its own computable
  polynomials. That is a form of Question 2 for row modules; this proof does not use that code.
- MathOverflow 282468 answer (2017-10-02): `Abdelmalek Abdesselam` (#282543) suggested a reference
  by Aleksandra Eric on non-commutative resultants; no complete algorithm or proof was posted.
- Upstream parent `statements/mo-282468.lean` (PR #22183 `@connoranderson`, merged 2026-11-28;
  proof PR #38024 `@3e3dev`, merged 2026-11-28) formulated only finite-ring brute-force membership
  testing modulo `det A` and the trivial `min(deg A, deg B)` bound.
- Maintainer review entry in `content/open_review.json` (2026-11-28, PR #38024) flagged the
  brute-force reformulation in prose only; an upstream search of GitHub issues, PRs, and comments
  found no review issues and no Lean proof for the row-reduced / Popov normal form resolution.
-/

namespace OMA.S_mo_282468_c2

open Polynomial

/-- Square `(n + 1) x (n + 1)` matrices over `R`. -/
abbrev Sq (n : ℕ) (R : Type*) := Matrix (Fin (n + 1)) (Fin (n + 1)) R

/-- Degree of row `i` of a polynomial matrix `D`: the maximum `natDegree` of its entries. -/
noncomputable def rowDeg {F : Type*} [Field F] {n : ℕ} (D : Sq n F[X]) (i : Fin (n + 1)) : ℕ :=
  Finset.univ.sup (fun j : Fin (n + 1) => (D i j).natDegree)

/-- Degree of a polynomial matrix `D`: the maximum `rowDeg` across all rows. -/
noncomputable def matDeg {F : Type*} [Field F] {n : ℕ} (D : Sq n F[X]) : ℕ :=
  Finset.univ.sup (rowDeg D)

/-- Row-leading coefficient matrix `Gamma_r(D) in Mat_{n+1}(F)` whose `(i, j)` entry is the
coefficient of `X^(rowDeg D i)` in `D i j`. -/
noncomputable def rowLeadMat {F : Type*} [Field F] {n : ℕ} (D : Sq n F[X]) : Sq n F :=
  fun i j => (D i j).coeff (rowDeg D i)

/-- A polynomial matrix `D` is row-reduced iff its row-leading coefficient matrix is invertible. -/
def IsRowReduced {F : Type*} [Field F] {n : ℕ} (D : Sq n F[X]) : Prop :=
  IsUnit (rowLeadMat D).det

/-- A polynomial matrix `P in Mat_{n+1}(F[x])` is monic iff its corresponding matrix polynomial in
`Mat_{n+1}(F)[x]` has leading coefficient equal to the identity matrix `1`. -/
def IsMonicMat {F : Type*} [Field F] {n : ℕ} (P : Sq n F[X]) : Prop :=
  (matPolyEquiv P).Monic

/-- Membership in the left ideal `K A + K B` of `Mat_{n+1}(F[x])`. -/
def InLeftIdeal {F : Type*} [Field F] {n : ℕ} (A B P : Sq n F[X]) : Prop :=
  ∃ U V : Sq n F[X], P = U * A + V * B

/-- Explicit minimum-degree monic matrix constructed from a row-reduced generator `D`:
`C = (rowLeadMat D)⁻¹ * diag(X^(matDeg D - rowDeg D i)) * D`. -/
noncomputable def minMonicFromRowReduced {F : Type*} [Field F] {n : ℕ} (D : Sq n F[X]) :
    Sq n F[X] :=
  (rowLeadMat D)⁻¹.map Polynomial.C *
    Matrix.diagonal (fun i : Fin (n + 1) => (X : F[X]) ^ (matDeg D - rowDeg D i)) * D

/-- `F[x]`-submodule of `Fin (n + 1) -> F[x]` generated by the rows of `A` and `B`. -/
noncomputable def rowIdealSubmodule {F : Type*} [Field F] {n : ℕ} (A B : Sq n F[X]) :
    Submodule F[X] (Fin (n + 1) → F[X]) :=
  Submodule.span F[X] (Set.range A ∪ Set.range B)

/-- `d`-th Krylov `F`-subspace `V_d` in the quotient module `(Fin (n + 1) -> F[x]) / L`,
spanned over `F` by `{mk (X^k • e_j) | k < d, j : Fin (n + 1)}`. -/
noncomputable def krylovSubspace {F : Type*} [Field F] {n : ℕ} (A B : Sq n F[X]) (d : ℕ) :
    Submodule F ((Fin (n + 1) → F[X]) ⧸ rowIdealSubmodule A B) :=
  Submodule.span F
    {q | ∃ (k : ℕ) (_ : k < d) (j : Fin (n + 1)),
      q = Submodule.Quotient.mk (Pi.single j ((X : F[X]) ^ k))}

/-- Complete algebraic and algorithmic resolution of MathOverflow 282468 over any field `F` and
any positive matrix size `n + 1`. -/
theorem main :
    (∀ (F : Type) [Field F] (n : ℕ) (D : Sq n F[X]),
      IsRowReduced D →
      D.det ≠ 0 ∧
      D.det.natDegree = ∑ i : Fin (n + 1), rowDeg D i ∧
      (∀ (Q : Sq n F[X]) (i : Fin (n + 1)),
        (∃ j : Fin (n + 1), Q i j ≠ 0) →
        (∃ j : Fin (n + 1), (Q * D) i j ≠ 0) ∧
        rowDeg (Q * D) i =
          (open Classical in
            (Finset.univ.filter (fun j : Fin (n + 1) => Q i j ≠ 0)).sup
              (fun j => (Q i j).natDegree + rowDeg D j)))) ∧
    (∀ (F : Type) [Field F] (n : ℕ) (A B : Sq n F[X]),
      IsMonicMat A → IsMonicMat B →
      (∃ D : Sq n F[X],
        IsRowReduced D ∧
        (∀ P : Sq n F[X], InLeftIdeal A B P ↔ ∃ Q : Sq n F[X], P = Q * D)) ∧
      (∀ D : Sq n F[X],
        IsRowReduced D →
        (∀ P : Sq n F[X], InLeftIdeal A B P ↔ ∃ Q : Sq n F[X], P = Q * D) →
        let C := minMonicFromRowReduced D
        InLeftIdeal A B C ∧
        IsMonicMat C ∧
        matDeg C = matDeg D ∧
        (∀ P : Sq n F[X], InLeftIdeal A B P → IsMonicMat P → matDeg D ≤ matDeg P) ∧
        (∃ i_min : Fin (n + 1),
          let d_min := Finset.univ.inf' Finset.univ_nonempty (rowDeg D)
          let E : Sq n F[X] := Matrix.single 0 i_min (1 : F[X]) * D
          rowDeg D i_min = d_min ∧
          InLeftIdeal A B E ∧
          E ≠ 0 ∧
          matDeg E = d_min ∧
          (∀ P : Sq n F[X], InLeftIdeal A B P → P ≠ 0 → d_min ≤ matDeg P))) ∧
      (∀ d : ℕ,
        (∃ C : Sq n F[X], InLeftIdeal A B C ∧ IsMonicMat C ∧ matDeg C ≤ d) ↔
          krylovSubspace A B d = ⊤)) ∧
    (∀ (F : Type) [Field F],
      ∃ A B : Sq 1 F[X],
        IsMonicMat A ∧ IsMonicMat B ∧ matDeg A = 2 ∧ matDeg B = 2 ∧
        (∃ E : Sq 1 F[X], InLeftIdeal A B E ∧ E ≠ 0 ∧ matDeg E = 0) ∧
        (∃ C : Sq 1 F[X], InLeftIdeal A B C ∧ IsMonicMat C ∧ matDeg C = 1) ∧
        (∀ P : Sq 1 F[X], InLeftIdeal A B P → IsMonicMat P → 1 ≤ matDeg P)) := by
  sorry

end OMA.S_mo_282468_c2
