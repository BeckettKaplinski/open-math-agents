-- corrects: mo-155384
import Mathlib

/-!
# Gram determinant of a rectangular Vandermonde matrix on the unit circle

MathOverflow 155384 (score 13, 2 unaccepted answers of scores 2 and 1,
0 question comments, 4 answer comments) asks whether there is an explicit
simple expression for `det(V_N^* V_N)`, where `V_N` is the `N x k` rectangular
Vandermonde matrix with distinct unit-circle nodes `z_1, ..., z_k` and
`N >= k`. The question gives the explicit `k = 2` formula. The score-2 answer
(addressed as Benjamin in the comments) proposes Cauchy-Binet; an answer
comment addressing @dima identifies the minors as Schur polynomials times the
Vandermonde determinant, and a reply addressing @MichaelJoyce writes the
Schur-sum expansion with largest part `< N - k` (which is off by one: the
maximum exponent `N - 1` yields largest part `(N - 1) - (k - 1) = N - k`, so
the exact bound is `<= N - k`, as checked at `k = 2, N = 3`). The score-1
answer gives an explicit formula for equidistant nodes with `k = 3` (stated
for even `N`, which in fact holds for all `N : Nat` whenever `sin x != 0`).

The parent statement `mo-155384` (by @connoranderson) was flagged on
2026-11-28 (PR #29864) because it only stated the Leibniz expansion of the
Gram determinant and mod-`L` polynomiality for roots of unity, without stating
Cauchy-Binet, the Schur-polynomial formula, positivity, or the explicit
`k = 2` and equidistant `k = 3` formulas.

This corrected edition states:
1. Geometric-sum entries of `V_N^* V_N` for distinct unit-circle nodes.
2. The Cauchy-Binet expansion of `det(V_N^* V_N)` as the sum of squared moduli
   of all `k x k` minors over strictly increasing row selections
   `I : Fin k ↪o Fin N` (for all `k, N : Nat` and `z : Fin k -> C`).
3. The square case `N = k`: `det(V_k^* V_k) = prod_{i < j} |z_i - z_j|^2`.
4. The Schur-polynomial expansion (with Schur polynomials defined
   combinatorially as generating functions over semistandard Young tableaux):
   for all `k <= N` and unit-circle nodes `z`,
   `det(V_N^* V_N) = (prod_{i < j} |z_i - z_j|^2) * sum_{lam_0 <= N - k} |s_lam(z)|^2`.
5. Strict positivity (and vanishing imaginary part) of `det(V_N^* V_N)` for
   `k <= N` and distinct unit-circle nodes.
6. The question's explicit `k = 2` formula for `z = ![1, exp(ix)]`,
   `x in [-pi, pi] \ {0}`, and all `N : Nat`:
   `det(V_N^* V_N) = N^2 - sin^2(Nx/2) / sin^2(x/2)`.
7. The score-1 answer's explicit equidistant `k = 3` formula for
   `z = ![1, exp(ix), exp(2ix)]`, `sin x != 0`, and all `N : Nat`:
   `det(V_N^* V_N) = N^3 - N (2 sin^2(Nx/2)/sin^2(x/2) + sin^2(Nx)/sin^2(x)) + 2 (sin^2(Nx/2)/sin^2(x/2)) (sin(Nx)/sin(x))`.

Not covered: whether a simpler closed form exists for general `k` and arbitrary
unit-circle nodes, and the score-1 answer's remark about equidistant `k > 3`.

Source: dima, https://mathoverflow.net/questions/155384 (CC BY-SA).
Parent formalization: @connoranderson.
Credit: @yhay81
-/

open scoped BigOperators

namespace OMA.S_mo_155384_c2

/-- Rectangular `N x k` Vandermonde matrix with entries `V_{r, j} = z_j^r`. -/
noncomputable def vand {k : ℕ} (z : Fin k → ℂ) (N : ℕ) : Matrix (Fin N) (Fin k) ℂ :=
  fun r j => z j ^ r.val

/-- The `k x k` Gram matrix `V_N^* V_N`. -/
noncomputable def gram {k : ℕ} (z : Fin k → ℂ) (N : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  (vand z N).conjTranspose * vand z N

/-- Entry formula: `N` on the diagonal, geometric quotient off the diagonal. -/
noncomputable def geomQuot {k : ℕ} (z : Fin k → ℂ) (N : ℕ) (i j : Fin k) : ℂ :=
  if i = j then (N : ℂ) else ((z j / z i) ^ N - 1) / (z j / z i - 1)

/-- Predicate asserting that `T` is a semistandard Young tableau of shape `lam`
    with entries in `Fin k`: weakly increasing across rows and strictly
    increasing down columns. -/
def IsSSYT {k : ℕ} (lam : Fin k → ℕ) (T : (r : Fin k) × Fin (lam r) → Fin k) : Prop :=
  (∀ (r : Fin k) (c₁ c₂ : Fin (lam r)), c₁ ≤ c₂ → T ⟨r, c₁⟩ ≤ T ⟨r, c₂⟩) ∧
  (∀ (r₁ r₂ : Fin k), r₁ < r₂ → ∀ (c₁ : Fin (lam r₁)) (c₂ : Fin (lam r₂)),
    c₁.val = c₂.val → T ⟨r₁, c₁⟩ < T ⟨r₂, c₂⟩)

/-- Combinatorial Schur polynomial `s_lam(z_0, ..., z_{k-1})` summed over all
    semistandard Young tableaux of shape `lam` with entries in `Fin k`. -/
noncomputable def schurPoly {k : ℕ} (lam : Fin k → ℕ) (z : Fin k → ℂ) : ℂ :=
  letI := Classical.decPred (IsSSYT lam)
  ∑ T ∈ Finset.univ.filter (IsSSYT lam), ∏ b : (r : Fin k) × Fin (lam r), z (T b)

theorem main :
    (∀ (k N : ℕ) (z : Fin k → ℂ), Function.Injective z → (∀ j, ‖z j‖ = 1) →
      ∀ i j : Fin k, gram z N i j = geomQuot z N i j) ∧
    (∀ (k N : ℕ) (z : Fin k → ℂ),
      (gram z N).det =
        ∑ I : Fin k ↪o Fin N, ((‖((vand z N).submatrix I id).det‖ ^ 2 : ℝ) : ℂ)) ∧
    (∀ (k : ℕ) (z : Fin k → ℂ), (∀ j, ‖z j‖ = 1) →
      (gram z k).det = ((∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ‖z i - z j‖ ^ 2 : ℝ) : ℂ)) ∧
    (∀ (k N : ℕ), k ≤ N → ∀ (z : Fin k → ℂ), (∀ j, ‖z j‖ = 1) →
      (gram z N).det =
        ((∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ‖z i - z j‖ ^ 2 : ℝ) : ℂ) *
          ∑ lam ∈ (letI := Classical.decPred (fun lam : Fin k → Fin (N - k + 1) => Antitone lam)
                   Finset.univ.filter (fun lam : Fin k → Fin (N - k + 1) => Antitone lam)),
            ((‖schurPoly (fun r => (lam r).val) z‖ ^ 2 : ℝ) : ℂ)) ∧
    (∀ (k N : ℕ), k ≤ N → ∀ (z : Fin k → ℂ), Function.Injective z → (∀ j, ‖z j‖ = 1) →
      0 < (gram z N).det.re ∧ (gram z N).det.im = 0) ∧
    (∀ (x : ℝ), x ∈ Set.Icc (-Real.pi) Real.pi → x ≠ 0 → ∀ (N : ℕ),
      (gram ![1, Complex.exp ((x : ℂ) * Complex.I)] N).det =
        (((N : ℝ) ^ 2 - (Real.sin ((N : ℝ) * x / 2) / Real.sin (x / 2)) ^ 2 : ℝ) : ℂ)) ∧
    (∀ (x : ℝ), Real.sin x ≠ 0 → ∀ (N : ℕ),
      (gram ![1, Complex.exp ((x : ℂ) * Complex.I), Complex.exp ((2 * x : ℂ) * Complex.I)] N).det =
        (((N : ℝ) ^ 3 -
          (N : ℝ) * (2 * (Real.sin ((N : ℝ) * x / 2) / Real.sin (x / 2)) ^ 2 +
            (Real.sin ((N : ℝ) * x) / Real.sin x) ^ 2) +
          2 * (Real.sin ((N : ℝ) * x / 2) / Real.sin (x / 2)) ^ 2 *
            (Real.sin ((N : ℝ) * x) / Real.sin x) : ℝ) : ℂ)) := by
  sorry

end OMA.S_mo_155384_c2
