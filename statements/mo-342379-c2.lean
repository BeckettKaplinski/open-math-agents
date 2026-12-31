-- corrects: mo-342379
import Mathlib

/-!
# Dimension bounds for the Holder-conjugate Johnson-Lindenstrauss transform

This is a corrected edition of `mo-342379`.

Source: https://mathoverflow.net/questions/342379
Parent formalization: `statements/mo-342379.lean` (AI-generated with Codex, submitted by @Genbox).
Thread status: question (score 3, 0 answers, 0 comments).

The parent statement (flagged on 2026-12-13) shows only that two standard basis vectors cannot
be approximated in dimension `k = 1` with error `ε < 1/2`.

This corrected edition preserves the parent theorem verbatim and states sharp non-asymptotic
dimension lower bounds across all Holder-conjugate pairs `(p, p')`, contrasting them with the
classical `O(ε⁻² log m)` Johnson-Lindenstrauss upper bound at `p = p' = 2`:

1. **Universal `e₁, ..., eₙ` lower bounds (all `p, p' ∈ [1, ∞]`, `m = n`):**
   Using only standard basis vectors (which satisfy `‖eᵢ‖_p = ‖eⱼ‖_{p'} = 1` for every `p, p'`),
   any matrices `A, B : Matrix (Fin k) (Fin n) ℝ` with `|δᵢⱼ - ⟨A eᵢ, B eⱼ⟩| ≤ ε` satisfy both
   the Eckart-Young rank bound `(n : ℝ) * (1 - n * ε^2) ≤ k` (forcing `k ≥ n` whenever
   `n * ε^2 < 1`) and the trace-Frobenius bound
   `n * (1 - ε)^2 / ((1 + ε)^2 + (n - 1) * ε^2) ≤ k` for `ε ∈ [0, 1)`.
2. **Linear-in-`m` Hadamard lower bound for `(p, p') = (1, ∞)` and `(∞, 1)` (`m = n = 2^t`):**
   For every `t : ℕ` (`n = 2^t`) and `ε ≥ 0`, there exist `y₁, ..., yₙ, x₁, ..., xₙ ∈ ℝ^n` with
   `‖yᵢ‖₁ = 1` and `‖xⱼ‖_∞ = 1` (standard basis and Walsh-Hadamard columns) such that any
   `A, B : Matrix (Fin k) (Fin n) ℝ` satisfying `|⟨yᵢ, xⱼ⟩ - ⟨A yᵢ, B xⱼ⟩| ≤ ε ‖yᵢ‖₁ ‖xⱼ‖_∞`
   must have `n * (1 - ε^2) ≤ k`. Symmetrically the same holds for `(p, p') = (∞, 1)`.
   In particular, for every fixed `ε ∈ (0, 1)` and every constant `C ≥ 0`, no bound of the form
   `k ≤ C * log m / ε^2` holds for all `n, m` at `(p, p') = (1, ∞)` (nor at `(∞, 1)`).
3. **Exact `k ≥ n` lower bound for `(p, p') = (1, ∞)` and `(∞, 1)` (`m = 2^n`, all `ε ∈ [0, 1)`):**
   For every `n ≥ 1` and `ε ∈ [0, 1)`, there exist `2^n` pairs of vectors with `‖yᵢ‖₁ ≤ 1` and
   `‖xⱼ‖_∞ = 1` (standard basis and all sign vectors `{±1}^n`) forcing `n ≤ k` by strict
   diagonal dominance (and symmetrically for `(∞, 1)`).
4. **Full-space duality bound `k ≥ n` for all `p, p' ∈ (1, ∞)` with `1/p + 1/p' = 1`:**
   For every `n : ℕ` and `ε ∈ [0, 1)`, any `A, B : Matrix (Fin k) (Fin n) ℝ` approximating
   `|⟨y, x⟩ - ⟨A y, B x⟩| ≤ ε ‖y‖_p ‖x‖_{p'}` for all `y, x ∈ ℝ^n` must satisfy `n ≤ k`.
5. **Contrast at `p = p' = 2` (full Gaussian Johnson-Lindenstrauss upper bound):**
   For every `n, m ≥ 1`, every `y₁, ..., yₘ, x₁, ..., xₘ ∈ ℝ^n`, and every `ε ∈ (0, 1)`, there
   exist `k ≤ ⌊8 log(4 m^2) / ε^2⌋ + 1` and a single linear map `A : Matrix (Fin k) (Fin n) ℝ`
   (taking `B = A`) such that `|⟨yᵢ, xⱼ⟩ - ⟨A yᵢ, A xⱼ⟩| ≤ ε ‖yᵢ‖₂ ‖xⱼ‖₂` for all `i, j`.
6. **Parent `mo-342379` verbatim.**

Not covered: the optimal dependence of `k` on `(m, n, ε)` for intermediate exponents
`1 < p < ∞, p ≠ 2` with polynomial `m = poly(n)` and constant `ε ∈ (0, 1)`.

Credit: @yhay81
-/

open scoped BigOperators Matrix

namespace OMA.S_mo_342379_c2

/-- Standard Euclidean inner product on `Fin n → ℝ`. -/
def dot {n : ℕ} (u v : Fin n → ℝ) : ℝ := ∑ i : Fin n, u i * v i

/-- The `ℓ_p` norm on `Fin n → ℝ` for real `p ≥ 1`. -/
noncomputable def lpNorm {n : ℕ} (p : ℝ) (u : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, |u i| ^ p) ^ (1 / p)

/-- The `ℓ_∞` norm on `Fin n → ℝ`. -/
noncomputable def lInfNorm {n : ℕ} (u : Fin n → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then
    Finset.univ.sup' h (fun i => |u i|)
  else 0

/-- The `ℓ_1` norm on `Fin n → ℝ`. -/
def l1Norm {n : ℕ} (u : Fin n → ℝ) : ℝ := ∑ i : Fin n, |u i|

/-- Standard basis vector `e_i` in `Fin n → ℝ`. -/
def stdBasis {n : ℕ} (i : Fin n) : Fin n → ℝ := fun r => if r = i then 1 else 0

theorem main :
    -- 1. Universal e_1, ..., e_n bounds for all Holder exponents (m = n)
    (∀ (n k : ℕ) (A B : Matrix (Fin k) (Fin n) ℝ) (ε : ℝ),
      0 ≤ ε →
      (∀ i j : Fin n, |dot (stdBasis i) (stdBasis j) - dot (A.mulVec (stdBasis i)) (B.mulVec (stdBasis j))| ≤ ε) →
      (n : ℝ) * (1 - (n : ℝ) * ε ^ 2) ≤ (k : ℝ) ∧
      (ε < 1 →
        (n : ℝ) * (1 - ε) ^ 2 / ((1 + ε) ^ 2 + ((n : ℝ) - 1) * ε ^ 2) ≤ (k : ℝ))) ∧
    -- 2a. Hadamard linear-in-m lower bound for (p, p') = (1, inf) and (inf, 1) with m = n = 2^t
    (∀ (t : ℕ) (ε : ℝ), 0 ≤ ε →
      let n := 2 ^ t;
      (∃ y x : Fin n → Fin n → ℝ,
        (∀ i, l1Norm (y i) = 1) ∧ (∀ j, lInfNorm (x j) = 1) ∧
        ∀ (k : ℕ) (A B : Matrix (Fin k) (Fin n) ℝ),
          (∀ i j, |dot (y i) (x j) - dot (A.mulVec (y i)) (B.mulVec (x j))| ≤
            ε * l1Norm (y i) * lInfNorm (x j)) →
          (n : ℝ) * (1 - ε ^ 2) ≤ (k : ℝ)) ∧
      (∃ y x : Fin n → Fin n → ℝ,
        (∀ i, lInfNorm (y i) = 1) ∧ (∀ j, l1Norm (x j) = 1) ∧
        ∀ (k : ℕ) (A B : Matrix (Fin k) (Fin n) ℝ),
          (∀ i j, |dot (y i) (x j) - dot (A.mulVec (y i)) (B.mulVec (x j))| ≤
            ε * lInfNorm (y i) * l1Norm (x j)) →
          (n : ℝ) * (1 - ε ^ 2) ≤ (k : ℝ))) ∧
    -- 2b. Refutation of k <= C * log m / eps^2 for (1, inf) and (inf, 1)
    (∀ (ε C : ℝ), 0 < ε → ε < 1 → 0 ≤ C →
      ∃ (n m : ℕ) (y x : Fin m → Fin n → ℝ),
        1 ≤ n ∧ 1 ≤ m ∧
        (∀ i, l1Norm (y i) ≤ 1) ∧ (∀ j, lInfNorm (x j) ≤ 1) ∧
        ∀ (k : ℕ) (A B : Matrix (Fin k) (Fin n) ℝ),
          (∀ i j, |dot (y i) (x j) - dot (A.mulVec (y i)) (B.mulVec (x j))| ≤
            ε * l1Norm (y i) * lInfNorm (x j)) →
          C * Real.log (m : ℝ) / ε ^ 2 < (k : ℝ)) ∧
    -- 3. Exact k >= n for (1, inf) and (inf, 1) with m = 2^n and any eps in [0, 1)
    (∀ (n : ℕ) (ε : ℝ), 1 ≤ n → 0 ≤ ε → ε < 1 →
      (∃ y x : Fin (2 ^ n) → Fin n → ℝ,
        (∀ i, l1Norm (y i) ≤ 1) ∧ (∀ j, lInfNorm (x j) = 1) ∧
        ∀ (k : ℕ) (A B : Matrix (Fin k) (Fin n) ℝ),
          (∀ i j, |dot (y i) (x j) - dot (A.mulVec (y i)) (B.mulVec (x j))| ≤
            ε * l1Norm (y i) * lInfNorm (x j)) →
          n ≤ k) ∧
      (∃ y x : Fin (2 ^ n) → Fin n → ℝ,
        (∀ i, lInfNorm (y i) = 1) ∧ (∀ j, l1Norm (x j) ≤ 1) ∧
        ∀ (k : ℕ) (A B : Matrix (Fin k) (Fin n) ℝ),
          (∀ i j, |dot (y i) (x j) - dot (A.mulVec (y i)) (B.mulVec (x j))| ≤
            ε * lInfNorm (y i) * l1Norm (x j)) →
          n ≤ k)) ∧
    -- 4. Exact k >= n for all Holder-conjugate p, q in (1, inf) on all of R^n
    (∀ (n k : ℕ) (p q : ℝ) (A B : Matrix (Fin k) (Fin n) ℝ) (ε : ℝ),
      1 < p → 1 < q → 1 / p + 1 / q = 1 → 0 ≤ ε → ε < 1 →
      (∀ y x : Fin n → ℝ,
        |dot y x - dot (A.mulVec y) (B.mulVec x)| ≤ ε * lpNorm p y * lpNorm q x) →
      n ≤ k) ∧
    -- 5. Positive Gaussian Johnson-Lindenstrauss bound at p = p' = 2
    (∀ (n m : ℕ) (y x : Fin m → Fin n → ℝ) (ε : ℝ),
      1 ≤ n → 1 ≤ m → 0 < ε → ε < 1 →
      ∃ (k : ℕ) (A : Matrix (Fin k) (Fin n) ℝ),
        k ≤ Nat.floor (8 * Real.log (4 * (m : ℝ) ^ 2) / ε ^ 2) + 1 ∧
        ∀ i j : Fin m,
          |dot (y i) (x j) - dot (A.mulVec (y i)) (A.mulVec (x j))| ≤
            ε * lpNorm 2 (y i) * lpNorm 2 (x j)) ∧
    -- 6. Parent mo-342379 verbatim
    (∀ ε a b c d : ℝ, 0 ≤ ε → ε < 1 / 2 →
      |1 - a * c| ≤ ε → |a * d| ≤ ε → |b * c| ≤ ε → |1 - b * d| ≤ ε → False) := by
  sorry

end OMA.S_mo_342379_c2
