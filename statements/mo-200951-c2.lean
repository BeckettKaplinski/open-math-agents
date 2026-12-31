-- corrects: mo-200951
import Mathlib

/-!
# Nekrasov-Okounkov hook length formula

This is a corrected edition of `mo-200951`.

Source: https://mathoverflow.net/questions/200951
Thread status: question (score 23, 0 answers, 1 comment).
Parent formalization: `statements/mo-200951.lean` (Credit: @yhay81), flagged in
`content/open_review.json` on 2026-12-12 for formalizing only the misprinted sum version
(refuted trivially at `n = 0`) rather than the true product formula pointed out in the
question's comment (G.-N. Han, `hal-00395682`, Theorem 1.2).

Conventions (preserving `colLen`, `hook`, and `cellSum` from `mo-200951` verbatim):
* A partition `λ ⊢ n` is a `Nat.Partition n`; its parts sorted in decreasing order
  `λ₀ ≥ λ₁ ≥ ...` give the rows of the Young diagram; cell `(i, j)` lies in the diagram
  when `j < λᵢ`; its hook length is `(λᵢ - j) + (λ'ⱼ - i) - 1`.
* `cellProd β l` is the product `∏_{v ∈ λ} (1 - β / h_v^2)` in `ℚ`.
* `genBinom a j` is the generalized binomial coefficient `∏_{r=0}^{j-1} (a - r) / j!` in `ℚ`.

What is stated:
1. **Nekrasov-Okounkov formula for all `β ∈ ℚ` and all `n : ℕ`**:
   the coefficient of `X^n` in `∏_{k=1}^{n} ∑_{j=0}^{n} (-1)^j C(β - 1, j) X^{kj}` equals
   `∑_{λ ⊢ n} ∏_{v ∈ λ} (1 - β / h_v^2)` (in particular, `β = 0` yields the partition count).
2. **Specialization to all integers `β ≥ 1` and all `n : ℕ`**:
   the coefficient of `X^n` in `∏_{k=1}^{n} (1 - X^k)^{β - 1}` equals
   `∑_{λ ⊢ n} ∏_{v ∈ λ} (1 - β / h_v^2)`.
3. **Euler pentagonal number theorem (`β = 2`)**, correcting the sum to a product.
4. **Jacobi cube identity (`β = 4`)**, with `k ≥ 0` (correcting the post's `k ≥ 1`).
5. **Ramanujan tau hook-length formula (`β = 25`)**, correcting the post's sum to a product.
6. **Refutation of the misprinted parent `mo-200951` identity** (with `cellSum`).

Not covered: the question's open-ended requests for proofs of Ramanujan's congruences for `τ`
and new modularity insights for powers of the Dedekind eta function via this formula.

Credit: @yhay81
-/

namespace OMA.S_mo_200951_c2

open scoped BigOperators

/-- `λ'ⱼ`: the number of rows of length larger than `j`. -/
def colLen (l : List ℕ) (j : ℕ) : ℕ := (l.filter fun a => j < a).length

/-- The hook length of the cell `(i, j)` of the diagram with rows `l`. -/
def hook (l : List ℕ) (i j : ℕ) : ℕ := (l.getD i 0 - j) + (colLen l j - i) - 1

/-- `∑_{v ∈ λ} (1 - β / h_v^2)` for the diagram with rows `l` (parent misprint). -/
def cellSum (β : ℚ) (l : List ℕ) : ℚ :=
  ∑ i ∈ Finset.range l.length, ∑ j ∈ Finset.range (l.getD i 0),
    (1 - β / ((hook l i j : ℚ) ^ 2))

/-- `∏_{v ∈ λ} (1 - β / h_v^2)` for the diagram with rows `l` (sorted decreasingly). -/
def cellProd (β : ℚ) (l : List ℕ) : ℚ :=
  ∏ i ∈ Finset.range l.length, ∏ j ∈ Finset.range (l.getD i 0),
    (1 - β / ((hook l i j : ℚ) ^ 2))

/-- Generalized binomial coefficient `C(a, j) = (∏_{r=0}^{j-1} (a - r)) / j!` in `ℚ`. -/
def genBinom (a : ℚ) (j : ℕ) : ℚ :=
  (∏ r ∈ Finset.range j, (a - (r : ℚ))) / (j.factorial : ℚ)

/-- Truncated polynomial expansion of `∏_{k=1}^{n} (1 - X^k)^{β - 1}` over `ℚ`. -/
noncomputable def eulerPowTrunc (β : ℚ) (n : ℕ) : Polynomial ℚ :=
  ∏ k ∈ Finset.Icc 1 n,
    ∑ j ∈ Finset.range (n + 1),
      Polynomial.C ((-1 : ℚ) ^ j * genBinom (β - 1) j) * Polynomial.X ^ (k * j)

/-- Sum of hook-length products over all partitions of `n`. -/
noncomputable def hookSum (β : ℚ) (n : ℕ) : ℚ :=
  ∑ p : Nat.Partition n, cellProd β (p.parts.sort (fun a b => b ≤ a))

theorem main :
    -- 1. Full Nekrasov-Okounkov formula for all rational β and all n
    (∀ (β : ℚ) (n : ℕ), (eulerPowTrunc β n).coeff n = hookSum β n) ∧
    -- 2. Polynomial specialization for all natural β ≥ 1 and all n
    (∀ (β n : ℕ), 1 ≤ β →
      (∏ k ∈ Finset.Icc 1 n, (1 - (Polynomial.X : Polynomial ℚ) ^ k) ^ (β - 1)).coeff n =
        hookSum (β : ℚ) n) ∧
    -- 3. Euler pentagonal number theorem (β = 2)
    (∀ n : ℕ,
      hookSum 2 n = (PowerSeries.pentagonalSeries ℚ).coeff n) ∧
    -- 4. Jacobi cube identity (β = 4, summing over k ≥ 0)
    (∀ n : ℕ,
      hookSum 4 n =
        ∑ k ∈ Finset.range (n + 1),
          if k * (k + 1) / 2 = n then (-1 : ℚ) ^ k * (2 * (k : ℚ) + 1) else 0) ∧
    -- 5. Ramanujan tau formula (β = 25)
    (∀ n : ℕ, 1 ≤ n →
      (∏ k ∈ Finset.Icc 1 (n - 1), (1 - (Polynomial.X : Polynomial ℚ) ^ k) ^ 24).coeff (n - 1) =
        hookSum 25 (n - 1)) ∧
    -- 6. Disproof of the misprinted parent identity (sum over cells)
    ¬ (∀ β n : ℕ, 1 ≤ β →
      (∏ k ∈ Finset.Icc 1 n, (1 - (Polynomial.X : Polynomial ℚ) ^ k) ^ (β - 1)).coeff n =
        ∑ p : Nat.Partition n, cellSum (β : ℚ) (p.parts.sort (fun a b => b ≤ a))) := by
  sorry

end OMA.S_mo_200951_c2
