-- corrects: mo-205833
import Mathlib

/-!
# Maximizing a sum of logarithms of linear combinations on the simplex

MathOverflow 205833 (score 3, 5 question comments, 1 unaccepted answer 206145
by Max Alekseyev with score 1 and 2 answer comments) asks: given an `m x n`
matrix `c` of nonnegative constants, find `lambda` in the probability simplex
maximizing `L(lambda) = sum_{i=1}^m log (sum_{k=1}^n lambda_k c_{i,k})`.

Comment 510294 notes concavity; comment 511082 asks for a method and whether
it converges; answer 206145 states the AM-GM upper bound
`L(lambda) <= m * log (max_k C_k / m)` where `C_k = sum_i c_{i,k}`, and comment
511259 notes interest in the optimizing `lambda` values themselves.

The parent statement `mo-205833` formalized only the single case `m = 1, n = 2`.
This corrected edition states (for every `m >= 1`, `n >= 1`, and nonnegative
`m x n` matrix `c` with every row having a positive entry, restricting to
feasible simplex points with all row sums positive to avoid `Real.log 0 = 0`):
1. existence of a global maximizer on the feasible simplex,
2. the exact KKT necessary and sufficient characterization
   `forall k, sum_i c_{i,k} / (c * lambda)_i <= m`, with equality whenever
   `lambda_k > 0`,
3. concavity of `L` and uniqueness of the optimal row-sum vector `c * lambda`,
4. Cover's (1984) multiplicative-updates iteration
   `T(lambda)_k = (lambda_k / m) * sum_i c_{i,k} / (c * lambda)_i`: invariance
   of the feasible simplex, monotone ascent `L(lambda) <= L(T(lambda))`, the
   explicit `O(1 / T)` rate
   `L(lambda*) - L(T^[T](lambda_0)) <= m * D_KL(lambda* || lambda_0) / (T + 1)`,
   and global convergence to `L(lambda*)` from any strictly positive start,
5. the AM-GM upper bound from unaccepted answer 206145, and
6. the parent `m = 1, n = 2` inequality verbatim.

Not covered: degenerate matrices containing an all-zero row (where the extended
real objective is `-infinity` everywhere), or an explicit closed-form formula
for the maximizing `lambda` (which does not exist in general for `m > n`).

Source: https://mathoverflow.net/questions/205833
Parent formalization: AI-generated with Codex, submitted by @Genbox.
Credit: @yhay81
-/

namespace OMA.S_mo_205833_c2

def simplex (n : ℕ) : Set (Fin n → ℝ) :=
  {lam | (∀ k, 0 ≤ lam k) ∧ ∑ k, lam k = 1}

def rowSum {m n : ℕ} (c : Fin m → Fin n → ℝ) (lam : Fin n → ℝ) (i : Fin m) : ℝ :=
  ∑ k, lam k * c i k

noncomputable def obj {m n : ℕ} (c : Fin m → Fin n → ℝ) (lam : Fin n → ℝ) : ℝ :=
  ∑ i, Real.log (rowSum c lam i)

noncomputable def coverStep {m n : ℕ} (c : Fin m → Fin n → ℝ)
    (lam : Fin n → ℝ) (k : Fin n) : ℝ :=
  lam k / (m : ℝ) * ∑ i, c i k / rowSum c lam i

noncomputable def klDiv {n : ℕ} (p q : Fin n → ℝ) : ℝ :=
  ∑ k, p k * Real.log (p k / q k)

theorem main :
    (∀ (m n : ℕ) (c : Fin m → Fin n → ℝ), 1 ≤ m → 1 ≤ n →
      (∀ i k, 0 ≤ c i k) → (∀ i, ∃ k, 0 < c i k) →
      (∃ lamStar ∈ simplex n, (∀ i, 0 < rowSum c lamStar i) ∧
        ∀ lam ∈ simplex n, (∀ i, 0 < rowSum c lam i) → obj c lam ≤ obj c lamStar) ∧
      (∀ lam ∈ simplex n, (∀ i, 0 < rowSum c lam i) →
        ((∀ μ ∈ simplex n, (∀ i, 0 < rowSum c μ i) → obj c μ ≤ obj c lam) ↔
          ∀ k : Fin n, ∑ i, c i k / rowSum c lam i ≤ (m : ℝ))) ∧
      (∀ lam ∈ simplex n, (∀ i, 0 < rowSum c lam i) →
        (∀ μ ∈ simplex n, (∀ i, 0 < rowSum c μ i) → obj c μ ≤ obj c lam) →
        ∀ k : Fin n, 0 < lam k → ∑ i, c i k / rowSum c lam i = (m : ℝ)) ∧
      (∀ lam₁ ∈ simplex n, ∀ lam₂ ∈ simplex n, ∀ t : ℝ,
        (∀ i, 0 < rowSum c lam₁ i) → (∀ i, 0 < rowSum c lam₂ i) →
        0 ≤ t → t ≤ 1 →
        t * obj c lam₁ + (1 - t) * obj c lam₂ ≤ obj c (t • lam₁ + (1 - t) • lam₂)) ∧
      (∀ lam₁ ∈ simplex n, ∀ lam₂ ∈ simplex n,
        (∀ i, 0 < rowSum c lam₁ i) → (∀ i, 0 < rowSum c lam₂ i) →
        (∀ μ ∈ simplex n, (∀ i, 0 < rowSum c μ i) → obj c μ ≤ obj c lam₁) →
        (∀ μ ∈ simplex n, (∀ i, 0 < rowSum c μ i) → obj c μ ≤ obj c lam₂) →
        rowSum c lam₁ = rowSum c lam₂) ∧
      (∀ lam ∈ simplex n, (∀ i, 0 < rowSum c lam i) →
        coverStep c lam ∈ simplex n ∧
        (∀ i, 0 < rowSum c (coverStep c lam) i) ∧
        obj c lam ≤ obj c (coverStep c lam)) ∧
      (∀ lamStar ∈ simplex n, ∀ lam₀ ∈ simplex n,
        (∀ i, 0 < rowSum c lamStar i) →
        (∀ μ ∈ simplex n, (∀ i, 0 < rowSum c μ i) → obj c μ ≤ obj c lamStar) →
        (∀ k, 0 < lam₀ k) →
        (∀ T : ℕ,
          obj c lamStar - obj c ((coverStep c)^[T] lam₀) ≤
            (m : ℝ) * klDiv lamStar lam₀ / ((T : ℝ) + 1)) ∧
        Filter.Tendsto (fun T : ℕ => obj c ((coverStep c)^[T] lam₀))
          Filter.atTop (nhds (obj c lamStar))) ∧
      (∀ lam ∈ simplex n, (∀ i, 0 < rowSum c lam i) →
        ∀ (hM : (Finset.univ : Finset (Fin n)).Nonempty),
        let Cmax := Finset.univ.sup' hM fun k => ∑ i, c i k
        obj c lam ≤ (m : ℝ) * Real.log (Cmax / (m : ℝ)) ∧
        Real.exp (obj c lam) ≤ (Cmax / (m : ℝ)) ^ m)) ∧
    (∀ a b t : ℝ, 0 < a → a ≤ b → 0 ≤ t → t ≤ 1 →
      Real.log (t * a + (1 - t) * b) ≤ Real.log b) := by sorry

end OMA.S_mo_205833_c2
