-- corrects: mo-228295
import Mathlib

/-!
# Dimension sums of GL(n) representations over Young diagrams with at most r rows

Source: https://mathoverflow.net/questions/228295
Extends and corrects the parent statement `mo-228295` (AI-generated with Codex, submitted by
`@Genbox`).
Formalization: Credit: @yhay81.

For integers `2 ≤ r ≤ n` and `N ≥ 0`, let `Y_{N,r}` be the set of Young diagrams (partitions) with
`N` boxes and at most `r` rows, and let `d_λ` be the dimension of the irreducible `GL(n, ℂ)`
representation indexed by `λ`, given by the Weyl dimension formula
`d_λ = ∏_{0 ≤ i < j < n} (λ_i - λ_j + j - i) / (j - i)`.
The question asks for a closed formula for `s_{N,r,n} = ∑_{λ ∈ Y_{N,r}} d_λ`, or a good lower
bound in the large `N` limit, generalizing `s_{N,2,2} = (N/2 + 1)²` (for even `N`).
The parent statement only proved `∑_{k=0}^m (2k + 1) = (m + 1)²`.

This corrected edition states:
1. Exact integrality of the Weyl dimension formula: `weylDen n ∣ weylNum n lam` for every weakly
   decreasing `lam : Fin n → ℕ`.
2. A unified exact closed formula for `r = 2` and all `n ≥ 2`, `N : ℕ`:
   `s N 2 n = C(N / 2 + n - 1, n - 1) * C((N + 1) / 2 + n - 1, n - 1)`,
   generalizing `s_{2m,2,2} = (m + 1)²` to all `n ≥ 2` and both parities of `N`.
3. An exact closed formula for `r = n = 3` and all `N : ℕ`:
   `s N 3 3 = ∑_{j=0}^{⌊N/2⌋} C(N - 2j + 2, 2) * C(j + 2, 2)`
   (the coefficient of `q^N` in `(1 - q)^{-3} (1 - q²)^{-3}`).
4. Sharp two-sided bounds of exact asymptotic order `N^{rn - r(r-1)/2 - 1}` for all `2 ≤ r ≤ n`:
   - Lower bound (for `N ≥ r(r + 1)`):
     `(N / (r(r + 1)))^{rn - r(r-1)/2 - 1} ≤ subDen r n * s N r n`.
   - Upper bound (for all `N : ℕ`):
     `subDen r n * s N r n ≤ (N + 1)^{r - 1} * (N + n)^{rn - r(r+1)/2}`.
5. The parent odd-sum identity verbatim.

Not covered: a closed formula for `s_{N,r,n}` for general `3 ≤ r ≤ n` beyond `r = n = 3`, and the
exact leading constant of `s_{N,r,n} / N^{rn - r(r-1)/2 - 1}` for general `(r, n)`.
-/

namespace OMA.S_mo_228295_c2

/-- The finite set of Young diagrams with `N` boxes and at most `r` rows, padded with zeros to
length `n`. -/
def diags (N r n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset (fun _ : Fin n => Finset.range (N + 1))).filter
    (fun lam => (∀ i j : Fin n, i ≤ j → lam j ≤ lam i) ∧
      (∑ i, lam i) = N ∧ ∀ i : Fin n, r ≤ i.val → lam i = 0)

/-- The numerator `∏_{0 ≤ i < j < n} (λ_i - λ_j + j - i)` of the `GL(n)` Weyl dimension formula. -/
def weylNum (n : ℕ) (lam : Fin n → ℕ) : ℕ :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
    ((lam i - lam j) + (j.val - i.val))

/-- The denominator `∏_{0 ≤ i < j < n} (j - i)` of the `GL(n)` Weyl dimension formula. -/
def weylDen (n : ℕ) : ℕ :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
    (j.val - i.val)

/-- The reduced denominator `∏_{0 ≤ i < r, i < j < n} (j - i)` after cancelling pairs with
`r ≤ i < j`. -/
def subDen (r n : ℕ) : ℕ :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < r),
    ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (j.val - i.val)

/-- The Weyl dimension `d_λ` of the irreducible `GL(n, ℂ)` representation indexed by `lam`. -/
def weylDim (n : ℕ) (lam : Fin n → ℕ) : ℕ :=
  weylNum n lam / weylDen n

/-- The sum `s_{N,r,n} = ∑_{λ ∈ Y_{N,r}} d_λ`. -/
def dimSum (N r n : ℕ) : ℕ :=
  ∑ lam ∈ diags N r n, weylDim n lam

theorem main :
    (∀ (n : ℕ) (lam : Fin n → ℕ), Antitone lam → weylDen n ∣ weylNum n lam) ∧
    (∀ (n N : ℕ), 2 ≤ n →
      dimSum N 2 n =
        Nat.choose (N / 2 + n - 1) (n - 1) * Nat.choose ((N + 1) / 2 + n - 1) (n - 1)) ∧
    (∀ N : ℕ,
      dimSum N 3 3 =
        ∑ j ∈ Finset.range (N / 2 + 1),
          Nat.choose (N - 2 * j + 2) 2 * Nat.choose (j + 2) 2) ∧
    (∀ (r n N : ℕ), 2 ≤ r → r ≤ n → r * (r + 1) ≤ N →
      (N / (r * (r + 1))) ^ (r * n - r * (r - 1) / 2 - 1) ≤ subDen r n * dimSum N r n) ∧
    (∀ (r n N : ℕ), 2 ≤ r → r ≤ n →
      subDen r n * dimSum N r n ≤
        (N + 1) ^ (r - 1) * (N + n) ^ (r * n - r * (r + 1) / 2)) ∧
    (∀ m : ℕ, (∑ k ∈ Finset.range (m + 1), (2 * k + 1)) = (m + 1) ^ 2) := by
  sorry

end OMA.S_mo_228295_c2
