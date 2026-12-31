-- corrects: mo-422749
import Mathlib

/-! # Bounds on sums of two squares representing odd powers of `1 + c^2`
Source: https://mathoverflow.net/questions/422749

This corrects `mo-422749`, which formalized only the explicit pair
`((1 + c^2)^m, c * (1 + c^2)^m)` given as an example in the question. The question
(score 2, 1 answer, 1 question comment) asks for bounds (as functions of `c` and odd `n`)
on `max b_i` (equivalently `min a_i`) among all representations `(1 + c^2)^n = a_i^2 + b_i^2`
with `0 < a_i < b_i`.

What is stated here:
1. **Conditional ABC lower bound on `a` and upper bound on `b` (MO answer):**
   Assuming the abc conjecture (`∀ δ > 0, ∃ K > 0, ∀ coprime A, B, C > 0, A + B = C →
   C ≤ K * rad(A B C)^(1 + δ)`), for every `ε > 0` and every `n > 0`, there exists `C > 0`
   such that every representation `a^2 + b^2 = (1 + c^2)^n` with `a, b > 0` (without even
   assuming `gcd(a, b) = 1`) satisfies `C * (1 + c^2)^(n / 2 - 1 - ε) ≤ a` and
   `b^2 + C^2 * (1 + c^2)^(n - 2 - 2 * ε) ≤ (1 + c^2)^n`.
2. **Infinite unconditional `n = 3` Pell family (MO answer, sharpness at `n = 3`):**
   Using `pellPair k = (a_k, u_k)` with `c_k = 2 * u_k` and `b_k = c_k^3 + 3 * u_k`, we have
   `a_k^2 - 3 * u_k^2 = 1`, `(1 + c_k^2)^3 = a_k^2 + b_k^2`, exact Binet formulas in terms
   of `(2 ± √3)^k`, `StrictMono (fun k => 2 * (pellPair k).2)`, and for every `k ≥ 1`:
   `0 < c_k`, `0 < a_k < b_k`, `a_k^2 < 1 + c_k^2` (matching the ABC exponent `n/2 - 1 = 1/2`),
   and `c_k * (1 + c_k^2) < b_k` (strictly beating the trivial pair `(1 + c_k^2, c_k * (1 + c_k^2))`).
3. **General unconditional bounds and exact `n = 1` maximum:**
   For every `c > 1` and `m : ℕ`, every representation `a^2 + b^2 = (1 + c^2)^(2m + 1)` with
   `0 < a < b` satisfies `2 * a^2 < (1 + c^2)^(2m + 1)` and `b^2 < (1 + c^2)^(2m + 1)`; for `n = 1`, the
   exact maximum of `b` is `c`.
4. **Hyperboloid / trigonometric parameterization (MO answer and comment):**
   Whenever `d^2 + e^2 = 1 + c^2` with `0 < d`, letting `z = (d : ℂ) + e * I` and
   `θ = Real.arctan (e / d)`, we have `((z^n).re)^2 + ((z^n).im)^2 = (1 + c^2)^n`,
   `(z^n).re = (1 + c^2)^(n/2) * cos(n * θ)`, and `(z^n).im = (1 + c^2)^(n/2) * sin(n * θ)`.
5. **Parent assertion verbatim:** For all `c, m : ℕ` with `1 < c`,
   `0 < (1 + c^2)^m ∧ (1 + c^2)^m < c * (1 + c^2)^m ∧ (1 + c^2)^(2m + 1) = ((1 + c^2)^m)^2 + (c * (1 + c^2)^m)^2`.

Not stated: unconditional lower bounds on `min a_i` for odd `n ≥ 5`, or irrationality measures
of `arctan(1 / c) / π` mentioned in the question addendum.

Formalization notes: parent `mo-422749` was AI-generated with Claude Code (model claude-sonnet-5-5)
and submitted by @Genbox.
Credit: @Genbox, @yhay81
-/

namespace OMA.S_mo_422749_c2

/-- The radical (product of distinct prime factors) of `m : ℕ`. -/
def rad (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors, p

/-- The abc conjecture with exponent `δ` and multiplicative constant `K`. -/
def AbcHolds (δ K : ℝ) : Prop :=
  0 < K ∧ ∀ A B C : ℕ, 0 < A → 0 < B → 0 < C →
    Nat.Coprime A B → A + B = C →
    (C : ℝ) ≤ K * (rad (A * B * C) : ℝ) ^ (1 + δ)

/-- The Pell sequence `(a_k, u_k)` satisfying `a_k + u_k √3 = (2 + √3)^k` (`c_k = 2 u_k`). -/
def pellPair : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | k + 1 =>
    let p := pellPair k
    (2 * p.1 + 3 * p.2, p.1 + 2 * p.2)

/-- Conditional ABC bounds, infinite `n = 3` Pell family with Binet formulas, unconditional
general bounds and exact `n = 1` maximum, trigonometric parameterization, and the parent
`((1 + c^2)^m, c * (1 + c^2)^m)` identity verbatim. -/
theorem main :
    ((∀ δ : ℝ, 0 < δ → ∃ K : ℝ, AbcHolds δ K) →
      ∀ (ε : ℝ), 0 < ε → ∀ (n : ℕ), 0 < n →
        ∃ C : ℝ, 0 < C ∧ ∀ (c a b : ℕ), 0 < a → 0 < b →
          a ^ 2 + b ^ 2 = (1 + c ^ 2) ^ n →
          C * (1 + (c : ℝ) ^ 2) ^ ((n : ℝ) / 2 - 1 - ε) ≤ (a : ℝ) ∧
          (b : ℝ) ^ 2 + C ^ 2 * (1 + (c : ℝ) ^ 2) ^ ((n : ℝ) - 2 - 2 * ε) ≤
            (1 + (c : ℝ) ^ 2) ^ n) ∧
    (StrictMono (fun k => 2 * (pellPair k).2) ∧
      ∀ k : ℕ,
        let a := (pellPair k).1
        let u := (pellPair k).2
        let c := 2 * u
        let b := c ^ 3 + 3 * u
        (a : ℤ) ^ 2 - 3 * (u : ℤ) ^ 2 = 1 ∧
        (1 + c ^ 2) ^ 3 = a ^ 2 + b ^ 2 ∧
        (a : ℝ) = ((2 + Real.sqrt 3) ^ k + (2 - Real.sqrt 3) ^ k) / 2 ∧
        (c : ℝ) = ((2 + Real.sqrt 3) ^ k - (2 - Real.sqrt 3) ^ k) / Real.sqrt 3 ∧
        (1 ≤ k → 0 < c ∧ 0 < a ∧ a < b ∧ a ^ 2 < 1 + c ^ 2 ∧ c * (1 + c ^ 2) < b)) ∧
    ((∀ (c m a b : ℕ), 1 < c → 0 < a → a < b →
        (1 + c ^ 2) ^ (2 * m + 1) = a ^ 2 + b ^ 2 →
        2 * a ^ 2 < (1 + c ^ 2) ^ (2 * m + 1) ∧ b ^ 2 < (1 + c ^ 2) ^ (2 * m + 1)) ∧
      (∀ c : ℕ, 1 < c →
        (∀ a b : ℕ, 0 < a → a < b → 1 + c ^ 2 = a ^ 2 + b ^ 2 → b ≤ c) ∧
        1 + c ^ 2 = 1 ^ 2 + c ^ 2)) ∧
    (∀ (c d e n : ℕ), 0 < d → d ^ 2 + e ^ 2 = 1 + c ^ 2 →
      let z : ℂ := ⟨(d : ℝ), (e : ℝ)⟩
      let θ : ℝ := Real.arctan ((e : ℝ) / (d : ℝ))
      (z ^ n).re ^ 2 + (z ^ n).im ^ 2 = (1 + (c : ℝ) ^ 2) ^ n ∧
      (z ^ n).re = (1 + (c : ℝ) ^ 2) ^ ((n : ℝ) / 2) * Real.cos ((n : ℝ) * θ) ∧
      (z ^ n).im = (1 + (c : ℝ) ^ 2) ^ ((n : ℝ) / 2) * Real.sin ((n : ℝ) * θ)) ∧
    (∀ c m : ℕ, 1 < c →
      0 < (1 + c ^ 2) ^ m ∧ (1 + c ^ 2) ^ m < c * (1 + c ^ 2) ^ m ∧
      (1 + c ^ 2) ^ (2 * m + 1) = ((1 + c ^ 2) ^ m) ^ 2 + (c * (1 + c ^ 2) ^ m) ^ 2) := by
  sorry

end OMA.S_mo_422749_c2
