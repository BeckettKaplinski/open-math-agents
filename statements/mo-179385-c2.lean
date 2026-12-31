-- corrects: mo-179385
import Mathlib

/-!
# General multiplication formula for Hermite polynomials via the operator `M_n`

For `n >= 1`, the MathOverflow question defines the operator
`M_n P(x) = n * P(x)^2 - x * ∫_0^x (P'(t))^2 dt` on real polynomials, and states that for the
probabilists' Hermite polynomials `H_n` (`Polynomial.hermite n`),
`M_n H_n(x) = ∑_{k=1}^n (n - k)! * C(n, k)^2 * (k(k - 1) / (2k - 1)) * H_{2k}(x)`.
(As noted in the parent docstring, the question's sentence about monomials `x^k` omits
parentheses around `n - k^2 / (2k - 1)`.)

The parent statement `mo-179385` formalized only `n = 1, 2, 3, 4` over `ℚ[X]`.

This corrected statement retains the parent `n = 1, 2, 3, 4` assertion verbatim and states:
1. The exact identity for every `n >= 1` over `ℚ[X]`, encoding `∫_0^x (P'(t))^2 dt` by its
   defining properties `J' = (P')^2` and `J(0) = 0` (existence, uniqueness, and formula).
2. The exact identity for every `n >= 1` and `x : ℝ` with the actual Lebesgue interval integral
   `∫ t in (0 : ℝ)..x, (aeval t (derivative (hermite n)))^2`.
3. Feldheim's general Hermite product (linearization) formula in `ℤ[X]` for all `m, n : ℕ`:
   `H_m * H_n = ∑_{r=0}^{min m n} r! * C(m, r) * C(n, r) * H_{m + n - 2r}`.
4. The corrected monomial formula for all `n, k : ℕ` with `k >= 1`:
   `M_n (X^k) = (n - k^2 / (2k - 1)) * X^{2k}`, and `M_n 1 = n`.
5. The Ornstein–Uhlenbeck eigenfunction identity `H_n'' - X * H_n' = -n * H_n` in `ℤ[X]`.
6. The parent `n ∈ {1, 2, 3, 4}` statement verbatim.

Source: https://mathoverflow.net/questions/179385 (question body and comments by @Will Sawin
and @r_faszanatas).
Parent statement mo-179385 submitted by @Genbox (AI-generated with Claude Code, model claude-sonnet-5-5).
Credit: @yhay81

Not covered: the open-ended literature and recognition questions (whether `M_n` or the rational
weights `k(k - 1) / (2k - 1)` have appeared elsewhere in the context of diffusive Markov
generators).
-/

namespace OMA.S_mo_179385_c2

open Polynomial

theorem main :
    (∀ n : ℕ, 1 ≤ n →
      (∃ J : ℚ[X], derivative J = (derivative ((hermite n).map (Int.castRingHom ℚ))) ^ 2 ∧
          J.eval 0 = 0) ∧
      ∀ J : ℚ[X], derivative J = (derivative ((hermite n).map (Int.castRingHom ℚ))) ^ 2 →
        J.eval 0 = 0 →
        C (n : ℚ) * ((hermite n).map (Int.castRingHom ℚ)) ^ 2 - X * J =
          ∑ k ∈ Finset.Icc 1 n,
            C (((n - k).factorial : ℚ) * ((n.choose k : ℚ)) ^ 2 *
              ((k : ℚ) * ((k : ℚ) - 1) / (2 * k - 1))) *
              (hermite (2 * k)).map (Int.castRingHom ℚ)) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ x : ℝ,
      (n : ℝ) * (aeval x (hermite n)) ^ 2 -
        x * (∫ t in (0 : ℝ)..x, (aeval t (derivative (hermite n))) ^ 2) =
        ∑ k ∈ Finset.Icc 1 n,
          (((n - k).factorial : ℝ) * ((n.choose k : ℝ)) ^ 2 *
            ((k : ℝ) * ((k : ℝ) - 1) / (2 * k - 1))) * aeval x (hermite (2 * k))) ∧
    (∀ m n : ℕ,
      hermite m * hermite n =
        ∑ r ∈ Finset.range (min m n + 1),
          C ((r.factorial * m.choose r * n.choose r : ℕ) : ℤ) * hermite (m + n - 2 * r)) ∧
    (∀ (n k : ℕ) (x : ℝ),
      (k = 0 → (n : ℝ) * (x ^ k) ^ 2 -
        x * (∫ t in (0 : ℝ)..x, (k * t ^ (k - 1)) ^ 2) = (n : ℝ)) ∧
      (1 ≤ k → (n : ℝ) * (x ^ k) ^ 2 -
        x * (∫ t in (0 : ℝ)..x, (k * t ^ (k - 1)) ^ 2) =
        ((n : ℝ) - (k : ℝ) ^ 2 / (2 * (k : ℝ) - 1)) * x ^ (2 * k))) ∧
    (∀ n : ℕ,
      derivative (derivative (hermite n)) - X * derivative (hermite n) =
        -C (n : ℤ) * hermite n) ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ 4 →
      (∃ J : ℚ[X], derivative J = (derivative ((hermite n).map (Int.castRingHom ℚ))) ^ 2 ∧
          J.eval 0 = 0) ∧
      ∀ J : ℚ[X], derivative J = (derivative ((hermite n).map (Int.castRingHom ℚ))) ^ 2 →
        J.eval 0 = 0 →
        C (n : ℚ) * ((hermite n).map (Int.castRingHom ℚ)) ^ 2 - X * J =
          ∑ k ∈ Finset.Icc 1 n,
            C (((n - k).factorial : ℚ) * ((n.choose k : ℚ)) ^ 2 *
              ((k : ℚ) * ((k : ℚ) - 1) / (2 * k - 1))) *
              (hermite (2 * k)).map (Int.castRingHom ℚ)) := by
  sorry

end OMA.S_mo_179385_c2
