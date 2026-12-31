-- corrects: mo-221702
import Mathlib

/-!
# Characterization and order-based bounds for the maximum of `x^n + x^(-n)` in `F_p`

For a prime `p` and `x` in `ZMod p`, the question defines `f_p(x)` as the maximum element
(as a natural number in `{0, ..., p - 1}`) of the set `{x^n + x^(-n) : n in Z}`, asks
whether it can be computed efficiently for large `p`, and asks for non-trivial upper bounds
for special `x` whose multiplicative order is a special divisor of `p - 1`.

This corrected statement retains the parent example `p = 17, x = 2` verbatim and states
the general results from the question body and answers:
1. The finite range `n < p` coincides with all integer exponents `m in Z` for `x != 0`, and
   `n |-> x^n + x^(-n)` satisfies the Lucas recurrence with parameter `x + x^(-1)`.
2. For every prime `p >= 3`, `x != 0` of multiplicative order `g = orderOf x`, and `a` in
   `ZMod p`, `a.val` lies in the value set if and only if `a^2 - 4` has a square root `s`
   in `ZMod p` such that `((a + s) / 2)^g = 1` or `((a - s) / 2)^g = 1`.
3. For every prime `p >= 5` and `x != 0`, `f_p(x) = 2` when `orderOf x = 1`,
   `f_p(x) = p - 1` if and only if `3 ∣ orderOf x` (refining the answer's order-6 phrasing,
   since `u + u^(-1) = -1` holds iff `orderOf u = 3`), and `f_p(x) = p - 2` whenever
   `2 ∣ orderOf x` and `¬ (3 ∣ orderOf x)`. For `p = 3` and `x != 0`, `f_3(x) = 2`.
4. For every prime `p` and `x != 0` with `orderOf x = 5`, one has `p % 5 = 1`, `11 <= p`,
   and `(p - 1) / 2 <= f_p(x) <= p - sqrt(p + 5 / 4) - 1 / 2`, with equality in the upper
   bound attained at `p = 11` (where `f_11(x) = 7`).

Source: https://mathoverflow.net/questions/221702 (question body and answers).
Parent statement mo-221702 submitted by @Genbox (AI-generated with Claude Code, model claude-sonnet-5-5).
Credit: @yhay81

Not covered: no polynomial-time algorithm for computing `f_p(x)` for general large primes `p`
and arbitrary `x`, no complexity-theoretic hardness result, no references, and no order-specific
upper bounds beyond orders `1`, `5`, and those divisible by `2` or `3`.
-/

namespace OMA.S_mo_221702_c2

/-- The set of values `x^n + x^(-n)` in `F_p`, as integers in `{0, ..., p-1}`, over `n < p`. -/
def valueSet (p : ℕ) [NeZero p] (x : ZMod p) : Finset ℕ :=
  (Finset.range p).image (fun n => (x ^ n + (x⁻¹) ^ n).val)

/-- `f_p(x)`: the maximum element of the value set. -/
def fp (p : ℕ) [NeZero p] (x : ZMod p) : ℕ := (valueSet p x).sup id

theorem main :
    (valueSet 17 (2 : ZMod 17) = {2, 11, 0, 6, 15} ∧ fp 17 (2 : ZMod 17) = 15) ∧
    (∀ (p : ℕ) [Fact p.Prime] (x : ZMod p), x ≠ 0 →
      (∀ m : ℤ, (x ^ m + x ^ (-m)).val ∈ valueSet p x) ∧
      (∀ k ∈ valueSet p x, ∃ m : ℤ, (x ^ m + x ^ (-m)).val = k) ∧
      (∀ n : ℕ, x ^ (n + 2) + x⁻¹ ^ (n + 2) =
        (x + x⁻¹) * (x ^ (n + 1) + x⁻¹ ^ (n + 1)) - (x ^ n + x⁻¹ ^ n))) ∧
    (∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ (x a : ZMod p), x ≠ 0 →
      (a.val ∈ valueSet p x ↔
        ∃ s : ZMod p, s ^ 2 = a ^ 2 - 4 ∧
          (((a + s) / 2) ^ orderOf x = 1 ∨ ((a - s) / 2) ^ orderOf x = 1))) ∧
    (∀ (x : ZMod 3), x ≠ 0 → fp 3 x = 2) ∧
    (∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (x : ZMod p), x ≠ 0 →
      (orderOf x = 1 → fp p x = 2) ∧
      (fp p x = p - 1 ↔ 3 ∣ orderOf x) ∧
      (2 ∣ orderOf x → ¬ 3 ∣ orderOf x → fp p x = p - 2)) ∧
    (∀ (p : ℕ) [Fact p.Prime] (x : ZMod p), x ≠ 0 → orderOf x = 5 →
      p % 5 = 1 ∧ 11 ≤ p ∧
      ((p : ℝ) - 1) / 2 ≤ (fp p x : ℝ) ∧
      (fp p x : ℝ) ≤ (p : ℝ) - Real.sqrt ((p : ℝ) + 5 / 4) - 1 / 2) ∧
    (∃ x : ZMod 11, x ≠ 0 ∧ orderOf x = 5 ∧
      (fp 11 x : ℝ) = (11 : ℝ) - Real.sqrt ((11 : ℝ) + 5 / 4) - 1 / 2) := by
  sorry

end OMA.S_mo_221702_c2
