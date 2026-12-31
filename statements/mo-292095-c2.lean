-- corrects: mo-292095
import Mathlib

/-!
# Exact identities, functional equation, 2-adic partial fractions, and Mellin transform for `∑_{k=1}^∞ (k / 2^k) / (e^{t/2^k} + 1)`

Source: https://mathoverflow.net/questions/292095
Parent formalization: `statements/mo-292095.lean` (AI-generated with Claude Code, model
`claude-sonnet-5-5`, submitted by `@Genbox`).
Thread status: question (score 2, 0 answers, 1 comment).

For `t > 0`, the question notes the telescoping identities for
`∑_{k=1}^n (1/2^k)/(e^{t/2^k} + 1)` and its infinite limit `1/t - 1/(e^t - 1)`, and asks to
evaluate `dyadicS t = ∑_{k=1}^∞ (k/2^k)/(e^{t/2^k} + 1)` with a view toward the values
`ζ(1 + 2ipπ / log 2)`. The parent statement (flagged on 2026-12-01) states only the two
telescoping identities without the factor `k`.

This corrected edition preserves both parent claims verbatim and states:
1. Both parent telescoping identities (finite sum for `t ≠ 0`, `HasSum` for `t > 0`) verbatim.
2. Exact dyadic series identity for every `t > 0`:
   `HasSum (fun j => 1/t - 1/(2^j (e^{t/2^j} - 1))) (dyadicS t)`.
3. Exact functional equation and its `n`-step iteration for every `t > 0`:
   `2 dyadicS (2t) - dyadicS t = 1/t - 2/(e^{2t} - 1)`, and
   `2^n dyadicS (2^n t) - dyadicS t = n/t - ∑_{j=0}^{n-1} 2^{j+1}/(e^{2^{j+1} t} - 1)`.
4. Exact 2-adic partial-fraction series for every `t > 0` (via the Mittag-Leffler expansion
   of `π cot(π x)`):
   `HasSum (fun r => 2t (padicValNat 2 (r + 1) + 1) / (t^2 + 4π^2 (r + 1)^2)) (1 - dyadicS t)`.
5. Exact `t → 0⁺` limit and right derivative at `0`:
   `dyadicS t → 1` and `(dyadicS t - 1) / t → -1/9` as `t → 0⁺`.
6. Exact Mellin transform for every real `0 < s < 1`: `t ↦ dyadicS t * t^(s - 1)` is
   integrable on `(0, ∞)` and there exists `η : ℝ` with
   `∑_{n=0}^{N-1} (-1)^n / (n + 1)^s → η` (the Dirichlet eta value `(1 - 2^(1 - s)) ζ(s)`)
   such that `∫_0^∞ dyadicS t * t^(s - 1) dt = (2^(s - 1) / (1 - 2^(s - 1))^2) * Γ(s) * η`.

Not covered: closed-form evaluation of `ζ(1 + 2ipπ / log 2)` in terms of `Γ` values and the
meromorphic continuation of the Mellin transform to the line `Re s = 1`.

Credit: @yhay81
-/

namespace OMA.S_mo_292095_c2

/-- The series `S(t) = ∑_{k=1}^∞ (k / 2^k) / (e^{t/2^k} + 1)`. -/
noncomputable def dyadicS (t : ℝ) : ℝ :=
  ∑' k : ℕ, (((k : ℝ) + 1) / (2 : ℝ) ^ (k + 1)) * (1 / (Real.exp (t / 2 ^ (k + 1)) + 1))

theorem main :
    (∀ t : ℝ, t ≠ 0 → ∀ n : ℕ,
      ∑ k ∈ Finset.range n, (1 / (2 : ℝ) ^ (k + 1)) * (1 / (Real.exp (t / 2 ^ (k + 1)) + 1)) =
        (1 / (2 : ℝ) ^ n) * (1 / (Real.exp (t / 2 ^ n) - 1)) - 1 / (Real.exp t - 1)) ∧
    (∀ t : ℝ, 0 < t →
      HasSum (fun k : ℕ => (1 / (2 : ℝ) ^ (k + 1)) * (1 / (Real.exp (t / 2 ^ (k + 1)) + 1)))
        (1 / t - 1 / (Real.exp t - 1))) ∧
    (∀ t : ℝ, 0 < t →
      HasSum (fun j : ℕ => 1 / t - 1 / ((2 : ℝ) ^ j * (Real.exp (t / 2 ^ j) - 1)))
        (dyadicS t)) ∧
    (∀ t : ℝ, 0 < t →
      2 * dyadicS (2 * t) - dyadicS t = 1 / t - 2 / (Real.exp (2 * t) - 1) ∧
      ∀ n : ℕ,
        (2 : ℝ) ^ n * dyadicS ((2 : ℝ) ^ n * t) - dyadicS t =
          (n : ℝ) / t - ∑ j ∈ Finset.range n, (2 : ℝ) ^ (j + 1) / (Real.exp ((2 : ℝ) ^ (j + 1) * t) - 1)) ∧
    (∀ t : ℝ, 0 < t →
      HasSum (fun r : ℕ =>
        (2 * t * ((padicValNat 2 (r + 1) : ℝ) + 1)) /
          (t ^ 2 + 4 * Real.pi ^ 2 * ((r : ℝ) + 1) ^ 2))
        (1 - dyadicS t)) ∧
    (Filter.Tendsto dyadicS (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
      Filter.Tendsto (fun t : ℝ => (dyadicS t - 1) / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1 / 9))) ∧
    (∀ s : ℝ, 0 < s → s < 1 →
      MeasureTheory.IntegrableOn (fun t : ℝ => dyadicS t * t ^ (s - 1)) (Set.Ioi 0) ∧
      ∃ η : ℝ,
        Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ s)
          Filter.atTop (nhds η) ∧
        (∫ t in Set.Ioi (0 : ℝ), dyadicS t * t ^ (s - 1)) =
          ((2 : ℝ) ^ (s - 1) / (1 - (2 : ℝ) ^ (s - 1)) ^ 2) * Real.Gamma s * η) := by
  sorry

end OMA.S_mo_292095_c2
