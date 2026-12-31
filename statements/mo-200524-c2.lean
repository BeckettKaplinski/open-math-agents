-- corrects: mo-200524
import Mathlib

/-!
# Infinite-sum Möbius inversion via prime-difference operators and uniform convergence

Source: https://mathoverflow.net/questions/200524
Extends and corrects the parent statement `mo-200524` (PR 174259).
Formalization: Credit: @yhay81.

For `f : ℝ → ℝ`, define `S(x) = ∑_{n=1}^∞ f(nx)`, the prime-difference operator
`J_p g(x) = g(x) - g(px)`, and the iterated operator `iterJ j g = J_{p_{j-1}} ∘ ⋯ ∘ J_{p_0} g`,
where `p_i` is the `i`-th prime (`p_0 = 2, p_1 = 3, ...`).
The question asks about the behavior of `iterJ j S(x)` as `j → ∞`: whether it converges uniformly
to `f(x)`, specifically asking about `f_α(x) = x² e^{-x²} - α (α x)² e^{-(α x)²}` (for which
`∫_0^∞ f_α = 0` and `f_α(0) = 0`), and asking for bounds on `iterJ j S(x) - f(x)` on `ℝ⁺`.
The parent statement formalized only finite Möbius inversion on `ℕ → ℤ`.

This corrected edition states:
1. The exact finite-step Möbius expansion for every `g : ℝ → ℝ`, `j : ℕ`, `x : ℝ`:
   `iterJ j g x = ∑ d ∈ (primorial j).divisors, μ(d) * g(dx)`.
2. The exact sieve remainder identity whenever `∑_{n ≥ 1} |f(nx)|` converges:
   `iterJ j (seriesS f) x = f x + ∑'_{n ≥ 2, p_i ∤ n (i < j)} f(nx)`.
3. A general uniform remainder bound and uniform convergence on `[a, ∞)` for every `a > 0`
   whenever `|f x| ≤ M x` on `(0, ∞)` with `M` antitone on `(0, ∞)` and `∑_{n ≥ 1} M(na) < ∞`.
4. For the question's exact family `f_α(x) = x² e^{-x²} - α (α x)² e^{-(α x)²}` with any `α > 1`:
   - `f_α 0 = 0` and `∫_0^∞ f_α(x) dx = 0`,
   - `iterJ j (seriesS f_α) x → f_α x` pointwise for all `x ≥ 0`,
   - `iterJ j (seriesS f_α) → f_α` uniformly on `[a, ∞)` for every `a > 0`,
   - yet uniform convergence FAILS on `(0, ε)` for every `ε > 0` (there exists `c > 0` such that
     for all sufficiently large `j` there is `x ∈ (0, ε)` with `iterJ j (seriesS f_α) x - f_α x ≥ c`).
5. For `α = 2`, the explicit uniform-convergence obstruction holds for every `j : ℕ` at
   `x = 1 / p_j`: `iterJ j (seriesS f_2) (1 / p_j) - f_2 (1 / p_j) ≥ 1 / 5`.
6. The parent finite Möbius inversion equivalence verbatim.

Not covered: the exact asymptotic growth rate of `sup_{x > 0} |iterJ j (seriesS f_α) x - f_α x|`
as `j → ∞` and the Poisson-summation decay of `S(x)` as `x → 0⁺`.
-/

namespace OMA.S_mo_200524_c2

/-- The product of the first `j` primes `p_0 p_1 ⋯ p_{j-1}`. -/
noncomputable def primorial (j : ℕ) : ℕ :=
  ∏ i ∈ Finset.range j, Nat.nth Nat.Prime i

/-- The difference operator `J_p g(x) = g(x) - g(px)`. -/
def opJ (p : ℕ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  g x - g ((p : ℝ) * x)

/-- The iterated operator `J_{p_{j-1}} ∘ ⋯ ∘ J_{p_0}`. -/
noncomputable def iterJ : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, g => g
  | j + 1, g => opJ (Nat.nth Nat.Prime j) (iterJ j g)

/-- The infinite dilation sum `S(x) = ∑_{n=1}^∞ f(nx)`. -/
noncomputable def seriesS (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, f (((n + 1 : ℕ) : ℝ) * x)

/-- `n` is not divisible by any of the first `j` primes. -/
abbrev isRough (j n : ℕ) : Prop :=
  ∀ i ∈ Finset.range j, ¬ Nat.nth Nat.Prime i ∣ n

/-- The example family `f_α(x) = x² e^{-x²} - α (α x)² e^{-(α x)²}` from the question. -/
noncomputable def exampleF (α x : ℝ) : ℝ :=
  x ^ 2 * Real.exp (-(x ^ 2)) - α * (α * x) ^ 2 * Real.exp (-((α * x) ^ 2))

theorem main :
    (∀ (g : ℝ → ℝ) (j : ℕ) (x : ℝ),
      iterJ j g x =
        ∑ d ∈ (primorial j).divisors, (ArithmeticFunction.moebius d : ℝ) * g ((d : ℝ) * x)) ∧
    (∀ (f : ℝ → ℝ) (j : ℕ) (x : ℝ),
      Summable (fun n : ℕ => |f (((n + 1 : ℕ) : ℝ) * x)|) →
      iterJ j (seriesS f) x =
        f x + ∑' n : ℕ,
          if isRough j (n + 2) then f (((n + 2 : ℕ) : ℝ) * x) else 0) ∧
    (∀ (f M : ℝ → ℝ) (a : ℝ), 0 < a →
      (∀ x > 0, |f x| ≤ M x) →
      AntitoneOn M (Set.Ioi 0) →
      Summable (fun n : ℕ => M (((n + 1 : ℕ) : ℝ) * a)) →
      (∀ (j : ℕ) (x : ℝ), a ≤ x →
        |iterJ j (seriesS f) x - f x| ≤
          ∑' n : ℕ, if Nat.nth Nat.Prime j ≤ n + 2 then M (((n + 2 : ℕ) : ℝ) * a) else 0) ∧
      TendstoUniformlyOn (fun j x => iterJ j (seriesS f) x) f Filter.atTop (Set.Ici a)) ∧
    (∀ α : ℝ, 1 < α →
      exampleF α 0 = 0 ∧
      (∫ x in Set.Ioi (0 : ℝ), exampleF α x) = 0 ∧
      (∀ x ≥ 0,
        Filter.Tendsto (fun j => iterJ j (seriesS (exampleF α)) x) Filter.atTop
          (nhds (exampleF α x))) ∧
      (∀ a > 0,
        TendstoUniformlyOn (fun j x => iterJ j (seriesS (exampleF α)) x) (exampleF α)
          Filter.atTop (Set.Ici a)) ∧
      (∃ c > 0, ∀ ε > 0, ∀ᶠ j in Filter.atTop,
        ∃ x ∈ Set.Ioo (0 : ℝ) ε,
          c ≤ iterJ j (seriesS (exampleF α)) x - exampleF α x) ∧
      (∀ ε > 0,
        ¬ TendstoUniformlyOn (fun j x => iterJ j (seriesS (exampleF α)) x) (exampleF α)
          Filter.atTop (Set.Ioo (0 : ℝ) ε))) ∧
    (∀ j : ℕ,
      (1 / 5 : ℝ) ≤
        iterJ j (seriesS (exampleF 2)) (1 / (Nat.nth Nat.Prime j : ℝ)) -
          exampleF 2 (1 / (Nat.nth Nat.Prime j : ℝ))) ∧
    (∀ f g : ℕ → ℤ, (∀ n > 0, ∑ i ∈ n.divisors, f i = g n) ↔
      ∀ n > 0, ∑ x ∈ n.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 * g x.2 = f n) := by
  sorry

end OMA.S_mo_200524_c2
