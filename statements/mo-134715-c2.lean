-- corrects: mo-134715
import Mathlib

/-!
# Necessary and sufficient conditions for integral roots of the Lloyd polynomial

This is a corrected edition of `mo-134715`.

Source: https://mathoverflow.net/questions/134715
Parent formalization: `statements/mo-134715.lean` (AI-generated with Claude Code, model
`claude-sonnet-5-5`, submitted by `@Genbox`).
Thread status: question (score 8, 0 answers, 0 comments).

For a `t`-error correcting code of length `n` over `F_q`, the Lloyd polynomial is
`L_t(n, x) = ∑_{j=0}^t (-1)^j C(x - 1, j) C(n - x, t - j) (q - 1)^(t - j)`.
MathOverflow question 134715 asks what necessary or sufficient conditions are known for
`L_t(n, x)` to have only integral roots. The parent statement (flagged on 2026-12-01) states
only the remarked special case `q = 2, t = 2` (`∃ x : ℤ, L_2(n, x) = 0 ↔ ∃ l, n = l² + 1`).

This corrected edition keeps the parent definition `lloyd` verbatim, defines the matching
rational polynomial `lloydPoly` (whose leading coefficient is `(-q)^t / t!`), defines
`HasOnlyIntRoots t n q` to mean that `lloydPoly t n q` splits completely over `ℤ` (all `t`
roots counted with multiplicity are integers), and states:
1. Consistency: for all `t n q : ℕ` and `x : ℤ`, `(lloydPoly t n q).eval (x : ℚ) = lloyd t n q x`.
2. General necessary conditions for all `t ≥ 1, q ≥ 2, n : ℕ`: if `HasOnlyIntRoots t n q`,
   then:
   - (Vieta sum of roots) `(2 * q : ℤ) ∣ t * (2 * (q - 1) * n - (q - 2) * t + q)`,
   - (evaluation at `x = 1`) `(q : ℤ)^t ∣ ∏_{i=0}^{t-1} (n - 1 - i)`,
   - (integer evaluation) for every `m : ℤ`, `(q : ℤ)^t ∣ t! * lloyd t n q m`.
3. Binary (`q = 2`) reflection symmetry `lloydPoly t n 2` under `x ↦ n + 1 - x` gives factor
   `(-1)^t`; in particular, for odd `t`, `x = (n + 1)/2` is always a rational root, and
   `HasOnlyIntRoots t n 2` forces `Odd n`.
4. Exact iff characterization for `t = 1` and all `q ≥ 2, n : ℕ`:
   `HasOnlyIntRoots 1 n q ↔ (q : ℤ) ∣ (n : ℤ) - 1`.
5. Exact iff characterization for `t = 2` and all `q ≥ 2, n : ℕ`:
   `HasOnlyIntRoots 2 n q ↔ ∃ s : ℤ, s^2 = 4(q-1)(n-1) + (q-2)^2 ∧`
   `2q ∣ (2(q-1)n + 4 - q + s) ∧ 2q ∣ (2(q-1)n + 4 - q - s)`.
6. Exact iff characterization for `t = 3, q = 2` and all `n : ℕ`:
   `HasOnlyIntRoots 3 n 2 ↔ Odd n ∧ ∃ m : ℤ, m^2 = 3 * n - 5`
   (recovering the binary Golay length `n = 23` with roots `8, 12, 16`).
7. Exact iff characterization for `t = 4, q = 2` and all `n : ℕ`:
   `HasOnlyIntRoots 4 n 2 ↔ ∃ u v : ℤ, u^2 + v^2 = 2 * (3 * n - 7) ∧ u^2 * v^2 = 3 * (n - 1) * (n - 3)`.
8. The parent `q = 2, t = 2` statement verbatim.

Not covered: complete iff characterizations for `t ≥ 3, q ≥ 3` or `t ≥ 5, q = 2`, the
non-existence theorems for nontrivial perfect codes (van Lint / Tietäväinen), and
distinctness or location of roots in `{1, ..., n}`.

Credit: @yhay81
-/

open Polynomial

namespace OMA.S_mo_134715_c2

/-- The Lloyd polynomial `L_t(n,x)` evaluated at an integer `x` (verbatim from `mo-134715`). -/
def lloyd (t n q : ℕ) (x : ℤ) : ℤ :=
  ∑ j ∈ Finset.range (t + 1),
    (-1) ^ j * Ring.choose (x - 1) j * Ring.choose ((n : ℤ) - x) (t - j) * ((q : ℤ) - 1) ^ (t - j)

/-- The Lloyd polynomial `L_t(n, X)` as a polynomial in `ℚ[X]`. -/
noncomputable def lloydPoly (t n q : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.range (t + 1),
    C (((-1 : ℚ) ^ j) * (((q : ℚ) - 1) ^ (t - j)) /
        ((j.factorial * (t - j).factorial : ℕ) : ℚ)) *
      (∏ a ∈ Finset.range j, (X - C (1 + (a : ℚ)))) *
      (∏ b ∈ Finset.range (t - j), (C ((n : ℚ) - (b : ℚ)) - X))

/-- `lloydPoly t n q` has only integral roots (all `t` roots counted with multiplicity lie in `ℤ`). -/
def HasOnlyIntRoots (t n q : ℕ) : Prop :=
  ∃ rs : Multiset ℤ, rs.card = t ∧
    lloydPoly t n q =
      C (((-(q : ℚ)) ^ t) / (t.factorial : ℚ)) *
        (rs.map (fun r : ℤ => X - C (r : ℚ))).prod

theorem main :
    (∀ (t n q : ℕ) (x : ℤ), (lloydPoly t n q).eval (x : ℚ) = (lloyd t n q x : ℚ)) ∧
    (∀ (t n q : ℕ), 1 ≤ t → 2 ≤ q → HasOnlyIntRoots t n q →
      (2 * (q : ℤ)) ∣ (t : ℤ) * (2 * ((q : ℤ) - 1) * (n : ℤ) - ((q : ℤ) - 2) * (t : ℤ) + (q : ℤ)) ∧
      ((q : ℤ) ^ t) ∣ (∏ i ∈ Finset.range t, ((n : ℤ) - 1 - (i : ℤ))) ∧
      (∀ m : ℤ, ((q : ℤ) ^ t) ∣ ((t.factorial : ℤ) * lloyd t n q m))) ∧
    (∀ (t n : ℕ),
      (lloydPoly t n 2).comp (C ((n : ℚ) + 1) - X) = C ((-1 : ℚ) ^ t) * lloydPoly t n 2) ∧
    (∀ (t n : ℕ), Odd t →
      (lloydPoly t n 2).eval (((n : ℚ) + 1) / 2) = 0 ∧
      (HasOnlyIntRoots t n 2 → Odd n)) ∧
    (∀ (q n : ℕ), 2 ≤ q →
      (HasOnlyIntRoots 1 n q ↔ (q : ℤ) ∣ (n : ℤ) - 1)) ∧
    (∀ (q n : ℕ), 2 ≤ q →
      (HasOnlyIntRoots 2 n q ↔
        ∃ s : ℤ, s ^ 2 = 4 * ((q : ℤ) - 1) * ((n : ℤ) - 1) + ((q : ℤ) - 2) ^ 2 ∧
          (2 * (q : ℤ)) ∣ (2 * ((q : ℤ) - 1) * (n : ℤ) + 4 - (q : ℤ) + s) ∧
          (2 * (q : ℤ)) ∣ (2 * ((q : ℤ) - 1) * (n : ℤ) + 4 - (q : ℤ) - s))) ∧
    (∀ n : ℕ,
      (HasOnlyIntRoots 3 n 2 ↔ Odd n ∧ ∃ m : ℤ, m ^ 2 = 3 * (n : ℤ) - 5)) ∧
    (∀ n : ℕ,
      (HasOnlyIntRoots 4 n 2 ↔
        ∃ u v : ℤ, u ^ 2 + v ^ 2 = 2 * (3 * (n : ℤ) - 7) ∧
          u ^ 2 * v ^ 2 = 3 * ((n : ℤ) - 1) * ((n : ℤ) - 3))) ∧
    (∀ n : ℕ, (∃ x : ℤ, lloyd 2 n 2 x = 0) ↔ ∃ l : ℕ, n = l ^ 2 + 1) := by
  sorry

end OMA.S_mo_134715_c2
