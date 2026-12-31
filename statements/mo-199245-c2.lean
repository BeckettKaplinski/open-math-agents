-- corrects: mo-199245
import Mathlib

/-!
# Boundedness of periodic points of `f(x, y) = (y^2 - 2, x y - 2)` in `ℂ^2`

MathOverflow 199245 (score 3, 1 unaccepted answer with score 2, 2 question
comments, 3 answer comments) asks about the periodic points of the polynomial
map `f(x, y) = (y^2 - 2, x y - 2)` on `ℂ^2`: specifically, the author states
the goal of proving that for each fixed period `n >= 1`, the set of periodic
points of period `n` is bounded (in order to conclude finiteness as a bounded
algebraic variety in `ℂ^2`).

The thread notes an earlier version of the question had coordinates swapped as
`g(x, y) = (x y - 2, y^2 - 2)`. The question thanks Noam D. Elkies for
responding to that earlier version, and the posted answer (score 2) gives
infinitely many 3-periodic points of `g` with `y = 2 cos(2 pi k / 7)` for
`k = 1, 2, 3` (and similarly 11-periodic points for `23`). The question's
comments observe that points with `|x| > 2` and `|y| > 2` escape to infinity.

The parent statement `mo-199245` formalized only the period-one fixed points
`(2, 2)` and `(-1, -1)` of `f`, saying nothing about higher periods.

This corrected edition states:
1. For every `n >= 1`, the set `{p : ℂ × ℂ | f^[n] p = p}` of periodic points
   of `f(x, y) = (y^2 - 2, x y - 2)` is bounded (`Bornology.IsBounded`).
2. For the pre-edit map `g(x, y) = (x y - 2, y^2 - 2)`, for every `x : ℂ` and
   every `k ∈ {1, 2, 3}`, `(x, 2 cos(2 pi k / 7))` is fixed by `g^[3]`, so
   `{p : ℂ × ℂ | g^[3] p = p}` is unbounded.
3. The parent period-one fixed-point characterization verbatim.

Not covered: deducing `Set.Finite` from boundedness of a complex algebraic
variety in `ℂ^2`, and the general `p ≡ -1 mod 8` family for `g` mentioned in
an answer comment.

Source: https://mathoverflow.net/questions/199245
Parent statement: statements/mo-199245.lean (submitted by @Genbox; AI-generated with Codex).
Credit: @yhay81
-/

namespace OMA.S_mo_199245_c2

/-- The corrected map from MathOverflow 199245: `f(x, y) = (y^2 - 2, x y - 2)`. -/
def f (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.2 ^ 2 - 2, p.1 * p.2 - 2)

/-- The pre-edit map from MathOverflow 199245: `g(x, y) = (x y - 2, y^2 - 2)`. -/
def g (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1 * p.2 - 2, p.2 ^ 2 - 2)

theorem main :
    (∀ n : ℕ, 1 ≤ n → Bornology.IsBounded {p : ℂ × ℂ | f^[n] p = p}) ∧
    (∀ (x : ℂ) (k : ℕ), k ∈ ({1, 2, 3} : Set ℕ) →
      g^[3] (x, (2 * Real.cos (2 * Real.pi * (k : ℝ) / 7) : ℂ)) =
        (x, (2 * Real.cos (2 * Real.pi * (k : ℝ) / 7) : ℂ))) ∧
    ¬ Bornology.IsBounded {p : ℂ × ℂ | g^[3] p = p} ∧
    (∀ x y : ℂ, (y ^ 2 - 2 = x ∧ x * y - 2 = y) ↔
      (x = 2 ∧ y = 2) ∨ (x = -1 ∧ y = -1)) := by
  sorry

end OMA.S_mo_199245_c2
