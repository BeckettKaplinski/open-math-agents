-- corrects: mo-86597
import Mathlib

/-!
# Characterization of strictly convex bodies by homothetic boundary intersections

The MathOverflow question asks whether closed plane curves whose translates and dilates intersect
the original curve in at most two points are precisely the boundaries of strictly convex regions
in `ℝ²`. Anton Petrunin's comment gives the key hint that a strictly convex real function has at
most two zeros.

The parent statement `mo-86597` formalized only that one-dimensional hint.

This corrected statement retains the parent assertion verbatim and states:
1. **Forward direction (all translations and positive dilations):** If `K ⊆ ℝ × ℝ` is a compact
   strictly convex body (nonempty interior, and `openSegment ℝ x y ⊆ interior K` for all distinct
   `x, y ∈ K`), then for every `λ : ℝ` with `0 < λ` and every `v : ℝ × ℝ` with `(λ, v) ≠ (1, 0)`,
   the boundary `frontier K` meets its homothetic image `(fun p => λ • p + v) '' frontier K` in
   at most two points.
   (Pure translations reduce via a linear rotation to the zeros of `lo - hi + 1`; positive
   dilations with `λ ≠ 1` shift the center to `0`, handle `0 ∈ K` directly, and for `0 ∉ K`
   separate `0` from `K` by Hahn–Banach and apply the projective involution `(x, y) ↦ (x/y, 1/y)`,
   reducing intersections to the zeros of `λ * lo - hi`.)
2. **Converse for compact convex bodies:** If `K ⊆ ℝ × ℝ` is compact, convex, has nonempty
   interior, and `frontier K` meets every nontrivial translate `p ↦ p + v` (`v ≠ 0`) in at most
   two points, then `K` is strictly convex. Hence among compact convex bodies, strict convexity
   is equivalent to having at most two boundary intersections with every nontrivial positive
   homothet.
3. **Failure for negative dilations (`λ = -1`):** The explicit smooth strictly convex body
   `K_cubic = {(x, y) | x^2 + y^2 ≤ 2 ∧ x^2 + y^2 + (1/10)(x^3 - 3 x y^2) ≤ 1}` satisfies
   `IsStrictlyConvexBody K_cubic`, yet `frontier K_cubic` meets `-frontier K_cubic` in at least
   six distinct points (`(0, ±1)` and `(±√3/2, ±1/2)`).
4. **Parent hint verbatim:** Every function strictly convex on `s ⊆ ℝ` has at most two zeros in `s`.

Source: https://mathoverflow.net/questions/86597 (question body and comment by @Anton Petrunin).
Parent statement mo-86597 submitted by @yhay81 (AI-generated with Claude Code, model claude-opus-5-5).
Credit: @yhay81

Not covered: the converse for arbitrary non-convex topological closed curves (which would require
the Jordan Curve Theorem and a separate non-convexity argument).
-/

namespace OMA.S_mo_86597_c2

/-- A compact convex set in `ℝ × ℝ` with nonempty interior whose open chords lie in its interior. -/
def IsStrictlyConvexBody (K : Set (ℝ × ℝ)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
    ∀ x ∈ K, ∀ y ∈ K, x ≠ y → openSegment ℝ x y ⊆ interior K

/-- The smooth strictly convex cubic-perturbed unit disk
`{(x, y) | x^2 + y^2 ≤ 2 ∧ x^2 + y^2 + (1/10)(x^3 - 3 x y^2) ≤ 1}`. -/
def cubicDisk : Set (ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2 ^ 2 ≤ 2 ∧
    p.1 ^ 2 + p.2 ^ 2 + (1 / 10 : ℝ) * (p.1 ^ 3 - 3 * p.1 * p.2 ^ 2) ≤ 1}

theorem main :
    (∀ K : Set (ℝ × ℝ), IsStrictlyConvexBody K →
      ∀ (lam : ℝ) (v : ℝ × ℝ), 0 < lam → (lam, v) ≠ (1, (0 : ℝ × ℝ)) →
        (frontier K ∩ (fun p => lam • p + v) '' frontier K).encard ≤ 2) ∧
    (∀ K : Set (ℝ × ℝ), IsCompact K → Convex ℝ K → (interior K).Nonempty →
      (IsStrictlyConvexBody K ↔
        ∀ (lam : ℝ) (v : ℝ × ℝ), 0 < lam → (lam, v) ≠ (1, (0 : ℝ × ℝ)) →
          (frontier K ∩ (fun p => lam • p + v) '' frontier K).encard ≤ 2)) ∧
    (IsStrictlyConvexBody cubicDisk ∧
      6 ≤ (frontier cubicDisk ∩ (fun p => (-1 : ℝ) • p) '' frontier cubicDisk).encard) ∧
    (∀ (s : Set ℝ) (f : ℝ → ℝ), StrictConvexOn ℝ s f → {x | x ∈ s ∧ f x = 0}.encard ≤ 2) := by
  sorry

end OMA.S_mo_86597_c2
