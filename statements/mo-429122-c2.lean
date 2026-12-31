-- corrects: mo-429122
import Mathlib

/-!
# Is a surjective map with positive partial derivatives and non-zero Jacobian injective?

Source: https://mathoverflow.net/questions/429122 (jokersobak, 2022): "Injectiveness of a monotonic
surjective mapping ℝⁿ → ℝⁿ with det J ≠ 0".
Credit: @Qnia28 (correcting `mo-429122` by @Genbox).

Let `F : ℝⁿ → ℝⁿ` be a surjective `C¹` map with `∂F_i/∂x_j > 0` for all `i, j` and `det J ≠ 0`
everywhere. The question asks whether `F` must have an inverse, and whether there are general results.
For `n = 2` it sketches, by a picture of the level curves, why two solutions of `F(x) = y` cannot exist.

## What changed relative to `mo-429122`

The parent states only the case `n = 1`, where the claim is the strict monotonicity of a function with
positive derivative. Here the question is stated for every `n`, together with its answer: the
implication holds exactly for `n ≤ 2`. So for each `n ≥ 3` there is a map with all the required
properties that is not injective.

## What is known

* For `n = 2` injectivity is due to D. Gale and H. Nikaido, "The Jacobian matrix and global univalence
  of mappings", Math. Annalen 159 (1965), 81-93: after exchanging the two components if `det J < 0`,
  the Jacobian matrices are P-matrices. Surjectivity is not needed. The proof given here is another
  one: it looks at the extrema of the second component on a level curve of the first.
* The same paper asks whether a non-zero Jacobian and non-negative entries suffice in general, and
  T. Parthasarathy, "On Global Univalence Theorems" (Lecture Notes in Math. 977, 1983), lists that
  question for maps on a rectangular region of `ℝ³` as unanswered. The maps for `n ≥ 3` found here
  answer it in the negative, even for positive entries and a surjective map on all of `ℝⁿ`. I found
  no earlier counterexample, but the literature was searched only online, both sources were read only
  through summaries, and a later answer that I missed is possible.
* The related question with all principal minors non-zero is not touched: here they change sign.
* The post had no answer in the copy available to me.

## Conventions

`ℝⁿ` is `Fin n → ℝ`, the partial derivative `∂F_i/∂x_j` at `x` is the `i`-th coordinate of the
derivative `fderiv ℝ F x` applied to the `j`-th basis vector, and `C¹` is `ContDiff ℝ 1`. A bijective `F`
of this kind has a `C¹` inverse by the inverse function theorem, so the question is one of injectivity.
-/

namespace OMA.S_mo_429122_c2

/-- The Jacobian matrix `(∂F_i/∂x_j)` of `F` at `x`. -/
noncomputable def jacobian {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => fderiv ℝ F x (Pi.single j 1) i

/-- The hypotheses of the question. -/
structure Admissible {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) : Prop where
  contDiff : ContDiff ℝ 1 F
  surjective : Function.Surjective F
  partial_pos : ∀ x i j, 0 < jacobian F x i j
  det_ne_zero : ∀ x, (jacobian F x).det ≠ 0

theorem main : ∀ n : ℕ,
    (∀ F : (Fin n → ℝ) → (Fin n → ℝ), Admissible F → Function.Injective F) ↔ n ≤ 2 := by
  sorry

end OMA.S_mo_429122_c2
