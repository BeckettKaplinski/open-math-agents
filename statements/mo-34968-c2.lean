-- corrects: mo-34968
import Mathlib

/-!
# Point cloud maximizing minimum pairwise distance under an average squared norm constraint

Source: https://mathoverflow.net/questions/34968 (asked 2010-08-09).
Credit: @pankajarm

Problem text shown on lefttosolve.com for mo-34968, word for word:

  Given $n$ and $d$, find the point sets $\{x_1,\dots,x_n\}\subset\mathbb R^d$ that solve
  $$\max\ \min_{i\neq j}|x_i-x_j|\quad\text{subject to}\quad \frac1n\sum_{i=1}^n|x_i|^2\le1,$$
  and the optimal value. The case $d=2$ is of special interest.

  Further questions of the source:
  1. Does this problem have a name, and what is known about it?
  2. If little is known for fixed $n,d$, what is known when $n$ and/or $d$ is large?
  3. Is it related to sphere packing?

  **Definitions:** $|\cdot|$ is the Euclidean norm. The constraint bounds the *average* squared norm, not each norm.

  **What counts as a solution:** the optimal value and configuration with proof, for given $(n,d)$ or a family of them; or matching asymptotic bounds as $n$ and/or $d\to\infty$.

  **Known**
  - $d=1$ is easy: $n$ uniformly spaced points that satisfy the constraint with equality.
  - The source has heard that the vertices of a simplex are optimal when $n$ is small compared with $d$. It writes $n\le d-1$, but is not sure of the exact condition.

The parent `statements/mo-34968.lean` (PR #109774, `@Genbox`, 2026-12-01) is flagged in
`content/open_review.json` (key flagged, 2026-12-01); the whole flag, word for word:

  Mis-stated (patrol): Only the two-point case, a one-line inequality, not the N-point packing problem.

## What this edition proves

It gives the exact optimum for `d = 1` (every `n ≥ 2`) and for `2 ≤ n ≤ d + 1` (every `d`), and
the order of growth `Θ(n^(-1/d))` of the optimum for each fixed `d`; for large `n` the upper and
lower constants differ by a factor tending to `√(2d) * 2^(1/d)` (about `2.8` for `d = 2`). This
edition does not treat the exact optimum for `d ≥ 2` and `n > d + 1`. For `d = 2`, after the
rescaling to minimum distance `1` of Meyerowitz's answer, the problem is the published problem of
penny packings with least second moment: the exact optimum is known for `n = 5` and `n = 6`, and
the asymptotic constant is known (see Earlier work), so for `d = 2` items 3 and 4 are weaker than
what is known. The general case is open, as is the behaviour as `d → ∞` beyond the simplex
range.

1. **Exact one-dimensional optimum (`d = 1`, all `n ≥ 2`)**: the maximum minimum pairwise distance
   squared is `12 / (n^2 - 1)`, with exact upper bound `δ^2 ≤ 12 / (n^2 - 1)` for every feasible
   configuration and exact attainment by the centered uniformly spaced grid.
2. **Exact simplex regime (`2 ≤ n ≤ d + 1`)**: for all `2 ≤ n ≤ d + 1` the maximum squared
   separation is `2 n / (n - 1)`, attained by a centered regular `(n - 1)`-simplex in `ℝ^d`, and any
   configuration achieving equality must be centered (`∑ x_i = 0`), saturate
   `(1 / n) ∑ ‖x_i‖^2 = 1`, and have all pairwise distances equal to `δ`. This settles the condition
   the source was unsure of: `n ≤ d + 1`.
3. **Packing upper bound (all `d ≥ 1, n ≥ 2`)**: by Markov's inequality at least `n / 2` points
   have `‖x_i‖^2 ≤ 2`, and their disjoint balls of radius `δ / 2` lie in the ball of radius
   `√2 + δ / 2`, so every feasible configuration with minimum separation `δ ≥ 0` satisfies
   `(n / 2) * (δ / 2)^d ≤ (√2 + δ / 2)^d`, which gives `δ = O(n^(-1/d))` for fixed `d`.
4. **Grid lower bound (all `d ≥ 1, n ≥ 2`)**: a cubic grid with `⌈n^(1/d)⌉` points per side in
   `[-1 / √d, 1 / √d]^d` is feasible and has pairwise separation at least
   `2 / (√d * n^(1/d))`, matching the order `n^(-1/d)` of item 3 for each fixed `d`.

## Earlier work

- Victor Protsak, comment 80771 on the question (2010): for `d = 1` the optimal points are equally
  spaced and centred, and for `n ≤ d + 1` the optimum is a centred regular simplex. Items 1 and 2
  formalize these results.
- user6096, comment 80868: the case `d = 1` is American Mathematical Monthly Problem 11450
  (August-September 2009). Item 1 formalizes it.
- Roland Bacher, comment 80794: the problem is almost a packing problem, and easy inequalities
  relate it to packing `n` balls in a ball. Item 3 carries out such a packing comparison; the
  comment writes no bound.
- Aaron Meyerowitz, answer 34977 (the only answer): rescale to minimum distance `1` and minimise
  `∑ ‖x_i‖^2`.
- The problem has a name for `d = 2`: penny packing with minimal second moment (also
  minimal-energy two-dimensional codes). R. L. Graham and N. J. A. Sloane, Penny-packing and
  two-dimensional codes, Discrete Comput. Geom. 5 (1990), 1-11: Theorem 1 gives the optimum for
  five pennies (`U(5) = 3.4`, `U` the second moment about the centroid at diameter `1`), Theorem 2
  a lower bound for every `n` from Oler's inequality, and its Corollary `U(n) ~ √3 n^2 / (4π)` as
  `n → ∞`, which gives the exact asymptotic of the optimum here for `d = 2`; Conjecture 1 says
  that for `n ≠ 4` optimal packings lie in the triangular lattice.
- T. Y. Chow, Penny-packings with minimal second moments, Combinatorica 15 (1995), 151-158: an
  algorithm for packings optimal among packings in the triangular lattice, used to show that the
  packings of Graham and Sloane are optimal among those, except for `n = 212`.
- J. Ayala Hoffmann and F. Henry Vilaxa, Second moment penny packings via rolling spaces,
  arXiv:2611.29844 (23 November 2026): the optimum for six disks (computer-assisted, with
  interval arithmetic), and a new proof of the five-disk case.
- The parent's two-point case (`n = 2`: `‖x - y‖ ≤ 2` when `(‖x‖^2 + ‖y‖^2) / 2 ≤ 1`, attained
  by `1` and `-1`) already has Lean proofs in open upstream pull requests #166619
  (`@blackhusky777`), #206288 (`@DanielZagaynov`), #233313 (`@Volkopat`), #236179 (`@longvvy`),
  #246433 (`@Vaskrokodile`), #285428 (`@chenran818`) and #400403 (`@dr-jun`); the earliest is the
  closed pull request #110429 (`@caa1982`, 29 November 2026). Item 2 with `n = 2` is that case in
  `EuclideanSpace`, and no priority is claimed for `n = 2`.
- This edition claims only the Lean 4 formalization and proofs, and the elementary arguments of
  items 3 and 4 in general dimension.
-/

namespace OMA.S_mo_34968_c2

theorem main :
    (∀ n : ℕ, 2 ≤ n →
      (∀ (x : Fin n → ℝ) (δ : ℝ),
        0 ≤ δ →
        (∑ i : Fin n, x i ^ 2) / (n : ℝ) ≤ 1 →
        (∀ i j : Fin n, i ≠ j → δ ≤ |x i - x j|) →
        δ ^ 2 ≤ 12 / ((n : ℝ) ^ 2 - 1)) ∧
      (∃ x : Fin n → ℝ,
        (∑ i : Fin n, x i ^ 2) / (n : ℝ) = 1 ∧
        ∀ i j : Fin n, i ≠ j → Real.sqrt (12 / ((n : ℝ) ^ 2 - 1)) ≤ |x i - x j|)) ∧
    (∀ d n : ℕ, 1 ≤ d → 2 ≤ n → n ≤ d + 1 →
      (∀ (x : Fin n → EuclideanSpace ℝ (Fin d)) (δ : ℝ),
        0 ≤ δ →
        (∑ i : Fin n, ‖x i‖ ^ 2) / (n : ℝ) ≤ 1 →
        (∀ i j : Fin n, i ≠ j → δ ≤ ‖x i - x j‖) →
        δ ^ 2 ≤ 2 * (n : ℝ) / ((n : ℝ) - 1) ∧
          (δ ^ 2 = 2 * (n : ℝ) / ((n : ℝ) - 1) →
            (∑ i : Fin n, x i) = 0 ∧
            (∑ i : Fin n, ‖x i‖ ^ 2) / (n : ℝ) = 1 ∧
            ∀ i j : Fin n, i ≠ j → ‖x i - x j‖ = δ)) ∧
      (∃ x : Fin n → EuclideanSpace ℝ (Fin d),
        (∑ i : Fin n, x i) = 0 ∧
        (∑ i : Fin n, ‖x i‖ ^ 2) / (n : ℝ) = 1 ∧
        ∀ i j : Fin n, i ≠ j → ‖x i - x j‖ ^ 2 = 2 * (n : ℝ) / ((n : ℝ) - 1))) ∧
    (∀ d n : ℕ, 1 ≤ d → 2 ≤ n →
      ∀ (x : Fin n → EuclideanSpace ℝ (Fin d)) (δ : ℝ),
        0 ≤ δ →
        (∑ i : Fin n, ‖x i‖ ^ 2) / (n : ℝ) ≤ 1 →
        (∀ i j : Fin n, i ≠ j → δ ≤ ‖x i - x j‖) →
        ((n : ℝ) / 2) * (δ / 2) ^ d ≤ (Real.sqrt 2 + δ / 2) ^ d) ∧
    (∀ d n : ℕ, 1 ≤ d → 2 ≤ n →
      ∃ x : Fin n → EuclideanSpace ℝ (Fin d),
        (∑ i : Fin n, ‖x i‖ ^ 2) / (n : ℝ) ≤ 1 ∧
        ∀ i j : Fin n, i ≠ j →
          2 / (Real.sqrt (d : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ≤ ‖x i - x j‖) := by
  sorry

end OMA.S_mo_34968_c2
