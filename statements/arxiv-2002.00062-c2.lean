-- corrects: arxiv-2002.00062
import Mathlib

/-!
# Aksoy-Kilic-Kocak conjecture on embedding finite metric trees into `(ℝⁿ, d_∞)`

Source: https://arxiv.org/abs/2002.00062
Credit: @yhay81

Aksoy, Kilic, and Kocak (2020) showed that a finite star tree with at most `2^n` leaves embeds
isometrically into `(ℝⁿ, d_∞)` and that no finite metric tree with more than `2^n` leaves does,
and conjectured (Abstract and Introduction) that an arbitrary finite metric tree with at most
`2^n` leaves can be isometrically embedded into `(ℝⁿ, d_∞)`. The paper adopts the convention
that interior vertices of degree `2` are excluded.

The parent statement `arxiv-2002.00062` only states the star embedding and the leaf-count
necessity bound, omitting this conjecture. This corrected edition states the conjecture for
finite trees with unit edge lengths, the vertex graph metric, and no vertices of degree `2`.

Conventions:
- A finite unit-edge tree is a `SimpleGraph V` satisfying `G.IsTree` on a finite type `V : Type`,
  carrying the graph distance `G.dist`.
- Leaves are vertices of degree `1`, and `∀ v, G.degree v ≠ 2` excludes degree-`2` interior
  vertices as in the source.
- Mathlib equips `Fin n → ℝ` with the sup metric `d_∞`.
- `1 ≤ n` rules out the degenerate dimension `n = 0`.
- Unit-edge trees with the vertex graph metric are a special case of positively weighted finite
  metric trees with their full metric realizations, so the negation of this statement refutes the
  conjecture in full generality (using the 32-leaf trivalent tree of arXiv:2608.16288).

Not covered: the `ℓ₁` characterization (`≤ 2n` leaves) and the positive results for stars and
trees with at most `31` leaves.
-/

namespace OMA.S_arxiv_2002_00062_c2

theorem main :
    ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      1 ≤ n →
      G.IsTree →
      (∀ v, G.degree v ≠ 2) →
      (Finset.univ.filter (fun v => G.degree v = 1)).card ≤ 2 ^ n →
      ∃ f : V → (Fin n → ℝ), ∀ u v, dist (f u) (f v) = G.dist u v := by
  sorry

end OMA.S_arxiv_2002_00062_c2
