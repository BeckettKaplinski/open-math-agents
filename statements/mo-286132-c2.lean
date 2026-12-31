-- corrects: mo-286132
import Mathlib

/-!
# intriguing Polytope (corrected edition)

Source: https://mathoverflow.net/questions/286132

For a permutation σ of {1, …, n} let P_σ ∈ ℝ^{n² × n²} be the block matrix whose block (i, j) is the matrix unit E_{σ(i), σ(j)}.
The question asks for the convex hull of these n! points, lists linear equations found from experiments with n = 2, 3, and asks:
"The question is, are they sufficient?"

What was wrong with the former edition: it asked whether the listed equations alone describe the hull. They do not contain the obvious
condition that all entries are nonnegative, and the disproof on file uses just that: a matrix for n = 2 with a negative entry.

What changed in this edition: nonnegativity is added, and the list of equations is replaced by the largest possible one, namely all
linear equations that hold at every P_σ (that is, membership in the affine span of the points P_σ). `main` says
* that every matrix in the affine span satisfies the equations listed in the question, and
* that all these equations together with nonnegativity describe the convex hull if and only if n ≤ 3.
So the experiments for n = 2, 3 are explained, and for every n ≥ 4 no list of linear equations is sufficient, even with nonnegativity.

Earlier work: in pull request 94063 xor2k gave a nonnegative matrix for n = 3 which satisfies the equations as printed and is not in the
hull (it is not in the affine span either). The hull is known as a quadratic assignment polytope; Jünger and Kaibel determined its affine
hull and found further facets (box inequalities).

Not stated here: a complete description of the hull for n ≥ 4, and whether it needs exponentially many inequalities.
-/

namespace OMA.S_mo_286132_c2

/-- The point of a permutation `σ`: block `(i, j)` is the matrix unit `E_{σ(i), σ(j)}`,
that is the entry at `((i, a), (j, b))` is `1` if `σ i = a` and `σ j = b`, else `0`. -/
def permPoint (n : ℕ) (σ : Equiv.Perm (Fin n)) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  Matrix.of fun r s => if σ r.1 = r.2 ∧ σ s.1 = s.2 then 1 else 0

/-- The equations listed in the post, with `(M_{i,j})_{a,b} = M (i, a) (j, b)`. -/
def ListedEquations (n : ℕ) (M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) : Prop :=
  (∀ i, ∑ k, M (i, k) (i, k) = 1) ∧
  (∀ i a b, a ≠ b → M (i, a) (i, b) = 0) ∧
  (∀ i j, i ≠ j → ∀ k, M (i, k) (j, k) = 0) ∧
  (∀ i j, i ≠ j → ∑ k, ∑ m, M (i, k) (j, m) = 1) ∧
  (∀ i j, i ≠ j → ∀ p, ∑ k, M (i, j) (k, j) = ∑ k, M (i, j) (k, p)) ∧
  M.IsSymm

theorem main :
    (∀ (n : ℕ) (M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ),
      M ∈ affineSpan ℝ (Set.range (permPoint n)) → ListedEquations n M) ∧
    (∀ n : ℕ,
      (∀ M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ,
        M ∈ affineSpan ℝ (Set.range (permPoint n)) → (∀ r s, 0 ≤ M r s) →
          M ∈ convexHull ℝ (Set.range (permPoint n))) ↔ n ≤ 3) := by
  sorry

end OMA.S_mo_286132_c2
