-- corrects: mo-150906
import Mathlib

/-!
# Expected number of distinct local-maximum values on a connected graph: a constant `c < 1`

Source: https://mathoverflow.net/questions/150906

Label the vertices of a connected graph on `N` vertices by a uniformly random bijection onto
`1, …, N`, and for every vertex take the largest label in its closed neighbourhood. The question
asks: "Can you deliver an upper bound for the expected value of the cardinality of this set like
c*N for any connected graph of N nodes?" The asker's own comments (complete graph: expected
value 1; `N = 3`: largest value 5/3) show that a constant `c < 1` is wanted.

What was corrected (review #376278, supplementing #111274): the original edition `mo-150906`
asks only for some `c > 0`, which `c = 1` satisfies trivially (there are at most `N` values).
This edition adds `c < 1`. It also adds `2 ≤ N`: for the one-vertex graph the expected value is
`1 = N`, so no `c < 1` can work there, and the question's bound "like c*N" is about graphs with
at least two vertices. The definitions are unchanged.
-/

namespace OMA.S_mo_150906_c2

/-- The vertex together with all its graph neighbors. -/
noncomputable def closedNeighborhood {N : ℕ} (G : SimpleGraph (Fin N)) (i : Fin N) :
    Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun j => j = i ∨ G.Adj i j)

/-- The largest label in the closed neighborhood of `i`, with labels represented by `1, …, N`. -/
noncomputable def localMaximum {N : ℕ} (G : SimpleGraph (Fin N))
    (σ : Equiv.Perm (Fin N)) (i : Fin N) : ℕ :=
  (closedNeighborhood G i).sup (fun j => (σ j).val + 1)

/-- The set of distinct local-maximum values arising from a labeling. -/
noncomputable def localMaximaValues {N : ℕ} (G : SimpleGraph (Fin N))
    (σ : Equiv.Perm (Fin N)) : Finset ℕ := by
  classical
  exact Finset.univ.image (fun i : Fin N => localMaximum G σ i)

/-- The number of distinct local-maximum values. -/
noncomputable def localMaximaCard {N : ℕ} (G : SimpleGraph (Fin N))
    (σ : Equiv.Perm (Fin N)) : ℕ :=
  (localMaximaValues G σ).card

/-- The expectation under the uniform distribution on all bijective labelings. -/
noncomputable def expectedLocalMaxima {N : ℕ} (G : SimpleGraph (Fin N)) : ℝ :=
  (∑ σ : Equiv.Perm (Fin N), (localMaximaCard G σ : ℝ)) /
    (Fintype.card (Equiv.Perm (Fin N)) : ℝ)

/-- There is a constant `c < 1` such that, for every connected graph on `N ≥ 2` vertices, the
expected number of distinct local-maximum values is at most `c · N`. -/
theorem main :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ (N : ℕ) (G : SimpleGraph (Fin N)),
        2 ≤ N → G.Connected → expectedLocalMaxima G ≤ c * (N : ℝ) := by
  sorry

end OMA.S_mo_150906_c2
