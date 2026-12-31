-- corrects: mo-223548
import Mathlib

/-!
# CDS-colorable graphs: complete multipartite, unbalanced split, symmetric chain order incomparability, and indifference graphs

MathOverflow 223548 (score 13, 1 unaccepted answer of score 1, 8 question
comments, 3 answer comments) asks for terminology (Question 1) and interesting
classes of graphs (Question 2) admitting a proper coloring whose shape
(decreasing sequence of color class sizes) majorizes the shape of every other
proper coloring. Such graphs are called CDS-colorable (for chromatic difference
sequence) or dominantly colorable.

The parent statement `mo-223548` was flagged on 2026-12-03 (PR #129534) because
it only stated that complete multipartite graphs have this property, which a
comment in the thread already notes as an uninteresting example.

Beyond complete multipartite graphs, the thread explicitly identifies three
further classes of CDS-colorable graphs:
1. Unbalanced split graphs (mentioned in the answer comments, attributed to
   Karen Collins): split graphs `V = K ∪ I` (`K` a clique, `I` an independent
   set, disjoint) where either some vertex of `K` has no neighbor in `I` or
   some vertex of `I` is adjacent to every vertex of `K`.
2. Incomparability graphs of symmetric chain orders (answer, citing Griggs 1988
   and the uniform stable set cover characterization): finite ranked posets
   admitting a partition into chains covering symmetric intervals of ranks
   `[d_j, N - d_j]`, including Boolean lattices `Finset (Fin n)` and all finite
   products of nonempty chains.
3. Indifference graphs / unit interval graphs (question comments, Theorem 2 of
   Timothy Chow's notes): finite graphs representable by `f : V → ℝ` with
   `Adj u v ↔ u ≠ v ∧ |f u - f v| ≤ 1`.

This corrected edition states all four classes (preserving the parent's
complete multipartite statement up to unfolding `IsCDSColorable`; the parent
notes Brendan McKay's comment on that class), together with explicit symmetric
chain decompositions for Boolean lattices and finite products of nonempty
chains.

Not covered: the terminology / literature-search question (Question 1), the
open conjecture alluded to by the asker, a general characterization of
CDS-colorable graphs, and the comparability-graph / sum-coloring literature
mentioned in the answer.

Source: Timothy Chow, https://mathoverflow.net/questions/223548 (CC BY-SA 3.0).
Credit: @yhay81
-/

namespace OMA.S_mo_223548_c2

/-- `κ` is a proper coloring of `G` by natural numbers. -/
def IsProperColoring {V : Type} (G : SimpleGraph V) (κ : V → ℕ) : Prop :=
  ∀ u v, G.Adj u v → κ u ≠ κ v

/-- The shape of the coloring `κ` majorizes the shape of `κ'`. -/
def Majorizes {V : Type} [Fintype V] (κ κ' : V → ℕ) : Prop :=
  ∀ (k : ℕ) (T : Finset ℕ), T.card ≤ k → ∃ T' : Finset ℕ, T'.card ≤ k ∧
    (Finset.univ.filter fun v => κ' v ∈ T).card ≤ (Finset.univ.filter fun v => κ v ∈ T').card

/-- `G` is CDS-colorable (admits a dominant proper coloring). -/
def IsCDSColorable {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ κ : V → ℕ, IsProperColoring G κ ∧
    ∀ κ' : V → ℕ, IsProperColoring G κ' → Majorizes κ κ'

/-- `G` is an unbalanced split graph: `V` partitions into a clique `K` and an
independent set `I` such that either some vertex in `K` has no neighbor in `I`
or some vertex in `I` is adjacent to every vertex in `K`. -/
def IsUnbalancedSplit {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ K I : Finset V, Disjoint K I ∧ (∀ v : V, v ∈ K ∨ v ∈ I) ∧
    (∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v) ∧
    (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧
    ((∃ v ∈ K, ∀ u ∈ I, ¬ G.Adj v u) ∨ (∃ u ∈ I, ∀ v ∈ K, G.Adj u v))

/-- The incomparability graph of a partial order. -/
def incompGraph (V : Type) [PartialOrder V] : SimpleGraph V where
  Adj x y := ¬ x ≤ y ∧ ¬ y ≤ x
  symm := ⟨fun _ _ h => ⟨h.2, h.1⟩⟩
  loopless := ⟨fun _ h => h.1 le_rfl⟩

/-- `C` is a symmetric chain covering ranks `[d, N - d]` with respect to `rk` and `N`. -/
def IsSymmChain {V : Type} [PartialOrder V] [Fintype V]
    (rk : V → ℕ) (N : ℕ) (C : Finset V) (d : ℕ) : Prop :=
  2 * d ≤ N ∧
  (∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x) ∧
  (∀ x ∈ C, d ≤ rk x ∧ rk x ≤ N - d) ∧
  (∀ s : ℕ, d ≤ s → s ≤ N - d → (C.filter fun x => rk x = s).card = 1)

/-- A finite poset admits a symmetric chain decomposition (is a symmetric chain order). -/
def HasSCD (V : Type) [PartialOrder V] [Fintype V] : Prop :=
  ∃ (N : ℕ) (rk : V → ℕ) (r : ℕ) (C : Fin r → Finset V) (d : Fin r → ℕ),
    (∀ x y : V, x < y → rk x < rk y) ∧
    (∀ x : V, rk x ≤ N) ∧
    (∀ x : V, ∃! j : Fin r, x ∈ C j) ∧
    (∀ j : Fin r, IsSymmChain rk N (C j) (d j))

/-- A finite graph is an indifference (unit interval) graph. -/
def IsUnitIntervalGraph {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ f : V → ℝ, ∀ u v : V, G.Adj u v ↔ u ≠ v ∧ |f u - f v| ≤ 1

/-- Complete multipartite graphs, unbalanced split graphs, incomparability graphs
of symmetric chain orders (including Boolean lattices and finite products of
nonempty chains), and unit interval (indifference) graphs are all CDS-colorable. -/
theorem main :
    (∀ (m : ℕ) (V : Fin m → Type) [∀ i, Fintype (V i)],
      IsCDSColorable (SimpleGraph.completeMultipartiteGraph V)) ∧
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      IsUnbalancedSplit G → IsCDSColorable G) ∧
    (∀ (V : Type) [PartialOrder V] [Fintype V],
      HasSCD V → IsCDSColorable (incompGraph V)) ∧
    (∀ n : ℕ, HasSCD (Finset (Fin n))) ∧
    (∀ (m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) → HasSCD (∀ i : Fin m, Fin (d i))) ∧
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      IsUnitIntervalGraph G → IsCDSColorable G) := by
  sorry

end OMA.S_mo_223548_c2
