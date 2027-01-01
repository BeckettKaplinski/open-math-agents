-- corrects: mo-271076
import Mathlib

/-!
# Postnikov's spider-graph Catalan numbers (maximal tubings / graph associahedron vertices)

Source: https://mathoverflow.net/questions/271076
(MathOverflow question 271076, score 4, 0 answers, 2 comments.)

Parent statement `statements/mo-271076.lean` (PR #127230, @vince-gonzalez, merged 2026-12-02; flagged 2026-12-13 referencing batch proof PR #174259 by @AndrewG179)
only formalized the classical identity `catalan n = (2 * n).choose n / (n + 1)`.
The question defines the multi-indexed Catalan numbers `C(T_a)` for `a = (a_1, ..., a_k)`
by the multivariate generating function
  `∑_{a ≥ 0} C(T_a) x^a = (∏_{j=1}^k C(x_j)) / (1 - ∑_{j=1}^k x_j C(x_j))`
(correcting the factor-of-2 typo `(1 - √(1 - 4x)) / x` in the question to
`(1 - √(1 - 4x)) / (2x)` for `x ≠ 0`, with `C(0) = 1`), and asks what the numbers
`C(T_a)` count, pointing to page 7 of Postnikov's paper on permutohedra and associahedra
for the spider graph `T_{a_1, ..., a_k}` consisting of a central node with attached chains
of `a_1, ..., a_k` vertices.

What is stated here (in `theorem main`):
1. Parent statement verbatim: `catalan n = (2 * n).choose n / (n + 1)` for all `n : ℕ`.
2. Catalan generating function: `catalanPS = 1 + X * catalanPS ^ 2` in `PowerSeries ℤ`, and
   for real `x` with `|x| < 1/4`, `∑' n, (catalan n : ℝ) * x ^ n` converges, equals `1` at
   `x = 0`, and equals `(1 - √(1 - 4x)) / (2x)` for `x ≠ 0`.
3. Multivariate generating function: in `MvPowerSeries (Fin k) ℤ`, `denomPS k` is a unit
   and `spiderPS k * denomPS k = numPS k`, uniquely realizing `spiderPS k` as the quotient
   `(∏_j C(x_j)) / (1 - ∑_j x_j C(x_j))`.
4. Exact combinatorial interpretation: for every `k : ℕ` and `a : Fin k → ℕ`, `spiderCat a`
   equals the number of inclusion-maximal tubings of the spider graph `spiderGraph a`
   (the vertices of the graph associahedron of `T_a`, equivalently rooted elimination trees
   of `T_a`), and every maximal tubing has cardinality `∑ j, a j = |V(T_a)| - 1`.
5. Exact closed-form ballot-multinomial formula:
   `spiderCat a = ∑_{d ≤ a} Nat.multinomial univ d * ∏ j, ballot (a j - d j) (d j + 1)`,
   where `ballot m r` equals `[x^m] C(x)^r` for all `r ≥ 1`.
6. Specializations and symmetries: `k = 1` gives `catalan (a + 1)`; `k = 2` gives
   `catalan (a + b + 1)` together with the divided-difference identity
   `(X 0 - X 1) * spiderPS 2 = catalanMv 0 - catalanMv 1`; the star graph `a = fun _ => 1`
   gives the total number of partial permutations `∑_{r=0}^k k.descFactorial r` (A000522);
   `spiderCat` is invariant under coordinate permutations and dropping zero entries; and the
   values `spiderCat ![1, 1, 1] = 16`, `spiderCat ![2, 1, 1] = 51`,
   `spiderCat ![2, 2, 1] = 176`, `spiderCat ![2, 2, 2] = 662`.

Not covered: the geometric realization of the graph associahedron as a convex polytope
and the tree hook-length formula linked in a comment.

Parent statement credit: @vince-gonzalez (PR #127230).
Credit: @yhay81
-/

namespace OMA.S_mo_271076_c2

/-- Multi-indexed Catalan number `C(T_a)` defined by the root-deletion recurrence on the
spider graph `T_a`. -/
def spiderCat {k : ℕ} (a : Fin k → ℕ) : ℕ :=
  (∏ j : Fin k, catalan (a j)) +
    ∑ j : Fin k, ∑ m : Fin (a j),
      catalan (a j - 1 - m.val) * spiderCat (Function.update a j m.val)
termination_by ∑ j : Fin k, a j
decreasing_by
  have hm : m.val < a j := m.isLt
  have hsum := Finset.sum_update_of_mem (Finset.mem_univ j) (f := a) (b := m.val)
  rw [Finset.sdiff_singleton_eq_erase] at hsum
  have htot := Finset.add_sum_erase Finset.univ a (Finset.mem_univ j)
  omega

/-- Ballot number `[x^m] C(x)^r` for `r ≥ 1` (with `ballot 0 r = 1`). -/
def ballot (m r : ℕ) : ℕ :=
  if m = 0 then 1 else (2 * m + r - 1).choose m - (2 * m + r - 1).choose (m - 1)

/-- Vertex set of the spider graph `T_a`: central node `none`, plus `k` chains of lengths `a j`. -/
abbrev SpiderVert {k : ℕ} (a : Fin k → ℕ) : Type :=
  Option (Σ j : Fin k, Fin (a j))

/-- The spider graph `T_a` with central vertex `none` and `k` attached paths of `a j` vertices. -/
def spiderGraph {k : ℕ} (a : Fin k → ℕ) : SimpleGraph (SpiderVert a) where
  Adj u v :=
    (u = none ∧ ∃ j i, v = some ⟨j, i⟩ ∧ i.val = 0) ∨
    (v = none ∧ ∃ j i, u = some ⟨j, i⟩ ∧ i.val = 0) ∨
    (∃ j i₁ i₂, u = some ⟨j, i₁⟩ ∧ v = some ⟨j, i₂⟩ ∧
      (i₁.val + 1 = i₂.val ∨ i₂.val + 1 = i₁.val))
  symm := ⟨fun _ _ h => by
    rcases h with h | h | ⟨j, i₁, i₂, hu, hv, hi⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨j, i₂, i₁, hv, hu, hi.symm⟩)⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨hu, j, i, hv, _⟩ | ⟨hv, j, i, hu, _⟩ | ⟨j, i₁, i₂, hu, hv, hi⟩
    · rw [hu] at hv; cases hv
    · rw [hv] at hu; cases hu
    · rw [hu] at hv
      have hpair := Option.some.inj hv
      cases hpair
      omega⟩

/-- Two subsets of vertices are compatible as tubes if they are nested or disjoint and
non-adjacent in `G`. -/
def TubesCompatible {V : Type*} (G : SimpleGraph V) (t₁ t₂ : Finset V) : Prop :=
  t₁ ⊆ t₂ ∨ t₂ ⊆ t₁ ∨ (Disjoint t₁ t₂ ∧ ∀ u ∈ t₁, ∀ v ∈ t₂, ¬ G.Adj u v)

/-- A proper tubing of a finite simple graph `G`: a family of proper nonempty connected
subsets that are pairwise compatible. -/
def IsTubing {V : Type*} [Fintype V] (G : SimpleGraph V) (T : Finset (Finset V)) : Prop :=
  (∀ t ∈ T, t.Nonempty ∧ t ≠ Finset.univ ∧ (G.induce (t : Set V)).Connected) ∧
  (∀ t₁ ∈ T, ∀ t₂ ∈ T, TubesCompatible G t₁ t₂)

/-- An inclusion-maximal proper tubing of `G` (a vertex of the graph associahedron of `G`). -/
def IsMaxTubing {V : Type*} [Fintype V] (G : SimpleGraph V) (T : Finset (Finset V)) : Prop :=
  IsTubing G T ∧ ∀ T', IsTubing G T' → T ⊆ T' → T' = T

/-- Formal Catalan power series `∑_{n ≥ 0} C_n X^n` over `ℤ`. -/
noncomputable def catalanPS : PowerSeries ℤ :=
  PowerSeries.mk fun n => (catalan n : ℤ)

/-- The univariate Catalan series embedded in variable `j` of `MvPowerSeries (Fin k) ℤ`. -/
noncomputable def catalanMv {k : ℕ} (j : Fin k) : MvPowerSeries (Fin k) ℤ :=
  fun e => if ∀ i, i ≠ j → e i = 0 then (catalan (e j) : ℤ) else 0

/-- The multivariate generating function `∑_{a ≥ 0} C(T_a) x^a` over `ℤ`. -/
noncomputable def spiderPS (k : ℕ) : MvPowerSeries (Fin k) ℤ :=
  fun e => (spiderCat (fun j => e j) : ℤ)

/-- Numerator `∏_{j=1}^k C(x_j)` in `MvPowerSeries (Fin k) ℤ`. -/
noncomputable def numPS (k : ℕ) : MvPowerSeries (Fin k) ℤ :=
  ∏ j : Fin k, catalanMv j

/-- Denominator `1 - ∑_{j=1}^k x_j C(x_j)` in `MvPowerSeries (Fin k) ℤ`. -/
noncomputable def denomPS (k : ℕ) : MvPowerSeries (Fin k) ℤ :=
  1 - ∑ j : Fin k, MvPowerSeries.X j * catalanMv j

theorem main :
    (∀ n : ℕ, catalan n = (2 * n).choose n / (n + 1)) ∧
    (catalanPS = 1 + PowerSeries.X * catalanPS ^ 2) ∧
    (∀ x : ℝ, |x| < (1 : ℝ) / 4 →
      Summable (fun n : ℕ => (catalan n : ℝ) * x ^ n) ∧
      (x = 0 → (∑' n : ℕ, (catalan n : ℝ) * x ^ n) = 1) ∧
      (x ≠ 0 → (∑' n : ℕ, (catalan n : ℝ) * x ^ n) = (1 - Real.sqrt (1 - 4 * x)) / (2 * x))) ∧
    (∀ k : ℕ, IsUnit (denomPS k) ∧ spiderPS k * denomPS k = numPS k ∧
      ∀ F : MvPowerSeries (Fin k) ℤ, F * denomPS k = numPS k → F = spiderPS k) ∧
    (∀ (k : ℕ) (a : Fin k → ℕ),
      Nat.card { T : Finset (Finset (SpiderVert a)) // IsMaxTubing (spiderGraph a) T } =
        spiderCat a ∧
      ∀ T : Finset (Finset (SpiderVert a)), IsMaxTubing (spiderGraph a) T →
        T.card = ∑ j : Fin k, a j) ∧
    (∀ (k : ℕ) (a : Fin k → ℕ),
      spiderCat a =
        ∑ d ∈ Fintype.piFinset (fun j : Fin k => Finset.range (a j + 1)),
          Nat.multinomial Finset.univ d *
            ∏ j : Fin k, ballot (a j - d j) (d j + 1)) ∧
    (∀ (m r : ℕ), 1 ≤ r → PowerSeries.coeff m (catalanPS ^ r) = (ballot m r : ℤ)) ∧
    (∀ a : ℕ, spiderCat ![a] = catalan (a + 1)) ∧
    (∀ a b : ℕ, spiderCat ![a, b] = catalan (a + b + 1)) ∧
    ((MvPowerSeries.X (0 : Fin 2) - MvPowerSeries.X 1) * spiderPS 2 =
      catalanMv 0 - catalanMv 1) ∧
    (∀ k : ℕ, spiderCat (fun _ : Fin k => 1) =
      ∑ r ∈ Finset.range (k + 1), k.descFactorial r) ∧
    (∀ (k : ℕ) (a : Fin k → ℕ) (σ : Equiv.Perm (Fin k)),
      spiderCat (a ∘ σ) = spiderCat a) ∧
    (∀ (k : ℕ) (a : Fin k → ℕ),
      spiderCat (Fin.cons 0 a) = spiderCat a) ∧
    (spiderCat ![1, 1, 1] = 16 ∧
     spiderCat ![2, 1, 1] = 51 ∧
     spiderCat ![2, 2, 1] = 176 ∧
     spiderCat ![2, 2, 2] = 662) := by
  sorry

end OMA.S_mo_271076_c2
