-- corrects: mo-91044
import Mathlib

/-!
# Stochastic domination and max-flow min-cut on the power set lattice

MathOverflow 91044 (score 8, 1 unaccepted answer with score 1, 0 question
comments, 0 answer comments) asks for an efficient (near `O(2^n)`) algorithm
to decide whether one probability distribution `g` on the power set `P(X)` of
an `n`-element set `X` dominates another probability distribution `f` on all
upper subsets `U <= P(X)`, and notes the translation to a maximum-flow problem
on two copies of `P(X)` with source capacities `f(A)`, sink capacities `g(B)`,
and unit capacities on edges `A -> B` with `A <= B`. The unaccepted answer
reduces the question to deciding whether a zero-sum signed function
`h : P(X) -> R` has an upper set with positive sum (and equivalently a lower
set with negative sum, via complementation).

The parent statement `mo-91044` formalized only Sperner's theorem, which says
nothing about stochastic domination or network flows.

This corrected edition states:
1. Strassen's coupling theorem on `P(Fin n)`: `g` dominates `f` on all upper
   sets iff there exists a coupling `w : P(Fin n) -> P(Fin n) -> R` with
   `w >= 0`, `w A B = 0` whenever `not (A <= B)`, left marginals `f`, and
   right marginals `g`.
2. Exact max-flow min-cut duality for the bipartite network described in the
   question:
   - weak duality: every feasible flow has total value at most every `s`-`t`
     cut capacity `sum_{A not in S1} f A + sum_{B in S2} g B + #{(A,B) : A in
     S1, B not in S2, A <= B}`,
   - strong duality: there exist a feasible flow `w` and an upper set `U`
     whose flow value equals both `sum_{A not in U} f A + sum_{B in U} g B`
     and the minimum `s`-`t` cut capacity over all pairs `(S1, S2)`, and
   - exact equivalence: `g` dominates `f` iff the maximum flow value is `1`.
3. The answer's zero-sum reduction (`h = f - g`, and conversely `f A = max 0
   (h A / S)`, `g A = max 0 (-h A / S)` where `2 * S = sum |h|`, for `h != 0`),
   plus the lower-set complement equivalence (`forall U upper, sum_U f <= sum_U
   g` iff `forall L lower, sum_L g <= sum_L f`).
4. The parent Sperner theorem verbatim.

Not covered: an `O(2^n)` algorithm or formal Turing-machine complexity bound.

Source: https://mathoverflow.net/questions/91044
Credit: @yhay81
-/

namespace OMA.S_mo_91044_c2

/-- `f` is a probability distribution on `P(Fin n)`. -/
def IsProb {n : ℕ} (f : Finset (Fin n) → ℝ) : Prop :=
  (∀ A, 0 ≤ f A) ∧ ∑ A, f A = 1

/-- `U` is an upper subset of the power set lattice `P(Fin n)`. -/
def IsUpperSet {n : ℕ} (U : Finset (Finset (Fin n))) : Prop :=
  ∀ A B, A ∈ U → A ⊆ B → B ∈ U

/-- `L` is a lower subset of the power set lattice `P(Fin n)`. -/
def IsLowerSet {n : ℕ} (L : Finset (Finset (Fin n))) : Prop :=
  ∀ A B, B ∈ L → A ⊆ B → A ∈ L

/-- `g` stochastically dominates `f` on all upper sets of `P(Fin n)`. -/
def Dominates {n : ℕ} (f g : Finset (Fin n) → ℝ) : Prop :=
  ∀ U : Finset (Finset (Fin n)), IsUpperSet U → ∑ A ∈ U, f A ≤ ∑ A ∈ U, g A

/-- `w` is an exact monotone coupling from `f` to `g` on `P(Fin n)`. -/
def IsCoupling {n : ℕ} (f g : Finset (Fin n) → ℝ)
    (w : Finset (Fin n) → Finset (Fin n) → ℝ) : Prop :=
  (∀ A B, 0 ≤ w A B) ∧
  (∀ A B, ¬ A ⊆ B → w A B = 0) ∧
  (∀ A, ∑ B, w A B = f A) ∧
  (∀ B, ∑ A, w A B = g B)

/-- `w` is a feasible `s`-`t` flow in the bipartite power-set network with
    source capacities `f`, sink capacities `g`, and edge capacities `1`. -/
def IsFeasibleFlow {n : ℕ} (f g : Finset (Fin n) → ℝ)
    (w : Finset (Fin n) → Finset (Fin n) → ℝ) : Prop :=
  (∀ A B, 0 ≤ w A B) ∧
  (∀ A B, w A B ≤ 1) ∧
  (∀ A B, ¬ A ⊆ B → w A B = 0) ∧
  (∀ A, ∑ B, w A B ≤ f A) ∧
  (∀ B, ∑ A, w A B ≤ g B)

/-- Total value of a flow `w`. -/
def flowVal {n : ℕ} (w : Finset (Fin n) → Finset (Fin n) → ℝ) : ℝ :=
  ∑ A, ∑ B, w A B

/-- Capacity of the `s`-`t` cut determined by source-side sets `(S₁, S₂)` in
    the two copies of `P(Fin n)`. -/
def cutCap {n : ℕ} (f g : Finset (Fin n) → ℝ)
    (S₁ S₂ : Finset (Finset (Fin n))) : ℝ :=
  (∑ A ∈ Finset.univ \ S₁, f A) +
  (∑ B ∈ S₂, g B) +
  (((Finset.univ : Finset (Finset (Fin n) × Finset (Fin n))).filter
    fun p => p.1 ∈ S₁ ∧ p.2 ∉ S₂ ∧ p.1 ⊆ p.2).card : ℝ)

theorem main :
    (∀ (n : ℕ) (f g : Finset (Fin n) → ℝ), IsProb f → IsProb g →
      (Dominates f g ↔ ∃ w, IsCoupling f g w)) ∧
    (∀ (n : ℕ) (f g : Finset (Fin n) → ℝ), IsProb f → IsProb g →
      (∀ w, IsFeasibleFlow f g w →
        ∀ S₁ S₂ : Finset (Finset (Fin n)), flowVal w ≤ cutCap f g S₁ S₂) ∧
      (∃ (w : Finset (Fin n) → Finset (Fin n) → ℝ) (U : Finset (Finset (Fin n))),
        IsFeasibleFlow f g w ∧ IsUpperSet U ∧
        flowVal w = cutCap f g U U ∧
        (∀ S₁ S₂ : Finset (Finset (Fin n)), cutCap f g U U ≤ cutCap f g S₁ S₂)) ∧
      (Dominates f g ↔ ∃ w, IsFeasibleFlow f g w ∧ flowVal w = 1)) ∧
    (∀ (n : ℕ) (f g : Finset (Fin n) → ℝ), IsProb f → IsProb g →
      (Dominates f g ↔
        ∀ L : Finset (Finset (Fin n)), IsLowerSet L → ∑ A ∈ L, g A ≤ ∑ A ∈ L, f A) ∧
      (¬ Dominates f g ↔
        ∃ U : Finset (Finset (Fin n)), IsUpperSet U ∧ 0 < ∑ A ∈ U, (f A - g A))) ∧
    (∀ (n : ℕ) (h : Finset (Fin n) → ℝ), ∑ A, h A = 0 →
      (∃ A, h A ≠ 0) →
      let S := (∑ A, |h A|) / 2
      let f := fun A => max 0 (h A / S)
      let g := fun A => max 0 (-h A / S)
      0 < S ∧ IsProb f ∧ IsProb g ∧
      ((∃ U : Finset (Finset (Fin n)), IsUpperSet U ∧ 0 < ∑ A ∈ U, h A) ↔
        ¬ Dominates f g)) ∧
    (∀ (n : ℕ) (𝒜 : Finset (Finset (Fin n))),
      IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n))) → 𝒜.card ≤ n.choose (n / 2)) := by
  sorry

end OMA.S_mo_91044_c2
