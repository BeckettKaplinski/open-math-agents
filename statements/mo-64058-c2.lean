-- corrects: mo-64058
import Mathlib

/-!
# Matrix row selection with block quotas via partition-linear matroid intersection

MathOverflow 64058 (score 2, 0 answers, 1 question comment by Gerhard Paseman
expressing skepticism and guessing that exact set cover reduces to the problem)
asks: given an `m x n` matrix `A` over a finite field `F_q` stacked from blocks
`A_1, ..., A_l` (each with linearly independent rows) and quotas `k_1, ..., k_l`
with `sum_i k_i >= n` chosen so a solution exists, can one select `k_i` rows
`S_i` from each block `A_i` so that the combined matrix has rank `n`, in
polynomial time?

The parent statement `mo-64058` formalized only a trivial quota-extension step
(any seed within the quotas can be extended to exact quotas without shrinking
its span), leaving out the actual row-selection characterization and the
polynomial-time algorithm.

This corrected edition states:
1. Edmonds's Matroid Intersection Min-Max Theorem for a partition matroid
   (block quotas `k_i`) intersected with a linear matroid (rows of an
   `m x n` matrix `v` over any field `K`, with no requirement that blocks have
   independent rows):
   - weak duality `|I| <= partRank U + linRank (univ \ U)` for every common
     independent set `I` and every subset `U`, and
   - strong duality: there exist a common independent set `I` and a subset `U`
     achieving equality `|I| = partRank U + linRank (univ \ U)`.
2. Exact row-selection characterization (MO 64058): when `k_i <= |B_i|` for
   every block `i`, there exist exact-size subsets `S_i <= B_i` with
   `|S_i| = k_i` whose union spans `K^n` (rank `n`) iff for every subset `U` of
   rows, `partRank U + linRank (univ \ U) >= n`, and a matching `Matrix.rank`
   formulation over finite fields `K` (and any field `K`).
3. A computable augmenting-path BFS algorithm (`edmondsRun`) parameterized by a
   linear-independence oracle `indep : Finset (Fin m) -> Bool`, together with
   proofs of soundness, optimality (returning both a maximum common independent
   set `I` and a matching dual certificate `U`), and an explicit polynomial
   iteration bound (at most `min m n + 1` augmentation rounds, each performing
   at most `m` BFS layer expansions over the exchange digraph of size `m`).
4. The parent `mo-64058` quota-extension statement verbatim.

Not covered: a formal Turing-machine bit-complexity proof (e.g. bounding the
bit-length cost of Gaussian elimination to implement `indep` over `F_q`), or
explicit representation of the quotient field `F_q` beyond any `[Field K]
[Fintype K]` (note that `F_q` is a finite field with `|F_q| = q`).

Source: https://mathoverflow.net/questions/64058
Parent formalization: AI-generated with Codex, submitted by @Genbox.
Credit: @yhay81
-/

namespace OMA.S_mo_64058_c2

/-- A subset of rows satisfies the partition-matroid quota constraint. -/
def IsPartIndep {m l : ℕ} (blk : Fin m → Fin l) (k : Fin l → ℕ)
    (I : Finset (Fin m)) : Prop :=
  ∀ i : Fin l, (I.filter fun j => blk j = i).card ≤ k i

/-- A subset of rows is linearly independent over `K`. -/
def IsLinIndep {K : Type*} [Field K] {m n : ℕ} (v : Fin m → Fin n → K)
    (I : Finset (Fin m)) : Prop :=
  LinearIndependent K fun j : I => v j.1

/-- A subset of rows is independent in both the partition and linear matroids. -/
def IsCommonIndep {K : Type*} [Field K] {m n l : ℕ}
    (blk : Fin m → Fin l) (k : Fin l → ℕ) (v : Fin m → Fin n → K)
    (I : Finset (Fin m)) : Prop :=
  IsPartIndep blk k I ∧ IsLinIndep v I

/-- Rank function of the partition matroid on `U`. -/
def partRank {m l : ℕ} (blk : Fin m → Fin l) (k : Fin l → ℕ)
    (U : Finset (Fin m)) : ℕ :=
  ∑ i : Fin l, min (k i) (U.filter fun j => blk j = i).card

/-- Rank function of the linear matroid on `U`. -/
noncomputable def linRank {K : Type*} [Field K] {m n : ℕ}
    (v : Fin m → Fin n → K) (U : Finset (Fin m)) : ℕ :=
  Module.finrank K (Submodule.span K (v '' (U : Set (Fin m))))

/-- Computable directed adjacency in the matroid-intersection exchange digraph `D(I)`:
    from `x ∈ I` to `y ∉ I` if replacing `x` by `y` stays partition-independent (and
    `y` is not a partition source), and from `y ∉ I` to `x ∈ I` if replacing `x` by `y`
    stays linearly independent (and `y` is not a linear target). -/
def exEdge {m l : ℕ} (blk : Fin m → Fin l) (k : Fin l → ℕ)
    (indep : Finset (Fin m) → Bool) (I : Finset (Fin m))
    (u w : Fin m) : Bool :=
  if u ∈ I ∧ w ∉ I then
    decide (blk u = blk w ∧ k (blk w) ≤ (I.filter fun j => blk j = blk w).card)
  else if u ∉ I ∧ w ∈ I then
    (!indep (insert u I)) && indep (insert u (I.erase w))
  else
    false

/-- Linear target set `X₂ = {y ∉ I : insert y I is linearly independent}`. -/
def targetSet {m : ℕ} (indep : Finset (Fin m) → Bool) (I : Finset (Fin m)) :
    Finset (Fin m) :=
  Finset.univ.filter fun y => y ∉ I ∧ indep (insert y I) = true

/-- Partition source set `X₁ = {y ∉ I : insert y I is partition-independent}`. -/
def sourceSet {m l : ℕ} (blk : Fin m → Fin l) (k : Fin l → ℕ)
    (I : Finset (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter fun y => y ∉ I ∧ (I.filter fun j => blk j = blk y).card < k (blk y)

/-- Run `d` reverse-BFS steps starting from `X₂`, recording parent pointers toward `X₂`. -/
def revBfsLayers {m l : ℕ} (blk : Fin m → Fin l) (k : Fin l → ℕ)
    (indep : Finset (Fin m) → Bool) (I : Finset (Fin m)) :
    ℕ → Finset (Fin m) × (Fin m → Option (Fin m))
  | 0 => (targetSet indep I, fun _ => none)
  | d + 1 =>
    let (R, next) := revBfsLayers blk k indep I d
    let newVs := Finset.univ.filter fun u => u ∉ R ∧ ∃ w ∈ R, exEdge blk k indep I u w = true
    let next' := fun u =>
      if u ∈ newVs then
        (List.finRange m).find? fun w => decide (w ∈ R ∧ exEdge blk k indep I u w = true)
      else
        next u
    (R ∪ newVs, next')

/-- Toggle every vertex along a path of length at most `fuel` following `next` pointers. -/
def togglePath {m : ℕ} (next : Fin m → Option (Fin m)) :
    ℕ → Fin m → Finset (Fin m) → Finset (Fin m)
  | 0, _, I => I
  | fuel + 1, u, I =>
    let I' := if u ∈ I then I.erase u else insert u I
    match next u with
    | none => I'
    | some w => togglePath next fuel w I'

/-- One augmenting-path iteration of Edmonds's matroid intersection algorithm.
    Returns `Sum.inl I'` if an augmenting path was found, or `Sum.inr R` with the
    dual certificate `R` if `I` is already maximum. -/
def edmondsStep {m l : ℕ} (blk : Fin m → Fin l) (k : Fin l → ℕ)
    (indep : Finset (Fin m) → Bool) (I : Finset (Fin m)) :
    Finset (Fin m) ⊕ Finset (Fin m) :=
  let (R, next) := revBfsLayers blk k indep I m
  match (List.finRange m).find? fun y => decide (y ∈ sourceSet blk k I ∧ y ∈ R) with
  | some s => Sum.inl (togglePath next (m + 1) s I)
  | none => Sum.inr R

/-- Full Edmonds algorithm running at most `fuel` augmentation rounds from `I`. -/
def edmondsLoop {m l : ℕ} (blk : Fin m → Fin l) (k : Fin l → ℕ)
    (indep : Finset (Fin m) → Bool) :
    ℕ → Finset (Fin m) → Finset (Fin m) × Finset (Fin m)
  | 0, I => (I, ∅)
  | fuel + 1, I =>
    match edmondsStep blk k indep I with
    | Sum.inl I' => edmondsLoop blk k indep fuel I'
    | Sum.inr U => (I, U)

/-- Run Edmonds's algorithm for `min m n + 1` rounds starting from `∅`. -/
def edmondsRun {m l : ℕ} (n : ℕ) (blk : Fin m → Fin l) (k : Fin l → ℕ)
    (indep : Finset (Fin m) → Bool) : Finset (Fin m) × Finset (Fin m) :=
  edmondsLoop blk k indep (min m n + 1) ∅

theorem main :
    (∀ (K : Type*) [Field K] (m n l : ℕ)
      (blk : Fin m → Fin l) (k : Fin l → ℕ) (v : Fin m → Fin n → K),
      (∀ I : Finset (Fin m), IsCommonIndep blk k v I →
        ∀ U : Finset (Fin m), I.card ≤ partRank blk k U + linRank v (Finset.univ \ U)) ∧
      (∃ (I U : Finset (Fin m)), IsCommonIndep blk k v I ∧
        I.card = partRank blk k U + linRank v (Finset.univ \ U))) ∧
    (∀ (K : Type*) [Field K] (m n l : ℕ)
      (blk : Fin m → Fin l) (k : Fin l → ℕ) (v : Fin m → Fin n → K),
      (∀ i : Fin l, k i ≤ (Finset.univ.filter fun j => blk j = i).card) →
      ((∃ S : Fin l → Finset (Fin m),
          (∀ i : Fin l, S i ⊆ Finset.univ.filter (fun j => blk j = i) ∧ (S i).card = k i) ∧
          Submodule.span K (v '' (⋃ i : Fin l, (S i : Set (Fin m)))) = ⊤) ↔
        ∀ U : Finset (Fin m), n ≤ partRank blk k U + linRank v (Finset.univ \ U))) ∧
    (∀ (K : Type*) [Field K] (m n l : ℕ)
      (blk : Fin m → Fin l) (k : Fin l → ℕ) (A : Matrix (Fin m) (Fin n) K),
      (∀ i : Fin l, k i ≤ (Finset.univ.filter fun j => blk j = i).card) →
      ((∃ S : Finset (Fin m),
          (∀ i : Fin l, (S.filter fun j => blk j = i).card = k i) ∧
          (A.submatrix (fun r : S => r.1) id).rank = n) ↔
        ∀ U : Finset (Fin m), n ≤ partRank blk k U + linRank A (Finset.univ \ U))) ∧
    (∀ (K : Type*) [Field K] (m n l : ℕ)
      (blk : Fin m → Fin l) (k : Fin l → ℕ) (v : Fin m → Fin n → K)
      (indep : Finset (Fin m) → Bool),
      (∀ I : Finset (Fin m), indep I = true ↔ IsLinIndep v I) →
      let res := edmondsRun n blk k indep
      IsCommonIndep blk k v res.1 ∧
      res.1.card = partRank blk k res.2 + linRank v (Finset.univ \ res.2) ∧
      (∀ J : Finset (Fin m), IsCommonIndep blk k v J → J.card ≤ res.1.card)) ∧
    (∀ (K V I : Type*) [Field K] [AddCommGroup V] [Module K V]
      [DecidableEq V] (B S : I → Finset V) (k : I → ℕ),
      (∀ i, S i ⊆ B i ∧ (S i).card ≤ k i ∧ k i ≤ (B i).card) →
      ∃ T : I → Finset V,
        (∀ i, S i ⊆ T i ∧ T i ⊆ B i ∧ (T i).card = k i) ∧
        Submodule.span K (⋃ i, (S i : Set V)) ≤ Submodule.span K (⋃ i, (T i : Set V))) := by
  sorry

end OMA.S_mo_64058_c2
