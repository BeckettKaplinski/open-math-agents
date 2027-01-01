-- corrects: mo-194006
import Mathlib

/-!
# Exponential independence-oracle lower bound for testing strong base-orderability

Source: https://mathoverflow.net/questions/194006
MathOverflow 194006 (score 2, 1 answer of score 0 and not accepted, 3 comments)
asks how to test in polynomial time whether a given matroid is strongly
base-orderable (SBO). The answer cites Seymour and Walton (1981), *Detecting
matroid minors*, and Bonin and Savitsky (2016), *An infinite family of excluded
minors for strong base-orderability*, giving the matroid construction
`M(A, B, E)` to show that detecting non-uniform excluded minors (in particular
`M(K_4)`) requires exponentially many independence-oracle queries even on
paving matroids. Comment 3 also notes the symmetric formulation of SBO.

The parent statement `mo-194006` (flagged on 2026-12-13, PR #172752) only
verified by `decide` that the uniform matroid `U_{2,3}` is strongly
base-orderable, without addressing the complexity of testing SBO.

This corrected edition preserves the parent `U_{2,3}` statement verbatim and
states:
1. **Parent `U_{2,3}` strong base-orderability verbatim** on `Fin 3`.
2. **Structural properties of `IsSBO` and `IsBO`** on finite matroids:
   - equivalence of the one-sided SBO condition (`∀ X ⊆ B₁, IsBase ((B₁ \ X) ∪ f '' X)`)
     with the symmetric condition from comment 3 (adding `IsBase ((B₂ \ f '' X) ∪ X)`),
   - `IsSBO → IsBO`,
   - every uniform matroid is strongly base-orderable,
   - every base-orderable bijection fixes `B₁ ∩ B₂` pointwise.
3. **Cycle matroid `M(K_4)`** (defined directly via acyclicity of subgraphs of
   `K_4` on `Fin 4`, with explicit rank function `rankK4`): it has rank `3`
   on `6` edges, is paving, and is not base-orderable (hence not SBO),
   witnessed by the disjoint spanning trees `{01, 02, 23}` and `{03, 12, 13}`.
4. **Seymour-Walton paving construction `swMatroid t A`** on
   `Fin (2 * t) ⊕ Fin 6` (for `A : Finset (Fin (2 * t))` with `A.card = t`):
   it is a valid paving matroid of rank `t + 3`, contains `M(K_4)` as the minor
   obtained by contracting `A` and deleting `Aᶜ`, and is therefore neither
   base-orderable nor strongly base-orderable.
5. **Unconditional exponential adaptive independence-oracle lower bound**:
   for every `t : ℕ` and every adaptive independence-oracle decision tree
   `alg : QueryAlg (Fin (2 * t) ⊕ Fin 6)` that correctly decides `IsSBO` (or
   `IsBO`) on all paving matroids of rank `t + 3` on `Fin (2 * t) ⊕ Fin 6`,
   `Nat.choose (2 * t) t ≤ alg.depth * (2 * t + 1) ^ 3`, and hence for every
   `C d : ℕ` there exists `t : ℕ` with `C * (2 * t + 6) ^ d < alg.depth`.

Not covered: the two-base variant where two explicit bases are supplied
alongside the independence oracle (comment 2), the full infinite family of
excluded minors for SBO in Bonin-Savitsky (2016) Section 9 beyond `M(K_4)`,
and polynomial-time SBO tests on restricted matroid classes or succinct
representations.

Formalization: parent statement AI-generated with Codex, submitted by @Genbox.
Credit: @Genbox (Codex), @yhay81
-/

open scoped BigOperators

namespace OMA.S_mo_194006_c2

/-- A finite matroid presented by its ground set and independent sets. -/
structure FinsetMatroid (α : Type) [DecidableEq α] where
  ground : Finset α
  Indep : Finset α → Prop
  indep_sub : ∀ X, Indep X → X ⊆ ground
  indep_empty : Indep ∅
  indep_subset : ∀ X Y, X ⊆ Y → Indep Y → Indep X
  indep_aug : ∀ X Y, Indep X → Indep Y → X.card < Y.card →
    ∃ e ∈ Y \ X, Indep (insert e X)

/-- A base is a maximal independent subset of the ground set. -/
def FinsetMatroid.IsBase {α : Type} [DecidableEq α] (M : FinsetMatroid α) (B : Finset α) : Prop :=
  M.Indep B ∧ ∀ e ∈ M.ground, e ∉ B → ¬ M.Indep (insert e B)

/-- Every base of `M` has cardinality `r`. -/
def FinsetMatroid.HasRank {α : Type} [DecidableEq α] (M : FinsetMatroid α) (r : ℕ) : Prop :=
  ∀ B, M.IsBase B → B.card = r

/-- `M` is the uniform matroid of rank `r` on its ground set. -/
def FinsetMatroid.IsUniform {α : Type} [DecidableEq α] (M : FinsetMatroid α) (r : ℕ) : Prop :=
  ∀ X ⊆ M.ground, M.Indep X ↔ X.card ≤ r

/-- `M` is a paving matroid of rank `r`: every base has size `r` and every
subset of size strictly less than `r` is independent. -/
def FinsetMatroid.IsPaving {α : Type} [DecidableEq α] (M : FinsetMatroid α) (r : ℕ) : Prop :=
  M.HasRank r ∧ ∀ X ⊆ M.ground, X.card < r → M.Indep X

/-- Weak base-orderability (symmetric single-element exchange bijection). -/
def FinsetMatroid.IsBO {α : Type} [DecidableEq α] (M : FinsetMatroid α) : Prop :=
  ∀ B₁ B₂, M.IsBase B₁ → M.IsBase B₂ →
    ∃ f : α → α, Set.BijOn f (B₁ : Set α) (B₂ : Set α) ∧
      ∀ e ∈ B₁, M.IsBase (insert (f e) (B₁.erase e)) ∧ M.IsBase (insert e (B₂.erase (f e)))

/-- Strong base-orderability (one-sided subset exchange bijection). -/
def FinsetMatroid.IsSBO {α : Type} [DecidableEq α] (M : FinsetMatroid α) : Prop :=
  ∀ B₁ B₂, M.IsBase B₁ → M.IsBase B₂ →
    ∃ f : α → α, Set.BijOn f (B₁ : Set α) (B₂ : Set α) ∧
      ∀ X ⊆ B₁, M.IsBase ((B₁ \ X) ∪ X.image f)

/-- Symmetric strong base-orderability (comment 3 on MO 194006). -/
def FinsetMatroid.IsSBOSymm {α : Type} [DecidableEq α] (M : FinsetMatroid α) : Prop :=
  ∀ B₁ B₂, M.IsBase B₁ → M.IsBase B₂ →
    ∃ f : α → α, Set.BijOn f (B₁ : Set α) (B₂ : Set α) ∧
      ∀ X ⊆ B₁, M.IsBase ((B₁ \ X) ∪ X.image f) ∧ M.IsBase ((B₂ \ X.image f) ∪ X)

/-- The six unordered edges of `K_4`: `01, 02, 03, 12, 13, 23`. -/
def edgeK4 : Fin 6 → Fin 4 × Fin 4
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (0, 2)
  | ⟨2, _⟩ => (0, 3)
  | ⟨3, _⟩ => (1, 2)
  | ⟨4, _⟩ => (1, 3)
  | ⟨5, _⟩ => (2, 3)

/-- The subgraph of `K_4` spanned by an edge subset `Z : Finset (Fin 6)`. -/
def k4Subgraph (Z : Finset (Fin 6)) : SimpleGraph (Fin 4) where
  Adj u v := ∃ e ∈ Z, edgeK4 e = (u, v) ∨ edgeK4 e = (v, u)
  symm := ⟨fun _ _ ⟨e, he, hor⟩ => ⟨e, he, hor.symm⟩⟩
  loopless := ⟨fun u ⟨e, _, hor⟩ => by
    fin_cases e <;> fin_cases u <;> simp [edgeK4] at hor⟩

/-- The four triangle edge sets of `K_4`. -/
def isTriangleK4 (Z : Finset (Fin 6)) : Bool :=
  decide (Z = {0, 1, 3} ∨ Z = {0, 2, 4} ∨ Z = {1, 2, 5} ∨ Z = {3, 4, 5})

/-- Explicit rank function of the cycle matroid `M(K_4)`. -/
def rankK4 (Z : Finset (Fin 6)) : ℕ :=
  if Z.card ≤ 2 then Z.card
  else if isTriangleK4 Z then 2
  else 3

/-- Left (`Fin (2 * t)`) coordinates of a subset of `Fin (2 * t) ⊕ Fin 6`. -/
def leftPart {t : ℕ} (X : Finset (Fin (2 * t) ⊕ Fin 6)) : Finset (Fin (2 * t)) :=
  Finset.univ.filter (fun i => Sum.inl i ∈ X)

/-- Right (`Fin 6`, i.e., `E(K_4)`) coordinates of a subset of `Fin (2 * t) ⊕ Fin 6`. -/
def rightPart {t : ℕ} (X : Finset (Fin (2 * t) ⊕ Fin 6)) : Finset (Fin 6) :=
  Finset.univ.filter (fun e => Sum.inr e ∈ X)

/-- Independence predicate of the Seymour-Walton paving matroid `M(A, B, E(K_4))`. -/
def swIndep (t : ℕ) (A : Finset (Fin (2 * t))) (X : Finset (Fin (2 * t) ⊕ Fin 6)) : Prop :=
  (leftPart X ∩ A).card + (rightPart X).card ≤ t + rankK4 (rightPart X) ∧ X.card ≤ t + 3

/-- Adaptive deterministic independence-oracle decision tree. -/
inductive QueryAlg (α : Type) where
  | answer (b : Bool) : QueryAlg α
  | query (S : Finset α) (onTrue onFalse : QueryAlg α) : QueryAlg α

/-- Execution of an adaptive query algorithm against an independence oracle. -/
def QueryAlg.eval {α : Type} (oracle : Finset α → Bool) : QueryAlg α → Bool
  | .answer b => b
  | .query S t f => if oracle S then t.eval oracle else f.eval oracle

/-- Worst-case number of oracle queries asked by `alg`. -/
def QueryAlg.depth {α : Type} : QueryAlg α → ℕ
  | .answer _ => 0
  | .query _ t f => 1 + max t.depth f.depth

theorem main :
    (∀ B₁ B₂ : Finset (Fin 3), B₁.card = 2 → B₂.card = 2 →
      ∃ f : Equiv.Perm (Fin 3), B₁.image f = B₂ ∧
        ∀ X : Finset (Fin 3), X ⊆ B₁ → ((B₁ \ X) ∪ X.image f).card = 2) ∧
    (∀ (α : Type) [DecidableEq α] (M : FinsetMatroid α),
      (M.IsSBO ↔ M.IsSBOSymm) ∧
      (M.IsSBO → M.IsBO) ∧
      (∀ r : ℕ, M.IsUniform r → M.IsSBO) ∧
      (∀ B₁ B₂ f, M.IsBase B₁ → M.IsBase B₂ → Set.BijOn f (B₁ : Set α) (B₂ : Set α) →
        (∀ e ∈ B₁, M.IsBase (insert (f e) (B₁.erase e))) →
        ∀ e ∈ B₁ ∩ B₂, f e = e)) ∧
    (∃ MK4 : FinsetMatroid (Fin 6),
      MK4.ground = Finset.univ ∧
      (∀ Z : Finset (Fin 6), MK4.Indep Z ↔ rankK4 Z = Z.card) ∧
      (∀ Z : Finset (Fin 6), MK4.Indep Z ↔ (k4Subgraph Z).IsAcyclic) ∧
      MK4.IsPaving 3 ∧
      ¬ MK4.IsBO ∧ ¬ MK4.IsSBO) ∧
    (∀ (t : ℕ) (A : Finset (Fin (2 * t))), A.card = t →
      ∃ M : FinsetMatroid (Fin (2 * t) ⊕ Fin 6),
        M.ground = Finset.univ ∧
        (∀ X, M.Indep X ↔ swIndep t A X) ∧
        M.IsPaving (t + 3) ∧
        (∀ Y : Finset (Fin 6),
          M.Indep (A.image Sum.inl ∪ Y.image Sum.inr) ↔ rankK4 Y = Y.card) ∧
        ¬ M.IsBO ∧ ¬ M.IsSBO) ∧
    (∀ (t : ℕ) (alg : QueryAlg (Fin (2 * t) ⊕ Fin 6)),
      ((∀ (M : FinsetMatroid (Fin (2 * t) ⊕ Fin 6)) (oracle : Finset (Fin (2 * t) ⊕ Fin 6) → Bool),
          M.ground = Finset.univ → M.IsPaving (t + 3) →
          (∀ X, oracle X = true ↔ M.Indep X) →
          (alg.eval oracle = true ↔ M.IsSBO)) ∨
       (∀ (M : FinsetMatroid (Fin (2 * t) ⊕ Fin 6)) (oracle : Finset (Fin (2 * t) ⊕ Fin 6) → Bool),
          M.ground = Finset.univ → M.IsPaving (t + 3) →
          (∀ X, oracle X = true ↔ M.Indep X) →
          (alg.eval oracle = true ↔ M.IsBO))) →
      Nat.choose (2 * t) t ≤ alg.depth * (2 * t + 1) ^ 3) ∧
    (∀ C d : ℕ, ∃ t : ℕ,
      ∀ alg : QueryAlg (Fin (2 * t) ⊕ Fin 6),
        ((∀ (M : FinsetMatroid (Fin (2 * t) ⊕ Fin 6)) (oracle : Finset (Fin (2 * t) ⊕ Fin 6) → Bool),
            M.ground = Finset.univ → M.IsPaving (t + 3) →
            (∀ X, oracle X = true ↔ M.Indep X) →
            (alg.eval oracle = true ↔ M.IsSBO)) ∨
         (∀ (M : FinsetMatroid (Fin (2 * t) ⊕ Fin 6)) (oracle : Finset (Fin (2 * t) ⊕ Fin 6) → Bool),
            M.ground = Finset.univ → M.IsPaving (t + 3) →
            (∀ X, oracle X = true ↔ M.Indep X) →
            (alg.eval oracle = true ↔ M.IsBO))) →
        C * (2 * t + 6) ^ d < alg.depth) := by
  sorry

end OMA.S_mo_194006_c2
