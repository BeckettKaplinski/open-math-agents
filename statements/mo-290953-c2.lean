-- corrects: mo-290953
import Mathlib

/-!
# Convexity, optimality, zero-KL criterion, and EM updates for Markov mixtures

MathOverflow 290953 (score 3, 0 answers, 11 question comments of score 0) asks
to minimize the sum of row-wise KL divergences
`∑ i, ∑ j, D(p̂(j | i) ‖ α * r(j) + (1 - α) * q(j | i))`
over probability distributions `r` and `q i` for a fixed mixture parameter
`α ∈ [0, 1]`, and asks for simple iterative update equations (the comments also
ask whether the problem is convex for fixed `α` and note non-identifiability).

The parent statement `mo-290953` (by @Genbox, Codex) was flagged on 2026-12-13
(PR #186865) because it only verified that convex mixtures of probability rows
are probability rows, without addressing the KL optimization problem.

This corrected edition states:
1. The parent feasibility statement verbatim.
2. Nonnegativity (Gibbs' inequality) of the extended-real KL objective `klObj`
   (using the standard conventions `0 log 0 = 0` and `a log(a / 0) = +∞` for
   `a > 0`), and agreement with `klObjReal` on the positive-support domain.
3. Exact zero-KL characterization for all `α ∈ [0, 1]`: a feasible pair `(r, q)`
   achieves `klObj = 0` iff `α ≤ ∑ j, min_i p̂(i, j)`.
4. Non-identifiability characterization for `α ∈ (0, 1)`: two feasible pairs
   give the same mixture iff `q₁ i j - q₂ i j = -(α / (1 - α)) * (r₁ j - r₂ j)`
   for all `i, j`; and for any zeroth-order empirical matrix `p̂ i j = s j` with
   two positive entries, infinitely many feasible pairs achieve `klObj = 0`.
5. Joint convexity (`ConvexOn ℝ`) of `klObjReal` on the feasible positive-support
   domain for every fixed `α ∈ [0, 1]` (resolving the convexity question asked
   in the comments).
6. Existence of a global minimizer of `klObj` over all feasible `(r, q)`.
7. Necessary and sufficient KKT optimality conditions for global minimizers on
   the feasible positive-support domain.
8. Explicit closed-form EM multiplicative updates `(emStepR, emStepQ)`:
   - feasibility and full positive-support invariance for all `α ∈ [0, 1]`;
   - exact monotone descent inequality
     `klObjReal(r, q) - klObjReal(r', q') ≥ emMassR * KL(r' ‖ r) + ∑ i, emMassQ i * KL(q' i ‖ q i) ≥ 0`;
   - convergence of `klObjReal(r_t, q_t)` to a nonnegative limit and vanishing of
     each weighted step KL divergence `emMassR_t * KL(r_{t+1} ‖ r_t) → 0` and
     `emMassQ_t i * KL(q_{t+1} i ‖ q_t i) → 0`;
   - every fixed point with full positive support on `supp(p̂)` satisfies the KKT
     conditions and is a global minimizer of `klObj` over all feasible pairs;
   - an explicit `2 × 2` example at `α = 1 / 2` showing that a boundary fixed
     point with a zero entry in `r` can be strictly suboptimal.

Not covered: global convergence of arbitrary interior-initialized EM iterates
to the global minimum value (as opposed to objective monotonicity and vanishing
step divergences), convergence rates, out-of-sample generalization, and tuning
or identifiability when `α` is treated as a free parameter.

Source: https://mathoverflow.net/questions/290953
Parent formalization: @Genbox (Codex).
Credit: @Genbox, @yhay81
-/

namespace OMA.S_mo_290953_c2

open scoped BigOperators

/-- A vector on a finite type is a probability distribution. -/
def IsProb {K : Type*} [Fintype K] (p : K → ℝ) : Prop :=
  (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1

/-- A mixture parameter pair `(r, q)` is feasible if `r` and every row `q i` are probabilities. -/
def IsFeasible {I J : Type*} [Fintype J] (r : J → ℝ) (q : I → J → ℝ) : Prop :=
  IsProb r ∧ ∀ i, IsProb (q i)

/-- The mixed transition matrix `p(j | i) = α r(j) + (1 - α) q(j | i)`. -/
def mix {I J : Type*} (α : ℝ) (r : J → ℝ) (q : I → J → ℝ) (i : I) (j : J) : ℝ :=
  α * r j + (1 - α) * q i j

/-- Extended-real KL summand with `0 log 0 = 0` and `a log(a / 0) = +∞` for `a > 0`. -/
noncomputable def klTermE (a b : ℝ) : EReal :=
  if a = 0 then 0 else if b = 0 then ⊤ else ((a * Real.log (a / b) : ℝ) : EReal)

/-- Extended-real sum of row-wise KL divergences `∑ i, ∑ j, D(p̂(j | i) ‖ p(j | i))`. -/
noncomputable def klObj {I J : Type*} [Fintype I] [Fintype J]
    (phat : I → J → ℝ) (α : ℝ) (r : J → ℝ) (q : I → J → ℝ) : EReal :=
  ∑ i : I, ∑ j : J, klTermE (phat i j) (mix α r q i j)

/-- Real-valued sum of row-wise KL divergences on the positive-support domain. -/
noncomputable def klObjReal {I J : Type*} [Fintype I] [Fintype J]
    (phat : I → J → ℝ) (α : ℝ) (r : J → ℝ) (q : I → J → ℝ) : ℝ :=
  ∑ i : I, ∑ j : J, phat i j * Real.log (phat i j / mix α r q i j)

/-- Standard real-valued KL divergence `∑ j, a j * log(a j / b j)`. -/
noncomputable def klDivReal {J : Type*} [Fintype J] (a b : J → ℝ) : ℝ :=
  ∑ j : J, a j * Real.log (a j / b j)

/-- The mixture covers the support of every empirical row `p̂ i`. -/
def HasPosSupp {I J : Type*} (phat : I → J → ℝ) (α : ℝ) (r : J → ℝ) (q : I → J → ℝ) : Prop :=
  ∀ i j, 0 < phat i j → 0 < mix α r q i j

/-- Both `r` and `q` are strictly positive wherever `p̂` is positive. -/
def HasFullPosSupp {I J : Type*} (phat : I → J → ℝ) (r : J → ℝ) (q : I → J → ℝ) : Prop :=
  ∀ i j, 0 < phat i j → 0 < r j ∧ 0 < q i j

/-- Negative partial derivative of `klObjReal` with respect to `r j`. -/
noncomputable def gradR {I J : Type*} [Fintype I]
    (phat : I → J → ℝ) (α : ℝ) (r : J → ℝ) (q : I → J → ℝ) (j : J) : ℝ :=
  ∑ i : I, α * (phat i j / mix α r q i j)

/-- Negative partial derivative of `klObjReal` with respect to `q i j`. -/
noncomputable def gradQ {I J : Type*}
    (phat : I → J → ℝ) (α : ℝ) (r : J → ℝ) (q : I → J → ℝ) (i : I) (j : J) : ℝ :=
  (1 - α) * (phat i j / mix α r q i j)

/-- Unnormalized EM update for the zeroth-order component `r`. -/
noncomputable def emNumR {I J : Type*} [Fintype I]
    (phat : I → J → ℝ) (α : ℝ) (r : J → ℝ) (q : I → J → ℝ) (j : J) : ℝ :=
  r j * gradR phat α r q j

/-- Total responsibility mass assigned to `r`. -/
noncomputable def emMassR {I J : Type*} [Fintype I] [Fintype J]
    (phat : I → J → ℝ) (α : ℝ) (r : J → ℝ) (q : I → J → ℝ) : ℝ :=
  ∑ j : J, emNumR phat α r q j

/-- Closed-form EM multiplicative update for `r`. -/
noncomputable def emStepR {I J : Type*} [Fintype I] [Fintype J]
    (phat : I → J → ℝ) (α : ℝ) (r : J → ℝ) (q : I → J → ℝ) (j : J) : ℝ :=
  if emMassR phat α r q = 0 then r j else emNumR phat α r q j / emMassR phat α r q

/-- Unnormalized EM update for row `i` of the first-order component `q`. -/
noncomputable def emNumQ {I J : Type*}
    (phat : I → J → ℝ) (α : ℝ) (r : J → ℝ) (q : I → J → ℝ) (i : I) (j : J) : ℝ :=
  q i j * gradQ phat α r q i j

/-- Total responsibility mass assigned to row `i` of `q`. -/
noncomputable def emMassQ {I J : Type*} [Fintype J]
    (phat : I → J → ℝ) (α : ℝ) (r : J → ℝ) (q : I → J → ℝ) (i : I) : ℝ :=
  ∑ j : J, emNumQ phat α r q i j

/-- Closed-form EM multiplicative update for `q`. -/
noncomputable def emStepQ {I J : Type*} [Fintype J]
    (phat : I → J → ℝ) (α : ℝ) (r : J → ℝ) (q : I → J → ℝ) (i : I) (j : J) : ℝ :=
  if emMassQ phat α r q i = 0 then q i j else emNumQ phat α r q i j / emMassQ phat α r q i

/-- Iterated EM update starting from `(r0, q0)`. -/
noncomputable def emIter {I J : Type*} [Fintype I] [Fintype J]
    (phat : I → J → ℝ) (α : ℝ) (r0 : J → ℝ) (q0 : I → J → ℝ) :
    ℕ → (J → ℝ) × (I → J → ℝ)
  | 0 => (r0, q0)
  | t + 1 =>
    let p := emIter phat α r0 q0 t
    (emStepR phat α p.1 p.2, emStepQ phat α p.1 p.2)

theorem main :
    /- (1) Parent mo-290953 verbatim: mixtures of probability rows are probability rows. -/
    (∀ {I J : Type*} [Fintype J] (r : J → ℝ) (q : I → J → ℝ) (α : ℝ),
      0 ≤ α → α ≤ 1 → (∀ j, 0 ≤ r j) → (∀ i j, 0 ≤ q i j) →
      (∑ j, r j) = 1 → (∀ i, (∑ j, q i j) = 1) →
      ∀ i, (∀ j, 0 ≤ α * r j + (1 - α) * q i j) ∧
        (∑ j, (α * r j + (1 - α) * q i j)) = 1) ∧
    /- (2) Gibbs' inequality and positive-support evaluation of `klObj`. -/
    (∀ {I J : Type*} [Fintype I] [Fintype J]
      (phat : I → J → ℝ) (α : ℝ) (r : J → ℝ) (q : I → J → ℝ),
      0 ≤ α → α ≤ 1 → (∀ i, IsProb (phat i)) → IsFeasible r q →
      (0 : EReal) ≤ klObj phat α r q ∧
      (HasPosSupp phat α r q → klObj phat α r q = (klObjReal phat α r q : EReal)) ∧
      (¬ HasPosSupp phat α r q → klObj phat α r q = ⊤)) ∧
    /- (3) Exact zero-KL criterion: `min = 0` iff `α ≤ ∑ j, min_i p̂(i, j)`. -/
    (∀ {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
      (phat : I → J → ℝ) (α : ℝ),
      0 ≤ α → α ≤ 1 → (∀ i, IsProb (phat i)) →
      ((∃ r q, IsFeasible r q ∧ klObj phat α r q = 0) ↔
        α ≤ ∑ j : J, Finset.univ.inf' Finset.univ_nonempty (fun i => phat i j))) ∧
    /- (4) Non-identifiability for fixed `α ∈ (0, 1)`. -/
    ((∀ {I J : Type*} (α : ℝ) (r₁ r₂ : J → ℝ) (q₁ q₂ : I → J → ℝ),
        0 < α → α < 1 →
        ((∀ i j, mix α r₁ q₁ i j = mix α r₂ q₂ i j) ↔
          ∀ i j, q₁ i j - q₂ i j = -(α / (1 - α)) * (r₁ j - r₂ j))) ∧
      (∀ {I J : Type*} [Fintype I] [Fintype J] (s : J → ℝ) (α : ℝ),
        0 < α → α < 1 → IsProb s →
        (∃ j₁ j₂ : J, j₁ ≠ j₂ ∧ 0 < s j₁ ∧ 0 < s j₂) →
        Set.Infinite {p : (J → ℝ) × (I → J → ℝ) |
          IsFeasible p.1 p.2 ∧ klObj (fun _ => s) α p.1 p.2 = 0})) ∧
    /- (5) Joint convexity of `klObjReal` on the feasible positive-support domain. -/
    (∀ {I J : Type*} [Fintype I] [Fintype J] (phat : I → J → ℝ) (α : ℝ),
      0 ≤ α → α ≤ 1 → (∀ i, IsProb (phat i)) →
      ConvexOn ℝ
        {p : (J → ℝ) × (I → J → ℝ) | IsFeasible p.1 p.2 ∧ HasPosSupp phat α p.1 p.2}
        (fun p => klObjReal phat α p.1 p.2)) ∧
    /- (6) Existence of a global minimizer of `klObj` over all feasible pairs. -/
    (∀ {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
      (phat : I → J → ℝ) (α : ℝ),
      0 ≤ α → α ≤ 1 → (∀ i, IsProb (phat i)) →
      ∃ rstar qstar, IsFeasible rstar qstar ∧ HasPosSupp phat α rstar qstar ∧
        ∀ r q, IsFeasible r q → klObj phat α rstar qstar ≤ klObj phat α r q) ∧
    /- (7) Necessary and sufficient KKT conditions for global optimality. -/
    (∀ {I J : Type*} [Fintype I] [Fintype J]
      (phat : I → J → ℝ) (α : ℝ) (rstar : J → ℝ) (qstar : I → J → ℝ),
      0 ≤ α → α ≤ 1 → (∀ i, IsProb (phat i)) →
      IsFeasible rstar qstar → HasPosSupp phat α rstar qstar →
      ((∀ r q, IsFeasible r q → klObj phat α rstar qstar ≤ klObj phat α r q) ↔
        ((∀ j, gradR phat α rstar qstar j ≤ emMassR phat α rstar qstar) ∧
         (∀ j, 0 < rstar j → gradR phat α rstar qstar j = emMassR phat α rstar qstar) ∧
         (∀ i j, gradQ phat α rstar qstar i j ≤ emMassQ phat α rstar qstar i) ∧
         (∀ i j, 0 < qstar i j → gradQ phat α rstar qstar i j = emMassQ phat α rstar qstar i)))) ∧
    /- (8) Closed-form EM updates: invariance, exact monotone descent, convergence,
       interior fixed points are global minimizers, and suboptimal boundary fixed point. -/
    ((∀ {I J : Type*} [Fintype I] [Fintype J]
        (phat : I → J → ℝ) (α : ℝ) (r : J → ℝ) (q : I → J → ℝ),
        0 ≤ α → α ≤ 1 → (∀ i, IsProb (phat i)) →
        IsFeasible r q → HasFullPosSupp phat r q →
        let r' := emStepR phat α r q
        let q' := emStepQ phat α r q
        IsFeasible r' q' ∧ HasFullPosSupp phat r' q' ∧
        0 ≤ emMassR phat α r q * klDivReal r' r +
            ∑ i : I, emMassQ phat α r q i * klDivReal (q' i) (q i) ∧
        emMassR phat α r q * klDivReal r' r +
            ∑ i : I, emMassQ phat α r q i * klDivReal (q' i) (q i) ≤
          klObjReal phat α r q - klObjReal phat α r' q') ∧
      (∀ {I J : Type*} [Fintype I] [Fintype J]
        (phat : I → J → ℝ) (α : ℝ) (r0 : J → ℝ) (q0 : I → J → ℝ),
        0 ≤ α → α ≤ 1 → (∀ i, IsProb (phat i)) →
        IsFeasible r0 q0 → HasFullPosSupp phat r0 q0 →
        let seq := emIter phat α r0 q0
        ∃ L : ℝ, 0 ≤ L ∧
          Filter.Tendsto (fun t => klObjReal phat α (seq t).1 (seq t).2)
            Filter.atTop (nhds L) ∧
          Filter.Tendsto (fun t =>
            emMassR phat α (seq t).1 (seq t).2 * klDivReal (seq (t + 1)).1 (seq t).1)
            Filter.atTop (nhds 0) ∧
          ∀ i : I, Filter.Tendsto (fun t =>
            emMassQ phat α (seq t).1 (seq t).2 i * klDivReal ((seq (t + 1)).2 i) ((seq t).2 i))
            Filter.atTop (nhds 0)) ∧
      (∀ {I J : Type*} [Fintype I] [Fintype J]
        (phat : I → J → ℝ) (α : ℝ) (r : J → ℝ) (q : I → J → ℝ),
        0 ≤ α → α ≤ 1 → (∀ i, IsProb (phat i)) →
        IsFeasible r q → HasFullPosSupp phat r q →
        emStepR phat α r q = r → emStepQ phat α r q = q →
        ∀ r' q', IsFeasible r' q' → klObj phat α r q ≤ klObj phat α r' q') ∧
      (let phat : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else 0
       let r : Fin 2 → ℝ := ![1, 0]
       let q : Fin 2 → Fin 2 → ℝ := phat
       let rstar : Fin 2 → ℝ := ![1 / 2, 1 / 2]
       (∀ i, IsProb (phat i)) ∧ IsFeasible r q ∧ HasPosSupp phat (1 / 2) r q ∧
       emStepR phat (1 / 2) r q = r ∧ emStepQ phat (1 / 2) r q = q ∧
       IsFeasible rstar phat ∧
       klObj phat (1 / 2) rstar phat < klObj phat (1 / 2) r q)) := by
  sorry

end OMA.S_mo_290953_c2
