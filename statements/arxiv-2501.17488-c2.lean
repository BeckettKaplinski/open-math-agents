-- corrects: arxiv-2501.17488
import Mathlib

/-!
# Faster Newton methods for convex and nonconvex optimization in gradient complexity

Source: https://arxiv.org/abs/2501.17488v3 (Lesi Chen, Chengchang Liu, Luo Luo, and Jingzhao
Zhang, *Faster Newton Methods for Convex and Nonconvex Optimization in Gradient Complexity*)

This corrects `arxiv-2501.17488`, which formalized only Lemma 4.2 (the one-step regret bound for
the optimistic extragradient update on a Euclidean ball) without stating the paper's main
algorithms and convergence theorems.

This edition keeps the parent's `objective` and Lemma 4.2 verbatim in Part 1, and adds the paper's
main results for nonconvex and convex optimization with `L`-Lipschitz Hessians, using explicit
constants matching the paper's asymptotic bounds:

* **Part 1 (parent `arxiv-2501.17488` verbatim):** Lemma 4.2 (`lem:eg-update`).
* **Part 2 (Nonconvex optimization — Section 4):**
  - Lemma 4.1 (`lem:o2nc`, O2NC conversion): for any `C²`, `L`-Hessian-Lipschitz `f` bounded below
    by `f*` and any sequence `Δ_1, ..., Δ_{KT}` in `B_D(0)` with `y_n = x_{n-1} + Δ_n / 2`,
    `x_n = x_{n-1} + Δ_n`, the epoch averages `ȳ^{(k)}` satisfy
    `(1/K) ∑_k ‖∇f(ȳ^{(k)})‖ ≤ (f(x_0) - f*)/(D K T) + R_T(u^{(1)}, ..., u^{(K)})/(D K T) + L T² D²`.
  - Proposition C.1 (`prop:impli-expli`): equivalence between the implicit extragradient update
    with hint `∇f(z_n) + ∇²f(z_{π(n)}) (y_{n+1} - z_n)` and the explicit trust-region step in
    Algorithm 1 (NALEN), stated via first-order optimality on any closed convex set.
  - Lemma 4.3 (`lem:reg`): for any NALEN run (with lazy Hessian period `m ≥ 1`, `π(n) = m(n/m)`,
    `η = 1 / (2(m+1)LD)`, and `Δ_0, v_0 ∈ B_D(0)`), the `K`-shifting regret satisfies
    `R_T(u^{(1)}, ..., u^{(K)}) ≤ 5 (m + 1) L K D³`.
  - Theorem 4.1 (`thm:ALEN-NC`): choosing `T = ⌈m^{1/3}⌉` and
    `D = ((f(x_0) - f*) / (N L m^{2/3}))^{1/3}`, for any `ε > 0` and
    `N ≥ max (2T) (64 m^{1/3} (f(x_0) - f*) L^{1/2} ε^{-3/2})`, the NALEN output satisfies
    `‖∇f(ŷ)‖ ≤ ε` (and when `f(x_0) = f*`, `∇f(x_0) = 0` immediately).
* **Part 3 (MS oracle sub-solver — Section 5.2):**
  - Lemma 5.2 (`lem:sub-prob-grad-dom`): for convex `C²`, `L`-Hessian-Lipschitz `f` and `γ > 0`,
    `f_{x,γ}(y) = f(y) + (γ / 3) ‖y - x‖³` is `(L + 2γ)`-Hessian-Lipschitz and satisfies the cubic
    gradient dominance inequality (16) relative to its global minimizer `y*_γ(x)`.
  - Lemma 5.3 (`lem:sub-solover`): for `σ ∈ (0, 1)` (matching Definition 5.1 and equation (36) in
    the paper's proof; the displayed statement of Lemma 5.3 wrote `σ > 0`), `γ > 0`, and `m ≥ 2`,
    one CRN step followed by `S + 1` NALEN calls of length `N = ⌈128 m^{1/3} √((L+2γ)/γ)⌉` with
    `S = ⌈(3/2) log₂((6/σ)((L+2γ)/γ)^{2/3})⌉` outputs `ŷ` satisfying the MS oracle condition
    `‖∇f_{x,γ}(ŷ)‖ ≤ σ γ ‖x - ŷ‖²`.
* **Part 4 (Convex optimization — Section 5.1):**
  - Lemma 5.1 (`lem:A-NPE`, OptANPE / Carmon et al. 2022 Theorem 1 with `s = α = 2`): given a
    `(σ, γ)`-MS oracle with `σ ∈ (0, 99/100]` and `γ > 0` on convex `f` with minimizer `x*`,
    Algorithm 2 (CALEN, with the corrected step quadratic `a'_{t+1} = (λ'_t + √(λ'_t² + 4 λ'_t A_t))/2`
    and update `x_{t+1} = y_t` in the `λ_t ≥ λ'_t` branch) achieves `f(x_T) - f(x*) ≤ ε` (or hits
    `x̄_t = y_t` with `∇f(y_t) = 0`, already optimal) for `T ≥ 34 (γ ‖x_0 - x*‖³ / ε)^{2/7}`.
  - Theorem 5.1 (`thm:ALEN`): choosing `γ = L / m^{4/3}` (`m ≥ 2`) and `σ ∈ (0, 99/100]`,
    the combined CALEN + MS-Solver reaches `f(x_T) - f(x*) ≤ ε` with explicit iteration counts
    `N ≤ 128 √3 m + 1`, `S ≤ ⌈(3/2) log₂((6/σ) 3^{2/3} m^{8/9})⌉`, and
    `T = ⌈34 m^{-8/21} (L ‖x_0 - x*‖³ / ε)^{2/7}⌉` (so total inner steps
    `O((m + m^{13/21} (L R_0³ / ε)^{2/7}) ln m)` for fixed `σ ∈ (0, 99/100]`).
* **Part 5 (Newton subproblems — Section 6, Lemma 6.1):**
  For any symmetric `d × d` real matrix `A`, `b ∈ ℝ^d`, and `D, M > 0`:
  - Any global minimizer `h*` of the trust-region subproblem on `B_D(0)` or the CRN subproblem on
    `ℝ^d` admits `τ* ≥ 0` with `(A + τ* I) h* = -b` and `A + τ* I ⪰ 0`.
  - On `(max (-λ_min(A)) 0, ∞)`, `φ_TR(τ) = ‖(A + τ I)⁻¹ b‖ - D` and
    `φ_CRN(τ) = ‖(A + τ I)⁻¹ b‖ - 2τ / M` are continuous, antitone, and convex, and any root `τ*`
    in that domain yields a global minimizer `h* = -(A + τ* I)⁻¹ b` satisfying (20).

Not covered: the strongly convex restart extension (Appendix I, Theorem I.1), the
effective-dimension runtime cost accounting in equation (2) / Section 3.2, and the open question
in the abstract and Section 5.2 of whether the gradient-complexity bounds (in particular the
extra `ln d̄` factor in the convex case) are tight.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2501_17488_c2

open scoped InnerProductSpace Matrix

/-- Parent definition: quadratic proximal objective for the extragradient update. -/
noncomputable def objective {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (η : ℝ) (g v x : E) : ℝ :=
  ⟪g, x⟫_ℝ + (1 / (2 * η)) * ‖x - v‖ ^ 2

/-- Gradient of `f : EuclideanSpace ℝ (Fin d) → ℝ` via the Riesz representation of `fderiv`. -/
noncomputable def gradE {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ f x)

/-- Hessian operator of `f : EuclideanSpace ℝ (Fin d) → ℝ` at `x`. -/
noncomputable def hessE {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  fderiv ℝ (gradE f) x

/-- `f` is `C²` with `L`-Lipschitz continuous Hessian operator. -/
def HessianLip {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) : Prop :=
  0 < L ∧ ContDiff ℝ 2 f ∧
    ∀ x y : EuclideanSpace ℝ (Fin d), ‖hessE f x - hessE f y‖ ≤ L * ‖x - y‖

/-- Lazy Hessian snapshot index `π(n) = m * ⌊n / m⌋`. -/
def snapIdx (m n : ℕ) : ℕ := m * (n / m)

/-- The `K`-shifting regret (equation (4)) of a sequence `Δ_0, ..., Δ_{KT-1}` against `u`. -/
noncomputable def shiftingRegret {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (K T : ℕ) (y Δ : ℕ → EuclideanSpace ℝ (Fin d))
    (u : ℕ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range T,
    ⟪gradE f (y (k * T + j + 1)), Δ (k * T + j + 1) - u k⟫_ℝ

/-- Predicate specifying a valid run of Algorithm 1 (NALEN) with step size `η`, radius `D`,
lazy period `m`, and initial point `x_0`. -/
def IsNALENRun {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ) (η D : ℝ)
    (x0 : EuclideanSpace ℝ (Fin d))
    (x y z Δ v : ℕ → EuclideanSpace ℝ (Fin d)) : Prop :=
  let X := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) D
  x 0 = x0 ∧ Δ 0 ∈ X ∧ v 0 ∈ X ∧
  ∀ n : ℕ,
    z n = x n + ((1 : ℝ) / 2) • Δ n ∧
    Δ (n + 1) ∈ X ∧
    IsMinOn (fun w => ⟪gradE f (z n), w⟫_ℝ +
      ((1 : ℝ) / 4) * ⟪hessE f (z (snapIdx m n)) (w - Δ n), w - Δ n⟫_ℝ +
      (1 / (2 * η)) * ‖w - v n‖ ^ 2) X (Δ (n + 1)) ∧
    x (n + 1) = x n + Δ (n + 1) ∧
    y (n + 1) = x n + ((1 : ℝ) / 2) • Δ (n + 1) ∧
    v (n + 1) ∈ X ∧
    IsMinOn (objective η (gradE f (y (n + 1))) (v n)) X (v (n + 1))

/-- The cubic-regularized proximal objective `f_{x,γ}(y) = f(y) + (γ / 3) ‖y - x‖³`. -/
noncomputable def proxCubic {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (γ : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f y + (γ / 3) * ‖y - x‖ ^ 3

/-- Monteiro-Svaiter oracle condition (Definition 5.1, equation (14)). -/
def IsMSPoint {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (σ γ : ℝ)
    (x yhat : EuclideanSpace ℝ (Fin d)) : Prop :=
  ‖gradE (proxCubic f x γ) yhat‖ ≤ σ * γ * ‖x - yhat‖ ^ 2

/-- Predicate specifying a valid run of Algorithm 2 (CALEN / OptANPE) with an MS oracle
parameterized by `(σ, γ)` (incorporating the corrected quadratic `a'_{t+1}` and `x_{t+1} = y_t`
in the `λ_t ≥ λ'_t` branch). -/
def IsOptANPERun {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (σ γ : ℝ)
    (x0 : EuclideanSpace ℝ (Fin d))
    (x xbar y v : ℕ → EuclideanSpace ℝ (Fin d))
    (A A' a a' lam lam' : ℕ → ℝ) : Prop :=
  x 0 = x0 ∧ v 0 = x0 ∧ A 0 = 0 ∧
  IsMSPoint f σ γ x0 (y 0) ∧
  lam' 0 = 1 / (γ * ‖y 0 - x0‖) ∧
  ∀ t : ℕ,
    a' (t + 1) = (lam' t + Real.sqrt (lam' t ^ 2 + 4 * lam' t * A t)) / 2 ∧
    A' (t + 1) = A t + a' (t + 1) ∧
    xbar t = (A t / A' (t + 1)) • x t + (a' (t + 1) / A' (t + 1)) • v t ∧
    (t = 0 ∨ IsMSPoint f σ γ (xbar t) (y t)) ∧
    lam t = 1 / (γ * ‖y t - xbar t‖) ∧
    (if lam t ≥ lam' t then
      a (t + 1) = a' (t + 1) ∧ A (t + 1) = A' (t + 1) ∧ x (t + 1) = y t ∧
      lam' (t + 1) = 2 * lam' t
    else
      let β := lam t / lam' t
      a (t + 1) = β * a' (t + 1) ∧ A (t + 1) = A t + a (t + 1) ∧
      x (t + 1) = (((1 - β) * A t) / A (t + 1)) • x t +
        ((β * A' (t + 1)) / A (t + 1)) • y t ∧
      lam' (t + 1) = lam' t / 2) ∧
    v (t + 1) = v t - a (t + 1) • gradE f (y t)

/-- Trust-region Newton subproblem objective (equation (18)). -/
noncomputable def trObj {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b h : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪b, h⟫_ℝ + ((1 : ℝ) / 2) * ⟪WithLp.toLp 2 (A *ᵥ h.ofLp), h⟫_ℝ

/-- Cubic-regularized Newton subproblem objective (equation (19)). -/
noncomputable def crnObj {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (M : ℝ)
    (b h : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪b, h⟫_ℝ + ((1 : ℝ) / 2) * ⟪WithLp.toLp 2 (A *ᵥ h.ofLp), h⟫_ℝ + (M / 6) * ‖h‖ ^ 3

/-- The secular curve `φ̄(τ) = ‖(A + τ I)⁻¹ b‖` on `τ > max (-λ_min(A)) 0`. -/
noncomputable def secularNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (τ : ℝ) : ℝ :=
  ‖WithLp.toLp 2 ((A + τ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ *ᵥ b.ofLp)‖

/-- Positive semidefiniteness of a real symmetric matrix. -/
def IsPSD {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ v : EuclideanSpace ℝ (Fin d), 0 ≤ ⟪WithLp.toLp 2 (M *ᵥ v.ofLp), v⟫_ℝ

theorem main :
    -- (Part 1) Parent arxiv-2501.17488 verbatim, Lemma 4.2.
    (∀ {d : ℕ} {D η : ℝ} (_ : 0 < η)
      (g h v Δ w u : EuclideanSpace ℝ (Fin d)),
      let X := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) D
      Δ ∈ X → w ∈ X → u ∈ X →
      IsMinOn (objective η h v) X Δ → IsMinOn (objective η g v) X w →
      ⟪g, Δ - u⟫_ℝ ≤
        (1 / (2 * η)) * ‖u - v‖ ^ 2 - (1 / (2 * η)) * ‖u - w‖ ^ 2 +
        η * ‖h - g‖ ^ 2 - (1 / (2 * η)) * ‖Δ - v‖ ^ 2 -
        (1 / (4 * η)) * ‖Δ - w‖ ^ 2) ∧
    -- (Part 2) Nonconvex optimization (Lemma 4.1, Proposition C.1, Lemma 4.3, and Theorem 4.1).
    ((∀ {d K T : ℕ} {L D fstar : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
        (x y Δ : ℕ → EuclideanSpace ℝ (Fin d)),
        0 < K → 0 < T → 0 < D → HessianLip f L → (∀ w, fstar ≤ f w) →
        (∀ n < K * T,
          Δ (n + 1) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) D ∧
          y (n + 1) = x n + ((1 : ℝ) / 2) • Δ (n + 1) ∧
          x (n + 1) = x n + Δ (n + 1)) →
        let u : ℕ → EuclideanSpace ℝ (Fin d) := fun k =>
          let s := ∑ j ∈ Finset.range T, gradE f (y (k * T + j + 1))
          if s = 0 then 0 else (-(D / ‖s‖)) • s
        let ybar : ℕ → EuclideanSpace ℝ (Fin d) := fun k =>
          ((1 : ℝ) / T) • ∑ j ∈ Finset.range T, y (k * T + j + 1)
        ((1 : ℝ) / K) * ∑ k ∈ Finset.range K, ‖gradE f (ybar k)‖ ≤
          (f (x 0) - fstar) / (D * K * T) +
          shiftingRegret f K T y Δ u / (D * K * T) +
          L * (T : ℝ) ^ 2 * D ^ 2) ∧
      (∀ {d : ℕ} {η : ℝ} {X : Set (EuclideanSpace ℝ (Fin d))}
        {H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
        (g Δn vn Δ1 : EuclideanSpace ℝ (Fin d)),
        0 < η → Convex ℝ X → Δ1 ∈ X → (∀ a b, ⟪H a, b⟫_ℝ = ⟪a, H b⟫_ℝ) →
        let h1 := g + (((1 : ℝ) / 2) • H (Δ1 - Δn))
        let explObj := fun w => ⟪g, w⟫_ℝ + ((1 : ℝ) / 4) * ⟪H (w - Δn), w - Δn⟫_ℝ +
          (1 / (2 * η)) * ‖w - vn‖ ^ 2
        (IsMinOn (objective η h1 vn) X Δ1 ↔
          ∀ u ∈ X, 0 ≤ ⟪g + ((1 : ℝ) / 2) • H (Δ1 - Δn) + (1 / η) • (Δ1 - vn), u - Δ1⟫_ℝ) ∧
        (IsMinOn explObj X Δ1 → IsMinOn (objective η h1 vn) X Δ1) ∧
        ((∀ v : EuclideanSpace ℝ (Fin d), -(2 / η) * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ) →
          (IsMinOn (objective η h1 vn) X Δ1 ↔ IsMinOn explObj X Δ1))) ∧
      (∀ {d m K T : ℕ} {L D fstar : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
        {x0 : EuclideanSpace ℝ (Fin d)}
        (x y z Δ v : ℕ → EuclideanSpace ℝ (Fin d)),
        1 ≤ m → 0 < D → HessianLip f L → (∀ w, fstar ≤ f w) →
        IsNALENRun f m (1 / (2 * ((m : ℝ) + 1) * L * D)) D x0 x y z Δ v →
        ∀ u : ℕ → EuclideanSpace ℝ (Fin d),
          (∀ k < K, u k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) D) →
          shiftingRegret f K T y Δ u ≤ 5 * ((m : ℝ) + 1) * L * K * D ^ 3) ∧
      (∀ {d m N : ℕ} {L fstar ε : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
        (x0 : EuclideanSpace ℝ (Fin d)),
        1 ≤ m → 0 < ε → HessianLip f L → (∀ w, fstar ≤ f w) →
        let F0 := f x0 - fstar
        let T := Nat.ceil ((m : ℝ) ^ ((1 : ℝ) / 3))
        (F0 = 0 → gradE f x0 = 0) ∧
        (0 < F0 →
          2 * T ≤ N →
          64 * (m : ℝ) ^ ((1 : ℝ) / 3) * F0 * Real.sqrt L * ε ^ (-(3 : ℝ) / 2) ≤ (N : ℝ) →
          let D := (F0 / ((N : ℝ) * L * (m : ℝ) ^ ((2 : ℝ) / 3))) ^ ((1 : ℝ) / 3)
          let η := 1 / (2 * ((m : ℝ) + 1) * L * D)
          ∀ x y z Δ v : ℕ → EuclideanSpace ℝ (Fin d),
            IsNALENRun f m η D x0 x y z Δ v →
            ∃ k < N / T,
              let ybar := ((1 : ℝ) / T) • ∑ j ∈ Finset.range T, y (k * T + j + 1)
              ‖gradE f ybar‖ ≤ ε))) ∧
    -- (Part 3) MS oracle sub-solver (Lemma 5.2 and Lemma 5.3).
    ((∀ {d : ℕ} {L γ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
        (x ystar : EuclideanSpace ℝ (Fin d)),
        0 < γ → HessianLip f L → ConvexOn ℝ Set.univ f →
        IsMinOn (proxCubic f x γ) Set.univ ystar →
        HessianLip (proxCubic f x γ) (L + 2 * γ) ∧
        ∀ y : EuclideanSpace ℝ (Fin d),
          (3 / 2) * Real.sqrt (γ / 2) * (proxCubic f x γ y - proxCubic f x γ ystar) ≤
            ‖gradE (proxCubic f x γ) y‖ ^ ((3 : ℝ) / 2) ∧
          (γ / 2) * ‖y - ystar‖ ^ 2 ≤ ‖gradE (proxCubic f x γ) y‖) ∧
      (∀ {d m : ℕ} {L σ γ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
        (x ystar : EuclideanSpace ℝ (Fin d)),
        2 ≤ m → 0 < σ → σ < 1 → 0 < γ →
        HessianLip f L → ConvexOn ℝ Set.univ f →
        IsMinOn (proxCubic f x γ) Set.univ ystar →
        let M := L + 2 * γ
        let N := Nat.ceil (128 * (m : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt (M / γ))
        let S := Nat.ceil ((3 / 2) * Real.logb 2 ((6 / σ) * (M / γ) ^ ((2 : ℝ) / 3)))
        let T := Nat.ceil ((m : ℝ) ^ ((1 : ℝ) / 3))
        ∀ yseq : ℕ → EuclideanSpace ℝ (Fin d),
          IsMinOn (fun w => proxCubic f x γ x + ⟪gradE (proxCubic f x γ) x, w - x⟫_ℝ +
            ((1 : ℝ) / 2) * ⟪hessE (proxCubic f x γ) x (w - x), w - x⟫_ℝ +
            (M / 6) * ‖w - x‖ ^ 3) Set.univ (yseq 0) →
          (∀ s ≤ S,
            let Fs := proxCubic f x γ (yseq s) - proxCubic f x γ ystar
            Fs = 0 ∧ yseq (s + 1) = yseq s ∨
            0 < Fs ∧ ∃ x' y' z' Δ' v' : ℕ → EuclideanSpace ℝ (Fin d),
              let D := (Fs / ((N : ℝ) * M * (m : ℝ) ^ ((2 : ℝ) / 3))) ^ ((1 : ℝ) / 3)
              let η := 1 / (2 * ((m : ℝ) + 1) * M * D)
              IsNALENRun (proxCubic f x γ) m η D (yseq s) x' y' z' Δ' v' ∧
              ∃ k < N / T,
                yseq (s + 1) = ((1 : ℝ) / T) • ∑ j ∈ Finset.range T, y' (k * T + j + 1) ∧
                ∀ k' < N / T,
                  ‖gradE (proxCubic f x γ) (yseq (s + 1))‖ ≤
                    ‖gradE (proxCubic f x γ)
                      (((1 : ℝ) / T) • ∑ j ∈ Finset.range T, y' (k' * T + j + 1))‖) →
          IsMSPoint f σ γ x (yseq (S + 1)))) ∧
    -- (Part 4) Convex optimization (Lemma 5.1 OptANPE and Theorem 5.1 CALEN).
    ((∀ {d T : ℕ} {σ γ ε : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
        (x0 xstar : EuclideanSpace ℝ (Fin d))
        (x xbar y v : ℕ → EuclideanSpace ℝ (Fin d))
        (A A' a a' lam lam' : ℕ → ℝ),
        0 < σ → σ ≤ 99 / 100 → 0 < γ → 0 < ε →
        Differentiable ℝ f → ConvexOn ℝ Set.univ f → IsMinOn f Set.univ xstar →
        IsOptANPERun f σ γ x0 x xbar y v A A' a a' lam lam' →
        34 * (γ * ‖x0 - xstar‖ ^ 3 / ε) ^ ((2 : ℝ) / 7) ≤ (T : ℝ) →
        (y 0 = x0 ∧ f (y 0) - f xstar = 0) ∨
        (∃ t < T, y t = xbar t ∧ f (y t) - f xstar = 0) ∨ f (x T) - f xstar ≤ ε) ∧
      (∀ {d m : ℕ} {L σ ε : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
        (x0 xstar : EuclideanSpace ℝ (Fin d)),
        2 ≤ m → 0 < L → 0 < σ → σ ≤ 99 / 100 → 0 < ε →
        HessianLip f L → ConvexOn ℝ Set.univ f → IsMinOn f Set.univ xstar →
        let γ := L / (m : ℝ) ^ ((4 : ℝ) / 3)
        let M := L + 2 * γ
        let N := Nat.ceil (128 * (m : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt (M / γ))
        let S := Nat.ceil ((3 / 2) * Real.logb 2 ((6 / σ) * (M / γ) ^ ((2 : ℝ) / 3)))
        let T := Nat.ceil (34 * (γ * ‖x0 - xstar‖ ^ 3 / ε) ^ ((2 : ℝ) / 7))
        (N : ℝ) ≤ 128 * Real.sqrt 3 * (m : ℝ) + 1 ∧
        (S : ℝ) ≤ (3 / 2) * Real.logb 2 ((6 / σ) * (3 : ℝ) ^ ((2 : ℝ) / 3) *
          (m : ℝ) ^ ((8 : ℝ) / 9)) + 1 ∧
        (T : ℝ) ≤ 34 * (m : ℝ) ^ (-(8 : ℝ) / 21) * (L * ‖x0 - xstar‖ ^ 3 / ε) ^ ((2 : ℝ) / 7) + 1 ∧
        ∀ (x xbar y v : ℕ → EuclideanSpace ℝ (Fin d)) (A A' a a' lam lam' : ℕ → ℝ),
          IsOptANPERun f σ γ x0 x xbar y v A A' a a' lam lam' →
          (y 0 = x0 ∧ f (y 0) - f xstar = 0) ∨
          (∃ t < T, y t = xbar t ∧ f (y t) - f xstar = 0) ∨ f (x T) - f xstar ≤ ε)) ∧
    -- (Part 5) Implementation details (Lemma 6.1, trust-region and CRN subproblems).
    (∀ {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian)
      (b : EuclideanSpace ℝ (Fin d)) {D M : ℝ}, 0 < D → 0 < M →
      let lmin : ℝ := if hd : 0 < d then Finset.univ.inf'
        (⟨⟨0, hd⟩, Finset.mem_univ _⟩) hA.eigenvalues else 0
      let τ0 : ℝ := max (-lmin) 0
      let φTR : ℝ → ℝ := fun τ => secularNorm A b τ - D
      let φCRN : ℝ → ℝ := fun τ => secularNorm A b τ - 2 * τ / M
      ContinuousOn φTR (Set.Ioi τ0) ∧ AntitoneOn φTR (Set.Ioi τ0) ∧
      ConvexOn ℝ (Set.Ioi τ0) φTR ∧
      ContinuousOn φCRN (Set.Ioi τ0) ∧ AntitoneOn φCRN (Set.Ioi τ0) ∧
      ConvexOn ℝ (Set.Ioi τ0) φCRN ∧
      (∀ hstar : EuclideanSpace ℝ (Fin d),
        hstar ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) D →
        IsMinOn (trObj A b) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) D) hstar →
        ∃ τstar : ℝ, 0 ≤ τstar ∧
          WithLp.toLp 2 ((A + τstar • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ hstar.ofLp) = -b ∧
          IsPSD (A + τstar • (1 : Matrix (Fin d) (Fin d) ℝ))) ∧
      (∀ hstar : EuclideanSpace ℝ (Fin d),
        IsMinOn (crnObj A M b) Set.univ hstar →
        ∃ τstar : ℝ, 0 ≤ τstar ∧
          WithLp.toLp 2 ((A + τstar • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ hstar.ofLp) = -b ∧
          IsPSD (A + τstar • (1 : Matrix (Fin d) (Fin d) ℝ))) ∧
      (∀ τstar ∈ Set.Ioi τ0, φTR τstar = 0 →
        let hstar := -WithLp.toLp 2 ((A + τstar • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ *ᵥ b.ofLp)
        0 ≤ τstar ∧
        WithLp.toLp 2 ((A + τstar • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ hstar.ofLp) = -b ∧
        IsPSD (A + τstar • (1 : Matrix (Fin d) (Fin d) ℝ)) ∧
        hstar ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) D ∧
        IsMinOn (trObj A b) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) D) hstar) ∧
      (∀ τstar ∈ Set.Ioi τ0, φCRN τstar = 0 →
        let hstar := -WithLp.toLp 2 ((A + τstar • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ *ᵥ b.ofLp)
        0 ≤ τstar ∧
        WithLp.toLp 2 ((A + τstar • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ hstar.ofLp) = -b ∧
        IsPSD (A + τstar • (1 : Matrix (Fin d) (Fin d) ℝ)) ∧
        IsMinOn (crnObj A M b) Set.univ hstar)) := by
  sorry

end OMA.S_arxiv_2501_17488_c2
