-- corrects: arxiv-1912.07481
import Mathlib

/-!
# Iteration complexity lower bounds for strongly convex-strongly concave saddle point problems

Source: https://arxiv.org/abs/1912.07481 (Junyu Zhang, Mingyi Hong, and Shuzhong Zhang,
*On Lower Iteration Complexity Bounds for the Saddle Point Problems*)

This corrects `arxiv-1912.07481`, which formalized only the two auxiliary results
Proposition 3.1 (zero-chain property) and Lemma 3.3 (approximate dual solution for the proximal
instance) without stating the paper's lower complexity bound theorems.

This edition keeps the parent's `A`, `q`, `yhat`, `e1`, Proposition 3.1, and Lemma 3.3 verbatim
in Part 1, and adds the paper's main lower bound results:

* **Part 1 (parent `arxiv-1912.07481` verbatim):** Proposition 3.1 and Lemma 3.3.
* **Part 2 (Theorem 3.1 and Proposition 3.1 / Remark 3.2, proximal linear-span class):**
  For any `μx, μy, Lxy > 0` and the bilinearly coupled worst-case problem
  `Fprox n μx μy Lxy b x y = (μx / 2) ‖x‖² + (Lxy / 2) ⟪x, A n y⟫ - (μy / 2) ‖y‖² - ⟪b, y⟫`
  with `b = -(Lxy² / (4 μx)) e₁` and `n ≥ max 1 (2 * ((k + 1) / 2))`,
  `q α ^ (n / 2) ≤ μx μy / (√2 Lxy²)`:
  - `A n` is symmetric with spectral norm bound `‖A n v‖ ≤ 2 ‖v‖` (so `Fprox ∈ B(Lxy, μx, μy)`).
  - `Fprox` has a unique saddle point `(x*, y*)` satisfying `(A n ^ 2 + α I) y* = e₁`.
  - Every `(x̃, ỹ)` in the proximal linear-span subspaces `H_x^k × H_y^k` (and in fact any `x̃` and
    any `ỹ` supported on the first `⌈k/2⌉` coordinates) satisfies
    `‖ỹ - y*‖² ≥ q α ^ (2 * ⌈k/2⌉) / 16 * ‖y*‖²` and
    `max_y Fprox(x̃, y) - min_x Fprox(x, ỹ) ≥ q α ^ (2 * ⌈k/2⌉) * μy * ‖y*‖² / 32`.
  - Whenever `k` is even or `1 / 2 ≤ q α`, this yields the paper's exact `q α ^ k` bounds.
    (Note: for odd `k` with small `q α`, the paper's literal `q ^ k / 16` can exceed
    `q ^ (2 * ⌈k/2⌉) = q ^ (k + 1)` — e.g. `k = 1`, `q < 1/16` — so we state the exact
    `q ^ (2 * ⌈k/2⌉)` bound in general and `q ^ k` under `Even k ∨ 1 / 2 ≤ q α`.)
  - Explicit iteration complexity lower bound from `gap ≤ ε` and the quantitative rate bound
    `ln(q⁻¹) ≤ 2 (1 + √2) √(μx μy / Lxy²)` when `μx μy ≤ Lxy²`.
* **Part 3 (Lemma A.1 / Lemma 3.1 of Xu and Theorem 3.2, general deterministic proximal class):**
  - Householder orthogonal extension lemma (`lemma:yyx`): for proper subspaces `X < Xbar` of `ℝ^n`
    and any `xbar`, there exists an orthogonal matrix `Γ` fixing `X` pointwise with `Γ xbar ∈ Xbar`.
  - Adversary rotation theorem (`theorem:gen-prox`): for any deterministic proximal algorithm
    `A = (Ax, Ay, Au, Av)` interacting with `F_{U,V}` only via `Uᵀ A V`, `Vᵀ Aᵀ U`, and exact
    proximal maps of `f(x) = (μx / 2) ‖x‖²` and `g_V(y) = (μy / 2) ‖y‖² + ⟪Vᵀ b, y⟫` starting from
    `(0, 0)`, and any `k ≥ 1`, `n ≥ 4k + 2` with `q α ^ (n / 2) ≤ μx μy / (√2 Lxy²)`, there exist
    orthogonal matrices `U, V` such that the iterates stay in the rotated nested subspaces and the
    output satisfies `‖ỹ^k - Vᵀ y*‖² ≥ q α ^ (4k) / 16 * ‖y*‖²` and
    `gap_{U,V}(x̃^k, ỹ^k) ≥ q α ^ (4k) * μy * ‖y*‖² / 32`.
* **Part 4 (Lemmas 4.2–4.4 and Theorem 4.1, pure first-order linear-span class):**
  - Exact root estimation (`lemma:root-estimation`) for the quartic
    `1 - (4 + α) x + (6 + 2α + β) x² - (4 + α) x³ + x⁴ = 0` inside the paper's exact interval
    `(1 - (1/2 + √S / (2√2))⁻¹, 1 - (1/2 + √(S - 1) / 2)⁻¹)` where
    `S = Lx / μx + Lxy² / (μx μy) + Ly / μy`.
  - Exact inverse formula `A⁻¹[i,j] = 1` iff `i + j ≤ n - 1`, approximate solution
    `x̂*_i = q_pure ^ i`, and error bound `‖x̂* - x*‖ ≤ ((7 + α) / β) * q_pure ^ n` for
    `(A⁴ + α A² + β I) x* = b̂` (`lemma:apxsolu-pure`).
  - For the pure first-order worst-case problem `Fpure` with `n ≥ 4`, `k ≥ 1`, `2k ≤ n`, and
    `q_pure ^ (n / 2 - 1) ≤ β / (4√2 (7 + α))`, every `(x̃, ỹ)` with `x̃` supported on the first
    `k` coordinates satisfies `‖x̃ - x*‖² ≥ q_pure ^ (2k) / 16 * ‖x*‖²` and
    `max_y Fpure(x̃, y) - min_x Fpure(x, ỹ) ≥ q_pure ^ (2k) * μx * ‖x*‖² / 32`, together with the
    explicit logarithmic iteration lower bound (`remark:complexity-pure`).

Not covered: Theorem 4.2 (adversary rotation for the pure first-order class), the convex-concave
corollaries (Section 5), randomized/stochastic algorithms, and the upper-bound optimality question
for the general regime `(Lx, Ly, Lxy, μx, μy)` (later addressed by Kovalev and Gasnikov, 2022).

Credit: @yhay81
-/

namespace OMA.S_arxiv_1912_07481_c2

open Matrix

/-- The coupling matrix of display (13): entry 1 on the anti-diagonal and -1 directly below it
(0-based: 1 where i + j = n - 1 and -1 where i + j = n). -/
def A (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i.val + j.val + 1 = n then 1 else if i.val + j.val = n then -1 else 0

/-- The root q = ((2 + α) - sqrt ((2 + α)^2 - 4)) / 2 of 1 - (2 + α) q + q^2 = 0. -/
noncomputable def q (α : ℝ) : ℝ := ((2 + α) - Real.sqrt ((2 + α) ^ 2 - 4)) / 2

/-- The approximate solution (17): the paper's i-th entry is q^i / (1 - q), for i = 1, ..., n. -/
noncomputable def yhat (n : ℕ) (α : ℝ) : Fin n → ℝ :=
  fun i => q α ^ (i.val + 1) / (1 - q α)

/-- The first unit vector e_1. -/
def e1 (n : ℕ) : Fin n → ℝ := fun i => if i.val = 0 then 1 else 0

/-- Squared Euclidean norm on `Fin n → ℝ`. -/
def normSq {n : ℕ} (v : Fin n → ℝ) : ℝ := ∑ i, v i ^ 2

/-- Euclidean norm on `Fin n → ℝ`. -/
noncomputable def eucNorm {n : ℕ} (v : Fin n → ℝ) : ℝ := Real.sqrt (normSq v)

/-- The bilinearly coupled proximal worst-case objective (12). -/
noncomputable def Fprox (n : ℕ) (μx μy Lxy : ℝ) (b x y : Fin n → ℝ) : ℝ :=
  (μx / 2) * normSq x + (Lxy / 2) * dotProduct x (A n *ᵥ y) -
    (μy / 2) * normSq y - dotProduct b y

/-- The rotated proximal objective `F_{U, V}(x, y)` for orthogonal `U, V`. -/
noncomputable def FproxRot (n : ℕ) (μx μy Lxy : ℝ) (b : Fin n → ℝ) (U V : Matrix (Fin n) (Fin n) ℝ)
    (x y : Fin n → ℝ) : ℝ :=
  Fprox n μx μy Lxy b (U *ᵥ x) (V *ᵥ y)

/-- Duality gap `sup_y F(x, y) - inf_x F(x, y)` written via the exact saddle-point
characterization `∀ y', F(x, y') - F(x', y) ≤ gap` (achieved at the quadratic maximizer/minimizer). -/
def DualityGapLe {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (x y : Fin n → ℝ) (g : ℝ) : Prop :=
  ∀ x' y' : Fin n → ℝ, F x y' - F x' y ≤ g

/-- The proximal parameter vector `b = -(Lxy² / (4 μx)) e₁`. -/
noncomputable def bProx (n : ℕ) (μx Lxy : ℝ) : Fin n → ℝ :=
  fun i => -(Lxy ^ 2 / (4 * μx)) * e1 n i

/-- Run of a deterministic proximal algorithm `A = (Ax, Ay, Au, Av)` on `F_{U, V}` starting at
`(x₀, y₀) = (0, 0)`. At step `t` (0-based, producing iterate `t + 1` and output `t + 1`),
`Au t` and `Av t` receive the history `(x₀..xₜ, UᵀAV y₀..yₜ)` and `(y₀..yₜ, VᵀAU x₀..xₜ)`,
and `Ax t`, `Ay t` additionally receive `prox_{γₜ f}(uₜ)` and `prox_{σₜ g_V}(vₜ)`. -/
noncomputable def runProx {n : ℕ} (μx μy Lxy : ℝ) (b : Fin n → ℝ)
    (U V : Matrix (Fin n) (Fin n) ℝ)
    (γ σ : ℕ → ℝ)
    (Au : (t : ℕ) → (Fin (t + 1) → Fin n → ℝ) → (Fin (t + 1) → Fin n → ℝ) → Fin n → ℝ)
    (Av : (t : ℕ) → (Fin (t + 1) → Fin n → ℝ) → (Fin (t + 1) → Fin n → ℝ) → Fin n → ℝ)
    (Ax : (t : ℕ) → (Fin (t + 1) → Fin n → ℝ) → (Fin (t + 1) → Fin n → ℝ) →
      (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ))
    (Ay : (t : ℕ) → (Fin (t + 1) → Fin n → ℝ) → (Fin (t + 1) → Fin n → ℝ) →
      (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ)) :
    (k : ℕ) → (Fin (k + 1) → Fin n → ℝ) × (Fin (k + 1) → Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)
  | 0 => (fun _ => 0, fun _ => 0, 0, 0)
  | t + 1 =>
    let prev := runProx μx μy Lxy b U V γ σ Au Av Ax Ay t
    let xs := prev.1
    let ys := prev.2.1
    let Mxy := Uᵀ * A n * V
    let Myx := Vᵀ * A n * U
    let ut := Au t xs (fun j => Mxy *ᵥ ys j)
    let vt := Av t ys (fun j => Myx *ᵥ xs j)
    let pu := (1 + γ t * μx)⁻¹ • ut
    let pv := (1 + σ t * μy)⁻¹ • (vt - σ t • (Vᵀ *ᵥ b))
    let ox := Ax t xs (fun j => Mxy *ᵥ ys j) pu
    let oy := Ay t ys (fun j => Myx *ᵥ xs j) pv
    (Fin.snoc xs ox.1, Fin.snoc ys oy.1, ox.2, oy.2)

/-- The pure first-order worst-case objective (22). -/
noncomputable def Fpure (n : ℕ) (μx μy Lx Ly Lxy : ℝ) (b x y : Fin n → ℝ) : ℝ :=
  let Bx := (Lx - μx) / 4
  let By := (Ly - μy) / 4
  (1 / 2) * dotProduct x ((Bx • (A n ^ 2) + μx • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x) +
    (Lxy / 2) * dotProduct x (A n *ᵥ y) -
    (1 / 2) * dotProduct y ((By • (A n ^ 2) + μy • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ y) -
    dotProduct b y

/-- Parameters `(α_pure, β_pure)` of display (24). -/
noncomputable def alphaPure (μx μy Lx Ly Lxy : ℝ) : ℝ :=
  let Bx := (Lx - μx) / 4
  let By := (Ly - μy) / 4
  Lxy ^ 2 / (4 * Bx * By) + μx / Bx + μy / By

noncomputable def betaPure (μx μy Lx Ly : ℝ) : ℝ :=
  let Bx := (Lx - μx) / 4
  let By := (Ly - μy) / 4
  μx * μy / (Bx * By)

/-- The approximate right-hand side `b̂` of display (26). -/
def bhatPure (n : ℕ) (α β r : ℝ) : Fin n → ℝ :=
  fun i =>
    if i.val = 0 then (2 + α + β) * r - (3 + α) * r ^ 2 + r ^ 3
    else if i.val = 1 then r - 1
    else 0

/-- The approximate solution `x̂*_i = r^i` (0-based: `r^(i+1)`). -/
def xhatPure (n : ℕ) (r : ℝ) : Fin n → ℝ := fun i => r ^ (i.val + 1)

theorem main :
    -- (Part 1) Parent `arxiv-1912.07481` verbatim (Proposition 3.1 and Lemma 3.3).
    ((∀ (n k : ℕ) (v : Fin n → ℝ), 1 ≤ k → k + 1 ≤ n →
        (∀ i : Fin n, k ≤ i.val → v i = 0) →
        ∀ i : Fin n, k + 1 ≤ i.val → ((A n ^ 2) *ᵥ v) i = 0) ∧
      (∀ (n : ℕ) (α : ℝ), 0 < n → 0 < α →
        (0 < q α ∧ q α < 1 ∧ 1 - (2 + α) * q α + q α ^ 2 = 0 ∧
          ∀ t : ℝ, 1 - (2 + α) * t + t ^ 2 = 0 → q α ≤ t) ∧
        ∃ y : Fin n → ℝ, (A n ^ 2 + α • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ y = e1 n ∧
          (∀ z : Fin n → ℝ, (A n ^ 2 + α • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ z = e1 n → z = y) ∧
          eucNorm (yhat n α - y) ≤ q α ^ (n + 1) / (α * (1 - q α)))) ∧
    -- (Part 2) Proximal class properties, Theorem 3.1, and Proposition 3.1 (Remark 3.2).
    (∀ (n k : ℕ) (μx μy Lxy : ℝ), 0 < μx → 0 < μy → 0 < Lxy →
      let α := 4 * μx * μy / Lxy ^ 2
      let q0 := q α
      let b := bProx n μx Lxy
      (A n)ᵀ = A n ∧ (∀ v : Fin n → ℝ, eucNorm (A n *ᵥ v) ≤ 2 * eucNorm v) ∧
      (0 < n → 1 ≤ k → 2 * ((k + 1) / 2) ≤ n → q0 ^ ((n : ℝ) / 2) ≤ μx * μy / (Real.sqrt 2 * Lxy ^ 2) →
        ∃ (xs ys : Fin n → ℝ),
          (∀ x y : Fin n → ℝ, Fprox n μx μy Lxy b x ys ≥ Fprox n μx μy Lxy b xs ys ∧
            Fprox n μx μy Lxy b xs y ≤ Fprox n μx μy Lxy b xs ys) ∧
          (A n ^ 2 + α • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ ys = e1 n ∧
          ∀ (xt yt : Fin n → ℝ) (g ε : ℝ),
            (∀ i : Fin n, (k + 1) / 2 ≤ i.val → yt i = 0) →
            DualityGapLe (Fprox n μx μy Lxy b) xt yt g →
            q0 ^ (2 * ((k + 1) / 2)) * (normSq ys / 16) ≤ normSq (yt - ys) ∧
            q0 ^ (2 * ((k + 1) / 2)) * (μy * normSq ys / 32) ≤ g ∧
            ((Even k ∨ (1 : ℝ) / 2 ≤ q0) →
              q0 ^ k * (normSq ys / 16) ≤ normSq (yt - ys) ∧
              q0 ^ k * (μy * normSq ys / 32) ≤ g) ∧
            (0 < ε → g ≤ ε →
              Real.log (μy * normSq ys / (32 * ε)) / Real.log q0⁻¹ ≤ (k + 1 : ℝ) ∧
              ((Even k ∨ (1 : ℝ) / 2 ≤ q0) →
                Real.log (μy * normSq ys / (32 * ε)) / Real.log q0⁻¹ ≤ (k : ℝ)) ∧
              (μx * μy ≤ Lxy ^ 2 →
                (1 / (2 * (1 + Real.sqrt 2))) * Real.sqrt (Lxy ^ 2 / (μx * μy)) ≤
                  1 / Real.log q0⁻¹)))) ∧
    -- (Part 3) Lemma A.1 (Xu Lemma 3.1) and Theorem 3.2 (adversary rotation for general proximal).
    ((∀ (n : ℕ) (X Xbar : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
        (xbar : EuclideanSpace ℝ (Fin n)), X < Xbar →
        ∃ Γ : Matrix (Fin n) (Fin n) ℝ, Γᵀ * Γ = 1 ∧
          (∀ x ∈ X, WithLp.toLp 2 (Γ *ᵥ x.ofLp) = x) ∧
          WithLp.toLp 2 (Γ *ᵥ xbar.ofLp) ∈ Xbar) ∧
      (∀ (n k : ℕ) (μx μy Lxy : ℝ) (γ σ : ℕ → ℝ)
        (Au : (t : ℕ) → (Fin (t + 1) → Fin n → ℝ) → (Fin (t + 1) → Fin n → ℝ) → Fin n → ℝ)
        (Av : (t : ℕ) → (Fin (t + 1) → Fin n → ℝ) → (Fin (t + 1) → Fin n → ℝ) → Fin n → ℝ)
        (Ax : (t : ℕ) → (Fin (t + 1) → Fin n → ℝ) → (Fin (t + 1) → Fin n → ℝ) →
          (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ))
        (Ay : (t : ℕ) → (Fin (t + 1) → Fin n → ℝ) → (Fin (t + 1) → Fin n → ℝ) →
          (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ)),
        0 < μx → 0 < μy → 0 < Lxy → (∀ t, 0 ≤ γ t) → (∀ t, 0 ≤ σ t) →
        1 ≤ k → 4 * k + 2 ≤ n →
        q (4 * μx * μy / Lxy ^ 2) ^ ((n : ℝ) / 2) ≤ μx * μy / (Real.sqrt 2 * Lxy ^ 2) →
        ∃ (U V : Matrix (Fin n) (Fin n) ℝ) (ys : Fin n → ℝ),
          Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧
          (A n ^ 2 + (4 * μx * μy / Lxy ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ ys = e1 n ∧
          let res := runProx μx μy Lxy (bProx n μx Lxy) U V γ σ Au Av Ax Ay k
          let xtilde := res.2.2.1
          let ytilde := res.2.2.2
          (q (4 * μx * μy / Lxy ^ 2) ^ (4 * k) * (normSq ys / 16) ≤ normSq (ytilde - Vᵀ *ᵥ ys)) ∧
          (∀ g : ℝ, DualityGapLe (FproxRot n μx μy Lxy (bProx n μx Lxy) U V) xtilde ytilde g →
            q (4 * μx * μy / Lxy ^ 2) ^ (4 * k) * (μy * normSq ys / 32) ≤ g))) ∧
    -- (Part 4) Pure first-order class (Lemmas 4.2–4.4, Theorem 4.1, and Remark 4.1).
    (∀ (n k : ℕ) (μx μy Lx Ly Lxy : ℝ),
      0 < μx → μx < Lx → 0 < μy → μy < Ly → 0 < Lxy →
      let α := alphaPure μx μy Lx Ly Lxy
      let β := betaPure μx μy Lx Ly
      let S := Lx / μx + Lxy ^ 2 / (μx * μy) + Ly / μy
      0 < α ∧ 0 < β ∧
      ∃ r : ℝ,
        1 - (1 / 2 + Real.sqrt S / (2 * Real.sqrt 2))⁻¹ < r ∧
        r < 1 - (1 / 2 + Real.sqrt (S - 1) / 2)⁻¹ ∧
        1 - (4 + α) * r + (6 + 2 * α + β) * r ^ 2 - (4 + α) * r ^ 3 + r ^ 4 = 0 ∧
        (4 ≤ n →
          let Bx := (Lx - μx) / 4
          let By := (Ly - μy) / 4
          let Ainv : Matrix (Fin n) (Fin n) ℝ := fun i j => if i.val + j.val ≤ n - 1 then 1 else 0
          let b := (2 * Bx * By / Lxy) • (Ainv *ᵥ bhatPure n α β r)
          A n * Ainv = 1 ∧
          ∃ (xs ys : Fin n → ℝ),
            (∀ x y : Fin n → ℝ,
              Fpure n μx μy Lx Ly Lxy b x ys ≥ Fpure n μx μy Lx Ly Lxy b xs ys ∧
              Fpure n μx μy Lx Ly Lxy b xs y ≤ Fpure n μx μy Lx Ly Lxy b xs ys) ∧
            (A n ^ 4 + α • (A n ^ 2) + β • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ xs =
              bhatPure n α β r ∧
            eucNorm (xhatPure n r - xs) ≤ ((7 + α) / β) * r ^ n ∧
            (1 ≤ k → 2 * k ≤ n → r ^ ((n : ℝ) / 2 - 1) ≤ β / (4 * Real.sqrt 2 * (7 + α)) →
              ∀ (xt yt : Fin n → ℝ) (g ε : ℝ),
                (∀ i : Fin n, k ≤ i.val → xt i = 0) →
                DualityGapLe (Fpure n μx μy Lx Ly Lxy b) xt yt g →
                r ^ (2 * k) * (normSq xs / 16) ≤ normSq (xt - xs) ∧
                r ^ (2 * k) * (μx * normSq xs / 32) ≤ g ∧
                (0 < ε → g ≤ ε →
                  (1 / 2) * (Real.log (μx * normSq xs / (32 * ε)) / Real.log r⁻¹) ≤ (k : ℝ))))) := by
  sorry

end OMA.S_arxiv_1912_07481_c2
