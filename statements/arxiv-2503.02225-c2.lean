-- corrects: arxiv-2503.02225
import Mathlib

/-!
# Unified Sharpness-Aware Minimization convergence under expected residual

Source: https://arxiv.org/abs/2503.02225 (Dimitris Oikonomou and Nicolas Loizou,
Sharpness-Aware Minimization - General Analysis and Improved Rates, ICLR 2025,
Sections 2, 3, Appendix A, Appendix B, and Appendix C).
Credit: @yhay81.

Why this corrected edition exists: the parent statement `statements/arxiv-2503.02225.lean`
formalizes only the elementary sequence inequality of Appendix Lemma A.8 (`lem:descent`),
omitting the Unified SAM algorithm, the Expected Residual condition (ER), the Polyak-Lojasiewicz
convergence theorems (Theorems 3.2 and 3.5, Corollaries 3.3 and 3.4), the general non-convex
convergence guarantees (Proposition 3.6 and Theorem 3.7), and the arbitrary / single-element /
tau-nice sampling Expected Residual bounds (Propositions B.1 and B.2).

This statement includes the parent theorem verbatim as its first conjunct, and then states:
1. Appendix A basics (Definition A.1 descent lemma and Lemma A.2, Lemmas A.6 and A.7 for the
   Unified SAM gradient norm and inner product, and Lemma A.8 extended to all g >= 1).
2. Theorem 3.2 (constant step-size linear convergence up to a neighborhood for mu-PL functions
   under the Expected Residual condition, with explicit rho*, gamma*, and neighborhood N; we
   add the explicit guard gamma * mu <= 1 needed when B * mu + A is small, and require the
   Lipschitz bound L on each oracle g w and the objective gradient gradF).
3. Corollary 3.3 (USAM at lam = 0 and normalized SAM at lam = 1) and Corollary 3.4
   (deterministic full-batch Unified SAM with A = 0, B = 1, C = 0, where gamma * mu <= 1 is
   implied automatically by mu <= L).
4. Theorem 3.5 (decreasing step-size O(1/t) exact convergence for mu-PL functions with
   explicit constant M = t*^2 * delta_{t*} + (Q * mu + 4 * R) / mu^2, using rho_s = rho* / 2
   so gamma_s > 0 strictly rather than gammaStar(rho*) = 0, and avoiding the off-by-one
   T - t* - 1 slip in the appendix proof).
5. Proposition 3.6 (general non-convex constant step-size bound on min_{t < T} E||grad f(x^t)||^2,
   with zero-safe multiplicative step-size guards covering B = 0 and lam = 1).
6. Theorem 3.7 (general non-convex O(1/eps^4) iteration complexity guaranteeing
   min_{t < T} E||grad f(x^t)|| <= eps, correcting two typos in the paper's displayed theorem
   statement - (i) the factor 1 / (2 L (1 - lam) sqrt(3 A L_max)) is replaced by the exact
   1 / (12 A L_max^3 (1 - lam)^2) implied by 4 T A L_max^3 gamma rho^2 (1 - lam)^2 <= 1/3 with
   rho <= 1/sqrt(T), giving term 144 A L_max^3 (1 - lam)^2 delta_0 / eps^2, and (ii) the term
   288 L_max^2 (1 - lam)^2 / eps^2 (which misses C and lam^2 and vanishes at lam = 1) is
   replaced by the exact 288 L_max^3 (C (1 - lam)^2 + lam^2) / eps^4).
7. Appendix B Propositions B.1 and B.2 (Expected Residual constants for arbitrary finite
   sampling, single-element importance sampling with exact factor 1 / n correcting the stray tau
   in B.2(1), and tau-nice minibatch sampling over Fin n for n >= 2 and 1 <= tau <= n).

Conventions: stochastic expectations over i.i.d. draws from a finite probability distribution
`p : Omega -> Real` (`0 <= p w`, `sum p = 1`) are expressed directly as finite product sums
`expAt p g rho gam lam x0 phi t` over `Fin t -> Omega`, giving exact tower property with no
measurability side conditions. Normed updates use `lam / ||g x||` with Lean's convention
`0 / 0 = 0`, matching `0` perturbation when `g x = 0`. All parameters `L_max`, `mu`, `A`, `B`,
`C` obey the explicit nonnegativity/positivity hypotheses stated in each conjunct.

Not covered: infinite-dimensional/continuous sampling distributions, Proposition B.3
(x*-convexity under tau-nice sampling), and the numerical experiments of Sections 4 and D.
-/

namespace OMA.S_arxiv_2503_02225_c2

/-- One step of Unified SAM with oracle `g`, perturbation radius `ρ`, step size `γ`, and
normalization weight `λ ∈ [0, 1]`. -/
noncomputable def samStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → E) (ρ γ lam : ℝ) (x : E) : E :=
  x - γ • g (x + (ρ * (1 - lam + lam / ‖g x‖)) • g x)

/-- The `t`-step trajectory of Unified SAM for sample sequence `ω : Fin t → Ω`. -/
noncomputable def trajFin {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Ω → E → E) (ρ γ lam : ℕ → ℝ) (x0 : E) : ∀ t : ℕ, (Fin t → Ω) → E
  | 0, _ => x0
  | t + 1, ω =>
      samStep (g (ω ⟨t, Nat.lt_succ_self t⟩)) (ρ t) (γ t) (lam t)
        (trajFin g ρ γ lam x0 t (fun i => ω i.castSucc))

/-- Exact expectation of `φ (x^t)` over i.i.d. draws `ω_0, ..., ω_{t-1} ~ p`. -/
noncomputable def expAt {E Ω : Type*} [Fintype Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Ω → ℝ) (g : Ω → E → E) (ρ γ lam : ℕ → ℝ) (x0 : E) (φ : E → ℝ) (t : ℕ) : ℝ :=
  ∑ ω : Fin t → Ω, (∏ s : Fin t, p (ω s)) * φ (trajFin g ρ γ lam x0 t ω)

/-- Expected Residual (ER) condition for finite distribution `p` and oracle `g`. -/
def SatisfiesER {E Ω : Type*} [Fintype Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Ω → ℝ) (g : Ω → E → E) (f : E → ℝ) (gradF : E → E) (fInf A B C : ℝ) : Prop :=
  ∀ x : E,
    ∑ w : Ω, p w * ‖g w x‖ ^ 2 ≤ 2 * A * (f x - fInf) + B * ‖gradF x‖ ^ 2 + C

/-- The `ρ*` threshold of Theorem 3.2. -/
noncomputable def rhoStar (L μ A B lam : ℝ) : ℝ :=
  μ / (L * (μ + 2 * (B * μ + A) * (1 - lam) ^ 2))

/-- The `γ*` threshold of Theorem 3.2. -/
noncomputable def gammaStar (L μ A B lam ρ : ℝ) : ℝ :=
  (μ - L * ρ * (μ + 2 * (B * μ + A) * (1 - lam) ^ 2)) /
    (2 * L * (B * μ + A) * (2 * L ^ 2 * ρ ^ 2 * (1 - lam) ^ 2 + 1))

/-- The neighborhood term `N` of Theorem 3.2. -/
noncomputable def plNeigh (L μ C lam ρ γ : ℝ) : ℝ :=
  (L / μ) * (C * γ + ρ * (1 + 2 * γ * L ^ 2 * ρ) * (lam ^ 2 + C * (1 - lam) ^ 2))

theorem main :
    -- (0) Parent statement (Lemma A.8) verbatim
    (∀ (r δ : ℕ → ℝ) (g N : ℝ) (T : ℕ) (hT : 0 < T),
      (∀ t, 0 ≤ r t) → (∀ t, 0 ≤ δ t) → 1 < g → 0 ≤ N →
      (∀ t < T, r t ≤ g * δ t - δ (t + 1) + N) →
      (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne') r ≤ g ^ T / T * δ 0 + N) ∧
    -- (1) Lemma A.8 extended to g >= 1
    (∀ (r δ : ℕ → ℝ) (g N : ℝ) (T : ℕ) (hT : 0 < T),
      (∀ t, 0 ≤ r t) → (∀ t, 0 ≤ δ t) → 1 ≤ g → 0 ≤ N →
      (∀ t < T, r t ≤ g * δ t - δ (t + 1) + N) →
      (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne') r ≤ g ^ T / T * δ 0 + N) ∧
    -- (2) Real inner-product space Unified SAM convergence theorems (Sections 3, A, C)
    (∀ (E Ω : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype Ω]
      (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w) (hpsum : ∑ w : Ω, p w = 1)
      (f : E → ℝ) (gradF : E → E) (g : Ω → E → E) (L fInf : ℝ) (hL : 0 < L)
      (hgrad : ∀ x, HasGradientAt f (gradF x) x)
      (hfInf : ∀ x, fInf ≤ f x)
      (hunb : ∀ x, ∑ w : Ω, p w • g w x = gradF x)
      (hg_lip : ∀ w x y, ‖g w x - g w y‖ ≤ L * ‖x - y‖),
      -- (2a) Definition A.1 descent inequality and Lemma A.2
      (∀ x y, f y ≤ f x + inner ℝ (gradF x) (y - x) + L / 2 * ‖y - x‖ ^ 2) ∧
      (∀ x, ‖gradF x‖ ^ 2 ≤ 2 * L * (f x - fInf)) ∧
      -- (2b) Lemma A.6 (gradient norm bound) and Lemma A.7 (inner product bound)
      (∀ x ρ lam, 0 ≤ ρ → 0 ≤ lam → lam ≤ 1 →
        ∑ w : Ω, p w * ‖g w (x + (ρ * (1 - lam + lam / ‖g w x‖)) • g w x)‖ ^ 2 ≤
          4 * L ^ 2 * ρ ^ 2 * lam ^ 2 +
            2 * (2 * L ^ 2 * ρ ^ 2 * (1 - lam) ^ 2 + 1) * ∑ w : Ω, p w * ‖g w x‖ ^ 2) ∧
      (∀ x ρ lam β, 0 ≤ ρ → 0 ≤ lam → lam ≤ 1 → 0 < β →
        (1 - β / 2) * ‖gradF x‖ ^ 2 - L ^ 2 * ρ ^ 2 * lam ^ 2 / β -
            L ^ 2 * ρ ^ 2 * (1 - lam) ^ 2 / β * (∑ w : Ω, p w * ‖g w x‖ ^ 2) ≤
          ∑ w : Ω, p w * inner ℝ (g w (x + (ρ * (1 - lam + lam / ‖g w x‖)) • g w x)) (gradF x)) ∧
      -- (2c) Theorem 3.2 (constant step-size PL convergence under ER)
      (∀ μ A B C lam ρ γ x0,
        0 < μ → 0 ≤ A → 0 ≤ B → 0 ≤ C → 0 < B * μ + A →
        0 ≤ lam → lam ≤ 1 →
        (∀ x, 2 * μ * (f x - fInf) ≤ ‖gradF x‖ ^ 2) →
        SatisfiesER p g f gradF fInf A B C →
        0 ≤ ρ → ρ ≤ rhoStar L μ A B lam →
        0 < γ → γ ≤ gammaStar L μ A B lam ρ → γ * μ ≤ 1 →
        ∀ t : ℕ,
          expAt p g (fun _ => ρ) (fun _ => γ) (fun _ => lam) x0 (fun x => f x - fInf) t ≤
            (1 - γ * μ) ^ t * (f x0 - fInf) + plNeigh L μ C lam ρ γ) ∧
      -- (2d) Corollary 3.3 (USAM at lam = 0 and SAM at lam = 1)
      (∀ μ A B C ρ γ x0,
        0 < μ → 0 ≤ A → 0 ≤ B → 0 ≤ C → 0 < B * μ + A →
        (∀ x, 2 * μ * (f x - fInf) ≤ ‖gradF x‖ ^ 2) →
        SatisfiesER p g f gradF fInf A B C →
        0 ≤ ρ → ρ ≤ μ / (L * (μ + 2 * (B * μ + A))) →
        0 < γ → γ ≤ (μ - L * ρ * (μ + 2 * (B * μ + A))) /
          (2 * L * (B * μ + A) * (2 * L ^ 2 * ρ ^ 2 + 1)) → γ * μ ≤ 1 →
        ∀ t : ℕ,
          expAt p g (fun _ => ρ) (fun _ => γ) (fun _ => 0) x0 (fun x => f x - fInf) t ≤
            (1 - γ * μ) ^ t * (f x0 - fInf) + (L * C / μ) * (γ + ρ * (1 + 2 * γ * L ^ 2 * ρ))) ∧
      (∀ μ A B C ρ γ x0,
        0 < μ → 0 ≤ A → 0 ≤ B → 0 ≤ C → 0 < B * μ + A →
        (∀ x, 2 * μ * (f x - fInf) ≤ ‖gradF x‖ ^ 2) →
        SatisfiesER p g f gradF fInf A B C →
        0 ≤ ρ → ρ ≤ 1 / L →
        0 < γ → γ ≤ μ * (1 - L * ρ) / (2 * L * (B * μ + A)) → γ * μ ≤ 1 →
        ∀ t : ℕ,
          expAt p g (fun _ => ρ) (fun _ => γ) (fun _ => 1) x0 (fun x => f x - fInf) t ≤
            (1 - γ * μ) ^ t * (f x0 - fInf) + (L / μ) * (C * γ + ρ * (1 + 2 * γ * L ^ 2 * ρ))) ∧
      -- (2e) Theorem 3.5 (decreasing step sizes for mu-PL functions, explicit O(1/t) bound)
      (∀ μ A B C lam x0,
        0 < μ → 0 ≤ A → 0 ≤ B → 0 ≤ C → 0 < B * μ + A →
        0 ≤ lam → lam ≤ 1 →
        (∀ x, 2 * μ * (f x - fInf) ≤ ‖gradF x‖ ^ 2) →
        SatisfiesER p g f gradF fInf A B C →
        let ρs := rhoStar L μ A B lam / 2
        let γs := gammaStar L μ A B lam ρs
        let ρt : ℕ → ℝ := fun t => min (1 / (2 * (t : ℝ) + 1)) ρs
        let γt : ℕ → ℝ := fun t => min ((2 * (t : ℝ) + 1) / (((t : ℝ) + 1) ^ 2 * μ)) γs
        0 < ρs → 0 < γs → γs * μ ≤ 1 →
        ∃ (tStar : ℕ) (M : ℝ), 0 ≤ M ∧
          ∀ t : ℕ, max 1 tStar ≤ t →
            expAt p g ρt γt (fun _ => lam) x0 (fun x => f x - fInf) t ≤ M / (t : ℝ)) ∧
      -- (2f) Proposition 3.6 (general non-convex constant step-size bound)
      (∀ A B C lam ρ γ x0 T (hT : 0 < T),
        0 ≤ A → 0 ≤ B → 0 ≤ C → 0 ≤ lam → lam ≤ 1 →
        SatisfiesER p g f gradF fInf A B C →
        0 ≤ ρ → 4 * L * ρ ≤ 1 → 8 * B * L * (1 - lam) ^ 2 * ρ ≤ 1 →
        0 < γ → 8 * B * L * γ ≤ 1 →
        (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
            (fun t => expAt p g (fun _ => ρ) (fun _ => γ) (fun _ => lam) x0
              (fun x => ‖gradF x‖ ^ 2) t) ≤
          2 * (1 + 2 * A * γ * L * (ρ * (1 - lam) ^ 2 * (1 + 2 * γ * ρ * L ^ 2) + γ)) ^ T /
              ((T : ℝ) * γ) * (f x0 - fInf) +
            2 * L * (C * γ + ρ * (1 + 2 * γ * ρ * L ^ 2) * (lam ^ 2 + C * (1 - lam) ^ 2))) ∧
      -- (2g) Theorem 3.7 (corrected non-convex iteration complexity)
      (∀ A B C lam ε x0 (T : ℕ) (hT : 0 < T),
        0 ≤ A → 0 ≤ B → 0 ≤ C → 0 ≤ lam → lam ≤ 1 → 0 < ε →
        SatisfiesER p g f gradF fInf A B C →
        let δ0 := f x0 - fInf
        let M1 := 96 * B
        let M2 := 144 * A * L ^ 2 * (1 - lam) ^ 2
        let M3 := 5184 * L * A ^ 2 * (1 - lam) ^ 4 * δ0 / ε ^ 2
        let M4 := 864 * δ0 * A / ε ^ 2
        let M5 := 144 * C / ε ^ 2
        let M6 := 288 * L ^ 2 * (C * (1 - lam) ^ 2 + lam ^ 2) / ε ^ 2
        (δ0 * L / ε ^ 2) * max M1 (max M2 (max M3 (max M4 (max M5 M6)))) ≤ (T : ℝ) →
        ∃ ρ γ : ℝ, 0 ≤ ρ ∧ 0 < γ ∧
          (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
            (fun t => expAt p g (fun _ => ρ) (fun _ => γ) (fun _ => lam) x0
              (fun x => ‖gradF x‖) t) ≤ ε)) ∧
    -- (3) Corollary 3.4 (deterministic full-batch Unified SAM, automatic gamma * mu <= 1)
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (f : E → ℝ) (gradF : E → E) (L fInf μ lam ρ γ : ℝ) (x0 : E),
      0 < L → 0 < μ → 0 ≤ lam → lam ≤ 1 →
      (∀ x, HasGradientAt f (gradF x) x) →
      (∀ x, fInf ≤ f x) →
      (∀ x y, ‖gradF x - gradF y‖ ≤ L * ‖x - y‖) →
      (∀ x, 2 * μ * (f x - fInf) ≤ ‖gradF x‖ ^ 2) →
      0 ≤ ρ → ρ ≤ 1 / (L * (1 + 2 * (1 - lam) ^ 2)) →
      0 < γ → γ ≤ (1 - L * ρ * (1 + 2 * (1 - lam) ^ 2)) /
        (2 * L * (2 * L ^ 2 * ρ ^ 2 * (1 - lam) ^ 2 + 1)) →
      ∀ t : ℕ,
        f (trajFin (fun (_ : Unit) => gradF) (fun _ => ρ) (fun _ => γ) (fun _ => lam) x0 t
          (fun _ => ())) - fInf ≤
          (1 - γ * μ) ^ t * (f x0 - fInf) +
            L * ρ * (1 + 2 * γ * L ^ 2 * ρ) * lam ^ 2 / μ) ∧
    -- (4) Appendix B Propositions B.1 and B.2 (arbitrary, single-element, and tau-nice sampling)
    (∀ (E Ω : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype Ω]
      (n : ℕ) (hn : 0 < n) (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w) (hpsum : ∑ w : Ω, p w = 1)
      (fi : Fin n → E → ℝ) (gi : Fin n → E → E) (Li : Fin n → ℝ) (fInf_i : Fin n → ℝ)
      (hLi : ∀ i, 0 < Li i)
      (hgi : ∀ i x, HasGradientAt (fi i) (gi i x) x)
      (hInf_i : ∀ i x, fInf_i i ≤ fi i x)
      (hlip_i : ∀ i x y, ‖gi i x - gi i y‖ ≤ Li i * ‖x - y‖)
      (fInf : ℝ) (hfInf : ∀ x, fInf ≤ (∑ i : Fin n, fi i x) / (n : ℝ))
      (_hfInf_ge : (∑ i : Fin n, fInf_i i) / (n : ℝ) ≤ fInf),
      let f : E → ℝ := fun x => (∑ i : Fin n, fi i x) / (n : ℝ)
      let gradF : E → E := fun x => (1 / (n : ℝ)) • ∑ i : Fin n, gi i x
      let sigStar : ℝ := (∑ i : Fin n, (fInf - fInf_i i)) / (n : ℝ)
      -- (4a) Proposition B.1 - arbitrary sampling v with E[v_i] = 1
      (∀ (v : Ω → Fin n → ℝ) (_hv_unb : ∀ i, ∑ w : Ω, p w * v w i = 1),
        let A := (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          (fun i => Li i * ∑ w : Ω, p w * (v w i) ^ 2)
        SatisfiesER p (fun w x => (1 / (n : ℝ)) • ∑ i : Fin n, v w i • gi i x)
          f gradF fInf A 0 (2 * A * sigStar)) ∧
      -- (4b) Proposition B.2(1) - single-element importance sampling (exact factor 1/n)
      (∀ (q : Fin n → ℝ) (hq : ∀ i, 0 < q i) (hqsum : ∑ i : Fin n, q i = 1),
        let A := (1 / (n : ℝ)) * (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          (fun i => Li i / q i)
        SatisfiesER q (fun i x => (1 / ((n : ℝ) * q i)) • gi i x)
          f gradF fInf A 0 (2 * A * sigStar)) ∧
      -- (4c) Proposition B.2(2) - tau-nice sampling for n >= 2 and 1 <= tau <= n
      (∀ (h2 : 2 ≤ n) (τ : ℕ) (hτ1 : 1 ≤ τ) (hτn : τ ≤ n),
        let cards := (Finset.univ : Finset (Fin n)).powersetCard τ
        let Lmax := (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ Li
        let A := ((n : ℝ) - τ) / ((τ : ℝ) * ((n : ℝ) - 1)) * Lmax
        let B := (n : ℝ) * ((τ : ℝ) - 1) / ((τ : ℝ) * ((n : ℝ) - 1))
        SatisfiesER (fun S : {S // S ∈ cards} => (1 : ℝ) / (cards.card : ℝ))
          (fun S x => (1 / (τ : ℝ)) • ∑ i ∈ S.val, gi i x)
          f gradF fInf A B (2 * A * sigStar))) := by
  sorry

end OMA.S_arxiv_2503_02225_c2
