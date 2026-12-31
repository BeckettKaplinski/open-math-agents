-- corrects: mo-286840
import Mathlib

/-!
# Rejection sampling, Dirichlet normalization, and exact series for the simplex density

MathOverflow 286840 considers the standard (K - 1)-simplex S and the unnormalized density
f(p, alpha, beta) = prod_{k=1}^K p_k^{alpha_k - 1} (1 - p_k)^{beta_k - 1}
with normalizing constant Z(alpha, beta) = int_S f(p, alpha, beta) dp and probability
density Pr(P = p) = f(p, alpha, beta) / Z(alpha, beta), and asks two questions:
(1) How to draw a sample from this distribution?
(2) Does Z have a closed form?

The earlier statement mo-286840 (by @Genbox with Codex) stated only the algebraic
exponent-collecting identity for K = 2, without formalizing the integral Z, any sampling
method, convergence conditions, or any formula for Z for general K >= 2.

This corrected edition formalizes the open (K - 1)-simplex with K = n + 1 via the first n
coordinates p : Fin n -> R with p_i > 0, sum p_i < 1, and last coordinate
p_n = 1 - sum p_i (for Lebesgue measure on Fin n -> R), and states six parts:
1. Multivariate Dirichlet beta integral (for all n : N and alpha_k > 0): integrability
   of the Dirichlet kernel prod_k p_k^{alpha_k - 1} on the open simplex and exact value
   B(alpha) = (prod_k Gamma(alpha_k)) / Gamma(sum_k alpha_k) > 0.
2. Exact integrability, normalization, and Dirichlet(alpha) rejection sampling (for all
   n >= 1, alpha_k > 0, beta_k >= 1): integrability of targetDensity, 0 < Z(alpha, beta)
   <= B(alpha), normalization integral 1, acceptance function acc(p) = prod_k (1 - p_k)^{beta_k - 1}
   in (0, 1], exact acceptance probability Z(alpha, beta) / B(alpha) under Dirichlet(alpha),
   exact conditional law of accepted draws matching targetDensity / Z on every measurable
   set, and for equal beta_k = b >= 1 the sharp AM-GM envelope bound
   acc(p) <= ((n / (n + 1))^{n + 1})^{b - 1} (attained at the barycenter p_k = 1 / (n + 1)).
3. Exact finite Gamma closed form for all integer beta_k = m_k + 1 (n >= 1, alpha_k > 0):
   expanding prod_k (1 - p_k)^{m_k} gives Z as a finite alternating sum of Dirichlet
   beta constants.
4. Exact absolutely convergent multivariate hypergeometric series (Lauricella-type) for
   all real beta_k >= 1 (n >= 1, alpha_k > 0), using the generalized binomial coefficients
   Ring.choose ((1 - beta_k) + m - 1) m; this recovers B(alpha) when all beta_k = 1 and
   terminates to part 3 for integer beta_k >= 1.
5. Exact K = 2 (n = 1) single Beta closed form for all real alpha, beta satisfying
   alpha_0 + beta_1 > 1 and alpha_1 + beta_0 > 1.
6. The parent mo-286840 K = 2 kernel identity verbatim.

Not covered: proving or refuting the existence of a single-term elementary or Gamma closed
form for Z(alpha, beta) when K >= 3 and beta is non-integer; constructing a concrete
Gamma-based sampler for the Dirichlet(alpha) proposal; and convergence/series formulas for
general K >= 3 when some beta_k < 1.

Source: https://mathoverflow.net/questions/286840 (question body; 0 answers, 3 comments)
Parent formalization: mo-286840 by @Genbox (Codex).
Credit: @yhay81
-/

open MeasureTheory

namespace OMA.S_mo_286840_c2

def openSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {p | (∀ i, 0 < p i) ∧ ∑ i : Fin n, p i < 1}

def simplexFull (n : ℕ) (p : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc p (1 - ∑ i : Fin n, p i)

noncomputable def dirichletKernel {n : ℕ} (α : Fin (n + 1) → ℝ) (p : Fin n → ℝ) : ℝ :=
  ∏ k : Fin (n + 1), Real.rpow (simplexFull n p k) (α k - 1)

noncomputable def dirichletConst {n : ℕ} (α : Fin (n + 1) → ℝ) : ℝ :=
  (∏ k : Fin (n + 1), Real.Gamma (α k)) / Real.Gamma (∑ k : Fin (n + 1), α k)

noncomputable def compFactor {n : ℕ} (β : Fin (n + 1) → ℝ) (p : Fin n → ℝ) : ℝ :=
  ∏ k : Fin (n + 1), Real.rpow (1 - simplexFull n p k) (β k - 1)

noncomputable def targetDensity {n : ℕ} (α β : Fin (n + 1) → ℝ) (p : Fin n → ℝ) : ℝ :=
  (openSimplex n).indicator (fun p => dirichletKernel α p * compFactor β p) p

noncomputable def normConst {n : ℕ} (α β : Fin (n + 1) → ℝ) : ℝ :=
  ∫ p : Fin n → ℝ, targetDensity α β p

noncomputable def genBinomCoef (γ : ℝ) (m : ℕ) : ℝ :=
  Ring.choose (γ + (m : ℝ) - 1) m

theorem main :
    (∀ (n : ℕ) (α : Fin (n + 1) → ℝ), (∀ k, 0 < α k) →
      IntegrableOn (dirichletKernel α) (openSimplex n) volume ∧
      (∫ p in openSimplex n, dirichletKernel α p) = dirichletConst α ∧
      0 < dirichletConst α) ∧
    (∀ (n : ℕ) (_hn : 1 ≤ n) (α β : Fin (n + 1) → ℝ),
      (∀ k, 0 < α k) → (∀ k, 1 ≤ β k) →
      Integrable (targetDensity α β) volume ∧
      0 < normConst α β ∧
      normConst α β ≤ dirichletConst α ∧
      (∫ p : Fin n → ℝ, targetDensity α β p / normConst α β) = 1 ∧
      (let g : (Fin n → ℝ) → ℝ :=
         (openSimplex n).indicator (fun p => dirichletKernel α p / dirichletConst α)
       let acc : (Fin n → ℝ) → ℝ := compFactor β
       (∀ p ∈ openSimplex n, 0 < acc p ∧ acc p ≤ 1) ∧
       (∫ p : Fin n → ℝ, g p * acc p) = normConst α β / dirichletConst α ∧
       (∀ s : Set (Fin n → ℝ), MeasurableSet s →
         (∫ p in s, g p * acc p) / (∫ p : Fin n → ℝ, g p * acc p) =
           ∫ p in s, targetDensity α β p / normConst α β)) ∧
      (∀ b : ℝ, 1 ≤ b → (∀ k, β k = b) →
        let env : ℝ := Real.rpow (((n : ℝ) / ((n : ℝ) + 1)) ^ (n + 1)) (b - 1)
        (∀ p ∈ openSimplex n, compFactor β p ≤ env) ∧
        compFactor β (fun _ => 1 / ((n : ℝ) + 1)) = env ∧
        normConst α β ≤ env * dirichletConst α)) ∧
    (∀ (n : ℕ) (_hn : 1 ≤ n) (α : Fin (n + 1) → ℝ) (m : Fin (n + 1) → ℕ),
      (∀ k, 0 < α k) →
      normConst α (fun k => (m k : ℝ) + 1) =
        ∑ r ∈ Fintype.piFinset (fun k => Finset.range (m k + 1)),
          (∏ k : Fin (n + 1), (-1 : ℝ) ^ (r k) * (Nat.choose (m k) (r k) : ℝ)) *
            dirichletConst (fun k => α k + (r k : ℝ))) ∧
    (∀ (n : ℕ) (_hn : 1 ≤ n) (α β : Fin (n + 1) → ℝ),
      (∀ k, 0 < α k) → (∀ k, 1 ≤ β k) →
      HasSum
        (fun r : Fin (n + 1) → ℕ =>
          (∏ k : Fin (n + 1), genBinomCoef (1 - β k) (r k)) *
            dirichletConst (fun k => α k + (r k : ℝ)))
        (normConst α β)) ∧
    (∀ (α β : Fin 2 → ℝ),
      1 < α 0 + β 1 → 1 < α 1 + β 0 →
      Integrable (targetDensity α β) volume ∧
      normConst α β =
        Real.Gamma (α 0 + β 1 - 1) * Real.Gamma (α 1 + β 0 - 1) /
          Real.Gamma (α 0 + α 1 + β 0 + β 1 - 2)) ∧
    (∀ p a₁ a₂ b₁ b₂ : ℝ, 0 < p → p < 1 →
      Real.rpow p (a₁ - 1) * Real.rpow (1 - p) (b₁ - 1) *
        (Real.rpow (1 - p) (a₂ - 1) * Real.rpow p (b₂ - 1)) =
      Real.rpow p (a₁ + b₂ - 2) * Real.rpow (1 - p) (b₁ + a₂ - 2)) := by
  sorry

end OMA.S_mo_286840_c2
