-- corrects: mo-423769
import Mathlib

/-!
# Adjoint of the Cesaro operator on Hardy spaces H^p (1 < p < infinity)

MathOverflow 423769 (score 4, 1 unaccepted answer of score 1, 0 question
comments, 0 answer comments) asks whether, for `1 < p < infinity` and conjugate
exponent `q` with `1 / p + 1 / q = 1`, the Banach-space adjoint `C^*` of the
Cesaro operator `C` on `H^p(D)` can be identified with the operator `A` on
`H^q(D)`, where
- `C(f)(z) = sum_{n=0}^inf (1/(n+1) sum_{k=0}^n b_k) z^n`,
- `A(f)(z) = sum_{n=0}^inf (sum_{k=n}^inf b_k/(k+1)) z^n`,
for `f(z) = sum_{k=0}^inf b_k z^k in H^p(D)`. The question notes that `C` and
`A` are bounded on `H^p(D)` (citing A. G. Siskakis, J. London Math. Soc. 36,
1987, 153-164) and that for `p = 2` the adjoint of `C` is `A`. The score-1
answer states that `A` on `H^q` is similar to `C^*` for `C` on `H^p`: with
`e_n(t) = exp(2*pi*i*n*t)` (`n >= 0`), the map sending `e_n in H^q` to the
functional `e_n^* in (H^p)^*` (`e_n^*(sum b_k z^k) = b_n`) extends to a
bijective bounded linear isomorphism `U : H^q -> (H^p)^*`, and
`A = U^{-1} C^* U`.

The parent statement `mo-423769` (by @Genbox, Codex) was flagged on 2026-12-13
(PR #201641) because it only stated the finite truncated matrix transpose
identity without establishing Hardy-space boundedness or duality.

This corrected edition models `H^p` as the closed subspace `Hp p hp` of
`Lp C (ENNReal.ofReal p) circleMeasure` on `AddCircle 1` whose negative
Fourier coefficients vanish, and states:
1. For all conjugate exponents `1 < p, q < infinity` (`1 / p + 1 / q = 1`):
   - `Hp p hp` is a closed subspace of `L^p(AddCircle 1)` (hence a Banach space).
   - There exist bounded linear operators `C_p : Hp p hp ->L[C] Hp p hp`,
     `A_p : Hp p hp ->L[C] Hp p hp`, and `A_q : Hp q hq ->L[C] Hp q hq`
     realizing the exact Fourier-coefficient formulas for `C` and `A` (with the
     infinite series for `A` converging via partial sums `Finset.range N`).
   - There exists a continuous linear equivalence
     `U : Hp q hq ≃L[C] StrongDual C (Hp p hp)` given by the bilinear Cauchy
     pairing `U g f = integral t, f(t) * g(-t) dmu`, sending every
     `e_n in Hp q hq` (a.e. equal to `fourier n`) to the coefficient functional
     `f |-> fHat f.val n` on `Hp p hp`.
   - Under this isomorphism, `A_q g = U.symm ((U g).comp C_p)` for all
     `g in Hp q hq` (i.e. `A_q = U^{-1} C_p^* U`, where `phi |-> phi.comp C_p`
     is the Banach-space adjoint of `C_p`).
   - Every `f in Hp p hp` defines a summable power series on `|z| < 1`.
2. For `p = 2` (with `q = 2`), `A_2` is the Hilbert-space adjoint of `C_2`
   under the inner product `integral t, conj (g t) * f t dmu`.
3. The parent statement's finite transpose identity for truncated Cesaro
   matrices, retained verbatim.

Not covered: proving the classical Fatou boundary-value isometry between
holomorphic functions in `H^p(D)` and the boundary subspace `Hp p hp`,
unconditional (absolute) convergence of the `A`-series, and
Siskakis's operator norm `||C||_{H^p} = p` for `p >= 2` (and `p <= ||C||_{H^p} <= 2` for `1 <= p < 2`).

Source: https://mathoverflow.net/questions/423769
Parent formalization: @Genbox (Codex).
Credit: @yhay81
-/

open scoped BigOperators ComplexConjugate

namespace OMA.S_mo_423769_c2

/-- Normalized Haar probability measure on `R / Z`. -/
noncomputable abbrev circleMeasure : MeasureTheory.Measure (AddCircle (1 : ℝ)) :=
  AddCircle.haarAddCircle

/-- The `n`-th Fourier coefficient of an `L^p` function on `R / Z`. -/
noncomputable def fHat {p : ℝ} (f : MeasureTheory.Lp ℂ (ENNReal.ofReal p) circleMeasure)
    (n : ℤ) : ℂ :=
  ∫ t, fourier (-n) t * (f : AddCircle (1 : ℝ) → ℂ) t ∂circleMeasure

/-- Boundary-value Hardy subspace `H^p` inside `L^p(R / Z)` for `1 ≤ p`. -/
noncomputable def Hp (p : ℝ) (hp : 1 ≤ p) :
    Submodule ℂ (MeasureTheory.Lp ℂ (ENNReal.ofReal p) circleMeasure) where
  carrier := {f | ∀ n : ℤ, n < 0 → fHat f n = 0}
  zero_mem' := by
    intro n _
    change ∫ t, fourier (-n) t * ((0 : MeasureTheory.Lp ℂ (ENNReal.ofReal p) circleMeasure) :
      AddCircle (1 : ℝ) → ℂ) t ∂circleMeasure = 0
    refine MeasureTheory.integral_eq_zero_of_ae ?_
    filter_upwards [MeasureTheory.Lp.coeFn_zero ℂ (ENNReal.ofReal p) circleMeasure] with t ht
    rw [ht]; simp
  add_mem' := by
    intro f g hf hg n hn
    have hp1 : (1 : ENNReal) ≤ ENNReal.ofReal p := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
    have hint : ∀ u : MeasureTheory.Lp ℂ (ENNReal.ofReal p) circleMeasure,
        MeasureTheory.Integrable (fun t => fourier (-n) t * (u : AddCircle (1 : ℝ) → ℂ) t)
          circleMeasure := fun u => by
      have hu : MeasureTheory.Integrable (u : AddCircle (1 : ℝ) → ℂ) circleMeasure :=
        (MeasureTheory.Lp.memLp u).integrable hp1
      refine hu.norm.mono' ((fourier (-n)).continuous.aestronglyMeasurable.mul hu.aestronglyMeasurable) ?_
      filter_upwards with t
      rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul]
    have hae : (fun t => fourier (-n) t * ((f + g : MeasureTheory.Lp ℂ (ENNReal.ofReal p) circleMeasure) :
        AddCircle (1 : ℝ) → ℂ) t) =ᵐ[circleMeasure]
        (fun t => fourier (-n) t * (f : AddCircle (1 : ℝ) → ℂ) t +
          fourier (-n) t * (g : AddCircle (1 : ℝ) → ℂ) t) := by
      filter_upwards [MeasureTheory.Lp.coeFn_add f g] with t ht
      rw [ht, Pi.add_apply, mul_add]
    change ∫ t, fourier (-n) t * ((f + g : MeasureTheory.Lp ℂ (ENNReal.ofReal p) circleMeasure) :
      AddCircle (1 : ℝ) → ℂ) t ∂circleMeasure = 0
    rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_add (hint f) (hint g)]
    exact by rw [show ∫ t, fourier (-n) t * (f : AddCircle (1 : ℝ) → ℂ) t ∂circleMeasure = fHat f n from rfl,
      show ∫ t, fourier (-n) t * (g : AddCircle (1 : ℝ) → ℂ) t ∂circleMeasure = fHat g n from rfl,
      hf n hn, hg n hn, add_zero]
  smul_mem' := by
    intro c f hf n hn
    have hae : (fun t => fourier (-n) t * ((c • f : MeasureTheory.Lp ℂ (ENNReal.ofReal p) circleMeasure) :
        AddCircle (1 : ℝ) → ℂ) t) =ᵐ[circleMeasure]
        (fun t => c * (fourier (-n) t * (f : AddCircle (1 : ℝ) → ℂ) t)) := by
      filter_upwards [MeasureTheory.Lp.coeFn_smul c f] with t ht
      rw [ht, Pi.smul_apply, smul_eq_mul]; ring
    change ∫ t, fourier (-n) t * ((c • f : MeasureTheory.Lp ℂ (ENNReal.ofReal p) circleMeasure) :
      AddCircle (1 : ℝ) → ℂ) t ∂circleMeasure = 0
    rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_const_mul]
    exact by rw [show ∫ t, fourier (-n) t * (f : AddCircle (1 : ℝ) → ℂ) t ∂circleMeasure = fHat f n from rfl,
      hf n hn, mul_zero]

theorem main :
    (∀ (p q : ℝ) (hp : 1 < p) (hq : 1 < q), 1 / p + 1 / q = 1 →
      letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.le⟩
      letI : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq.le⟩
      IsClosed (Hp p hp.le : Set (MeasureTheory.Lp ℂ (ENNReal.ofReal p) circleMeasure)) ∧
      ∃ (C_p : Hp p hp.le →L[ℂ] Hp p hp.le)
        (A_p : Hp p hp.le →L[ℂ] Hp p hp.le)
        (A_q : Hp q hq.le →L[ℂ] Hp q hq.le)
        (U : Hp q hq.le ≃L[ℂ] StrongDual ℂ (Hp p hp.le)),
        (∀ (f : Hp p hp.le) (n : ℕ),
          fHat (C_p f).val n = (1 / ((n : ℂ) + 1)) * ∑ k ∈ Finset.range (n + 1), fHat f.val k) ∧
        (∀ (f : Hp p hp.le) (n : ℕ),
          Filter.Tendsto
            (fun N : ℕ => ∑ k ∈ Finset.range N, fHat f.val ((n + k : ℕ) : ℤ) / (((n + k : ℕ) : ℂ) + 1))
            Filter.atTop (nhds (fHat (A_p f).val n))) ∧
        (∀ (g : Hp q hq.le) (n : ℕ),
          Filter.Tendsto
            (fun N : ℕ => ∑ k ∈ Finset.range N, fHat g.val ((n + k : ℕ) : ℤ) / (((n + k : ℕ) : ℂ) + 1))
            Filter.atTop (nhds (fHat (A_q g).val n))) ∧
        (∀ (f : Hp p hp.le) (g : Hp q hq.le),
          U g f = ∫ t, (f.val : AddCircle (1 : ℝ) → ℂ) t *
            (g.val : AddCircle (1 : ℝ) → ℂ) (-t) ∂circleMeasure) ∧
        (∀ (n : ℕ) (e_n : Hp q hq.le),
          (e_n.val : AddCircle (1 : ℝ) → ℂ) =ᵐ[circleMeasure] fourier (n : ℤ) →
          ∀ f : Hp p hp.le, U e_n f = fHat f.val n) ∧
        (∀ g : Hp q hq.le, A_q g = U.symm ((U g).comp C_p)) ∧
        (∀ (f : Hp p hp.le) (z : ℂ), ‖z‖ < 1 →
          Summable (fun n : ℕ => fHat f.val n * z ^ n))) ∧
    (letI : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩
     ∃ (C_2 A_2 : Hp 2 (by norm_num) →L[ℂ] Hp 2 (by norm_num)),
      (∀ (f : Hp 2 (by norm_num)) (n : ℕ),
        fHat (C_2 f).val n = (1 / ((n : ℂ) + 1)) * ∑ k ∈ Finset.range (n + 1), fHat f.val k) ∧
      (∀ (g : Hp 2 (by norm_num)) (n : ℕ),
        Filter.Tendsto
          (fun N : ℕ => ∑ k ∈ Finset.range N, fHat g.val ((n + k : ℕ) : ℤ) / (((n + k : ℕ) : ℂ) + 1))
          Filter.atTop (nhds (fHat (A_2 g).val n))) ∧
      (∀ f g : Hp 2 (by norm_num),
        ∫ t, conj ((g.val : AddCircle (1 : ℝ) → ℂ) t) *
          ((C_2 f).val : AddCircle (1 : ℝ) → ℂ) t ∂circleMeasure =
        ∫ t, conj (((A_2 g).val : AddCircle (1 : ℝ) → ℂ) t) *
          (f.val : AddCircle (1 : ℝ) → ℂ) t ∂circleMeasure)) ∧
    (∀ (n : ℕ) (b c : ℕ → ℂ),
      (∑ i ∈ Finset.range n, (∑ j ∈ Finset.range n,
        if j ≤ i then b j / (i + 1 : ℂ) else 0) * c i) =
      ∑ j ∈ Finset.range n, b j * (∑ i ∈ Finset.range n,
        if j ≤ i then c i / (i + 1 : ℂ) else 0)) := by
  sorry

end OMA.S_mo_423769_c2
