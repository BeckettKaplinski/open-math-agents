-- corrects: mo-56400
import Mathlib

/-!
# Finite element inverse estimates on affine-equivalent domains

Source: https://mathoverflow.net/questions/56400
Parent formalization: `statements/mo-56400.lean`.
Thread status: question (score 7, unanswered, 1 unaccepted pointer answer citing
Ciarlet Theorem 3.2.6 p.140, 2 comments citing Braess Theorem II.6.8).

The parent statement (flagged on 2026-12-13) contained no Sobolev norms and only
showed that `sqrt L > (C / L) * sqrt L` for `L = C + 1` together with
`∫ x in 0..L, 1 = L`.

This corrected edition preserves the parent statement verbatim and states the
standard finite element inverse estimate framework (Ciarlet, *The Finite Element
Method for Elliptic Problems*, Theorems 3.1.3 and 3.2.6; Brenner and Scott,
Lemma 4.5.3):
1. **Parent statement verbatim** and its generalization to the full inhomogeneous
   `H^k` norm on `(0, L)` for every `k ≥ 1`: for constant `v = 1`,
   `‖v‖_{H^k(0, L)} = ‖v‖_{L²(0, L)} = √L > (C / L^k) √L` for sufficiently large `L`.
2. **Geometric shape-regularity bound (Ciarlet Theorem 3.1.3)**: if `K = b + B '' Ω`
   for an affine equivalence `x ↦ b + B x` on `ℝ^d` and `Metric.ball y₀ ρ ⊆ K`
   with `ρ > 0`, then `‖B⁻¹‖ ≤ Metric.diam Ω / (2 * ρ)`.
3. **Reference-domain and affine-equivalent inverse estimates (Ciarlet Theorem 3.2.6)**:
   for any dimension `d`, bounded open reference domain `Ω ⊆ ℝ^d`, order `k`, and
   finite-dimensional subspace `P` of `C^k` functions with square-integrable
   derivatives up to order `k` on `Ω` that is determined by its restriction to `Ω`,
   there exists a single constant `C ≥ 0` (depending only on `Ω, P, k`, independent
   of `b, B`, and `Metric.diam K`) such that:
   - on `Ω`, `|v|_{H^j(Ω)} ≤ C ‖v‖_{L²(Ω)}` (`j ≤ k`) and `‖v‖_{H^k(Ω)} ≤ C ‖v‖_{L²(Ω)}`;
   - on every affine-equivalent `K = b + B '' Ω` with `v ∘ (b + B) ∈ P`,
     `|v|_{H^j(K)} ≤ C ‖B⁻¹‖^j ‖v‖_{L²(K)}` for all `j ≤ k` (with no restriction
     on `Metric.diam K`);
   - under `‖B⁻¹‖ ≤ γ / Metric.diam K` (or inscribed ball `B(y₀, ρ) ⊆ K` with
     `Metric.diam K ≤ σ * (2 * ρ)`), `|v|_{H^k(K)} ≤ (C γ^k / Metric.diam(K)^k) ‖v‖_{L²(K)}`;
   - for the full inhomogeneous `H^k` norm in the small-element regime
     `0 < Metric.diam K ≤ D`,
     `‖v‖_{H^k(K)} ≤ (C * √(∑_{j ≤ k} (γ^j D^{k-j})^2) / Metric.diam(K)^k) ‖v‖_{L²(K)}`.
4. **Exact isotropic scaling (`K = b + h • Ω`, `h > 0`)**:
   `Metric.diam K = h * Metric.diam Ω` and
   `|v|_{H^j(K)}^2 = (h^d / (h^j)^2) |v ∘ (b + h • ·)|_{H^j(Ω)}^2` for all `j : ℕ`.
5. **Non-vacuous finite-element polynomial instance**: for every `d ≥ 1`, degree `p`,
   order `k`, and nonempty bounded open `Ω ⊆ ℝ^d` (including the open unit cube
   `(0, 1)^d`), the real polynomial space `polySpace d p` of total degree `≤ p`
   satisfies all hypotheses above, yielding a diameter- and translation-independent
   constant `C` on all scaled and translated cubes `b + h • (0, 1)^d` (`h > 0`).

Not covered: weak Sobolev spaces `W^{k,q}(K)` for `q ≠ 2` or non-`C^k` piecewise
polynomials across internal mesh interfaces, or global multi-element mesh estimates
without a shape-regularity assumption.

Credit: @yhay81
-/

open scoped BigOperators
open MeasureTheory

namespace OMA.S_mo_56400_c2

/-- Euclidean space `ℝ^d` with standard `ℓ²` norm and Lebesgue measure. -/
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Squared homogeneous `H^j` seminorm on `K ⊆ ℝ^d`, using the operator norm of
`iteratedFDeriv ℝ j v`. For `j = 0` this equals the squared `L²(K)` norm. -/
noncomputable def sobolevSeminormSq {d : ℕ} (K : Set (Euc d)) (j : ℕ) (v : Euc d → ℝ) : ℝ :=
  ∫ x in K, ‖iteratedFDeriv ℝ j v x‖ ^ 2

/-- Homogeneous `H^j` seminorm on `K ⊆ ℝ^d`. For `j = 0` this is `‖v‖_{L²(K)}`. -/
noncomputable def sobolevSeminorm {d : ℕ} (K : Set (Euc d)) (j : ℕ) (v : Euc d → ℝ) : ℝ :=
  Real.sqrt (sobolevSeminormSq K j v)

/-- Full inhomogeneous `H^k` norm on `K ⊆ ℝ^d`: `(∑_{j ≤ k} |v|_{H^j(K)}^2)^{1/2}`. -/
noncomputable def sobolevNorm {d : ℕ} (K : Set (Euc d)) (k : ℕ) (v : Euc d → ℝ) : ℝ :=
  Real.sqrt (∑ j ∈ Finset.range (k + 1), sobolevSeminormSq K j v)

/-- Admissible finite-dimensional reference space of `C^k` functions on a bounded open
domain `Ω ⊆ ℝ^d` whose elements are uniquely determined by their values on `Ω`. -/
def IsAdmissibleRefSpace {d : ℕ} (Ω : Set (Euc d)) (k : ℕ)
    (P : Submodule ℝ (Euc d → ℝ)) : Prop :=
  IsOpen Ω ∧
  Bornology.IsBounded Ω ∧
  FiniteDimensional ℝ P ∧
  (∀ v ∈ P, ContDiff ℝ (k : ℕ) v) ∧
  (∀ v ∈ P, ∀ j ≤ k, IntegrableOn (fun x => ‖iteratedFDeriv ℝ j v x‖ ^ 2) Ω volume) ∧
  (∀ v ∈ P, (∀ x ∈ Ω, v x = 0) → v = 0)

/-- The open unit cube `(0, 1)^d ⊆ ℝ^d`. -/
def unitCube (d : ℕ) : Set (Euc d) :=
  {x : Euc d | ∀ i : Fin d, x i ∈ Set.Ioo (0 : ℝ) 1}

/-- The finite-dimensional subspace of real polynomial functions on `ℝ^d` of total
degree at most `p`. -/
def polySpace (d p : ℕ) : Submodule ℝ (Euc d → ℝ) :=
  Submodule.span ℝ
    (Set.range fun e : {f : Fin d → ℕ // (∑ i : Fin d, f i) ≤ p} =>
      fun x : Euc d => ∏ i : Fin d, (x i) ^ (e.val i))

theorem main :
    (∀ C : ℝ, 0 ≤ C → ∃ L : ℝ, 0 < L ∧
      (∫ _x in (0 : ℝ)..L, (1 : ℝ)) = L ∧
      Real.sqrt L > (C / L) * Real.sqrt L) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ C : ℝ, 0 ≤ C → ∃ L : ℝ, 0 < L ∧
      let K : Set (Euc 1) := {x : Euc 1 | x 0 ∈ Set.Ioo (0 : ℝ) L};
      Metric.diam K = L ∧
      sobolevNorm K k (fun _ => 1) = Real.sqrt L ∧
      sobolevSeminorm K 0 (fun _ => 1) = Real.sqrt L ∧
      sobolevNorm K k (fun _ => 1) > (C / L ^ k) * sobolevSeminorm K 0 (fun _ => 1)) ∧
    (∀ (d : ℕ) (Ω : Set (Euc d)) (b : Euc d) (B : Euc d ≃L[ℝ] Euc d) (y₀ : Euc d) (ρ : ℝ),
      Ω.Nonempty → Bornology.IsBounded Ω → 0 < ρ →
      Metric.ball y₀ ρ ⊆ (fun x => b + B x) '' Ω →
      ‖(B.symm : Euc d →L[ℝ] Euc d)‖ ≤ Metric.diam Ω / (2 * ρ)) ∧
    (∀ (d : ℕ) (Ω : Set (Euc d)) (k : ℕ) (P : Submodule ℝ (Euc d → ℝ)),
      IsAdmissibleRefSpace Ω k P →
      ∃ C : ℝ, 0 ≤ C ∧
        (∀ v ∈ P,
          (∀ j ≤ k, sobolevSeminorm Ω j v ≤ C * sobolevSeminorm Ω 0 v) ∧
          sobolevNorm Ω k v ≤ C * sobolevSeminorm Ω 0 v) ∧
        (∀ (b : Euc d) (B : Euc d ≃L[ℝ] Euc d) (v : Euc d → ℝ),
          let K := (fun x => b + B x) '' Ω;
          (fun x => v (b + B x)) ∈ P →
          (∀ j ≤ k,
            sobolevSeminorm K j v ≤
              C * ‖(B.symm : Euc d →L[ℝ] Euc d)‖ ^ j * sobolevSeminorm K 0 v) ∧
          (∀ γ : ℝ, 0 ≤ γ → 0 < Metric.diam K →
            ‖(B.symm : Euc d →L[ℝ] Euc d)‖ ≤ γ / Metric.diam K →
            sobolevSeminorm K k v ≤
              (C * γ ^ k) / (Metric.diam K) ^ k * sobolevSeminorm K 0 v) ∧
          (∀ (y₀ : Euc d) (ρ σ : ℝ), 0 < ρ → 0 ≤ σ → 0 < Metric.diam K →
            Metric.ball y₀ ρ ⊆ K → Metric.diam K ≤ σ * (2 * ρ) →
            sobolevSeminorm K k v ≤
              C * (Metric.diam Ω * σ) ^ k / (Metric.diam K) ^ k * sobolevSeminorm K 0 v) ∧
          (∀ (γ D : ℝ), 0 ≤ γ → 0 < D → 0 < Metric.diam K → Metric.diam K ≤ D →
            ‖(B.symm : Euc d →L[ℝ] Euc d)‖ ≤ γ / Metric.diam K →
            sobolevNorm K k v ≤
              (C * Real.sqrt (∑ j ∈ Finset.range (k + 1), (γ ^ j * D ^ (k - j)) ^ 2)) /
                (Metric.diam K) ^ k * sobolevSeminorm K 0 v))) ∧
    (∀ (d : ℕ) (Ω : Set (Euc d)) (b : Euc d) (h : ℝ) (j : ℕ) (v : Euc d → ℝ),
      MeasurableSet Ω → 0 < h → ContDiff ℝ (j : ℕ) v →
      let K := (fun x => b + h • x) '' Ω;
      Metric.diam K = h * Metric.diam Ω ∧
      sobolevSeminormSq K j v =
        (h ^ d / (h ^ j) ^ 2) * sobolevSeminormSq Ω j (fun x => v (b + h • x))) ∧
    (∀ (d p k : ℕ) (Ω : Set (Euc d)),
      1 ≤ d → Ω.Nonempty → IsOpen Ω → Bornology.IsBounded Ω →
      IsAdmissibleRefSpace Ω k (polySpace d p)) ∧
    (∀ (d p k : ℕ), 1 ≤ d →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (b : Euc d) (h : ℝ) (v : Euc d → ℝ), 0 < h →
          let K := (fun x => b + h • x) '' unitCube d;
          (fun x => v (b + h • x)) ∈ polySpace d p →
          sobolevSeminorm K k v ≤ C / (Metric.diam K) ^ k * sobolevSeminorm K 0 v) := by
  sorry

end OMA.S_mo_56400_c2
