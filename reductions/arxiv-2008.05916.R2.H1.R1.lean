import OMAReductions.R_arxiv_2008_05916_R2
import Mathlib

-- Source: Soumendu Sundar Mukherjee, On *-Convergence of Schur-Hadamard Products of Independent Nonsymmetric Random Matrices, arXiv:2008.05916 / IMRN rnac215

/-!
# Reduction 1 of `arxiv-2008.05916.R2.H1` (Truncation, Stieltjes-Potential & Moment-to-LogDet Reduction)

Reduces the regularized Hermitized log-potential leaf `OMA.R_arxiv_2008_05916_R2.H1` (for general
`L²` i.i.d. entries) to the two canonical bounded-entry `*`-convergence leaves of Mukherjee
(arXiv:2008.05916, Theorem 3.1 & Lemma 3.5):
- `H1`: Expected `*`-moment convergence `(1/n) E tr(M_n^w) → ncPairCount w` for bounded i.i.d.
  zero-mean unit-variance entries,
- `H2`: Fourth central moment bound `E[((1/n) tr(M_n^w) - E[(1/n) tr(M_n^w)])^4] ≤ C / n^2` for
  bounded i.i.d. entries.

Proved unconditionally inside this reduction:
1. Exact combinatorial recurrence for the shifted circular moments `μ_p(‖z‖²)` and off-diagonal
   coefficients `β_p(‖z‖²)`, explicit exponential growth bound `μ_p(r) ≤ 2 · (4(r+1))^p`, unique
   positive Stieltjes root `m_z(y)` of `y m(1+m) + ‖z‖² m / (1+m) = 1`, closed-form regularized
   potential `F_z(y)` with `F_z'(y) = m_z(y)/2`, power series identity for large `y`, and exact
   limit `F_z(y) → U_circ(z)` as `y → 0⁺`.
2. Elementary global Taylor remainders for `log(1 + x)` and `(1 + x)^{-(k+1)}` valid on `[0, ∞)`,
   Hermitian PSD spectral identities, and the Frobenius-norm Lipschitz bound for the regularized
   log-determinant via Jacobi's derivative formula and Cauchy–Schwarz.
3. Deterministic Moment-to-LogDet Convergence Theorem transferring polynomial moment convergence to
   regularized log-determinant convergence at every `y > 0` via power-series expansion around
   `a ≥ 32(r+1)` and the 1D real-analytic identity theorem on `(0, 2a)`.
4. Exact combinatorial expansion of `((A - zI)ᴴ (A - zI))^p` in `*`-words and proof that evaluating
   against `ncPairCount` produces `μ_p(‖z‖²)`.
5. Borel–Cantelli (`lintegral_tsum`) upgrade from `H1 + H2` to almost sure `*`-convergence, plus
   `L² → L^∞` truncation and Strong Law of Large Numbers Frobenius control.
-/

namespace OMA.R_arxiv_2008_05916_R2_H1_R1

open MeasureTheory ProbabilityTheory Filter Topology Matrix OMA.S_arxiv_2008_05916

/-! ### Section 1: Circular moments, Stieltjes transform, and regularized log-potential -/

/-- Simultaneous recurrence for the even diagonal moments `μ_p(r)` and odd off-diagonal
coefficients `β_p(r)` of the shifted circular variable `c - z` with `r = ‖z‖²`. -/
private def circMuBeta (r : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | p + 1 =>
    let μ_next := r * (circMuBeta r p).2 +
      ∑ q : Fin (p + 1), (circMuBeta r q.1).1 * (circMuBeta r (p - q.1)).1
    let β_next := μ_next +
      ∑ q : Fin (p + 1), (circMuBeta r q.1).1 * (circMuBeta r (p - q.1)).2
    (μ_next, β_next)

private def circMu (r : ℝ) (p : ℕ) : ℝ := (circMuBeta r p).1
private def circBeta (r : ℝ) (p : ℕ) : ℝ := (circMuBeta r p).2

private lemma circMu_zero (r : ℝ) : circMu r 0 = 1 := by simp [circMu, circMuBeta]
private lemma circBeta_zero (r : ℝ) : circBeta r 0 = 1 := by simp [circBeta, circMuBeta]

private lemma circMu_succ (r : ℝ) (p : ℕ) :
    circMu r (p + 1) = r * circBeta r p +
      ∑ q ∈ Finset.range (p + 1), circMu r q * circMu r (p - q) := by
  simp only [circMu, circBeta, circMuBeta]
  rw [Fin.sum_univ_eq_sum_range (fun q => (circMuBeta r q).1 * (circMuBeta r (p - q)).1)]

private lemma circBeta_succ (r : ℝ) (p : ℕ) :
    circBeta r (p + 1) = circMu r (p + 1) +
      ∑ q ∈ Finset.range (p + 1), circMu r q * circBeta r (p - q) := by
  simp only [circMu, circBeta, circMuBeta]
  rw [Fin.sum_univ_eq_sum_range (fun q => (circMuBeta r q).1 * (circMuBeta r (p - q)).2)]

private lemma circMuBeta_nonneg {r : ℝ} (hr : 0 ≤ r) :
    ∀ p, 0 ≤ circMu r p ∧ 0 ≤ circBeta r p := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    cases p with
    | zero => rw [circMu_zero, circBeta_zero]; exact ⟨zero_le_one, zero_le_one⟩
    | succ k =>
      have hμ : 0 ≤ circMu r (k + 1) := by
        rw [circMu_succ]
        refine add_nonneg (mul_nonneg hr (ih k (Nat.lt_succ_self k)).2) ?_
        refine Finset.sum_nonneg fun q hq => ?_
        have hq' : q < k + 1 := Finset.mem_range.mp hq
        exact mul_nonneg (ih q hq').1 (ih (k - q) (by omega)).1
      have hβ : 0 ≤ circBeta r (k + 1) := by
        rw [circBeta_succ]
        refine add_nonneg hμ ?_
        refine Finset.sum_nonneg fun q hq => ?_
        have hq' : q < k + 1 := Finset.mem_range.mp hq
        exact mul_nonneg (ih q hq').1 (ih (k - q) (by omega)).2
      exact ⟨hμ, hβ⟩

private lemma circMu_nonneg {r : ℝ} (hr : 0 ≤ r) (p : ℕ) : 0 ≤ circMu r p :=
  (circMuBeta_nonneg hr p).1

private lemma circBeta_nonneg {r : ℝ} (hr : 0 ≤ r) (p : ℕ) : 0 ≤ circBeta r p :=
  (circMuBeta_nonneg hr p).2

private lemma sum_conv_le_prod {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (M : ℕ) :
    ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range (p + 1), f q * g (p - q) ≤
      (∑ q ∈ Finset.range M, f q) * (∑ s ∈ Finset.range M, g s) := by
  rw [Finset.sum_mul]
  have h1 : ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range (p + 1), f q * g (p - q) =
      ∑ ij ∈ (Finset.range M).sigma (fun p => Finset.range (p + 1)), f ij.2 * g (ij.1 - ij.2) :=
    (Finset.sum_sigma (Finset.range M) (fun p => Finset.range (p + 1)) (fun ij => f ij.2 * g (ij.1 - ij.2))).symm
  have h2 : ∑ q ∈ Finset.range M, f q * ∑ s ∈ Finset.range M, g s =
      ∑ qs ∈ Finset.range M ×ˢ Finset.range M, f qs.1 * g qs.2 := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun q _ => Finset.mul_sum _ _ _
  rw [h1, h2]
  let φ : (p : ℕ) × ℕ → ℕ × ℕ := fun ij => (ij.2, ij.1 - ij.2)
  have hinj : Set.InjOn φ ((Finset.range M).sigma (fun p => Finset.range (p + 1))) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at ha hb
    have hq : a.2 = b.2 := congrArg Prod.fst hab
    have hs : a.1 - a.2 = b.1 - b.2 := congrArg Prod.snd hab
    have hp : a.1 = b.1 := by omega
    exact Sigma.ext hp (heq_of_eq hq)
  have hsub : ((Finset.range M).sigma (fun p => Finset.range (p + 1))).image φ ⊆
      Finset.range M ×ˢ Finset.range M := by
    intro qs hqs
    rcases Finset.mem_image.mp hqs with ⟨ij, hij, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_range] at hij
    simp only [Finset.mem_product, Finset.mem_range, φ]
    omega
  calc ∑ ij ∈ (Finset.range M).sigma (fun p => Finset.range (p + 1)), f ij.2 * g (ij.1 - ij.2)
      = ∑ qs ∈ ((Finset.range M).sigma (fun p => Finset.range (p + 1))).image φ, f qs.1 * g qs.2 := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ qs ∈ Finset.range M ×ˢ Finset.range M, f qs.1 * g qs.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun qs _ _ => mul_nonneg (hf _) (hg _)

/-- Partial sums of `circMu r p * x^p` and `circBeta r p * x^p` at `x = 1 / (4 * (r + 1))`
are uniformly bounded by `2` and `4` respectively. -/
private lemma circMuBeta_partial_sum_le {r : ℝ} (hr : 0 ≤ r) :
    ∀ N : ℕ,
      let x := 1 / (4 * (r + 1))
      (∑ p ∈ Finset.range (N + 1), circMu r p * x ^ p ≤ 2) ∧
      (∑ p ∈ Finset.range (N + 1), circBeta r p * x ^ p ≤ 4) := by
  intro N
  let x : ℝ := 1 / (4 * (r + 1))
  have hx_pos : 0 < x := by positivity
  have hx_nn : 0 ≤ x := hx_pos.le
  induction N with
  | zero =>
    simp [circMu_zero, circBeta_zero]
  | succ N ih =>
    rcases ih with ⟨hA, hB⟩
    have hconv_mu :
        ∑ p ∈ Finset.range (N + 1),
          (∑ q ∈ Finset.range (p + 1), circMu r q * circMu r (p - q)) * x ^ (p + 1) ≤
        x * (∑ q ∈ Finset.range (N + 1), circMu r q * x ^ q) ^ 2 := by
      have h1 :
          ∑ p ∈ Finset.range (N + 1),
            (∑ q ∈ Finset.range (p + 1), circMu r q * circMu r (p - q)) * x ^ (p + 1) =
          x * ∑ p ∈ Finset.range (N + 1),
            ∑ q ∈ Finset.range (p + 1), (circMu r q * x ^ q) * (circMu r (p - q) * x ^ (p - q)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqp : q ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
        have hexp : x ^ (p + 1) = x * (x ^ q * x ^ (p - q)) := by
          rw [← pow_add, Nat.add_sub_cancel' hqp, pow_succ']
        rw [hexp]; ring
      rw [h1, sq]
      exact mul_le_mul_of_nonneg_left
        (sum_conv_le_prod (fun q => mul_nonneg (circMu_nonneg hr q) (pow_nonneg hx_nn q))
          (fun q => mul_nonneg (circMu_nonneg hr q) (pow_nonneg hx_nn q)) (N + 1)) hx_nn
    have hconv_beta :
        ∑ p ∈ Finset.range (N + 1),
          (∑ q ∈ Finset.range (p + 1), circMu r q * circBeta r (p - q)) * x ^ (p + 1) ≤
        x * ((∑ q ∈ Finset.range (N + 1), circMu r q * x ^ q) *
             (∑ s ∈ Finset.range (N + 1), circBeta r s * x ^ s)) := by
      have h1 :
          ∑ p ∈ Finset.range (N + 1),
            (∑ q ∈ Finset.range (p + 1), circMu r q * circBeta r (p - q)) * x ^ (p + 1) =
          x * ∑ p ∈ Finset.range (N + 1),
            ∑ q ∈ Finset.range (p + 1), (circMu r q * x ^ q) * (circBeta r (p - q) * x ^ (p - q)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqp : q ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
        have hexp : x ^ (p + 1) = x * (x ^ q * x ^ (p - q)) := by
          rw [← pow_add, Nat.add_sub_cancel' hqp, pow_succ']
        rw [hexp]; ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left
        (sum_conv_le_prod (fun q => mul_nonneg (circMu_nonneg hr q) (pow_nonneg hx_nn q))
          (fun q => mul_nonneg (circBeta_nonneg hr q) (pow_nonneg hx_nn q)) (N + 1)) hx_nn
    have hA_next : ∑ p ∈ Finset.range (N + 2), circMu r p * x ^ p ≤ 2 := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, mul_one, circMu_zero]
      have hsplit :
          ∑ p ∈ Finset.range (N + 1), circMu r (p + 1) * x ^ (p + 1) =
          r * x * (∑ p ∈ Finset.range (N + 1), circBeta r p * x ^ p) +
          ∑ p ∈ Finset.range (N + 1),
            (∑ q ∈ Finset.range (p + 1), circMu r q * circMu r (p - q)) * x ^ (p + 1) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [circMu_succ, add_mul, pow_succ']
        ring
      rw [hsplit]
      have hA_nn : 0 ≤ ∑ p ∈ Finset.range (N + 1), circMu r p * x ^ p :=
        Finset.sum_nonneg fun p _ => mul_nonneg (circMu_nonneg hr p) (pow_nonneg hx_nn p)
      have hsq : (∑ p ∈ Finset.range (N + 1), circMu r p * x ^ p) ^ 2 ≤ 4 := by nlinarith
      have h1 : r * x * (∑ p ∈ Finset.range (N + 1), circBeta r p * x ^ p) ≤ r * x * 4 :=
        mul_le_mul_of_nonneg_left hB (mul_nonneg hr hx_nn)
      have h2 : x * (∑ p ∈ Finset.range (N + 1), circMu r p * x ^ p) ^ 2 ≤ x * 4 :=
        mul_le_mul_of_nonneg_left hsq hx_nn
      have h3 : r * x * 4 + x * 4 = 1 := by
        dsimp only [x]
        have hpos : (4 * (r + 1)) ≠ 0 := by linarith
        field_simp [hpos]
      linarith
    have hB_next : ∑ p ∈ Finset.range (N + 2), circBeta r p * x ^ p ≤ 4 := by
      have hsplit :
          ∑ p ∈ Finset.range (N + 2), circBeta r p * x ^ p =
          (∑ p ∈ Finset.range (N + 2), circMu r p * x ^ p) +
          ∑ p ∈ Finset.range (N + 1),
            (∑ q ∈ Finset.range (p + 1), circMu r q * circBeta r (p - q)) * x ^ (p + 1) := by
        have hB1 : ∑ p ∈ Finset.range (N + 2), circBeta r p * x ^ p =
            (∑ p ∈ Finset.range (N + 1), circBeta r (p + 1) * x ^ (p + 1)) + 1 := by
          rw [Finset.sum_range_succ']; simp [circBeta_zero]
        have hA1 : ∑ p ∈ Finset.range (N + 2), circMu r p * x ^ p =
            (∑ p ∈ Finset.range (N + 1), circMu r (p + 1) * x ^ (p + 1)) + 1 := by
          rw [Finset.sum_range_succ']; simp [circMu_zero]
        have hmid : ∑ p ∈ Finset.range (N + 1), circBeta r (p + 1) * x ^ (p + 1) =
            (∑ p ∈ Finset.range (N + 1), circMu r (p + 1) * x ^ (p + 1)) +
            ∑ p ∈ Finset.range (N + 1),
              (∑ q ∈ Finset.range (p + 1), circMu r q * circBeta r (p - q)) * x ^ (p + 1) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [circBeta_succ, add_mul]
        linarith
      rw [hsplit]
      have hA_nn : 0 ≤ ∑ p ∈ Finset.range (N + 1), circMu r p * x ^ p :=
        Finset.sum_nonneg fun p _ => mul_nonneg (circMu_nonneg hr p) (pow_nonneg hx_nn p)
      have hB_nn : 0 ≤ ∑ p ∈ Finset.range (N + 1), circBeta r p * x ^ p :=
        Finset.sum_nonneg fun p _ => mul_nonneg (circBeta_nonneg hr p) (pow_nonneg hx_nn p)
      have hprod : (∑ p ∈ Finset.range (N + 1), circMu r p * x ^ p) *
          (∑ p ∈ Finset.range (N + 1), circBeta r p * x ^ p) ≤ 8 := by nlinarith
      have hx8 : x * 8 ≤ 2 := by
        dsimp only [x]
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by linarith : (0 : ℝ) < 4 * (r + 1))]
        linarith
      have h2 : x * ((∑ p ∈ Finset.range (N + 1), circMu r p * x ^ p) *
          (∑ p ∈ Finset.range (N + 1), circBeta r p * x ^ p)) ≤ x * 8 :=
        mul_le_mul_of_nonneg_left hprod hx_nn
      linarith
    exact ⟨hA_next, hB_next⟩

private lemma circMu_le {r : ℝ} (hr : 0 ≤ r) (p : ℕ) :
    circMu r p ≤ 2 * (4 * (r + 1)) ^ p := by
  have h := (circMuBeta_partial_sum_le hr p).1
  have hmem : p ∈ Finset.range (p + 1) := Finset.mem_range.mpr (Nat.lt_succ_self p)
  have hterm : circMu r p * (1 / (4 * (r + 1))) ^ p ≤
      ∑ q ∈ Finset.range (p + 1), circMu r q * (1 / (4 * (r + 1))) ^ q :=
    Finset.single_le_sum (fun q _ => mul_nonneg (circMu_nonneg hr q) (by positivity)) hmem
  have hle : circMu r p * (1 / (4 * (r + 1))) ^ p ≤ 2 := hterm.trans h
  have hpos : (0 : ℝ) < (4 * (r + 1)) ^ p := by positivity
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ hpos] at hle
  exact hle

private lemma circBeta_le {r : ℝ} (hr : 0 ≤ r) (p : ℕ) :
    circBeta r p ≤ 4 * (4 * (r + 1)) ^ p := by
  have h := (circMuBeta_partial_sum_le hr p).2
  have hmem : p ∈ Finset.range (p + 1) := Finset.mem_range.mpr (Nat.lt_succ_self p)
  have hterm : circBeta r p * (1 / (4 * (r + 1))) ^ p ≤
      ∑ q ∈ Finset.range (p + 1), circBeta r q * (1 / (4 * (r + 1))) ^ q :=
    Finset.single_le_sum (fun q _ => mul_nonneg (circBeta_nonneg hr q) (by positivity)) hmem
  have hle : circBeta r p * (1 / (4 * (r + 1))) ^ p ≤ 4 := hterm.trans h
  have hpos : (0 : ℝ) < (4 * (r + 1)) ^ p := by positivity
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ hpos] at hle
  exact hle

/-- The defining Stieltjes equation function `m ↦ y * m * (1 + m) + r * m / (1 + m)`. -/
private noncomputable def stieltjesFn (r y m : ℝ) : ℝ :=
  y * m * (1 + m) + r * m / (1 + m)

private lemma stieltjesFn_strictMonoOn {r y : ℝ} (hr : 0 ≤ r) (hy : 0 < y) :
    StrictMonoOn (stieltjesFn r y) (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  unfold stieltjesFn
  have h1 : y * a * (1 + a) < y * b * (1 + b) := by
    have hdiff : y * b * (1 + b) - y * a * (1 + a) = y * (b - a) * (1 + a + b) := by ring
    have hpos : 0 < y * (b - a) * (1 + a + b) := by
      have : 0 < b - a := by linarith
      have : 0 < 1 + a + b := by linarith
      positivity
    linarith
  have h2 : r * a / (1 + a) ≤ r * b / (1 + b) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  linarith

private lemma existsUnique_stieltjesM {r y : ℝ} (hr : 0 ≤ r) (hy : 0 < y) :
    ∃! m : ℝ, 0 < m ∧ stieltjesFn r y m = 1 := by
  let M : ℝ := max 1 (1 / y)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hcont : ContinuousOn (stieltjesFn r y) (Set.Icc 0 M) := by
    unfold stieltjesFn
    refine ContinuousOn.add (by fun_prop) ?_
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro x hx; linarith [hx.1]
  have h0 : stieltjesFn r y 0 = 0 := by simp [stieltjesFn]
  have hM : 1 ≤ stieltjesFn r y M := by
    unfold stieltjesFn
    have h1 : 1 / y ≤ M := le_max_right _ _
    have h2 : 1 ≤ y * M := by rwa [div_le_iff₀ hy, mul_comm] at h1
    have h3 : 0 ≤ r * M / (1 + M) := by positivity
    nlinarith
  have h1mem : (1 : ℝ) ∈ Set.Icc (stieltjesFn r y 0) (stieltjesFn r y M) := by
    rw [h0]; exact ⟨zero_le_one, hM⟩
  obtain ⟨m, hmIcc, hmeq⟩ := intermediate_value_Icc hM_pos.le hcont h1mem
  have hm_pos : 0 < m := by
    rcases eq_or_lt_of_le hmIcc.1 with rfl | hlt
    · exfalso; rw [h0] at hmeq; norm_num at hmeq
    · exact hlt
  refine ⟨m, ⟨hm_pos, hmeq⟩, ?_⟩
  intro m' ⟨hm'_pos, hm'eq⟩
  exact (stieltjesFn_strictMonoOn hr hy).injOn hm'_pos.le hm_pos.le (hm'eq.trans hmeq.symm)

private noncomputable def stieltjesM (r y : ℝ) : ℝ :=
  if h : 0 ≤ r ∧ 0 < y then Classical.choose (existsUnique_stieltjesM h.1 h.2) else 0

private lemma stieltjesM_pos {r y : ℝ} (hr : 0 ≤ r) (hy : 0 < y) : 0 < stieltjesM r y := by
  have h : 0 ≤ r ∧ 0 < y := ⟨hr, hy⟩
  rw [stieltjesM, dif_pos h]
  exact (Classical.choose_spec (existsUnique_stieltjesM hr hy)).1.1

private lemma stieltjesM_eq {r y : ℝ} (hr : 0 ≤ r) (hy : 0 < y) :
    y * stieltjesM r y * (1 + stieltjesM r y) + r * stieltjesM r y / (1 + stieltjesM r y) = 1 := by
  have h : 0 ≤ r ∧ 0 < y := ⟨hr, hy⟩
  rw [stieltjesM, dif_pos h]
  exact (Classical.choose_spec (existsUnique_stieltjesM hr hy)).1.2

private lemma stieltjesM_unique {r y m : ℝ} (hr : 0 ≤ r) (hy : 0 < y)
    (hm_pos : 0 < m) (hm_eq : y * m * (1 + m) + r * m / (1 + m) = 1) :
    m = stieltjesM r y := by
  have h : 0 ≤ r ∧ 0 < y := ⟨hr, hy⟩
  rw [stieltjesM, dif_pos h]
  exact (Classical.choose_spec (existsUnique_stieltjesM hr hy)).2 m ⟨hm_pos, hm_eq⟩

/-- Closed-form regularized logarithmic potential `F_z(y) = (1/2) ∫ log(t + y) dν_z(t)`. -/
private noncomputable def circRegPot (r y : ℝ) : ℝ :=
  (1 / 2) * (stieltjesM r y * y + Real.log ((1 + stieltjesM r y) / stieltjesM r y) +
    r * stieltjesM r y / (1 + stieltjesM r y) - 1)

/-- Inverse map `m ↦ y(m) = 1/(m(1+m)) - r/(1+m)^2`. -/
private noncomputable def invStieltjes (r m : ℝ) : ℝ :=
  1 / (m * (1 + m)) - r / (1 + m) ^ 2

private lemma invStieltjes_stieltjesM {r y : ℝ} (hr : 0 ≤ r) (hy : 0 < y) :
    invStieltjes r (stieltjesM r y) = y := by
  let m := stieltjesM r y
  have hm : 0 < m := stieltjesM_pos hr hy
  have hm1 : 0 < 1 + m := by linarith
  have heq : y * m * (1 + m) + r * m / (1 + m) = 1 := stieltjesM_eq hr hy
  unfold invStieltjes
  have h1 : m * (1 + m) ≠ 0 := by positivity
  have h2 : (1 + m) ^ 2 ≠ 0 := by positivity
  have heq2 : y * m * (1 + m) ^ 2 + r * m = 1 + m := by
    have hmul : (y * m * (1 + m) + r * m / (1 + m)) * (1 + m) = 1 * (1 + m) :=
      congrArg (fun t => t * (1 + m)) heq
    rw [add_mul, div_mul_cancel₀ _ hm1.ne'] at hmul
    nlinarith
  change 1 / (m * (1 + m)) - r / (1 + m) ^ 2 = y
  field_simp [h1, h2]
  nlinarith

private lemma hasDerivAt_invStieltjes {r m : ℝ} (hm : 0 < m) :
    HasDerivAt (invStieltjes r)
      (-(1 + 2 * m) / (m * (1 + m)) ^ 2 + 2 * r / (1 + m) ^ 3) m := by
  have hm1 : 0 < 1 + m := by linarith
  have h1 : HasDerivAt (fun t : ℝ => t * (1 + t)) (1 + 2 * m) m := by
    have h := (hasDerivAt_id m).fun_mul ((hasDerivAt_const m (1 : ℝ)).fun_add (hasDerivAt_id m))
    simpa [id_eq] using h.congr_deriv (by simp [id_eq]; ring)
  have h2 : HasDerivAt (fun t : ℝ => 1 / (t * (1 + t))) (-(1 + 2 * m) / (m * (1 + m)) ^ 2) m := by
    have h := h1.fun_inv (by positivity : m * (1 + m) ≠ 0)
    have hrew : (fun t : ℝ => (t * (1 + t))⁻¹) = (fun t : ℝ => 1 / (t * (1 + t))) := by
      ext t; simp [one_div]
    rwa [hrew] at h
  have h3 : HasDerivAt (fun t : ℝ => (1 + t) ^ 2) (2 * (1 + m)) m := by
    have h := ((hasDerivAt_const m (1 : ℝ)).fun_add (hasDerivAt_id m)).pow 2
    have h' : HasDerivAt (fun t : ℝ => (1 + t) ^ 2) (((2 : ℕ) : ℝ) * (1 + m) ^ (2 - 1) * (0 + 1)) m := h
    exact h'.congr_deriv (by norm_num)
  have h4 : HasDerivAt (fun t : ℝ => r / (1 + t) ^ 2) (-2 * r / (1 + m) ^ 3) m := by
    have h := (hasDerivAt_const m r).fun_div h3 (by positivity : (1 + m) ^ 2 ≠ 0)
    have hv : (0 * (1 + m) ^ 2 - r * (2 * (1 + m))) / ((1 + m) ^ 2) ^ 2 = -2 * r / (1 + m) ^ 3 := by
      field_simp [hm1.ne']; ring
    rwa [hv] at h
  have h5 := h2.fun_sub h4
  have hv : -(1 + 2 * m) / (m * (1 + m)) ^ 2 - -2 * r / (1 + m) ^ 3 =
      -(1 + 2 * m) / (m * (1 + m)) ^ 2 + 2 * r / (1 + m) ^ 3 := by ring
  rwa [hv] at h5

private lemma invStieltjes_deriv_neg {r y : ℝ} (hr : 0 ≤ r) (hy : 0 < y) :
    -(1 + 2 * stieltjesM r y) / (stieltjesM r y * (1 + stieltjesM r y)) ^ 2 +
      2 * r / (1 + stieltjesM r y) ^ 3 < 0 := by
  let m := stieltjesM r y
  have hm : 0 < m := stieltjesM_pos hr hy
  have hm1 : 0 < 1 + m := by linarith
  have heq : y * m * (1 + m) + r * m / (1 + m) = 1 := stieltjesM_eq hr hy
  have hrm : r * m < 1 + m := by
    have : 0 < y * m * (1 + m) := by positivity
    have hlt : r * m / (1 + m) < 1 := by linarith
    rwa [div_lt_one hm1] at hlt
  have hden : 0 < m ^ 2 * (1 + m) ^ 3 := by positivity
  have hrew : -(1 + 2 * m) / (m * (1 + m)) ^ 2 + 2 * r / (1 + m) ^ 3 =
      (-(1 + 2 * m) * (1 + m) + 2 * r * m ^ 2) / (m ^ 2 * (1 + m) ^ 3) := by
    field_simp [hm.ne', hm1.ne']
  change -(1 + 2 * m) / (m * (1 + m)) ^ 2 + 2 * r / (1 + m) ^ 3 < 0
  rw [hrew, div_neg_iff]
  right
  exact ⟨by nlinarith, hden⟩

private lemma continuousAt_stieltjesM {r y : ℝ} (hr : 0 ≤ r) (hy : 0 < y) :
    ContinuousAt (stieltjesM r) y := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  let m := stieltjesM r y
  have hm : 0 < m := stieltjesM_pos hr hy
  let m₁ := max (m / 2) (m - ε / 2)
  let m₂ := m + ε / 2
  have hm₁_pos : 0 < m₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hm₁_lt : m₁ < m := max_lt (by linarith) (by linarith)
  have hm_lt : m < m₂ := by dsimp only [m₂]; linarith
  have hm₂_pos : 0 < m₂ := by linarith
  let y₁ := invStieltjes r m₁
  let y₂ := invStieltjes r m₂
  have hy₁_gt : y < y₁ := by
    have heq : stieltjesFn r y m = 1 := stieltjesM_eq hr hy
    have hlt : y * m₁ * (1 + m₁) + r * m₁ / (1 + m₁) < 1 := by
      have := stieltjesFn_strictMonoOn hr hy hm₁_pos.le hm.le hm₁_lt
      unfold stieltjesFn at this heq; linarith
    have hm₁1 : 0 < 1 + m₁ := by linarith
    change y < 1 / (m₁ * (1 + m₁)) - r / (1 + m₁) ^ 2
    have h1 : y * (m₁ * (1 + m₁)) < 1 - r * m₁ / (1 + m₁) := by linarith
    have h2 : y < (1 - r * m₁ / (1 + m₁)) / (m₁ * (1 + m₁)) :=
      (lt_div_iff₀ (by positivity : 0 < m₁ * (1 + m₁))).mpr h1
    convert h2 using 1
    field_simp [hm₁_pos.ne', hm₁1.ne']
  have hy₂_lt : y₂ < y := by
    have heq : stieltjesFn r y m = 1 := stieltjesM_eq hr hy
    have hgt : 1 < y * m₂ * (1 + m₂) + r * m₂ / (1 + m₂) := by
      have := stieltjesFn_strictMonoOn hr hy hm.le hm₂_pos.le hm_lt
      unfold stieltjesFn at this heq; linarith
    have hm₂1 : 0 < 1 + m₂ := by linarith
    change 1 / (m₂ * (1 + m₂)) - r / (1 + m₂) ^ 2 < y
    have h1 : 1 - r * m₂ / (1 + m₂) < y * (m₂ * (1 + m₂)) := by linarith
    have h2 : (1 - r * m₂ / (1 + m₂)) / (m₂ * (1 + m₂)) < y :=
      (div_lt_iff₀ (by positivity : 0 < m₂ * (1 + m₂))).mpr h1
    convert h2 using 1
    field_simp [hm₂_pos.ne', hm₂1.ne']
  let δ := min (y / 2) (min (y₁ - y) (y - y₂))
  have hδ : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  refine ⟨δ, hδ, fun y' hy' => ?_⟩
  rw [Real.dist_eq] at hy' ⊢
  have hy'_pos : 0 < y' := by
    have : |y' - y| < y / 2 := lt_of_lt_of_le hy' (min_le_left _ _)
    linarith [(abs_lt.mp this).1]
  have hy'_lt : y' < y₁ := by
    have : |y' - y| < y₁ - y := lt_of_lt_of_le hy' ((min_le_right _ _).trans (min_le_left _ _))
    linarith [(abs_lt.mp this).2]
  have hy₂_lt' : y₂ < y' := by
    have : |y' - y| < y - y₂ := lt_of_lt_of_le hy' ((min_le_right _ _).trans (min_le_right _ _))
    linarith [(abs_lt.mp this).1]
  have hm₁_lt_m' : m₁ < stieltjesM r y' := by
    have hfn : stieltjesFn r y' m₁ < 1 := by
      unfold stieltjesFn
      have hy₁eq : y₁ * m₁ * (1 + m₁) + r * m₁ / (1 + m₁) = 1 := by
        dsimp only [y₁, invStieltjes]
        have hm₁1 : 0 < 1 + m₁ := by linarith
        field_simp [hm₁_pos.ne', hm₁1.ne']; ring
      have hpos : 0 < m₁ * (1 + m₁) := by positivity
      have : y' * (m₁ * (1 + m₁)) < y₁ * (m₁ * (1 + m₁)) := mul_lt_mul_of_pos_right hy'_lt hpos
      linarith
    have hanti := stieltjesFn_strictMonoOn hr hy'_pos
    by_contra hle; push Not at hle
    have h1 : stieltjesFn r y' (stieltjesM r y') = 1 := stieltjesM_eq hr hy'_pos
    have hle2 : stieltjesFn r y' (stieltjesM r y') ≤ stieltjesFn r y' m₁ := by
      rcases eq_or_lt_of_le hle with h | h
      · rw [h]
      · exact (hanti (stieltjesM_pos hr hy'_pos).le hm₁_pos.le h).le
    linarith
  have hm'_lt_m₂ : stieltjesM r y' < m₂ := by
    have hfn : 1 < stieltjesFn r y' m₂ := by
      unfold stieltjesFn
      have hy₂eq : y₂ * m₂ * (1 + m₂) + r * m₂ / (1 + m₂) = 1 := by
        dsimp only [y₂, invStieltjes]
        have hm₂1 : 0 < 1 + m₂ := by linarith
        field_simp [hm₂_pos.ne', hm₂1.ne']; ring
      have hpos : 0 < m₂ * (1 + m₂) := by positivity
      have : y₂ * (m₂ * (1 + m₂)) < y' * (m₂ * (1 + m₂)) := mul_lt_mul_of_pos_right hy₂_lt' hpos
      linarith
    have hanti := stieltjesFn_strictMonoOn hr hy'_pos
    by_contra hle; push Not at hle
    have h1 : stieltjesFn r y' (stieltjesM r y') = 1 := stieltjesM_eq hr hy'_pos
    have hle2 : stieltjesFn r y' m₂ ≤ stieltjesFn r y' (stieltjesM r y') := by
      rcases eq_or_lt_of_le hle with h | h
      · rw [h]
      · exact (hanti hm₂_pos.le (stieltjesM_pos hr hy'_pos).le h).le
    linarith
  have hm₁_ge : m - ε / 2 ≤ m₁ := le_max_right _ _
  change |stieltjesM r y' - m| < ε
  rw [abs_lt]
  constructor
  · linarith
  · dsimp only [m₂] at hm'_lt_m₂; linarith

private lemma hasDerivAt_stieltjesM {r y : ℝ} (hr : 0 ≤ r) (hy : 0 < y) :
    HasDerivAt (stieltjesM r)
      ((-(1 + 2 * stieltjesM r y) / (stieltjesM r y * (1 + stieltjesM r y)) ^ 2 +
        2 * r / (1 + stieltjesM r y) ^ 3)⁻¹) y := by
  have hm : 0 < stieltjesM r y := stieltjesM_pos hr hy
  have hd := hasDerivAt_invStieltjes (r := r) hm
  have hne : -(1 + 2 * stieltjesM r y) / (stieltjesM r y * (1 + stieltjesM r y)) ^ 2 +
      2 * r / (1 + stieltjesM r y) ^ 3 ≠ 0 := (invStieltjes_deriv_neg hr hy).ne
  refine HasDerivAt.of_local_left_inverse (f := invStieltjes r)
    (continuousAt_stieltjesM hr hy) hd hne ?_
  filter_upwards [eventually_gt_nhds hy] with y' hy'
  exact invStieltjes_stieltjesM hr hy'

private lemma hasDerivAt_circRegPot {r y : ℝ} (hr : 0 ≤ r) (hy : 0 < y) :
    HasDerivAt (circRegPot r) (stieltjesM r y / 2) y := by
  let m := stieltjesM r y
  let m' := (-(1 + 2 * m) / (m * (1 + m)) ^ 2 + 2 * r / (1 + m) ^ 3)⁻¹
  have hm_deriv : HasDerivAt (stieltjesM r) m' y := hasDerivAt_stieltjesM hr hy
  have hm : 0 < m := stieltjesM_pos hr hy
  have hm1 : 0 < 1 + m := by linarith
  have h1 : HasDerivAt (fun t => stieltjesM r t * t) (m' * y + m * 1) y :=
    hm_deriv.fun_mul (hasDerivAt_id y)
  have h2 : HasDerivAt (fun t => (1 + stieltjesM r t) / stieltjesM r t)
      ((m' * m - (1 + m) * m') / m ^ 2) y := by
    have h := ((hasDerivAt_const y (1 : ℝ)).fun_add hm_deriv).fun_div hm_deriv hm.ne'
    have hv : ((0 + m') * m - (1 + m) * m') / m ^ 2 = (m' * m - (1 + m) * m') / m ^ 2 := by ring
    rwa [hv] at h
  have h3 : HasDerivAt (fun t => Real.log ((1 + stieltjesM r t) / stieltjesM r t))
      (((m' * m - (1 + m) * m') / m ^ 2) / ((1 + m) / m)) y :=
    h2.log (by positivity : (1 + m) / m ≠ 0)
  have h4 : HasDerivAt (fun t => r * stieltjesM r t / (1 + stieltjesM r t))
      ((r * m' * (1 + m) - r * m * m') / (1 + m) ^ 2) y := by
    have h := ((hasDerivAt_const y r).fun_mul hm_deriv).fun_div
      ((hasDerivAt_const y (1 : ℝ)).fun_add hm_deriv) hm1.ne'
    have hv : ((0 * m + r * m') * (1 + m) - r * m * (0 + m')) / (1 + m) ^ 2 =
        (r * m' * (1 + m) - r * m * m') / (1 + m) ^ 2 := by ring
    rwa [hv] at h
  have h5 := (((h1.fun_add h3).fun_add h4).fun_sub (hasDerivAt_const y (1 : ℝ))).const_mul (1 / 2 : ℝ)
  have hfn : (fun t => (1 / 2 : ℝ) * (stieltjesM r t * t +
      Real.log ((1 + stieltjesM r t) / stieltjesM r t) +
      r * stieltjesM r t / (1 + stieltjesM r t) - 1)) = circRegPot r := rfl
  rw [hfn] at h5
  have hval : (1 / 2 : ℝ) * (m' * y + m * 1 + ((m' * m - (1 + m) * m') / m ^ 2) / ((1 + m) / m) +
      (r * m' * (1 + m) - r * m * m') / (1 + m) ^ 2 - 0) = m / 2 := by
    have hy_eq : y = 1 / (m * (1 + m)) - r / (1 + m) ^ 2 := (invStieltjes_stieltjesM hr hy).symm
    rw [hy_eq]
    field_simp [hm.ne', hm1.ne']
    ring
  rwa [hval] at h5

private lemma tendsto_circRegPot_zero {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (circRegPot r) (𝓝[>] 0)
      (nhds (if r ≤ 1 then (r - 1) / 2 else Real.log r / 2)) := by
  by_cases hr1 : r ≤ 1
  · rw [if_pos hr1]
    have hm_top : Tendsto (stieltjesM r) (𝓝[>] 0) atTop := by
      rw [tendsto_atTop]
      intro M
      let M' := max M 1
      have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hδ : 0 < (1 - r * M' / (1 + M')) / (M' * (1 + M')) := by
        have h1 : r * M' / (1 + M') < 1 := by
          rw [div_lt_one (by linarith)]; nlinarith
        exact div_pos (by linarith) (by positivity)
      filter_upwards [Ioo_mem_nhdsGT hδ] with y ⟨hy_pos, hy_lt⟩
      have hlt : y * M' * (1 + M') + r * M' / (1 + M') < 1 := by
        rw [lt_div_iff₀ (by positivity : 0 < M' * (1 + M'))] at hy_lt
        linarith
      have hle : M' ≤ stieltjesM r y := by
        by_contra hgt; push Not at hgt
        have hmono := stieltjesFn_strictMonoOn hr hy_pos (stieltjesM_pos hr hy_pos).le hM'_pos.le hgt
        unfold stieltjesFn at hmono
        have := stieltjesM_eq hr hy_pos
        linarith
      exact (le_max_left M 1).trans hle
    have hinv_m : Tendsto (fun y => (stieltjesM r y)⁻¹) (𝓝[>] 0) (nhds 0) :=
      tendsto_inv_atTop_zero.comp hm_top
    have hlog : Tendsto (fun y => Real.log ((1 + stieltjesM r y) / stieltjesM r y))
        (𝓝[>] 0) (nhds 0) := by
      have h1 : Tendsto (fun y => (1 + stieltjesM r y) / stieltjesM r y) (𝓝[>] 0) (nhds 1) := by
        have hrew : (fun y => (1 + stieltjesM r y) / stieltjesM r y) =ᶠ[𝓝[>] 0]
            (fun y => (stieltjesM r y)⁻¹ + 1) := by
          filter_upwards [self_mem_nhdsWithin] with y hy
          have hm := (stieltjesM_pos hr hy).ne'
          field_simp [hm]
        rw [tendsto_congr' hrew]
        simpa using hinv_m.add (tendsto_const_nhds (x := (1 : ℝ)))
      have h2 := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
      simpa only [Function.comp_def, Real.log_one] using h2
    have hrm : Tendsto (fun y => r * stieltjesM r y / (1 + stieltjesM r y)) (𝓝[>] 0) (nhds r) := by
      have hrew : (fun y => r * stieltjesM r y / (1 + stieltjesM r y)) =ᶠ[𝓝[>] 0]
          (fun y => r / ((stieltjesM r y)⁻¹ + 1)) := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        have hm := (stieltjesM_pos hr hy).ne'
        have hm1 : (1 + stieltjesM r y) ≠ 0 := by linarith [stieltjesM_pos hr hy]
        field_simp [hm, hm1]
      rw [tendsto_congr' hrew]
      have hden : Tendsto (fun y => (stieltjesM r y)⁻¹ + 1) (𝓝[>] 0) (nhds (0 + 1)) :=
        hinv_m.add tendsto_const_nhds
      have hdiv := (tendsto_const_nhds (x := r)).div hden (by norm_num)
      change Tendsto (fun y => r / ((stieltjesM r y)⁻¹ + 1)) (𝓝[>] 0) (nhds (r / (0 + 1))) at hdiv
      simpa using hdiv
    have hmy : Tendsto (fun y => stieltjesM r y * y) (𝓝[>] 0) (nhds 0) := by
      have hrew : (fun y => stieltjesM r y * y) =ᶠ[𝓝[>] 0]
          (fun y => (1 - r * stieltjesM r y / (1 + stieltjesM r y)) / (1 + stieltjesM r y)) := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        have heq := stieltjesM_eq hr hy
        have hm1 : 0 < 1 + stieltjesM r y := by linarith [stieltjesM_pos hr hy]
        rw [eq_div_iff hm1.ne']
        linarith
      rw [tendsto_congr' hrew]
      have h1add : Tendsto (fun y => 1 + stieltjesM r y) (𝓝[>] 0) atTop := by
        have := hm_top.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
        simpa [add_comm] using this
      have hden : Tendsto (fun y => (1 + stieltjesM r y)⁻¹) (𝓝[>] 0) (nhds 0) :=
        tendsto_inv_atTop_zero.comp h1add
      have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hrm).mul hden
      simpa [div_eq_mul_inv] using this
    have hcomb := (((hmy.add hlog).add hrm).sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul (1 / 2 : ℝ)
    have hlim_eq : (1 / 2 : ℝ) * (0 + 0 + r - 1) = (r - 1) / 2 := by ring
    rw [hlim_eq] at hcomb
    exact hcomb
  · rw [if_neg hr1]
    push Not at hr1
    let m₀ : ℝ := 1 / (r - 1)
    have hm₀_pos : 0 < m₀ := div_pos zero_lt_one (by linarith)
    have hm_lim : Tendsto (stieltjesM r) (𝓝[>] 0) (nhds m₀) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      let m₁ := max (m₀ / 2) (m₀ - ε / 2)
      have hm₁_pos : 0 < m₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hm₁_lt : m₁ < m₀ := max_lt (by linarith) (by linarith)
      have hδ : 0 < (1 - r * m₁ / (1 + m₁)) / (m₁ * (1 + m₁)) := by
        have hrm₁ : r * m₁ / (1 + m₁) < 1 := by
          rw [div_lt_one (by linarith)]
          have hmul : m₁ * (r - 1) < m₀ * (r - 1) :=
            mul_lt_mul_of_pos_right hm₁_lt (by linarith : 0 < r - 1)
          have hm₀r : m₀ * (r - 1) = 1 := by
            dsimp only [m₀]; exact div_mul_cancel₀ 1 (by linarith)
          linarith
        exact div_pos (by linarith) (by positivity)
      filter_upwards [Ioo_mem_nhdsGT hδ] with y ⟨hy_pos, hy_lt⟩
      have hm_lt_m₀ : stieltjesM r y < m₀ := by
        have h1 := stieltjesM_eq hr hy_pos
        have hrm_lt : r * stieltjesM r y / (1 + stieltjesM r y) < 1 := by
          have : 0 < y * stieltjesM r y * (1 + stieltjesM r y) := by
            have := stieltjesM_pos hr hy_pos; positivity
          linarith
        rw [div_lt_one (by linarith [stieltjesM_pos hr hy_pos])] at hrm_lt
        rw [lt_div_iff₀ (by linarith : 0 < r - 1)]
        linarith
      have hm₁_lt_m : m₁ < stieltjesM r y := by
        have hlt : y * m₁ * (1 + m₁) + r * m₁ / (1 + m₁) < 1 := by
          rw [lt_div_iff₀ (by positivity : 0 < m₁ * (1 + m₁))] at hy_lt
          linarith
        by_contra hle; push Not at hle
        have h1 := stieltjesM_eq hr hy_pos
        have : stieltjesFn r y (stieltjesM r y) ≤ stieltjesFn r y m₁ := by
          rcases eq_or_lt_of_le hle with h | h
          · rw [h]
          · exact (stieltjesFn_strictMonoOn hr hy_pos (stieltjesM_pos hr hy_pos).le hm₁_pos.le h).le
        unfold stieltjesFn at this; linarith
      rw [Real.dist_eq, abs_lt]
      have : m₀ - ε / 2 ≤ m₁ := le_max_right _ _
      constructor <;> linarith
    have hm₀1 : (1 + m₀) / m₀ = r := by
      dsimp only [m₀]
      field_simp [(by linarith : r - 1 ≠ 0)]
      ring
    have hrm₀ : r * m₀ / (1 + m₀) = 1 := by
      dsimp only [m₀]
      have hpos : r - 1 + 1 ≠ 0 := by linarith
      field_simp [(by linarith : r - 1 ≠ 0), hpos]
      ring
    have hmy : Tendsto (fun y => stieltjesM r y * y) (𝓝[>] 0) (nhds (m₀ * 0)) :=
      hm_lim.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    have hlog : Tendsto (fun y => Real.log ((1 + stieltjesM r y) / stieltjesM r y))
        (𝓝[>] 0) (nhds (Real.log ((1 + m₀) / m₀))) := by
      have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).add hm_lim).div hm_lim hm₀_pos.ne'
      have h2 := (Real.continuousAt_log (by rw [hm₀1]; linarith)).tendsto.comp h1
      simpa only [Function.comp_def, Pi.div_apply] using h2
    have hrm : Tendsto (fun y => r * stieltjesM r y / (1 + stieltjesM r y))
        (𝓝[>] 0) (nhds (r * m₀ / (1 + m₀))) := by
      have h := ((tendsto_const_nhds (x := r)).mul hm_lim).div
        ((tendsto_const_nhds (x := (1 : ℝ))).add hm_lim) (by linarith)
      exact h
    have hcomb := (((hmy.add hlog).add hrm).sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul (1 / 2 : ℝ)
    have hlim_eq : (1 / 2 : ℝ) * (m₀ * 0 + Real.log ((1 + m₀) / m₀) + r * m₀ / (1 + m₀) - 1) =
        Real.log r / 2 := by
      rw [mul_zero, zero_add, hm₀1, hrm₀]; ring
    rw [hlim_eq] at hcomb
    exact hcomb

/-- Power series representation of `stieltjesM r y` for large `y > 16 * (r + 1)`. -/
private lemma hasSum_stieltjesM {r y : ℝ} (hr : 0 ≤ r) (hy : 16 * (r + 1) < y) :
    HasSum (fun p : ℕ => (-1 : ℝ) ^ p * circMu r p / y ^ (p + 1)) (stieltjesM r y) := by
  have hy_pos : 0 < y := by linarith
  let R : ℝ := 4 * (r + 1)
  have hR_pos : 0 < R := by positivity
  have hRy : R / y < 1 / 4 := by
    rw [div_lt_div_iff₀ hy_pos (by norm_num : (0 : ℝ) < 4)]
    dsimp only [R]; linarith
  let u : ℝ := -1 / y
  have hu_abs : |u| = 1 / y := by
    dsimp only [u]; rw [abs_div, abs_neg, abs_one, abs_of_pos hy_pos]
  have hsum_mu : Summable (fun p : ℕ => ‖circMu r p * u ^ p‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (f := fun p => 2 * (R / y) ^ p) (fun p => ?_)
      ((summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left 2)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (circMu_nonneg hr p), abs_pow, hu_abs]
    have hle : circMu r p ≤ 2 * R ^ p := circMu_le hr p
    calc circMu r p * (1 / y) ^ p ≤ (2 * R ^ p) * (1 / y) ^ p :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = 2 * (R / y) ^ p := by rw [div_pow, div_pow, one_pow]; ring
  have hsum_beta : Summable (fun p : ℕ => ‖circBeta r p * u ^ p‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (f := fun p => 4 * (R / y) ^ p) (fun p => ?_)
      ((summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left 4)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (circBeta_nonneg hr p), abs_pow, hu_abs]
    have hle : circBeta r p ≤ 4 * R ^ p := circBeta_le hr p
    calc circBeta r p * (1 / y) ^ p ≤ (4 * R ^ p) * (1 / y) ^ p :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = 4 * (R / y) ^ p := by rw [div_pow, div_pow, one_pow]; ring
  have hsA : Summable (fun p => circMu r p * u ^ p) := hsum_mu.of_norm
  have hsB : Summable (fun p => circBeta r p * u ^ p) := hsum_beta.of_norm
  set A : ℝ := ∑' p, circMu r p * u ^ p
  set B : ℝ := ∑' p, circBeta r p * u ^ p
  have hA_pos : 0 < A := by
    have hsplit : A = 1 + ∑' p : ℕ, circMu r (p + 1) * u ^ (p + 1) := by
      dsimp only [A]
      rw [hsA.tsum_eq_zero_add]
      simp [circMu_zero]
    have htail_le : |∑' p : ℕ, circMu r (p + 1) * u ^ (p + 1)| ≤ 2 * (R / y) / (1 - R / y) := by
      have hs_tail : Summable (fun p : ℕ => ‖circMu r (p + 1) * u ^ (p + 1)‖) :=
        hsum_mu.comp_injective Nat.succ_injective
      calc |∑' p : ℕ, circMu r (p + 1) * u ^ (p + 1)|
          ≤ ∑' p : ℕ, ‖circMu r (p + 1) * u ^ (p + 1)‖ := by
            simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_tail
        _ ≤ ∑' p : ℕ, 2 * (R / y) * (R / y) ^ p := by
            refine Summable.tsum_le_tsum (fun p => ?_) hs_tail
              ((summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (circMu_nonneg hr _), abs_pow, hu_abs]
            have hle : circMu r (p + 1) ≤ 2 * R ^ (p + 1) := circMu_le hr (p + 1)
            calc circMu r (p + 1) * (1 / y) ^ (p + 1)
                ≤ (2 * R ^ (p + 1)) * (1 / y) ^ (p + 1) :=
                  mul_le_mul_of_nonneg_right hle (by positivity)
              _ = 2 * (R / y) * (R / y) ^ p := by
                  rw [pow_succ', div_pow, div_pow, one_pow, pow_succ']; ring
        _ = 2 * (R / y) * (1 - R / y)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith)]
        _ = 2 * (R / y) / (1 - R / y) := by ring
    have hlt1 : 2 * (R / y) / (1 - R / y) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    linarith [(abs_le.mp htail_le).1]
  have hAA : A * A = ∑' p : ℕ, (∑ q ∈ Finset.range (p + 1), circMu r q * circMu r (p - q)) * u ^ p := by
    have h := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsum_mu hsum_mu
    rw [h]
    refine tsum_congr fun p => ?_
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (circMu r a * u ^ a) * (circMu r b * u ^ b)),
        Finset.sum_mul]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqp : q ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    rw [show u ^ p = u ^ q * u ^ (p - q) by rw [← pow_add, Nat.add_sub_cancel' hqp]]
    ring
  have hAB : A * B = ∑' p : ℕ, (∑ q ∈ Finset.range (p + 1), circMu r q * circBeta r (p - q)) * u ^ p := by
    have h := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsum_mu hsum_beta
    rw [h]
    refine tsum_congr fun p => ?_
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (circMu r a * u ^ a) * (circBeta r b * u ^ b)),
        Finset.sum_mul]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqp : q ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    rw [show u ^ p = u ^ q * u ^ (p - q) by rw [← pow_add, Nat.add_sub_cancel' hqp]]
    ring
  have hsAA_base : Summable (fun p : ℕ =>
      (∑ q ∈ Finset.range (p + 1), circMu r q * circMu r (p - q)) * u ^ p) := by
    have h1 := summable_norm_sum_mul_antidiagonal_of_summable_norm hsum_mu hsum_mu
    refine h1.of_norm.congr fun p => ?_
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (circMu r a * u ^ a) * (circMu r b * u ^ b)),
        Finset.sum_mul]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqp : q ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    rw [show u ^ p = u ^ q * u ^ (p - q) by rw [← pow_add, Nat.add_sub_cancel' hqp]]
    ring
  have hsAB_base : Summable (fun p : ℕ =>
      (∑ q ∈ Finset.range (p + 1), circMu r q * circBeta r (p - q)) * u ^ p) := by
    have h1 := summable_norm_sum_mul_antidiagonal_of_summable_norm hsum_mu hsum_beta
    refine h1.of_norm.congr fun p => ?_
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (circMu r a * u ^ a) * (circBeta r b * u ^ b)),
        Finset.sum_mul]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqp : q ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    rw [show u ^ p = u ^ q * u ^ (p - q) by rw [← pow_add, Nat.add_sub_cancel' hqp]]
    ring
  have hsAA : Summable (fun p : ℕ =>
      (∑ q ∈ Finset.range (p + 1), circMu r q * circMu r (p - q)) * u ^ (p + 1)) := by
    refine (hsAA_base.mul_left u).congr fun p => ?_
    rw [pow_succ']; ring
  have hsAB : Summable (fun p : ℕ =>
      (∑ q ∈ Finset.range (p + 1), circMu r q * circBeta r (p - q)) * u ^ (p + 1)) := by
    refine (hsAB_base.mul_left u).congr fun p => ?_
    rw [pow_succ']; ring
  have hA_eq : A = 1 + r * u * B + u * (A * A) := by
    have h1 : A = 1 + ∑' p : ℕ, circMu r (p + 1) * u ^ (p + 1) := by
      dsimp only [A]; rw [hsA.tsum_eq_zero_add]; simp [circMu_zero]
    have h2 : (∑' p : ℕ, circMu r (p + 1) * u ^ (p + 1)) =
        (∑' p : ℕ, r * u * (circBeta r p * u ^ p)) +
        (∑' p : ℕ, (∑ q ∈ Finset.range (p + 1), circMu r q * circMu r (p - q)) * u ^ (p + 1)) := by
      rw [← Summable.tsum_add (hsB.mul_left (r * u)) hsAA]
      refine tsum_congr fun p => ?_
      rw [circMu_succ, add_mul, pow_succ']; ring
    have h3 : (∑' p : ℕ, (∑ q ∈ Finset.range (p + 1), circMu r q * circMu r (p - q)) * u ^ (p + 1)) =
        u * (A * A) := by
      rw [hAA, ← tsum_mul_left]
      refine tsum_congr fun p => ?_; rw [pow_succ']; ring
    have h4 : (∑' p : ℕ, r * u * (circBeta r p * u ^ p)) = r * u * B := by
      rw [tsum_mul_left]
    linarith
  have hB_eq : B = A + u * (A * B) := by
    have h1 : B = 1 + ∑' p : ℕ, circBeta r (p + 1) * u ^ (p + 1) := by
      dsimp only [B]; rw [hsB.tsum_eq_zero_add]; simp [circBeta_zero]
    have h1A : A = 1 + ∑' p : ℕ, circMu r (p + 1) * u ^ (p + 1) := by
      dsimp only [A]; rw [hsA.tsum_eq_zero_add]; simp [circMu_zero]
    have hsA_succ : Summable (fun p : ℕ => circMu r (p + 1) * u ^ (p + 1)) :=
      hsA.comp_injective Nat.succ_injective
    have h2 : (∑' p : ℕ, circBeta r (p + 1) * u ^ (p + 1)) =
        (∑' p : ℕ, circMu r (p + 1) * u ^ (p + 1)) +
        (∑' p : ℕ, (∑ q ∈ Finset.range (p + 1), circMu r q * circBeta r (p - q)) * u ^ (p + 1)) := by
      rw [← Summable.tsum_add hsA_succ hsAB]
      refine tsum_congr fun p => ?_
      rw [circBeta_succ, add_mul]
    have h3 : (∑' p : ℕ, (∑ q ∈ Finset.range (p + 1), circMu r q * circBeta r (p - q)) * u ^ (p + 1)) =
        u * (A * B) := by
      rw [hAB, ← tsum_mul_left]
      refine tsum_congr fun p => ?_; rw [pow_succ']; ring
    linarith
  set m : ℝ := A / y
  have hm_pos : 0 < m := div_pos hA_pos hy_pos
  have hm1 : 0 < 1 + m := by linarith
  have hB_sol : B = A / (1 + m) := by
    rw [eq_div_iff hm1.ne']
    have huA : u * A = -m := by dsimp only [u, m]; field_simp [hy_pos.ne']
    nlinarith
  have hm_eq : y * m * (1 + m) + r * m / (1 + m) = 1 := by
    rw [hB_sol] at hA_eq
    have hA_ym : A = y * m := by dsimp only [m]; field_simp [hy_pos.ne']
    rw [hA_ym] at hA_eq
    have hu_eq : u = -1 / y := rfl
    rw [hu_eq] at hA_eq
    field_simp [hy_pos.ne', hm1.ne'] at hA_eq ⊢
    nlinarith
  have hm_is : m = stieltjesM r y := stieltjesM_unique hr hy_pos hm_pos hm_eq
  rw [← hm_is]
  have hhasA : HasSum (fun p => circMu r p * u ^ p) A := hsA.hasSum
  have hdiv : HasSum (fun p => (circMu r p * u ^ p) / y) (A / y) := hhasA.div_const y
  convert hdiv using 1
  ext p
  dsimp only [u]
  rw [div_pow, pow_succ]
  ring

private lemma circRegPot_eq_tsum {r y : ℝ} (hr : 0 ≤ r) (hy : 16 * (r + 1) < y) :
    circRegPot r y = (1 / 2) * Real.log y +
      (1 / 2) * ∑' p : ℕ, (-1 : ℝ) ^ p * circMu r (p + 1) / (((p + 1 : ℕ) : ℝ) * y ^ (p + 1)) := by
  let y₀ : ℝ := 16 * (r + 1)
  have hy₀_pos : 0 < y₀ := by positivity
  let R : ℝ := 4 * (r + 1)
  let f : ℕ → ℝ → ℝ := fun p t => (-1 : ℝ) ^ p * circMu r (p + 1) / (((p + 1 : ℕ) : ℝ) * t ^ (p + 1))
  let f' : ℕ → ℝ → ℝ := fun p t => (-1 : ℝ) ^ (p + 1) * circMu r (p + 1) / t ^ (p + 2)
  let G : ℝ → ℝ := fun t => (1 / 2) * Real.log t + (1 / 2) * ∑' p : ℕ, f p t
  have hG_deriv : ∀ t > y₀, HasDerivAt G (stieltjesM r t / 2) t := by
    intro t ht
    have ht_pos : 0 < t := by linarith
    let c : ℝ := (y₀ + t) / 2
    have hc_gt : y₀ < c := by dsimp only [c]; linarith
    have hc_lt : c < t := by dsimp only [c]; linarith
    have hc_pos : 0 < c := by linarith
    have hRc : R / c < 1 / 4 := by
      rw [div_lt_div_iff₀ hc_pos (by norm_num : (0 : ℝ) < 4)]
      dsimp only [R, y₀] at *; linarith
    have hsum_f' : Summable (fun p : ℕ => 2 * (R / c) ^ (p + 1) / c) := by
      have : (fun p : ℕ => 2 * (R / c) ^ (p + 1) / c) =
          (fun p : ℕ => (2 * (R / c) / c) * (R / c) ^ p) := by
        ext p; rw [pow_succ']; ring
      rw [this]
      exact (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
    have hsum_f : Summable (fun p : ℕ => f p t) := by
      refine Summable.of_norm_bounded (g := fun p => 2 * (R / t) ^ (p + 1)) ?_ (fun p => ?_)
      · have : (fun p : ℕ => 2 * (R / t) ^ (p + 1)) = (fun p : ℕ => (2 * (R / t)) * (R / t) ^ p) := by
          ext p; rw [pow_succ']; ring
        rw [this]
        have hRt : R / t < 1 / 4 := by
          rw [div_lt_div_iff₀ ht_pos (by norm_num : (0 : ℝ) < 4)]
          dsimp only [R, y₀] at *; linarith
        exact (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
      · dsimp only [f]
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (circMu_nonneg hr _), abs_mul,
            abs_of_pos (by positivity : (0 : ℝ) < ((p + 1 : ℕ) : ℝ)),
            abs_of_pos (by positivity : 0 < t ^ (p + 1))]
        have h1 : (1 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos p
        have h2 : circMu r (p + 1) ≤ 2 * R ^ (p + 1) := circMu_le hr (p + 1)
        have hnn : 0 ≤ circMu r (p + 1) := circMu_nonneg hr (p + 1)
        calc circMu r (p + 1) / (((p + 1 : ℕ) : ℝ) * t ^ (p + 1))
            ≤ circMu r (p + 1) / (1 * t ^ (p + 1)) := by gcongr
          _ ≤ (2 * R ^ (p + 1)) / t ^ (p + 1) := by rw [one_mul]; gcongr
          _ = 2 * (R / t) ^ (p + 1) := by rw [div_pow]; ring
    have hderiv_tsum : HasDerivAt (fun s => ∑' p, f p s) (∑' p, f' p t) t := by
      refine hasDerivAt_tsum_of_isPreconnected (u := fun p => 2 * (R / c) ^ (p + 1) / c)
        hsum_f' isOpen_Ioi isPreconnected_Ioi ?_ ?_ (by exact hc_lt) hsum_f (by exact hc_lt)
      · intro p s hs
        have hs_pos : 0 < s := lt_trans hc_pos hs
        dsimp only [f, f']
        have hpow : HasDerivAt (fun x : ℝ => x ^ (p + 1)) (((p + 1 : ℕ) : ℝ) * s ^ p) s := by
          simpa using hasDerivAt_pow (p + 1) s
        have hdiv := (hasDerivAt_const s ((-1 : ℝ) ^ p * circMu r (p + 1))).fun_div
          (hpow.const_mul (((p + 1 : ℕ) : ℝ))) (by positivity)
        have hval : (0 * (((p + 1 : ℕ) : ℝ) * s ^ (p + 1)) -
            (-1 : ℝ) ^ p * circMu r (p + 1) * (((p + 1 : ℕ) : ℝ) * (((p + 1 : ℕ) : ℝ) * s ^ p))) /
            (((p + 1 : ℕ) : ℝ) * s ^ (p + 1)) ^ 2 =
            (-1 : ℝ) ^ (p + 1) * circMu r (p + 1) / s ^ (p + 2) := by
          have hp1 : ((p + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hsp : s ^ (p + 1) ≠ 0 := pow_ne_zero _ hs_pos.ne'
          rw [show p + 2 = (p + 1) + 1 by omega, pow_succ s (p + 1), pow_succ (-1 : ℝ) p]
          field_simp [hp1, hs_pos.ne', hsp]
          rw [pow_succ s p]; ring
        rwa [hval] at hdiv
      · intro p s hs
        have hs_pos : 0 < s := lt_trans hc_pos hs
        dsimp only [f']
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (circMu_nonneg hr _), abs_of_pos (by positivity : 0 < s ^ (p + 2))]
        have hle : circMu r (p + 1) ≤ 2 * R ^ (p + 1) := circMu_le hr (p + 1)
        have hpow_le : c ^ (p + 2) ≤ s ^ (p + 2) := pow_le_pow_left₀ hc_pos.le (le_of_lt hs) _
        calc circMu r (p + 1) / s ^ (p + 2)
            ≤ (2 * R ^ (p + 1)) / c ^ (p + 2) := by gcongr
          _ = 2 * (R / c) ^ (p + 1) / c := by
              have hdiv : (2 * R ^ (p + 1)) / (c ^ (p + 1) * c) = 2 * (R ^ (p + 1) / c ^ (p + 1)) / c := by
                rw [← div_div, mul_div_assoc]
              rw [show p + 2 = (p + 1) + 1 by omega, pow_succ c (p + 1), hdiv, ← div_pow]
    have hlog_deriv : HasDerivAt (fun s => Real.log s) t⁻¹ t := Real.hasDerivAt_log ht_pos.ne'
    have hG' := (hlog_deriv.const_mul (1 / 2 : ℝ)).fun_add (hderiv_tsum.const_mul (1 / 2 : ℝ))
    have hval : (1 / 2 : ℝ) * t⁻¹ + (1 / 2 : ℝ) * ∑' p, f' p t = stieltjesM r t / 2 := by
      have hst := hasSum_stieltjesM hr ht
      have hsplit := hst.tsum_eq.symm
      have hhs : Summable (fun p : ℕ => (-1 : ℝ) ^ p * circMu r p / t ^ (p + 1)) := hst.summable
      rw [hhs.tsum_eq_zero_add] at hsplit
      simp only [pow_zero, one_mul, circMu_zero, pow_one, zero_add] at hsplit
      have hrew : (∑' p : ℕ, (-1 : ℝ) ^ (p + 1) * circMu r (p + 1) / t ^ (p + 1 + 1)) =
          ∑' p : ℕ, f' p t := tsum_congr fun _ => rfl
      rw [hrew] at hsplit
      rw [hsplit, one_div]
      ring
    rwa [hval] at hG'
  have hdiff_const : ∀ t > y₀, G t - circRegPot r t = G y - circRegPot r y := by
    intro t ht
    have hderiv0 : ∀ s ∈ Set.Ioi y₀, HasDerivAt (fun x => G x - circRegPot r x) 0 s := by
      intro s hs
      have hs_pos : 0 < s := lt_trans hy₀_pos hs
      simpa using (hG_deriv s hs).fun_sub (hasDerivAt_circRegPot hr hs_pos)
    exact (convex_Ioi y₀).is_const_of_fderivWithin_eq_zero
      (fun s hs => (hderiv0 s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [((hderiv0 s hs).hasDerivWithinAt.hasFDerivWithinAt).fderivWithin
          (isOpen_Ioi.uniqueDiffOn s hs)]
        simp) ht hy
  have hlim_diff : Tendsto (fun t => G t - circRegPot r t) atTop (nhds 0) := by
    have hG_tail : Tendsto (fun t => G t - (1 / 2) * Real.log t) atTop (nhds 0) := by
      have hrew : (fun t => G t - (1 / 2) * Real.log t) =
          (fun t => (1 / 2) * ∑' p : ℕ, f p t) := by ext t; dsimp only [G]; ring
      rw [hrew]
      have h0 : Tendsto (fun t => ∑' p : ℕ, f p t) atTop (nhds 0) := by
        refine squeeze_zero_norm' (a := fun t => 2 * (R / t) / (1 - R / t)) ?_ ?_
        · filter_upwards [eventually_gt_atTop y₀] with t ht
          have ht_pos : 0 < t := lt_trans hy₀_pos ht
          have hRt : R / t < 1 / 4 := by
            rw [div_lt_div_iff₀ ht_pos (by norm_num : (0 : ℝ) < 4)]
            dsimp only [R, y₀] at *; linarith
          have hle_p : ∀ p : ℕ, ‖f p t‖ ≤ (2 * (R / t)) * (R / t) ^ p := by
            intro p
            dsimp only [f]
            rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                abs_of_nonneg (circMu_nonneg hr _), abs_mul,
                abs_of_pos (by positivity : (0 : ℝ) < ((p + 1 : ℕ) : ℝ)),
                abs_of_pos (by positivity : 0 < t ^ (p + 1))]
            have h1 : (1 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos p
            have h2 : circMu r (p + 1) ≤ 2 * R ^ (p + 1) := circMu_le hr (p + 1)
            have hnn : 0 ≤ circMu r (p + 1) := circMu_nonneg hr (p + 1)
            calc circMu r (p + 1) / (((p + 1 : ℕ) : ℝ) * t ^ (p + 1))
                ≤ circMu r (p + 1) / (1 * t ^ (p + 1)) := by gcongr
              _ ≤ (2 * R ^ (p + 1)) / t ^ (p + 1) := by rw [one_mul]; gcongr
              _ = 2 * (R / t) * (R / t) ^ p := by rw [pow_succ', div_pow]; ring
          have hs_norm : Summable (fun p : ℕ => ‖f p t‖) :=
            Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle_p
              ((summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _)
          calc ‖∑' p, f p t‖ ≤ ∑' p, ‖f p t‖ := norm_tsum_le_tsum_norm hs_norm
            _ ≤ ∑' p, (2 * (R / t)) * (R / t) ^ p :=
                Summable.tsum_le_tsum hle_p hs_norm
                  ((summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _)
            _ = 2 * (R / t) / (1 - R / t) := by
                rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith)]
                ring
        · have hRt0 : Tendsto (fun t : ℝ => R / t) atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop tendsto_id
          have hden : Tendsto (fun t : ℝ => 1 - R / t) atTop (nhds (1 - 0)) :=
            tendsto_const_nhds.sub hRt0
          have hdiv := ((tendsto_const_nhds (x := (2 : ℝ))).mul hRt0).div hden (by norm_num)
          change Tendsto (fun t => 2 * (R / t) / (1 - R / t)) atTop (nhds ((2 * 0) / (1 - 0))) at hdiv
          simpa using hdiv
      simpa using h0.const_mul (1 / 2 : ℝ)
    have hm_zero : Tendsto (stieltjesM r) atTop (nhds 0) := by
      refine squeeze_zero' (g := fun t => 1 / t) ?_ ?_ (tendsto_const_nhds.div_atTop tendsto_id)
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        exact (stieltjesM_pos hr ht).le
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have heq := stieltjesM_eq hr ht
        have hm := stieltjesM_pos hr ht
        have : t * stieltjesM r t ≤ 1 := by
          have h1 : 0 ≤ r * stieltjesM r t / (1 + stieltjesM r t) := by positivity
          nlinarith
        rwa [le_div_iff₀ ht, mul_comm]
    have htm_one : Tendsto (fun t => stieltjesM r t * t) atTop (nhds 1) := by
      have hrew : (fun t => stieltjesM r t * t) =ᶠ[atTop]
          (fun t => (1 - r * stieltjesM r t / (1 + stieltjesM r t)) / (1 + stieltjesM r t)) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have heq := stieltjesM_eq hr ht
        have hm1 : 0 < 1 + stieltjesM r t := by linarith [stieltjesM_pos hr ht]
        rw [eq_div_iff hm1.ne']; linarith
      rw [tendsto_congr' hrew]
      have h1m : Tendsto (fun t => 1 + stieltjesM r t) atTop (nhds (1 + 0)) :=
        tendsto_const_nhds.add hm_zero
      have hrm0 : Tendsto (fun t => r * stieltjesM r t / (1 + stieltjesM r t)) atTop (nhds 0) := by
        have hdiv := ((tendsto_const_nhds (x := r)).mul hm_zero).div h1m (by norm_num)
        change Tendsto (fun t => r * stieltjesM r t / (1 + stieltjesM r t)) atTop (nhds ((r * 0) / (1 + 0))) at hdiv
        simpa using hdiv
      have hdiv := ((tendsto_const_nhds (x := (1 : ℝ))).sub hrm0).div h1m (by norm_num)
      change Tendsto (fun t => (1 - r * stieltjesM r t / (1 + stieltjesM r t)) / (1 + stieltjesM r t)) atTop (nhds ((1 - 0) / (1 + 0))) at hdiv
      simpa using hdiv
    have hF_tail : Tendsto (fun t => circRegPot r t - (1 / 2) * Real.log t) atTop (nhds 0) := by
      have hrew : (fun t => circRegPot r t - (1 / 2) * Real.log t) =ᶠ[atTop]
          (fun t => (1 / 2) * (stieltjesM r t * t +
            Real.log ((1 + stieltjesM r t) / (stieltjesM r t * t)) +
            r * stieltjesM r t / (1 + stieltjesM r t) - 1)) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have hm := stieltjesM_pos hr ht
        have hm1 : 0 < 1 + stieltjesM r t := by linarith
        unfold circRegPot
        have hlog_eq : Real.log ((1 + stieltjesM r t) / stieltjesM r t) - Real.log t =
            Real.log ((1 + stieltjesM r t) / (stieltjesM r t * t)) := by
          rw [← Real.log_div (by positivity) ht.ne', div_div]
        linarith
      rw [tendsto_congr' hrew]
      have h1m : Tendsto (fun t => 1 + stieltjesM r t) atTop (nhds (1 + 0)) :=
        tendsto_const_nhds.add hm_zero
      have hlog0 : Tendsto (fun t => Real.log ((1 + stieltjesM r t) / (stieltjesM r t * t)))
          atTop (nhds 0) := by
        have hratio : Tendsto (fun t => (1 + stieltjesM r t) / (stieltjesM r t * t)) atTop (nhds 1) := by
          have hdiv := h1m.div htm_one one_ne_zero
          change Tendsto (fun t => (1 + stieltjesM r t) / (stieltjesM r t * t)) atTop (nhds ((1 + 0) / 1)) at hdiv
          simpa using hdiv
        have h2 := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
        simpa only [Function.comp_def, Real.log_one] using h2
      have hrm0 : Tendsto (fun t => r * stieltjesM r t / (1 + stieltjesM r t)) atTop (nhds 0) := by
        have hdiv := ((tendsto_const_nhds (x := r)).mul hm_zero).div h1m (by norm_num)
        change Tendsto (fun t => r * stieltjesM r t / (1 + stieltjesM r t)) atTop (nhds ((r * 0) / (1 + 0))) at hdiv
        simpa using hdiv
      have := (((htm_one.add hlog0).add hrm0).sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul (1 / 2 : ℝ)
      simpa using this
    have hsub := hG_tail.sub hF_tail
    simpa [sub_sub_sub_cancel_right] using hsub
  have hconst_lim : Tendsto (fun _ : ℝ => G y - circRegPot r y) atTop (nhds 0) := by
    refine hlim_diff.congr' ?_
    filter_upwards [eventually_gt_atTop y₀] with t ht
    exact hdiff_const t ht
  have heq0 : G y - circRegPot r y = 0 := tendsto_nhds_unique tendsto_const_nhds hconst_lim
  change circRegPot r y = G y
  linarith

/-! ### Section 2: Elementary Taylor remainders, Matrix spectral lemmas, and Frobenius-Lipschitz bound -/

/-- Elementary Taylor remainder for `log (1 + x)` valid for ALL `x ≥ 0` (no `x < 1` needed!). -/
private lemma abs_log_one_add_sub_sum_le (P : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |Real.log (1 + x) - ∑ p ∈ Finset.range P, (-1 : ℝ) ^ p * x ^ (p + 1) / ((p + 1 : ℕ) : ℝ)| ≤
      x ^ (P + 1) / ((P + 1 : ℕ) : ℝ) := by
  let g : ℝ → ℝ := fun t =>
    Real.log (1 + t) - ∑ p ∈ Finset.range P, (-1 : ℝ) ^ p * t ^ (p + 1) / ((p + 1 : ℕ) : ℝ)
  let b : ℝ → ℝ := fun t => t ^ (P + 1) / ((P + 1 : ℕ) : ℝ)
  have hg_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g ((-1 : ℝ) ^ P * t ^ P / (1 + t)) t := by
    intro t ht
    have ht1 : 0 < 1 + t := by linarith [Set.mem_Ici.mp ht]
    have hlog : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
      have h1 : HasDerivAt (fun s : ℝ => 1 + s) (0 + 1) t :=
        (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)
      have h2 := h1.log ht1.ne'
      simpa using h2
    have hsum : HasDerivAt
        (fun s => ∑ p ∈ Finset.range P, (-1 : ℝ) ^ p * s ^ (p + 1) / ((p + 1 : ℕ) : ℝ))
        (∑ p ∈ Finset.range P, (-1 : ℝ) ^ p * t ^ p) t := by
      have hterm : ∀ p ∈ Finset.range P,
          HasDerivAt (fun s : ℝ => (-1 : ℝ) ^ p * s ^ (p + 1) / ((p + 1 : ℕ) : ℝ))
            ((-1 : ℝ) ^ p * t ^ p) t := by
        intro p _
        have hp : ((p + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h1 := ((hasDerivAt_pow (p + 1) t).const_mul ((-1 : ℝ) ^ p)).div_const (((p + 1 : ℕ) : ℝ))
        have hval : (-1 : ℝ) ^ p * (((p + 1 : ℕ) : ℝ) * t ^ (p + 1 - 1)) / ((p + 1 : ℕ) : ℝ) =
            (-1 : ℝ) ^ p * t ^ p := by
          simp only [Nat.add_sub_cancel]
          field_simp [hp]
        rwa [hval] at h1
      simpa using HasDerivAt.fun_sum hterm
    have hsub := hlog.fun_sub hsum
    have hval : 1 / (1 + t) - ∑ p ∈ Finset.range P, (-1 : ℝ) ^ p * t ^ p =
        (-1 : ℝ) ^ P * t ^ P / (1 + t) := by
      have hgeom : (∑ p ∈ Finset.range P, (-1 : ℝ) ^ p * t ^ p) * (1 + t) =
          1 - (-1 : ℝ) ^ P * t ^ P := by
        have hrew : ∑ p ∈ Finset.range P, (-1 : ℝ) ^ p * t ^ p =
            ∑ p ∈ Finset.range P, (-t) ^ p := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← mul_pow]; simp
        rw [hrew]
        have hg := geom_sum_mul_neg (-t) P
        have h1 : 1 - -t = 1 + t := by ring
        rw [h1] at hg
        rw [hg, neg_eq_neg_one_mul, mul_pow]
      field_simp [ht1.ne']
      linarith
    rwa [hval] at hsub
  have hb_deriv : ∀ t : ℝ, HasDerivAt b (t ^ P) t := by
    intro t
    have hp : ((P + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h1 := (hasDerivAt_pow (P + 1) t).div_const (((P + 1 : ℕ) : ℝ))
    have hval : (((P + 1 : ℕ) : ℝ) * t ^ (P + 1 - 1)) / ((P + 1 : ℕ) : ℝ) = t ^ P := by
      simp only [Nat.add_sub_cancel]
      field_simp [hp]
    rwa [hval] at h1
  have h1 : g 0 = 0 := by dsimp only [g]; simp
  have h2 : b 0 = 0 := by dsimp only [b]; simp
  have hmono_sub : MonotoneOn (fun t => b t - g t) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun t ht => ((hb_deriv t).fun_sub (hg_deriv t ht)).continuousAt.continuousWithinAt
    · exact fun t ht => ((hb_deriv t).fun_sub (hg_deriv t (interior_subset ht))).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
      rw [((hb_deriv t).fun_sub (hg_deriv t (interior_subset ht))).deriv]
      have hle : |(-1 : ℝ) ^ P * t ^ P / (1 + t)| ≤ t ^ P := by
        rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (pow_nonneg ht' P), abs_of_pos (by linarith : 0 < 1 + t)]
        exact div_le_self (pow_nonneg ht' P) (by linarith)
      linarith [(abs_le.mp hle).2]
  have hmono_add : MonotoneOn (fun t => b t + g t) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun t ht => ((hb_deriv t).fun_add (hg_deriv t ht)).continuousAt.continuousWithinAt
    · exact fun t ht => ((hb_deriv t).fun_add (hg_deriv t (interior_subset ht))).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
      rw [((hb_deriv t).fun_add (hg_deriv t (interior_subset ht))).deriv]
      have hle : |(-1 : ℝ) ^ P * t ^ P / (1 + t)| ≤ t ^ P := by
        rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (pow_nonneg ht' P), abs_of_pos (by linarith : 0 < 1 + t)]
        exact div_le_self (pow_nonneg ht' P) (by linarith)
      linarith [(abs_le.mp hle).1]
  have hsub := hmono_sub (Set.mem_Ici.mpr (le_refl (0 : ℝ))) hx hx
  have hadd := hmono_add (Set.mem_Ici.mpr (le_refl (0 : ℝ))) hx hx
  dsimp only at hsub hadd
  rw [h1, h2, sub_zero] at hsub
  rw [h1, h2, add_zero] at hadd
  change |g x| ≤ b x
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Elementary Taylor remainder for `(1 + x)^{-(k + 1)}` valid for ALL `x ≥ 0`. -/
private lemma abs_inv_one_add_pow_sub_sum_le :
    ∀ (P k : ℕ) {x : ℝ}, 0 ≤ x →
      |((1 + x)⁻¹) ^ (k + 1) -
        ∑ p ∈ Finset.range P, (-1 : ℝ) ^ p * (Nat.choose (p + k) k : ℝ) * x ^ p| ≤
        (Nat.choose (P + k) k : ℝ) * x ^ P := by
  intro P
  induction P with
  | zero =>
    intro k x hx
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, zero_add, Nat.choose_self,
      Nat.cast_one, pow_zero, mul_one]
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  | succ P ih =>
    intro k x hx
    let R : ℝ → ℝ := fun t =>
      ((1 + t)⁻¹) ^ (k + 1) -
        ∑ p ∈ Finset.range (P + 1), (-1 : ℝ) ^ p * (Nat.choose (p + k) k : ℝ) * t ^ p
    let B : ℝ → ℝ := fun t => (Nat.choose (P + 1 + k) k : ℝ) * t ^ (P + 1)
    have hR0 : R 0 = 0 := by
      dsimp only [R]
      rw [Finset.sum_range_succ']
      simp
    have hB0 : B 0 = 0 := by dsimp only [B]; simp
    have hR_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivAt R (-((k + 1 : ℕ) : ℝ) *
          (((1 + t)⁻¹) ^ (k + 2) -
            ∑ p ∈ Finset.range P, (-1 : ℝ) ^ p * (Nat.choose (p + (k + 1)) (k + 1) : ℝ) * t ^ p)) t := by
      intro t ht
      have ht1 : 0 < 1 + t := by linarith [Set.mem_Ici.mp ht]
      have hinv : HasDerivAt (fun s => ((1 + s)⁻¹) ^ (k + 1))
          (-((k + 1 : ℕ) : ℝ) * ((1 + t)⁻¹) ^ (k + 2)) t := by
        have h1 : HasDerivAt (fun s : ℝ => (1 + s)⁻¹) (-1 / (1 + t) ^ 2) t := by
          have h := ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)).fun_inv ht1.ne'
          exact h.congr_deriv (by simp [id_eq])
        have h2 := h1.pow (k + 1)
        have hval : ((k + 1 : ℕ) : ℝ) * ((1 + t)⁻¹) ^ (k + 1 - 1) * (-1 / (1 + t) ^ 2) =
            -((k + 1 : ℕ) : ℝ) * ((1 + t)⁻¹) ^ (k + 2) := by
          simp only [Nat.add_sub_cancel]
          rw [show k + 2 = k + 2 by rfl, pow_add, inv_pow, inv_pow, sq]
          field_simp [ht1.ne', pow_ne_zero k ht1.ne']
        rwa [hval] at h2
      have hsum : HasDerivAt
          (fun s => ∑ p ∈ Finset.range (P + 1), (-1 : ℝ) ^ p * (Nat.choose (p + k) k : ℝ) * s ^ p)
          (-((k + 1 : ℕ) : ℝ) *
            ∑ p ∈ Finset.range P, (-1 : ℝ) ^ p * (Nat.choose (p + (k + 1)) (k + 1) : ℝ) * t ^ p) t := by
        have hsplit : (fun s : ℝ => ∑ p ∈ Finset.range (P + 1),
            (-1 : ℝ) ^ p * (Nat.choose (p + k) k : ℝ) * s ^ p) =
          (fun s => (1 : ℝ) + ∑ p ∈ Finset.range P,
            (-1 : ℝ) ^ (p + 1) * (Nat.choose (p + 1 + k) k : ℝ) * s ^ (p + 1)) := by
          ext s
          rw [Finset.sum_range_succ']
          simp [add_comm]
        rw [hsplit]
        have hterm : ∀ p ∈ Finset.range P,
            HasDerivAt (fun s : ℝ => (-1 : ℝ) ^ (p + 1) * (Nat.choose (p + 1 + k) k : ℝ) * s ^ (p + 1))
              (-((k + 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ p * (Nat.choose (p + (k + 1)) (k + 1) : ℝ) * t ^ p)) t := by
          intro p _
          have h1 := (hasDerivAt_pow (p + 1) t).const_mul ((-1 : ℝ) ^ (p + 1) * (Nat.choose (p + 1 + k) k : ℝ))
          have hbin : (p + 1) * Nat.choose (p + 1 + k) k = (k + 1) * Nat.choose (p + (k + 1)) (k + 1) := by
            have hc := Nat.choose_succ_right_eq (p + 1 + k) k
            have hsub : p + 1 + k - k = p + 1 := by omega
            have h3 : p + 1 + k = p + (k + 1) := by omega
            rw [hsub] at hc
            rw [h3] at hc ⊢
            linarith
          have hbinR : (((p + 1 : ℕ) : ℝ)) * (Nat.choose (p + 1 + k) k : ℝ) =
              ((k + 1 : ℕ) : ℝ) * (Nat.choose (p + (k + 1)) (k + 1) : ℝ) := by
            exact_mod_cast hbin
          have hval : (-1 : ℝ) ^ (p + 1) * (Nat.choose (p + 1 + k) k : ℝ) *
              (((p + 1 : ℕ) : ℝ) * t ^ (p + 1 - 1)) =
              -((k + 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ p * (Nat.choose (p + (k + 1)) (k + 1) : ℝ) * t ^ p) := by
            simp only [Nat.add_sub_cancel]
            rw [pow_succ]
            calc (-1 : ℝ) ^ p * -1 * (Nat.choose (p + 1 + k) k : ℝ) * (((p + 1 : ℕ) : ℝ) * t ^ p)
                = -(((-1 : ℝ) ^ p * t ^ p) * (((p + 1 : ℕ) : ℝ) * (Nat.choose (p + 1 + k) k : ℝ))) := by ring
              _ = -(((-1 : ℝ) ^ p * t ^ p) * (((k + 1 : ℕ) : ℝ) * (Nat.choose (p + (k + 1)) (k + 1) : ℝ))) := by rw [hbinR]
              _ = -((k + 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ p * (Nat.choose (p + (k + 1)) (k + 1) : ℝ) * t ^ p) := by ring
          rwa [hval] at h1
        have hs := (hasDerivAt_const t (1 : ℝ)).fun_add (HasDerivAt.fun_sum hterm)
        have hval : 0 + ∑ p ∈ Finset.range P,
            -((k + 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ p * (Nat.choose (p + (k + 1)) (k + 1) : ℝ) * t ^ p) =
            -((k + 1 : ℕ) : ℝ) *
              ∑ p ∈ Finset.range P, (-1 : ℝ) ^ p * (Nat.choose (p + (k + 1)) (k + 1) : ℝ) * t ^ p := by
          rw [zero_add, Finset.mul_sum]
        rwa [hval] at hs
      have hsub := hinv.fun_sub hsum
      have hval : -((k + 1 : ℕ) : ℝ) * ((1 + t)⁻¹) ^ (k + 2) -
          -((k + 1 : ℕ) : ℝ) *
            ∑ p ∈ Finset.range P, (-1 : ℝ) ^ p * (Nat.choose (p + (k + 1)) (k + 1) : ℝ) * t ^ p =
          -((k + 1 : ℕ) : ℝ) *
            (((1 + t)⁻¹) ^ (k + 2) -
              ∑ p ∈ Finset.range P, (-1 : ℝ) ^ p * (Nat.choose (p + (k + 1)) (k + 1) : ℝ) * t ^ p) := by
        ring
      rwa [hval] at hsub
    have hB_deriv : ∀ t : ℝ,
        HasDerivAt B (((k + 1 : ℕ) : ℝ) * (Nat.choose (P + (k + 1)) (k + 1) : ℝ) * t ^ P) t := by
      intro t
      have h1 := (hasDerivAt_pow (P + 1) t).const_mul (Nat.choose (P + 1 + k) k : ℝ)
      have hbin : (P + 1) * Nat.choose (P + 1 + k) k = (k + 1) * Nat.choose (P + (k + 1)) (k + 1) := by
        have hc := Nat.choose_succ_right_eq (P + 1 + k) k
        have hsub : P + 1 + k - k = P + 1 := by omega
        have h3 : P + 1 + k = P + (k + 1) := by omega
        rw [hsub] at hc
        rw [h3] at hc ⊢
        linarith
      have hbinR : (((P + 1 : ℕ) : ℝ)) * (Nat.choose (P + 1 + k) k : ℝ) =
          ((k + 1 : ℕ) : ℝ) * (Nat.choose (P + (k + 1)) (k + 1) : ℝ) := by
        exact_mod_cast hbin
      have hval : (Nat.choose (P + 1 + k) k : ℝ) * (((P + 1 : ℕ) : ℝ) * t ^ (P + 1 - 1)) =
          ((k + 1 : ℕ) : ℝ) * (Nat.choose (P + (k + 1)) (k + 1) : ℝ) * t ^ P := by
        simp only [Nat.add_sub_cancel]
        calc (Nat.choose (P + 1 + k) k : ℝ) * (((P + 1 : ℕ) : ℝ) * t ^ P)
            = (((P + 1 : ℕ) : ℝ) * (Nat.choose (P + 1 + k) k : ℝ)) * t ^ P := by ring
          _ = (((k + 1 : ℕ) : ℝ) * (Nat.choose (P + (k + 1)) (k + 1) : ℝ)) * t ^ P := by rw [hbinR]
          _ = ((k + 1 : ℕ) : ℝ) * (Nat.choose (P + (k + 1)) (k + 1) : ℝ) * t ^ P := by ring
      rwa [hval] at h1
    have hbound_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
        |-((k + 1 : ℕ) : ℝ) *
          (((1 + t)⁻¹) ^ (k + 2) -
            ∑ p ∈ Finset.range P, (-1 : ℝ) ^ p * (Nat.choose (p + (k + 1)) (k + 1) : ℝ) * t ^ p)| ≤
        ((k + 1 : ℕ) : ℝ) * (Nat.choose (P + (k + 1)) (k + 1) : ℝ) * t ^ P := by
      intro t ht
      have ht' : 0 ≤ t := Set.mem_Ici.mp ht
      rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))]
      have hih := ih (k + 1) ht'
      calc ((k + 1 : ℕ) : ℝ) * |((1 + t)⁻¹) ^ (k + 2) -
              ∑ p ∈ Finset.range P, (-1 : ℝ) ^ p * (Nat.choose (p + (k + 1)) (k + 1) : ℝ) * t ^ p|
          ≤ ((k + 1 : ℕ) : ℝ) * ((Nat.choose (P + (k + 1)) (k + 1) : ℝ) * t ^ P) :=
            mul_le_mul_of_nonneg_left hih (by positivity)
        _ = ((k + 1 : ℕ) : ℝ) * (Nat.choose (P + (k + 1)) (k + 1) : ℝ) * t ^ P := by ring
    have hmono_sub : MonotoneOn (fun t => B t - R t) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact fun t ht => ((hB_deriv t).fun_sub (hR_deriv t ht)).continuousAt.continuousWithinAt
      · exact fun t ht => ((hB_deriv t).fun_sub (hR_deriv t (interior_subset ht))).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [((hB_deriv t).fun_sub (hR_deriv t (interior_subset ht))).deriv]
        linarith [(abs_le.mp (hbound_deriv t (interior_subset ht))).2]
    have hmono_add : MonotoneOn (fun t => B t + R t) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact fun t ht => ((hB_deriv t).fun_add (hR_deriv t ht)).continuousAt.continuousWithinAt
      · exact fun t ht => ((hB_deriv t).fun_add (hR_deriv t (interior_subset ht))).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [((hB_deriv t).fun_add (hR_deriv t (interior_subset ht))).deriv]
        linarith [(abs_le.mp (hbound_deriv t (interior_subset ht))).1]
    have hsub := hmono_sub (Set.mem_Ici.mpr (le_refl (0 : ℝ))) hx hx
    have hadd := hmono_add (Set.mem_Ici.mpr (le_refl (0 : ℝ))) hx hx
    dsimp only at hsub hadd
    rw [hR0, hB0, sub_zero] at hsub
    rw [hR0, hB0, add_zero] at hadd
    change |R x| ≤ B x
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩

/-! ### Matrix spectral properties and Frobenius-Lipschitz bound -/

private lemma isHermitian_conjTranspose_mul_self {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) :
    (Cᴴ * C).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

private lemma eigenvalues_conjTranspose_mul_self_nonneg {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (i : Fin n) : 0 ≤ (isHermitian_conjTranspose_mul_self C).eigenvalues i := by
  have hH := isHermitian_conjTranspose_mul_self C
  have heq := hH.eigenvalues_eq i
  rw [heq]
  let v : Fin n → ℂ := (hH.eigenvectorBasis i).ofLp
  have hdot : star v ⬝ᵥ (Cᴴ * C) *ᵥ v = star (C *ᵥ v) ⬝ᵥ (C *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.star_mulVec, Matrix.dotProduct_mulVec]
  change 0 ≤ RCLike.re (star v ⬝ᵥ (Cᴴ * C) *ᵥ v)
  rw [hdot]
  simp only [dotProduct, Pi.star_apply, Complex.star_def, RCLike.re_to_complex, Complex.re_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private lemma regMat_det_re_eq_prod {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (y : ℝ) :
    ((Cᴴ * C + ((y : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))).det).re =
      ∏ i : Fin n, ((isHermitian_conjTranspose_mul_self C).eigenvalues i + y) := by
  have hH := isHermitian_conjTranspose_mul_self C
  let U : Matrix (Fin n) (Fin n) ℂ := hH.eigenvectorUnitary.1
  have hU : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2)
  have hU' : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2)
  have hspec : Cᴴ * C = U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  have hreg : Cᴴ * C + (y : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) =
      U * Matrix.diagonal (fun i => (((hH.eigenvalues i + y : ℝ)) : ℂ)) * Uᴴ := by
    have hdiag : Matrix.diagonal (fun _ : Fin n => (y : ℂ)) = (y : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    have h1 : (y : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) =
        U * Matrix.diagonal (fun _ : Fin n => (y : ℂ)) * Uᴴ := by
      rw [hdiag, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU]
    calc Cᴴ * C + (y : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
        = U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ +
          U * Matrix.diagonal (fun _ : Fin n => (y : ℂ)) * Uᴴ := by
            conv_lhs => rw [hspec, h1]
      _ = U * (Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) +
          Matrix.diagonal (fun _ : Fin n => (y : ℂ))) * Uᴴ := by rw [← Matrix.add_mul, ← Matrix.mul_add]
      _ = U * Matrix.diagonal (fun i => (((hH.eigenvalues i + y : ℝ)) : ℂ)) * Uᴴ := by
          congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hreg, Matrix.det_mul, Matrix.det_mul]
  have hUU : U.det * Uᴴ.det = 1 := by rw [← Matrix.det_mul, hU, Matrix.det_one]
  have hdet : U.det * (Matrix.diagonal (fun i => (((hH.eigenvalues i + y : ℝ)) : ℂ))).det * Uᴴ.det =
      (Matrix.diagonal (fun i => (((hH.eigenvalues i + y : ℝ)) : ℂ))).det := by
    calc U.det * (Matrix.diagonal (fun i => (((hH.eigenvalues i + y : ℝ)) : ℂ))).det * Uᴴ.det
        = (Matrix.diagonal (fun i => (((hH.eigenvalues i + y : ℝ)) : ℂ))).det * (U.det * Uᴴ.det) := by ring
      _ = _ := by rw [hUU, mul_one]
  rw [hdet, Matrix.det_diagonal]
  have hprod : (∏ i : Fin n, (((hH.eigenvalues i + y : ℝ)) : ℂ)) =
      (((∏ i : Fin n, (hH.eigenvalues i + y)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hprod, Complex.ofReal_re]

private lemma trace_pow_conjTranspose_mul_self {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (p : ℕ) :
    (((Cᴴ * C) ^ p).trace).re =
      ∑ i : Fin n, ((isHermitian_conjTranspose_mul_self C).eigenvalues i) ^ p := by
  have hH := isHermitian_conjTranspose_mul_self C
  let U : Matrix (Fin n) (Fin n) ℂ := hH.eigenvectorUnitary.1
  have hU : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2)
  have hU' : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2)
  have hspec : Cᴴ * C = U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  have hpow : (Cᴴ * C) ^ p = U * Matrix.diagonal (fun i => (((hH.eigenvalues i : ℝ) : ℂ)) ^ p) * Uᴴ := by
    induction p with
    | zero =>
      simp only [pow_zero, Matrix.diagonal_one, Matrix.mul_one]
      exact hU.symm
    | succ k ih =>
      calc (Cᴴ * C) ^ (k + 1)
          = (Cᴴ * C) ^ k * (Cᴴ * C) := pow_succ _ k
        _ = (U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ) ^ k) * Uᴴ) *
            (U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ) := by
              rw [ih]
              exact congrArg ((U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ) ^ k) * Uᴴ) * ·) hspec
        _ = U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ) ^ k) * (Uᴴ * U) *
            Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ) ^ k) *
            Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ))) * Uᴴ := by
            rw [hU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ) ^ (k + 1)) * Uᴴ := by
            simp only [Matrix.diagonal_mul_diagonal, pow_succ]
  rw [hpow, Matrix.trace_mul_cycle, hU', Matrix.one_mul, Matrix.trace_diagonal]
  simp only [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

/-- Derivative of `t ↦ det (1 + t • M + t^2 • N)` at `t = 0` is `M.trace`. -/
private lemma hasDerivAt_det_one_add_quad {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun t : ℝ => (1 + (t : ℂ) • M + ((t ^ 2 : ℝ) : ℂ) • N).det) M.trace 0 := by
  have hrew : (fun t : ℝ => (1 + (t : ℂ) • M + ((t ^ 2 : ℝ) : ℂ) • N).det) =
      (fun t : ℝ => ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i + (t : ℂ) * M (σ i) i +
            ((t ^ 2 : ℝ) : ℂ) * N (σ i) i)) := by
    ext t
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hrew]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      HasDerivAt (fun t : ℝ => ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i + (t : ℂ) * M (σ i) i +
            ((t ^ 2 : ℝ) : ℂ) * N (σ i) i))
        (if σ = 1 then M.trace else 0) 0 := by
    intro σ
    have hfac : ∀ i : Fin n,
        HasDerivAt (fun t : ℝ => (1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i + (t : ℂ) * M (σ i) i +
            ((t ^ 2 : ℝ) : ℂ) * N (σ i) i)
          (M (σ i) i) 0 := by
      intro i
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) 0 := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ => ((t ^ 2 : ℝ) : ℂ)) (0 : ℂ) 0 := by
        have hmul := h1.fun_mul h1
        have hfn : (fun t : ℝ => (t : ℂ) * (t : ℂ)) = (fun t : ℝ => ((t ^ 2 : ℝ) : ℂ)) := by
          ext t; push_cast; ring
        rw [hfn] at hmul
        simpa using hmul
      have h3 := ((hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i)).fun_add
          (h1.mul_const (M (σ i) i))).fun_add (h2.mul_const (N (σ i) i))
      have hval : (0 : ℂ) + 1 * M (σ i) i + 0 * N (σ i) i = M (σ i) i := by ring
      rwa [hval] at h3
    have hprod := HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ => hfac i)
    have hsmul := hprod.const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ)
    have hval : ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∑ i : Fin n,
          (∏ j ∈ Finset.univ.erase i,
            ((1 : Matrix (Fin n) (Fin n) ℂ) (σ j) j + ((0 : ℝ) : ℂ) * M (σ j) j +
              (((0 : ℝ) ^ 2 : ℝ) : ℂ) * N (σ j) j)) * M (σ i) i =
        (if σ = 1 then M.trace else 0) := by
      by_cases hσ : σ = 1
      · subst hσ
        simp only [ite_true, Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul,
          Complex.ofReal_zero, zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0),
          Matrix.trace, Matrix.diag_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1p : (∏ j ∈ Finset.univ.erase i,
            (1 : Matrix (Fin n) (Fin n) ℂ) ((1 : Equiv.Perm (Fin n)) j) j) = 1 :=
          Finset.prod_eq_one fun j _ => by rw [Equiv.Perm.one_apply, Matrix.one_apply_eq]
        rw [h1p, one_mul, Equiv.Perm.one_apply]
      · rw [if_neg hσ]
        have hex : ∃ a b : Fin n, a ≠ b ∧ σ a ≠ a ∧ σ b ≠ b := by
          have h1 : ∃ a : Fin n, σ a ≠ a := by
            by_contra hall; push Not at hall
            exact hσ (Equiv.ext hall)
          obtain ⟨a, ha⟩ := h1
          refine ⟨a, σ a, ha.symm, ha, ?_⟩
          intro hfix
          exact ha (σ.injective hfix)
        obtain ⟨a, b, hab, ha, hb⟩ := hex
        have hsum0 : ∑ i : Fin n,
            (∏ j ∈ Finset.univ.erase i,
              ((1 : Matrix (Fin n) (Fin n) ℂ) (σ j) j + ((0 : ℝ) : ℂ) * M (σ j) j +
                (((0 : ℝ) ^ 2 : ℝ) : ℂ) * N (σ j) j)) * M (σ i) i = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have hprod0 : ∏ j ∈ Finset.univ.erase i,
              ((1 : Matrix (Fin n) (Fin n) ℂ) (σ j) j + ((0 : ℝ) : ℂ) * M (σ j) j +
                (((0 : ℝ) ^ 2 : ℝ) : ℂ) * N (σ j) j) = 0 := by
            by_cases hia : i = a
            · refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hia ▸ hab.symm, Finset.mem_univ b⟩) ?_
              simp [Matrix.one_apply_ne hb]
            · refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hia, Finset.mem_univ a⟩) ?_
              simp [Matrix.one_apply_ne ha]
          rw [hprod0, zero_mul]
        rw [hsum0, mul_zero]
    have hsmul' : HasDerivAt (fun t : ℝ => ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i + (t : ℂ) * M (σ i) i +
          ((t ^ 2 : ℝ) : ℂ) * N (σ i) i))
        (((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∑ i : Fin n,
            (∏ j ∈ Finset.univ.erase i,
              ((1 : Matrix (Fin n) (Fin n) ℂ) (σ j) j + ((0 : ℝ) : ℂ) * M (σ j) j +
                (((0 : ℝ) ^ 2 : ℝ) : ℂ) * N (σ j) j)) * M (σ i) i) 0 := by
      simpa [smul_eq_mul] using hsmul
    rwa [hval] at hsmul'
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun σ _ => hterm σ)
  have hval : (∑ σ : Equiv.Perm (Fin n), if σ = 1 then M.trace else 0) = M.trace := by simp
  rwa [hval] at hsum

/-- Frobenius-norm Lipschitz bound for the regularized Hermitized log-determinant:
`|(1/(2n)) log Re det (Cᴴ C + y I) - (1/(2n)) log Re det (C'ᴴ C' + y I)| ≤ (1 / √y) √((1/n) ‖C - C'‖_F²)`. -/
private lemma regLogDet_lipschitz {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : 0 < y)
    (C C' : Matrix (Fin n) (Fin n) ℂ) :
    |(1 / (2 * (n : ℝ))) * Real.log (((Cᴴ * C + (y : ℂ) • 1).det).re) -
      (1 / (2 * (n : ℝ))) * Real.log (((C'ᴴ * C' + (y : ℂ) • 1).det).re)| ≤
      (1 / Real.sqrt y) * Real.sqrt ((1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, ‖C i j - C' i j‖ ^ 2) := by
  let D : Matrix (Fin n) (Fin n) ℂ := C - C'
  let γ : ℝ → Matrix (Fin n) (Fin n) ℂ := fun s => C' + (s : ℂ) • D
  let φ : ℝ → ℝ := fun s => (1 / (2 * (n : ℝ))) * Real.log ((((γ s)ᴴ * γ s + (y : ℂ) • 1).det).re)
  let K : ℝ := (1 / Real.sqrt y) * Real.sqrt ((1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, ‖D i j‖ ^ 2)
  have hφ0 : φ 0 = (1 / (2 * (n : ℝ))) * Real.log (((C'ᴴ * C' + (y : ℂ) • 1).det).re) := by
    simp [φ, γ]
  have hφ1 : φ 1 = (1 / (2 * (n : ℝ))) * Real.log (((Cᴴ * C + (y : ℂ) • 1).det).re) := by
    simp [φ, γ, D]
  have hderiv : ∀ s : ℝ, ∃ d : ℝ, HasDerivAt φ d s ∧ |d| ≤ K := by
    intro s
    let Cs := γ s
    have hH := isHermitian_conjTranspose_mul_self Cs
    let U : Matrix (Fin n) (Fin n) ℂ := hH.eigenvectorUnitary.1
    have hU : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2)
    have hU' : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2)
    let μ : Fin n → ℝ := fun j => hH.eigenvalues j + y
    have hμ_ge : ∀ j, y ≤ μ j := fun j => by
      dsimp only [μ]; linarith [eigenvalues_conjTranspose_mul_self_nonneg Cs j]
    have hμ_pos : ∀ j, 0 < μ j := fun j => lt_of_lt_of_le hy (hμ_ge j)
    have hdet_pos : 0 < (((Csᴴ * Cs + (y : ℂ) • 1).det).re) := by
      rw [regMat_det_re_eq_prod]
      exact Finset.prod_pos fun j _ => hμ_pos j
    have hspec : Csᴴ * Cs + (y : ℂ) • 1 = U * Matrix.diagonal (fun j => (μ j : ℂ)) * Uᴴ := by
      have hs : Csᴴ * Cs = U * Matrix.diagonal (fun j => ((hH.eigenvalues j : ℝ) : ℂ)) * Uᴴ := by
        have hs0 := hH.spectral_theorem
        rw [Unitary.conjStarAlgAut_apply] at hs0
        exact hs0
      have hdiag : Matrix.diagonal (fun _ : Fin n => (y : ℂ)) = (y : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      have h1 : (y : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) =
          U * Matrix.diagonal (fun _ : Fin n => (y : ℂ)) * Uᴴ := by
        rw [hdiag, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU]
      calc Csᴴ * Cs + (y : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
          = U * Matrix.diagonal (fun j => ((hH.eigenvalues j : ℝ) : ℂ)) * Uᴴ +
            U * Matrix.diagonal (fun _ : Fin n => (y : ℂ)) * Uᴴ := by
              conv_lhs => rw [hs, h1]
        _ = U * (Matrix.diagonal (fun j => ((hH.eigenvalues j : ℝ) : ℂ)) +
            Matrix.diagonal (fun _ : Fin n => (y : ℂ))) * Uᴴ := by rw [← Matrix.add_mul, ← Matrix.mul_add]
        _ = U * Matrix.diagonal (fun j => (μ j : ℂ)) * Uᴴ := by
            congr 2; ext i j; by_cases hij : i = j <;> simp [hij, μ]
    let M : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.diagonal (fun j => ((μ j)⁻¹ : ℂ)) * (Uᴴ * (Dᴴ * Cs + Csᴴ * D) * U)
    let N : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.diagonal (fun j => ((μ j)⁻¹ : ℂ)) * (Uᴴ * (Dᴴ * D) * U)
    have hfactor : ∀ t : ℝ,
        ((γ (s + t))ᴴ * γ (s + t) + (y : ℂ) • 1).det =
          ((∏ j : Fin n, μ j : ℝ) : ℂ) * (1 + (t : ℂ) • M + ((t ^ 2 : ℝ) : ℂ) • N).det := by
      intro t
      have hγ : γ (s + t) = Cs + (t : ℂ) • D := by
        dsimp only [γ, Cs]; push_cast; rw [add_smul, add_assoc]
      have hexp : (γ (s + t))ᴴ * γ (s + t) + (y : ℂ) • 1 =
          (Csᴴ * Cs + (y : ℂ) • 1) + (t : ℂ) • (Dᴴ * Cs + Csᴴ * D) + ((t ^ 2 : ℝ) : ℂ) • (Dᴴ * D) := by
        have ht2 : (t : ℂ) * (t : ℂ) = ((t ^ 2 : ℝ) : ℂ) := by push_cast; ring
        simp only [hγ, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
            Complex.conj_ofReal, Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
            smul_smul, ht2, smul_add]
        abel
      have hinv_diag : Matrix.diagonal (fun j => (μ j : ℂ)) *
          Matrix.diagonal (fun j => ((μ j)⁻¹ : ℂ)) = 1 := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1; ext j
        have hne : (μ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hμ_pos j).ne'
        exact mul_inv_cancel₀ hne
      have hmat : (γ (s + t))ᴴ * γ (s + t) + (y : ℂ) • 1 =
          U * Matrix.diagonal (fun j => (μ j : ℂ)) *
            (1 + (t : ℂ) • M + ((t ^ 2 : ℝ) : ℂ) • N) * Uᴴ := by
        have hcancel1 : U * Matrix.diagonal (fun j => (μ j : ℂ)) * M * Uᴴ =
            Dᴴ * Cs + Csᴴ * D := by
          dsimp only [M]
          calc U * Matrix.diagonal (fun j => (μ j : ℂ)) *
                (Matrix.diagonal (fun j => ((μ j)⁻¹ : ℂ)) * (Uᴴ * (Dᴴ * Cs + Csᴴ * D) * U)) * Uᴴ
              = U * (Matrix.diagonal (fun j => (μ j : ℂ)) * Matrix.diagonal (fun j => ((μ j)⁻¹ : ℂ))) *
                Uᴴ * (Dᴴ * Cs + Csᴴ * D) * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
            _ = (U * Uᴴ) * (Dᴴ * Cs + Csᴴ * D) * (U * Uᴴ) := by rw [hinv_diag, Matrix.mul_one]
            _ = Dᴴ * Cs + Csᴴ * D := by rw [hU, Matrix.one_mul, Matrix.mul_one]
        have hcancel2 : U * Matrix.diagonal (fun j => (μ j : ℂ)) * N * Uᴴ = Dᴴ * D := by
          dsimp only [N]
          calc U * Matrix.diagonal (fun j => (μ j : ℂ)) *
                (Matrix.diagonal (fun j => ((μ j)⁻¹ : ℂ)) * (Uᴴ * (Dᴴ * D) * U)) * Uᴴ
              = U * (Matrix.diagonal (fun j => (μ j : ℂ)) * Matrix.diagonal (fun j => ((μ j)⁻¹ : ℂ))) *
                Uᴴ * (Dᴴ * D) * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
            _ = (U * Uᴴ) * (Dᴴ * D) * (U * Uᴴ) := by rw [hinv_diag, Matrix.mul_one]
            _ = Dᴴ * D := by rw [hU, Matrix.one_mul, Matrix.mul_one]
        calc (γ (s + t))ᴴ * γ (s + t) + (y : ℂ) • 1
            = U * Matrix.diagonal (fun j => (μ j : ℂ)) * Uᴴ +
              (t : ℂ) • (U * Matrix.diagonal (fun j => (μ j : ℂ)) * M * Uᴴ) +
              ((t ^ 2 : ℝ) : ℂ) • (U * Matrix.diagonal (fun j => (μ j : ℂ)) * N * Uᴴ) := by
                rw [hexp, hspec, hcancel1, hcancel2]
          _ = U * Matrix.diagonal (fun j => (μ j : ℂ)) *
                (1 + (t : ℂ) • M + ((t ^ 2 : ℝ) : ℂ) • N) * Uᴴ := by
                simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
      rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
      have hUU : U.det * Uᴴ.det = 1 := by rw [← Matrix.det_mul, hU, Matrix.det_one]
      have hprod : (Matrix.diagonal (fun j => (μ j : ℂ))).det = ((∏ j : Fin n, μ j : ℝ) : ℂ) := by
        rw [Matrix.det_diagonal]; push_cast; rfl
      rw [hprod]
      calc U.det * ((∏ j : Fin n, μ j : ℝ) : ℂ) * (1 + (t : ℂ) • M + ((t ^ 2 : ℝ) : ℂ) • N).det * Uᴴ.det
          = ((∏ j : Fin n, μ j : ℝ) : ℂ) * (1 + (t : ℂ) • M + ((t ^ 2 : ℝ) : ℂ) • N).det * (U.det * Uᴴ.det) := by ring
        _ = ((∏ j : Fin n, μ j : ℝ) : ℂ) * (1 + (t : ℂ) • M + ((t ^ 2 : ℝ) : ℂ) • N).det := by rw [hUU, mul_one]
    have hd_det : HasDerivAt (fun x : ℝ => (((γ x)ᴴ * γ x + (y : ℂ) • 1).det).re)
        ((∏ j : Fin n, μ j) * (M.trace).re) s := by
      have hd0 : HasDerivAt (fun t : ℝ => (((γ (s + t))ᴴ * γ (s + t) + (y : ℂ) • 1).det).re)
          ((∏ j : Fin n, μ j) * (M.trace).re) 0 := by
        have hrew : (fun t : ℝ => (((γ (s + t))ᴴ * γ (s + t) + (y : ℂ) • 1).det).re) =
            (fun t : ℝ => (∏ j : Fin n, μ j) * ((1 + (t : ℂ) • M + ((t ^ 2 : ℝ) : ℂ) • N).det).re) := by
          ext t; rw [hfactor t, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [hrew]
        exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_det_one_add_quad M N)).const_mul _
      let F : ℝ → ℝ := fun t => (((γ (s + t))ᴴ * γ (s + t) + (y : ℂ) • 1).det).re
      let G : ℝ → ℝ := fun x => x - s
      have hshift : HasDerivAt G 1 s := by
        simpa [G] using (hasDerivAt_id s).fun_sub (hasDerivAt_const s s)
      have hd0' : HasDerivAt F ((∏ j : Fin n, μ j) * (M.trace).re) (G s) := by
        simpa [F, G, sub_self] using hd0
      have hcomp : HasDerivAt (F ∘ G) (((∏ j : Fin n, μ j) * (M.trace).re) * 1) s :=
        hd0'.comp s hshift
      have hfn : F ∘ G = (fun x : ℝ => (((γ x)ᴴ * γ x + (y : ℂ) • 1).det).re) := by
        ext x; simp [F, G]
      rw [hfn, mul_one] at hcomp
      exact hcomp
    have hd_log : HasDerivAt φ ((1 / (2 * (n : ℝ))) * (M.trace).re) s := by
      have h1 := (hd_det.log hdet_pos.ne').const_mul (1 / (2 * (n : ℝ)))
      have hprod_eq : (((Csᴴ * Cs + (y : ℂ) • 1).det).re) = ∏ j : Fin n, μ j :=
        regMat_det_re_eq_prod Cs y
      have hprod_ne : (∏ j : Fin n, μ j) ≠ 0 := (Finset.prod_pos fun j _ => hμ_pos j).ne'
      have hval : (1 / (2 * (n : ℝ))) * (((∏ j : Fin n, μ j) * (M.trace).re) /
          (((Csᴴ * Cs + (y : ℂ) • 1).det).re)) = (1 / (2 * (n : ℝ))) * (M.trace).re := by
        rw [hprod_eq]; field_simp [hprod_ne]
      rwa [hval] at h1
    have hbound : |(1 / (2 * (n : ℝ))) * (M.trace).re| ≤ K := by
      let DU : Matrix (Fin n) (Fin n) ℂ := D * U
      let CU : Matrix (Fin n) (Fin n) ℂ := Cs * U
      have hM_trace : (M.trace).re =
          2 * ∑ j : Fin n, (μ j)⁻¹ * ∑ i : Fin n, (star (DU i j) * CU i j).re := by
        dsimp only [M]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul,
          zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Complex.re_sum]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hconj : ((Uᴴ * (Dᴴ * Cs + Csᴴ * D) * U) j j).re =
            2 * ∑ i : Fin n, (star (DU i j) * CU i j).re := by
          have hsplit : Uᴴ * (Dᴴ * Cs + Csᴴ * D) * U = DUᴴ * CU + CUᴴ * DU := by
            dsimp only [DU, CU]
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
            simp only [Matrix.mul_assoc]
          rw [hsplit, Matrix.add_apply, Complex.add_re]
          have hsym : (CUᴴ * DU) j j = star ((DUᴴ * CU) j j) := by
            have : (CUᴴ * DU)ᴴ = DUᴴ * CU := by
              rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
            calc (CUᴴ * DU) j j = star (((CUᴴ * DU)ᴴ) j j) := by simp [Matrix.conjTranspose_apply]
              _ = star ((DUᴴ * CU) j j) := by rw [this]
          rw [hsym, Complex.star_def, Complex.conj_re]
          have hsum_eq : ((DUᴴ * CU) j j).re = ∑ i : Fin n, (star (DU i j) * CU i j).re := by
            rw [Matrix.mul_apply, Complex.re_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [Matrix.conjTranspose_apply]
          rw [hsum_eq]; simp only [Complex.star_def]; ring
        have hdiag_mul : (Matrix.diagonal (fun k => ((μ k)⁻¹ : ℂ)) * (Uᴴ * (Dᴴ * Cs + Csᴴ * D) * U)) j j =
            (((μ j)⁻¹ : ℝ) : ℂ) * (Uᴴ * (Dᴴ * Cs + Csᴴ * D) * U) j j := by
          rw [Matrix.diagonal_mul]; push_cast; rfl
        have hstep : (((Matrix.diagonal (fun k => ((μ k)⁻¹ : ℂ)) * (Uᴴ * (Dᴴ * Cs + Csᴴ * D) * U)) j j)).re =
            2 * ((μ j)⁻¹ * ∑ i : Fin n, (star (DU i j) * CU i j).re) := by
          rw [hdiag_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hconj]
          ring
        simpa [Matrix.mul_apply, Matrix.diagonal_apply] using hstep
      have hCU_col : ∀ j : Fin n, ∑ i : Fin n, ‖CU i j‖ ^ 2 ≤ μ j := by
        intro j
        have h1 : (CUᴴ * CU) j j = ((hH.eigenvalues j : ℝ) : ℂ) := by
          have hCU_prod : CUᴴ * CU = Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) := by
            dsimp only [CU]
            have hs : Csᴴ * Cs = U * Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) * Uᴴ := by
              have hs0 := hH.spectral_theorem
              rw [Unitary.conjStarAlgAut_apply] at hs0
              exact hs0
            calc (Cs * U)ᴴ * (Cs * U) = Uᴴ * (Csᴴ * Cs) * U := by
                  rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
              _ = Uᴴ * (U * Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) * Uᴴ) * U := by
                  conv_lhs => rw [hs]
              _ = (Uᴴ * U) * Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) * (Uᴴ * U) := by
                  simp only [Matrix.mul_assoc]
              _ = Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) := by
                  rw [hU', Matrix.one_mul, Matrix.mul_one]
          rw [hCU_prod, Matrix.diagonal_apply_eq]
        have h2 : ∑ i : Fin n, ‖CU i j‖ ^ 2 = ((CUᴴ * CU) j j).re := by
          rw [Matrix.mul_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_re, Complex.conj_re,
            Complex.conj_im, neg_mul, sub_neg_eq_add]
          rw [Complex.sq_norm, Complex.normSq_apply]
        rw [h2, h1, Complex.ofReal_re]
        dsimp only [μ]; linarith
      have hDU_frob : ∑ j : Fin n, ∑ i : Fin n, ‖DU i j‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, ‖D i j‖ ^ 2 := by
        have htr1 : ∑ j : Fin n, ∑ i : Fin n, ‖DU i j‖ ^ 2 = ((DU * DUᴴ).trace).re := by
          rw [Finset.sum_comm]
          simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.mul_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_re, Complex.conj_re,
            Complex.conj_im, mul_neg, sub_neg_eq_add]
          rw [Complex.sq_norm, Complex.normSq_apply]
        have htr2 : ∑ i : Fin n, ∑ j : Fin n, ‖D i j‖ ^ 2 = ((D * Dᴴ).trace).re := by
          simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.mul_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_re, Complex.conj_re,
            Complex.conj_im, mul_neg, sub_neg_eq_add]
          rw [Complex.sq_norm, Complex.normSq_apply]
        rw [htr1, htr2]
        have hmat_eq : DU * DUᴴ = D * Dᴴ := by
          dsimp only [DU]
          rw [Matrix.conjTranspose_mul]
          calc D * U * (Uᴴ * Dᴴ) = D * (U * Uᴴ) * Dᴴ := by simp only [Matrix.mul_assoc]
            _ = D * Dᴴ := by rw [hU, Matrix.mul_one]
        rw [hmat_eq]
      have hcs : |∑ j : Fin n, (μ j)⁻¹ * ∑ i : Fin n, (star (DU i j) * CU i j).re| ≤
          Real.sqrt ((∑ j : Fin n, ∑ i : Fin n, ‖DU i j‖ ^ 2) / y) * Real.sqrt (n : ℝ) := by
        have h1 : |∑ j : Fin n, (μ j)⁻¹ * ∑ i : Fin n, (star (DU i j) * CU i j).re| ≤
            ∑ j : Fin n, ∑ i : Fin n, (‖DU i j‖ / Real.sqrt (μ j)) * (‖CU i j‖ / Real.sqrt (μ j)) := by
          calc |∑ j : Fin n, (μ j)⁻¹ * ∑ i : Fin n, (star (DU i j) * CU i j).re|
              ≤ ∑ j : Fin n, |(μ j)⁻¹ * ∑ i : Fin n, (star (DU i j) * CU i j).re| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j : Fin n, ∑ i : Fin n, (‖DU i j‖ / Real.sqrt (μ j)) * (‖CU i j‖ / Real.sqrt (μ j)) := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [abs_mul, abs_of_pos (inv_pos.mpr (hμ_pos j))]
                calc (μ j)⁻¹ * |∑ i : Fin n, (star (DU i j) * CU i j).re|
                    ≤ (μ j)⁻¹ * ∑ i : Fin n, |(star (DU i j) * CU i j).re| :=
                      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr (hμ_pos j).le)
                  _ = ∑ i : Fin n, (μ j)⁻¹ * |(star (DU i j) * CU i j).re| := Finset.mul_sum _ _ _
                  _ ≤ ∑ i : Fin n, (‖DU i j‖ / Real.sqrt (μ j)) * (‖CU i j‖ / Real.sqrt (μ j)) := by
                      refine Finset.sum_le_sum fun i _ => ?_
                      have hre : |(star (DU i j) * CU i j).re| ≤ ‖DU i j‖ * ‖CU i j‖ := by
                        calc |(star (DU i j) * CU i j).re| ≤ ‖star (DU i j) * CU i j‖ :=
                              Complex.abs_re_le_norm _
                          _ = ‖DU i j‖ * ‖CU i j‖ := by rw [norm_mul, norm_star]
                      have hsq : (μ j)⁻¹ * (‖DU i j‖ * ‖CU i j‖) =
                          (‖DU i j‖ / Real.sqrt (μ j)) * (‖CU i j‖ / Real.sqrt (μ j)) := by
                        rw [div_mul_div_comm, Real.mul_self_sqrt (hμ_pos j).le, inv_mul_eq_div]
                      rw [← hsq]
                      exact mul_le_mul_of_nonneg_left hre (inv_nonneg.mpr (hμ_pos j).le)
        have h2 := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin n × Fin n)))
          (f := fun p => ‖DU p.2 p.1‖ / Real.sqrt (μ p.1))
          (g := fun p => ‖CU p.2 p.1‖ / Real.sqrt (μ p.1))
        have hsum_prod : ∑ p : Fin n × Fin n, (‖DU p.2 p.1‖ / Real.sqrt (μ p.1)) *
            (‖CU p.2 p.1‖ / Real.sqrt (μ p.1)) =
            ∑ j : Fin n, ∑ i : Fin n, (‖DU i j‖ / Real.sqrt (μ j)) * (‖CU i j‖ / Real.sqrt (μ j)) :=
          Fintype.sum_prod_type _
        have hDU_bound : ∑ p : Fin n × Fin n, (‖DU p.2 p.1‖ / Real.sqrt (μ p.1)) ^ 2 ≤
            (∑ j : Fin n, ∑ i : Fin n, ‖DU i j‖ ^ 2) / y := by
          rw [Fintype.sum_prod_type, Finset.sum_div]
          refine Finset.sum_le_sum fun j _ => ?_
          rw [Finset.sum_div]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [div_pow, Real.sq_sqrt (hμ_pos j).le]
          exact div_le_div_of_nonneg_left (sq_nonneg _) hy (hμ_ge j)
        have hCU_bound : ∑ p : Fin n × Fin n, (‖CU p.2 p.1‖ / Real.sqrt (μ p.1)) ^ 2 ≤ (n : ℝ) := by
          rw [Fintype.sum_prod_type]
          calc ∑ j : Fin n, ∑ i : Fin n, (‖CU i j‖ / Real.sqrt (μ j)) ^ 2
              = ∑ j : Fin n, (∑ i : Fin n, ‖CU i j‖ ^ 2) / μ j := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_div]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [div_pow, Real.sq_sqrt (hμ_pos j).le]
            _ ≤ ∑ _j : Fin n, (1 : ℝ) := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [div_le_one (hμ_pos j)]
                exact hCU_col j
            _ = (n : ℝ) := by simp
        have hsq_bound : (∑ j : Fin n, ∑ i : Fin n,
            (‖DU i j‖ / Real.sqrt (μ j)) * (‖CU i j‖ / Real.sqrt (μ j))) ^ 2 ≤
            ((∑ j : Fin n, ∑ i : Fin n, ‖DU i j‖ ^ 2) / y) * (n : ℝ) := by
          rw [← hsum_prod]
          exact h2.trans (mul_le_mul hDU_bound hCU_bound (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hy.le))
        have hsqrt := Real.le_sqrt_of_sq_le hsq_bound
        rw [Real.sqrt_mul (div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hy.le)] at hsqrt
        exact h1.trans hsqrt
      rw [hM_trace, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * (n : ℝ))),
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      calc (1 / (2 * (n : ℝ))) * (2 * |∑ j : Fin n, (μ j)⁻¹ * ∑ i : Fin n, (star (DU i j) * CU i j).re|)
          = (1 / (n : ℝ)) * |∑ j : Fin n, (μ j)⁻¹ * ∑ i : Fin n, (star (DU i j) * CU i j).re| := by
            field_simp [hn_pos.ne']
        _ ≤ (1 / (n : ℝ)) * (Real.sqrt ((∑ j : Fin n, ∑ i : Fin n, ‖DU i j‖ ^ 2) / y) * Real.sqrt (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = K := by
            dsimp only [K]
            rw [hDU_frob, Real.sqrt_div (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
                Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ)),
                Real.sqrt_div zero_le_one, Real.sqrt_one]
            have hnsq : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
              (Real.mul_self_sqrt hn_pos.le).symm
            have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
            have hsy_ne : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
            conv_lhs => rw [hnsq]
            field_simp [hsn_ne, hsy_ne]
            rw [Real.sqrt_sq (Real.sqrt_nonneg _), mul_comm]
    exact ⟨(1 / (2 * (n : ℝ))) * (M.trace).re, hd_log, hbound⟩
  have hcont : ContinuousOn φ (Set.Icc 0 1) :=
    fun s _ => (hderiv s).choose_spec.1.continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ φ (Set.Ioo 0 1) :=
    fun s _ => (hderiv s).choose_spec.1.differentiableAt.differentiableWithinAt
  obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope φ zero_lt_one hcont hdiff
  rw [sub_zero, div_one] at hc
  have hgoal : |φ 1 - φ 0| ≤ K := by
    rw [← hc]
    obtain ⟨d, hd, hle⟩ := hderiv c
    rwa [hd.deriv]
  simpa only [hφ1, hφ0, K, D, Matrix.sub_apply] using hgoal

/-! ### Section 2b: Deterministic Moment-to-LogDet Convergence Theorem -/

private lemma nat_choose_le_two_pow (n k : ℕ) : Nat.choose n k ≤ 2 ^ n := by
  by_cases hk : k ≤ n
  · calc Nat.choose n k
        ≤ ∑ i ∈ Finset.range (n + 1), Nat.choose n i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      _ = 2 ^ n := Nat.sum_range_choose n
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _

/-- Elementary remainder for `-log (1 - u)` on `[0, q]` (`q < 1`):
`0 ≤ -log (1 - u) - ∑_{k < K} u^(k+1)/(k+1) ≤ q^(K+1) / (1 - q)`. -/
private lemma neg_log_one_sub_remainder (K : ℕ) {q u : ℝ} (hu0 : 0 ≤ u) (huq : u ≤ q) (hq1 : q < 1) :
    0 ≤ -Real.log (1 - u) - ∑ k ∈ Finset.range K, u ^ (k + 1) / ((k + 1 : ℕ) : ℝ) ∧
    -Real.log (1 - u) - ∑ k ∈ Finset.range K, u ^ (k + 1) / ((k + 1 : ℕ) : ℝ) ≤
      q ^ (K + 1) / (1 - q) := by
  let h : ℝ → ℝ := fun x =>
    -Real.log (1 - x) - ∑ k ∈ Finset.range K, x ^ (k + 1) / ((k + 1 : ℕ) : ℝ)
  let b : ℝ → ℝ := fun x => x ^ (K + 1) / (((K + 1 : ℕ) : ℝ) * (1 - q))
  have hh0 : h 0 = 0 := by dsimp only [h]; simp
  have hb0 : b 0 = 0 := by dsimp only [b]; simp
  have hh_deriv : ∀ x ∈ Set.Icc (0 : ℝ) q, HasDerivAt h (x ^ K / (1 - x)) x := by
    intro x hx
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    have hlog : HasDerivAt (fun s => -Real.log (1 - s)) (1 / (1 - x)) x := by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s) (0 - 1) x :=
        (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
      have h2 := (h1.log hx1.ne').neg
      exact h2.congr_deriv (by ring)
    have hsum : HasDerivAt (fun s => ∑ k ∈ Finset.range K, s ^ (k + 1) / ((k + 1 : ℕ) : ℝ))
        (∑ k ∈ Finset.range K, x ^ k) x := by
      have hterm : ∀ k ∈ Finset.range K,
          HasDerivAt (fun s : ℝ => s ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) (x ^ k) x := by
        intro k _
        have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h1 := (hasDerivAt_pow (k + 1) x).div_const (((k + 1 : ℕ) : ℝ))
        exact h1.congr_deriv (by simp only [Nat.add_sub_cancel]; field_simp [hk])
      simpa using HasDerivAt.fun_sum hterm
    have hsub := hlog.fun_sub hsum
    have hval : 1 / (1 - x) - ∑ k ∈ Finset.range K, x ^ k = x ^ K / (1 - x) := by
      have hg := geom_sum_mul_neg x K
      field_simp [hx1.ne']
      linarith
    rwa [hval] at hsub
  have hb_deriv : ∀ x : ℝ, HasDerivAt b (x ^ K / (1 - q)) x := by
    intro x
    have hK : ((K + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h1 := (hasDerivAt_pow (K + 1) x).div_const (((K + 1 : ℕ) : ℝ) * (1 - q))
    exact h1.congr_deriv (by
      simp only [Nat.add_sub_cancel]
      have hqne : (1 - q) ≠ 0 := by linarith
      field_simp [hK, hqne])
  have hq0 : 0 ≤ q := le_trans hu0 huq
  have hmono_h : MonotoneOn h (Set.Icc 0 q) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 q) ?_ ?_ ?_
    · exact fun x hx => (hh_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hh_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hh_deriv x hx').deriv]
      exact div_nonneg (pow_nonneg hx'.1 K) (by linarith [hx'.2])
  have hmono_bh : MonotoneOn (fun x => b x - h x) (Set.Icc 0 q) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 q) ?_ ?_ ?_
    · exact fun x hx => ((hb_deriv x).fun_sub (hh_deriv x hx)).continuousAt.continuousWithinAt
    · exact fun x hx => ((hb_deriv x).fun_sub (hh_deriv x (interior_subset hx))).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [((hb_deriv x).fun_sub (hh_deriv x hx')).deriv]
      have hle : x ^ K / (1 - x) ≤ x ^ K / (1 - q) :=
        div_le_div_of_nonneg_left (pow_nonneg hx'.1 K) (by linarith) (by linarith [hx'.2])
      linarith
  have hlow := hmono_h (Set.left_mem_Icc.mpr hq0) ⟨hu0, huq⟩ hu0
  have hhigh := hmono_bh (Set.left_mem_Icc.mpr hq0) ⟨hu0, huq⟩ hu0
  dsimp only at hlow hhigh
  rw [hh0] at hlow
  rw [hh0, hb0, sub_zero] at hhigh
  have hb_le : b u ≤ q ^ (K + 1) / (1 - q) := by
    dsimp only [b]
    have hK1 : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos K
    have hpow : u ^ (K + 1) ≤ q ^ (K + 1) := pow_le_pow_left₀ hu0 huq (K + 1)
    have h1q : 0 < 1 - q := by linarith
    calc u ^ (K + 1) / (((K + 1 : ℕ) : ℝ) * (1 - q))
        ≤ q ^ (K + 1) / (1 * (1 - q)) := by gcongr
      _ = q ^ (K + 1) / (1 - q) := by rw [one_mul]
  exact ⟨hlow, by linarith⟩

/-- For `y > 16 * (r + 1)`, moment convergence to `circMu r p` implies convergence of the
regularized log-average `(1/(2n)) ∑ log(λ_i + y)` directly to `circRegPot r y`. -/
private lemma log_avg_tendsto_large {r y : ℝ} (hr : 0 ≤ r) (hy : 16 * (r + 1) < y)
    (lam : ∀ n : ℕ, Fin n → ℝ) (hlam_nn : ∀ n i, 0 ≤ lam n i)
    (hmom : ∀ p : ℕ, Tendsto (fun n : ℕ => (1 / (n : ℝ)) * ∑ i : Fin n, (lam n i) ^ p)
      atTop (nhds (circMu r p))) :
    Tendsto (fun n : ℕ => (1 / (2 * (n : ℝ))) * ∑ i : Fin n, Real.log (lam n i + y))
      atTop (nhds (circRegPot r y)) := by
  have hy_pos : 0 < y := by linarith
  let R : ℝ := 4 * (r + 1)
  have hR_pos : 0 < R := by positivity
  have hRy : R / y < 1 / 4 := by
    rw [div_lt_div_iff₀ hy_pos (by norm_num : (0 : ℝ) < 4)]
    dsimp only [R]; linarith
  rw [circRegPot_eq_tsum hr hy]
  let term : ℕ → ℝ := fun p => (-1 : ℝ) ^ p * circMu r (p + 1) / (((p + 1 : ℕ) : ℝ) * y ^ (p + 1))
  have hterm_le : ∀ p : ℕ, ‖term p‖ ≤ 2 * (R / y) * (R / y) ^ p := by
    intro p
    dsimp only [term]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (circMu_nonneg hr _), abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < ((p + 1 : ℕ) : ℝ)),
        abs_of_pos (by positivity : 0 < y ^ (p + 1))]
    have h1 : (1 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos p
    have h2 : circMu r (p + 1) ≤ 2 * R ^ (p + 1) := circMu_le hr (p + 1)
    have hnn : 0 ≤ circMu r (p + 1) := circMu_nonneg hr (p + 1)
    calc circMu r (p + 1) / (((p + 1 : ℕ) : ℝ) * y ^ (p + 1))
        ≤ circMu r (p + 1) / (1 * y ^ (p + 1)) := by gcongr
      _ ≤ (2 * R ^ (p + 1)) / y ^ (p + 1) := by rw [one_mul]; gcongr
      _ = 2 * (R / y) * (R / y) ^ p := by rw [pow_succ', div_pow]; ring
  have hsum_term : Summable term :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _) hterm_le
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail_lim : Tendsto (fun P : ℕ => ∑ p ∈ Finset.range P, term p) atTop (nhds (∑' p, term p)) :=
    hsum_term.hasSum.tendsto_sum_nat
  have hrem_lim : Tendsto (fun P : ℕ => (R / y) ^ (P + 1)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by linarith)).comp (tendsto_add_atTop_nat 1)
  obtain ⟨P₁, hP₁⟩ := (Metric.tendsto_atTop.mp htail_lim) (ε / 3) (by linarith)
  obtain ⟨P₂, hP₂⟩ := (Metric.tendsto_atTop.mp hrem_lim) (ε / 6) (by linarith)
  let P : ℕ := max P₁ P₂
  have hP_tail : |∑ p ∈ Finset.range P, term p - ∑' p, term p| < ε / 3 := by
    simpa [Real.dist_eq] using hP₁ P (le_max_left _ _)
  have hP_rem : (R / y) ^ (P + 1) < ε / 6 := by
    have h := hP₂ P (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  let polyAvg : ℕ → ℝ := fun n =>
    ∑ p ∈ Finset.range P, ((-1 : ℝ) ^ p / (((p + 1 : ℕ) : ℝ) * y ^ (p + 1))) *
      ((1 / (n : ℝ)) * ∑ i : Fin n, (lam n i) ^ (p + 1))
  have hpoly_lim : Tendsto polyAvg atTop (nhds (∑ p ∈ Finset.range P, term p)) := by
    refine tendsto_finsetSum _ fun p _ => ?_
    have h1 := (hmom (p + 1)).const_mul ((-1 : ℝ) ^ p / (((p + 1 : ℕ) : ℝ) * y ^ (p + 1)))
    have heq : ((-1 : ℝ) ^ p / (((p + 1 : ℕ) : ℝ) * y ^ (p + 1))) * circMu r (p + 1) = term p := by
      dsimp only [term]; ring
    rwa [heq] at h1
  have hrem_n : Tendsto (fun n : ℕ =>
      (1 / (2 * ((P + 1 : ℕ) : ℝ) * y ^ (P + 1))) *
        ((1 / (n : ℝ)) * ∑ i : Fin n, (lam n i) ^ (P + 1)))
      atTop (nhds ((1 / (2 * ((P + 1 : ℕ) : ℝ) * y ^ (P + 1))) * circMu r (P + 1))) :=
    (hmom (P + 1)).const_mul _
  have hrem_bound : (1 / (2 * ((P + 1 : ℕ) : ℝ) * y ^ (P + 1))) * circMu r (P + 1) < ε / 6 := by
    have h1 : (1 : ℝ) ≤ ((P + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos P
    have h2 : circMu r (P + 1) ≤ 2 * R ^ (P + 1) := circMu_le hr (P + 1)
    have hnn : 0 ≤ circMu r (P + 1) := circMu_nonneg hr (P + 1)
    calc (1 / (2 * ((P + 1 : ℕ) : ℝ) * y ^ (P + 1))) * circMu r (P + 1)
        = circMu r (P + 1) / (2 * ((P + 1 : ℕ) : ℝ) * y ^ (P + 1)) := by ring
      _ ≤ circMu r (P + 1) / (2 * 1 * y ^ (P + 1)) := by gcongr
      _ ≤ (2 * R ^ (P + 1)) / (2 * 1 * y ^ (P + 1)) := by gcongr
      _ = (R / y) ^ (P + 1) := by rw [div_pow]; ring
      _ < ε / 6 := hP_rem
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hpoly_lim) (ε / 3) (by linarith)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hrem_n) (ε / 6) (by linarith)
  refine ⟨max (max N₁ N₂) 1, fun n hn => ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hn)
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have h1 := hN₁ n ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
  have h2 := hN₂ n ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
  rw [Real.dist_eq] at h1 h2 ⊢
  have hlog_split : (1 / (2 * (n : ℝ))) * ∑ i : Fin n, Real.log (lam n i + y) =
      (1 / 2) * Real.log y + (1 / 2) * ((1 / (n : ℝ)) * ∑ i : Fin n, Real.log (1 + lam n i / y)) := by
    have hsum_eq : ∑ i : Fin n, Real.log (lam n i + y) =
        (n : ℝ) * Real.log y + ∑ i : Fin n, Real.log (1 + lam n i / y) := by
      have hterm_eq : ∀ i : Fin n, Real.log (lam n i + y) = Real.log y + Real.log (1 + lam n i / y) := by
        intro i
        have hpos1 : 0 < 1 + lam n i / y := by
          have := hlam_nn n i; positivity
        rw [← Real.log_mul hy_pos.ne' hpos1.ne']
        congr 1; field_simp [hy_pos.ne']; ring
      simp_rw [hterm_eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hsum_eq]; field_simp [hnR.ne']
  have htaylor_avg : |(1 / 2) * ((1 / (n : ℝ)) * ∑ i : Fin n, Real.log (1 + lam n i / y)) -
      (1 / 2) * polyAvg n| ≤
      (1 / (2 * ((P + 1 : ℕ) : ℝ) * y ^ (P + 1))) *
        ((1 / (n : ℝ)) * ∑ i : Fin n, (lam n i) ^ (P + 1)) := by
    have hpoly_rew : polyAvg n = (1 / (n : ℝ)) * ∑ i : Fin n,
        ∑ p ∈ Finset.range P, (-1 : ℝ) ^ p * (lam n i / y) ^ (p + 1) / ((p + 1 : ℕ) : ℝ) := by
      dsimp only [polyAvg]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
      rw [div_pow]; ring
    rw [hpoly_rew, ← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (n : ℝ))]
    calc (1 / 2) * ((1 / (n : ℝ)) * |∑ i : Fin n,
            (Real.log (1 + lam n i / y) -
              ∑ p ∈ Finset.range P, (-1 : ℝ) ^ p * (lam n i / y) ^ (p + 1) / ((p + 1 : ℕ) : ℝ))|)
        ≤ (1 / 2) * ((1 / (n : ℝ)) * ∑ i : Fin n,
            |Real.log (1 + lam n i / y) -
              ∑ p ∈ Finset.range P, (-1 : ℝ) ^ p * (lam n i / y) ^ (p + 1) / ((p + 1 : ℕ) : ℝ)|) := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (1 / 2) * ((1 / (n : ℝ)) * ∑ i : Fin n, (lam n i / y) ^ (P + 1) / ((P + 1 : ℕ) : ℝ)) := by
          gcongr with i _
          exact abs_log_one_add_sub_sum_le P (div_nonneg (hlam_nn n i) hy_pos.le)
      _ = (1 / (2 * ((P + 1 : ℕ) : ℝ) * y ^ (P + 1))) *
            ((1 / (n : ℝ)) * ∑ i : Fin n, (lam n i) ^ (P + 1)) := by
          have hpull : ∑ i : Fin n, (lam n i / y) ^ (P + 1) / ((P + 1 : ℕ) : ℝ) =
              (1 / (((P + 1 : ℕ) : ℝ) * y ^ (P + 1))) * ∑ i : Fin n, (lam n i) ^ (P + 1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [div_pow]; ring
          rw [hpull]; ring
  rw [hlog_split]
  have hrem_n_lt : (1 / (2 * ((P + 1 : ℕ) : ℝ) * y ^ (P + 1))) *
      ((1 / (n : ℝ)) * ∑ i : Fin n, (lam n i) ^ (P + 1)) < ε / 3 := by
    linarith [(abs_lt.mp h2).2]
  have htri : |(1 / 2) * Real.log y + (1 / 2) * ((1 / (n : ℝ)) * ∑ i : Fin n, Real.log (1 + lam n i / y)) -
      ((1 / 2) * Real.log y + (1 / 2) * ∑' p, term p)| ≤
      |(1 / 2) * ((1 / (n : ℝ)) * ∑ i : Fin n, Real.log (1 + lam n i / y)) - (1 / 2) * polyAvg n| +
      (1 / 2) * |polyAvg n - ∑ p ∈ Finset.range P, term p| +
      (1 / 2) * |∑ p ∈ Finset.range P, term p - ∑' p, term p| := by
    have hsub : (1 / 2) * Real.log y + (1 / 2) * ((1 / (n : ℝ)) * ∑ i : Fin n, Real.log (1 + lam n i / y)) -
        ((1 / 2) * Real.log y + (1 / 2) * ∑' p, term p) =
        ((1 / 2) * ((1 / (n : ℝ)) * ∑ i : Fin n, Real.log (1 + lam n i / y)) - (1 / 2) * polyAvg n) +
        (1 / 2) * (polyAvg n - ∑ p ∈ Finset.range P, term p) +
        (1 / 2) * (∑ p ∈ Finset.range P, term p - ∑' p, term p) := by ring
    rw [hsub]
    calc |((1 / 2) * ((1 / (n : ℝ)) * ∑ i : Fin n, Real.log (1 + lam n i / y)) - (1 / 2) * polyAvg n) +
            (1 / 2) * (polyAvg n - ∑ p ∈ Finset.range P, term p) +
            (1 / 2) * (∑ p ∈ Finset.range P, term p - ∑' p, term p)|
        ≤ |((1 / 2) * ((1 / (n : ℝ)) * ∑ i : Fin n, Real.log (1 + lam n i / y)) - (1 / 2) * polyAvg n) +
            (1 / 2) * (polyAvg n - ∑ p ∈ Finset.range P, term p)| +
            |(1 / 2) * (∑ p ∈ Finset.range P, term p - ∑' p, term p)| := abs_add_le _ _
      _ ≤ |(1 / 2) * ((1 / (n : ℝ)) * ∑ i : Fin n, Real.log (1 + lam n i / y)) - (1 / 2) * polyAvg n| +
            |(1 / 2) * (polyAvg n - ∑ p ∈ Finset.range P, term p)| +
            |(1 / 2) * (∑ p ∈ Finset.range P, term p - ∑' p, term p)| := by gcongr; exact abs_add_le _ _
      _ = _ := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

/-- For `a ≥ 32 * (r + 1)` and any `k : ℕ`, the inverse-power average `(1/n) ∑ (λ_i + a)^{-(k+1)}`
converges to `c_k(a) = ∑' p, (-1)^p * C(p+k, k) * circMu r p / a^(p+k+1)`. -/
private lemma inv_pow_avg_tendsto {r a : ℝ} (hr : 0 ≤ r) (ha : 32 * (r + 1) ≤ a)
    (lam : ∀ n : ℕ, Fin n → ℝ) (hlam_nn : ∀ n i, 0 ≤ lam n i)
    (hmom : ∀ p : ℕ, Tendsto (fun n : ℕ => (1 / (n : ℝ)) * ∑ i : Fin n, (lam n i) ^ p)
      atTop (nhds (circMu r p))) (k : ℕ) :
    Tendsto (fun n : ℕ => (1 / (n : ℝ)) * ∑ i : Fin n, ((lam n i + a)⁻¹) ^ (k + 1))
      atTop (nhds (∑' p : ℕ, (-1 : ℝ) ^ p * (Nat.choose (p + k) k : ℝ) * circMu r p / a ^ (p + k + 1))) := by
  have ha_pos : 0 < a := by linarith
  let R : ℝ := 4 * (r + 1)
  have hR_pos : 0 < R := by positivity
  have h2Ra : 2 * R / a ≤ 1 / 4 := by
    rw [div_le_div_iff₀ ha_pos (by norm_num : (0 : ℝ) < 4)]
    dsimp only [R]; linarith
  let term : ℕ → ℝ := fun p =>
    (-1 : ℝ) ^ p * (Nat.choose (p + k) k : ℝ) * circMu r p / a ^ (p + k + 1)
  have hterm_le : ∀ p : ℕ, ‖term p‖ ≤ (2 * (2 : ℝ) ^ k / a ^ (k + 1)) * (2 * R / a) ^ p := by
    intro p
    dsimp only [term]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (circMu_nonneg hr p),
        abs_of_pos (by positivity : 0 < a ^ (p + k + 1))]
    have hch : (Nat.choose (p + k) k : ℝ) ≤ (2 : ℝ) ^ (p + k) := by
      exact_mod_cast nat_choose_le_two_pow (p + k) k
    have hmu : circMu r p ≤ 2 * R ^ p := circMu_le hr p
    have hnn_ch : (0 : ℝ) ≤ (Nat.choose (p + k) k : ℝ) := Nat.cast_nonneg _
    have hnn_mu : 0 ≤ circMu r p := circMu_nonneg hr p
    calc (Nat.choose (p + k) k : ℝ) * circMu r p / a ^ (p + k + 1)
        ≤ (2 : ℝ) ^ (p + k) * (2 * R ^ p) / a ^ (p + k + 1) := by gcongr
      _ = (2 * (2 : ℝ) ^ k / a ^ (k + 1)) * (2 * R / a) ^ p := by
          dsimp only [R]
          rw [pow_add (2 : ℝ) p k, div_pow, show p + k + 1 = p + (k + 1) by omega, pow_add a p (k + 1)]
          simp only [mul_pow]
          ring
  have hsum_term : Summable term :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _) hterm_le
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail_lim : Tendsto (fun P : ℕ => ∑ p ∈ Finset.range P, term p) atTop (nhds (∑' p, term p)) :=
    hsum_term.hasSum.tendsto_sum_nat
  have hrem_lim : Tendsto (fun P : ℕ => (2 * (2 : ℝ) ^ k / a ^ (k + 1)) * (2 * R / a) ^ P) atTop (nhds 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2 * R / a) (by positivity) (by linarith)).const_mul
      (2 * (2 : ℝ) ^ k / a ^ (k + 1))
    simpa using h
  obtain ⟨P₁, hP₁⟩ := (Metric.tendsto_atTop.mp htail_lim) (ε / 3) (by linarith)
  obtain ⟨P₂, hP₂⟩ := (Metric.tendsto_atTop.mp hrem_lim) (ε / 6) (by linarith)
  let P : ℕ := max P₁ P₂
  have hP_tail : |∑ p ∈ Finset.range P, term p - ∑' p, term p| < ε / 3 := by
    simpa [Real.dist_eq] using hP₁ P (le_max_left _ _)
  have hP_rem : (2 * (2 : ℝ) ^ k / a ^ (k + 1)) * (2 * R / a) ^ P < ε / 6 := by
    have h := hP₂ P (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  let polyAvg : ℕ → ℝ := fun n =>
    ∑ p ∈ Finset.range P, ((-1 : ℝ) ^ p * (Nat.choose (p + k) k : ℝ) / a ^ (p + k + 1)) *
      ((1 / (n : ℝ)) * ∑ i : Fin n, (lam n i) ^ p)
  have hpoly_lim : Tendsto polyAvg atTop (nhds (∑ p ∈ Finset.range P, term p)) := by
    refine tendsto_finsetSum _ fun p _ => ?_
    have h1 := (hmom p).const_mul ((-1 : ℝ) ^ p * (Nat.choose (p + k) k : ℝ) / a ^ (p + k + 1))
    have heq : ((-1 : ℝ) ^ p * (Nat.choose (p + k) k : ℝ) / a ^ (p + k + 1)) * circMu r p = term p := by
      dsimp only [term]; ring
    rwa [heq] at h1
  have hrem_n : Tendsto (fun n : ℕ =>
      ((Nat.choose (P + k) k : ℝ) / a ^ (P + k + 1)) *
        ((1 / (n : ℝ)) * ∑ i : Fin n, (lam n i) ^ P))
      atTop (nhds (((Nat.choose (P + k) k : ℝ) / a ^ (P + k + 1)) * circMu r P)) :=
    (hmom P).const_mul _
  have hrem_bound : ((Nat.choose (P + k) k : ℝ) / a ^ (P + k + 1)) * circMu r P < ε / 6 := by
    have hch : (Nat.choose (P + k) k : ℝ) ≤ (2 : ℝ) ^ (P + k) := by
      exact_mod_cast nat_choose_le_two_pow (P + k) k
    have hmu : circMu r P ≤ 2 * R ^ P := circMu_le hr P
    have hnn_ch : (0 : ℝ) ≤ (Nat.choose (P + k) k : ℝ) := Nat.cast_nonneg _
    have hnn_mu : 0 ≤ circMu r P := circMu_nonneg hr P
    calc ((Nat.choose (P + k) k : ℝ) / a ^ (P + k + 1)) * circMu r P
        = (Nat.choose (P + k) k : ℝ) * circMu r P / a ^ (P + k + 1) := by ring
      _ ≤ (2 : ℝ) ^ (P + k) * (2 * R ^ P) / a ^ (P + k + 1) := by gcongr
      _ = (2 * (2 : ℝ) ^ k / a ^ (k + 1)) * (2 * R / a) ^ P := by
          dsimp only [R]
          rw [pow_add (2 : ℝ) P k, div_pow, show P + k + 1 = P + (k + 1) by omega, pow_add a P (k + 1)]
          simp only [mul_pow]
          ring
      _ < ε / 6 := hP_rem
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hpoly_lim) (ε / 3) (by linarith)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hrem_n) (ε / 6) (by linarith)
  refine ⟨max (max N₁ N₂) 1, fun n hn => ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hn)
  have h1 := hN₁ n ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
  have h2 := hN₂ n ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
  rw [Real.dist_eq] at h1 h2 ⊢
  have htaylor_avg : |(1 / (n : ℝ)) * ∑ i : Fin n, ((lam n i + a)⁻¹) ^ (k + 1) - polyAvg n| ≤
      ((Nat.choose (P + k) k : ℝ) / a ^ (P + k + 1)) *
        ((1 / (n : ℝ)) * ∑ i : Fin n, (lam n i) ^ P) := by
    have hpoly_rew : polyAvg n = (1 / (n : ℝ)) * ∑ i : Fin n,
        (a⁻¹) ^ (k + 1) * ∑ p ∈ Finset.range P,
          (-1 : ℝ) ^ p * (Nat.choose (p + k) k : ℝ) * (lam n i / a) ^ p := by
      dsimp only [polyAvg]
      rw [Finset.mul_sum]
      conv_rhs =>
        arg 2; ext i; rw [Finset.mul_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_pow, inv_pow, show p + k + 1 = p + (k + 1) by omega, pow_add]
      field_simp [ha_pos.ne']
    have hfac : ∀ i : Fin n, ((lam n i + a)⁻¹) ^ (k + 1) =
        (a⁻¹) ^ (k + 1) * ((1 + lam n i / a)⁻¹) ^ (k + 1) := by
      intro i
      rw [← mul_pow, ← mul_inv]
      congr 2; field_simp [ha_pos.ne']; ring
    rw [hpoly_rew, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / (n : ℝ))]
    calc (1 / (n : ℝ)) * |∑ i : Fin n, (((lam n i + a)⁻¹) ^ (k + 1) -
            (a⁻¹) ^ (k + 1) * ∑ p ∈ Finset.range P,
              (-1 : ℝ) ^ p * (Nat.choose (p + k) k : ℝ) * (lam n i / a) ^ p)|
        ≤ (1 / (n : ℝ)) * ∑ i : Fin n, |((lam n i + a)⁻¹) ^ (k + 1) -
            (a⁻¹) ^ (k + 1) * ∑ p ∈ Finset.range P,
              (-1 : ℝ) ^ p * (Nat.choose (p + k) k : ℝ) * (lam n i / a) ^ p| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (1 / (n : ℝ)) * ∑ i : Fin n,
            (a⁻¹) ^ (k + 1) * ((Nat.choose (P + k) k : ℝ) * (lam n i / a) ^ P) := by
          gcongr with i _
          rw [hfac i, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < (a⁻¹) ^ (k + 1))]
          exact mul_le_mul_of_nonneg_left
            (abs_inv_one_add_pow_sub_sum_le P k (div_nonneg (hlam_nn n i) ha_pos.le)) (by positivity)
      _ = ((Nat.choose (P + k) k : ℝ) / a ^ (P + k + 1)) *
            ((1 / (n : ℝ)) * ∑ i : Fin n, (lam n i) ^ P) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [div_pow, inv_pow, show P + k + 1 = P + (k + 1) by omega, pow_add a P (k + 1)]
          field_simp [ha_pos.ne']
  have hrem_n_lt : ((Nat.choose (P + k) k : ℝ) / a ^ (P + k + 1)) *
      ((1 / (n : ℝ)) * ∑ i : Fin n, (lam n i) ^ P) < ε / 3 := by
    linarith [(abs_lt.mp h2).2]
  have htri : |(1 / (n : ℝ)) * ∑ i : Fin n, ((lam n i + a)⁻¹) ^ (k + 1) - ∑' p, term p| ≤
      |(1 / (n : ℝ)) * ∑ i : Fin n, ((lam n i + a)⁻¹) ^ (k + 1) - polyAvg n| +
      |polyAvg n - ∑ p ∈ Finset.range P, term p| +
      |∑ p ∈ Finset.range P, term p - ∑' p, term p| := by
    have h12 := abs_sub_le ((1 / (n : ℝ)) * ∑ i : Fin n, ((lam n i + a)⁻¹) ^ (k + 1))
      (polyAvg n) (∑' p, term p)
    have h23 := abs_sub_le (polyAvg n) (∑ p ∈ Finset.range P, term p) (∑' p, term p)
    linarith
  linarith

/-- Termwise differentiation of the power-series potential `L(t) = c₀ - (1/2) ∑ ((a-t)^{k+1}/(k+1)) c_k`. -/
private lemma hasDerivAt_potSeries {a c₀ : ℝ} (ha_pos : 0 < a) (c : ℕ → ℝ)
    (hc_bounds : ∀ k : ℕ, 0 ≤ c k ∧ c k ≤ (a⁻¹) ^ (k + 1)) :
    ∀ t ∈ Set.Ioo (0 : ℝ) (2 * a),
      HasDerivAt (fun s => c₀ - (1 / 2) * ∑' k : ℕ, ((a - s) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * c k)
        ((∑' k : ℕ, (a - t) ^ k * c k) / 2) t := by
  intro t ht
  let ρ : ℝ := (|t - a| + a) / 2
  have hta_lt : |t - a| < a := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hρ_gt : |t - a| < ρ := by dsimp only [ρ]; linarith
  have hρ_lt : ρ < a := by dsimp only [ρ]; linarith
  have hρ_nn : 0 ≤ ρ := le_trans (abs_nonneg _) hρ_gt.le
  have hsum_u : Summable (fun k : ℕ => (ρ / a) ^ k / a) := by
    have : (fun k : ℕ => (ρ / a) ^ k / a) = (fun k : ℕ => (1 / a) * (ρ / a) ^ k) := by
      ext k; ring
    rw [this]
    exact (summable_geometric_of_lt_one (by positivity) ((div_lt_one ha_pos).mpr hρ_lt)).mul_left _
  have hsum_f : Summable (fun k : ℕ => ((a - t) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * c k) := by
    refine Summable.of_norm_bounded (g := fun k => (ρ / a) ^ k)
      (summable_geometric_of_lt_one (by positivity) ((div_lt_one ha_pos).mpr hρ_lt)) (fun k => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_sub_comm,
        abs_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)),
        abs_of_nonneg (hc_bounds k).1]
    have hK1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hck0 : 0 ≤ c k := (hc_bounds k).1
    have hck := (hc_bounds k).2
    have hpow : |t - a| ^ (k + 1) ≤ ρ ^ (k + 1) := pow_le_pow_left₀ (abs_nonneg _) hρ_gt.le _
    calc |t - a| ^ (k + 1) / ((k + 1 : ℕ) : ℝ) * c k
        ≤ ρ ^ (k + 1) / 1 * (a⁻¹) ^ (k + 1) := by gcongr
      _ = (ρ / a) ^ (k + 1) := by rw [div_one, ← mul_pow, div_eq_mul_inv]
      _ ≤ (ρ / a) ^ k := by
          rw [pow_succ]
          exact mul_le_of_le_one_right (by positivity) ((div_le_one ha_pos).mpr hρ_lt.le)
  have hderiv_tsum : HasDerivAt
      (fun s => ∑' k : ℕ, ((a - s) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * c k)
      (∑' k : ℕ, -((a - t) ^ k * c k)) t := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun k s => ((a - s) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * c k)
      (g' := fun k s => -((a - s) ^ k * c k))
      (u := fun k => (ρ / a) ^ k / a)
      (t := Set.Ioo (a - ρ) (a + ρ))
      (y₀ := t) (y := t)
      hsum_u isOpen_Ioo isPreconnected_Ioo ?_ ?_
      ⟨by linarith [(abs_lt.mp hρ_gt).1], by linarith [(abs_lt.mp hρ_gt).2]⟩
      hsum_f ⟨by linarith [(abs_lt.mp hρ_gt).1], by linarith [(abs_lt.mp hρ_gt).2]⟩
    · intro k s _
      have h1 : HasDerivAt (fun x : ℝ => a - x) (-1 : ℝ) s := by
        simpa using (hasDerivAt_const s a).fun_sub (hasDerivAt_id s)
      have h2 := ((h1.pow (k + 1)).div_const (((k + 1 : ℕ) : ℝ))).mul_const (c k)
      exact h2.congr_deriv (by
        simp only [Nat.add_sub_cancel]
        have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hk])
    · intro k s hs
      have hsa : |a - s| ≤ ρ := by
        rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_pow, abs_of_nonneg (hc_bounds k).1]
      have hpow := pow_le_pow_left₀ (abs_nonneg _) hsa k
      have hck0 : 0 ≤ c k := (hc_bounds k).1
      have hck := (hc_bounds k).2
      calc |a - s| ^ k * c k
          ≤ ρ ^ k * (a⁻¹) ^ (k + 1) := by gcongr
        _ = (ρ / a) ^ k / a := by rw [pow_succ, inv_pow, div_pow ρ a k]; ring
  have hL' := (hasDerivAt_const t c₀).fun_sub (hderiv_tsum.const_mul (1 / 2 : ℝ))
  have hval : 0 - (1 / 2 : ℝ) * ∑' k : ℕ, -((a - t) ^ k * c k) = (∑' k : ℕ, (a - t) ^ k * c k) / 2 := by
    rw [tsum_neg]; ring
  rwa [hval] at hL'

/-- Real analyticity of the Stieltjes power series `t ↦ ∑' k, (a - t)^k * c k` on `(0, 2 * a)`. -/
private lemma analyticOnNhd_stieltjesSeries {a : ℝ} (ha_pos : 0 < a) (c : ℕ → ℝ)
    (hc_bounds : ∀ k : ℕ, 0 ≤ c k ∧ c k ≤ (a⁻¹) ^ (k + 1)) :
    AnalyticOnNhd ℝ (fun t => ∑' k : ℕ, (a - t) ^ k * c k) (Set.Ioo 0 (2 * a)) := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ := fun k =>
    ((-1 : ℝ) ^ k * c k) • ContinuousMultilinearMap.mkPiAlgebraFin ℝ k ℝ
  have hp_apply : ∀ k y, p k (fun _ => y) = (-1 : ℝ) ^ k * c k * y ^ k := by
    intro k y
    simp [p, ContinuousMultilinearMap.mkPiAlgebraFin_apply]
  have hp_norm : ∀ k, ‖p k‖ ≤ (a⁻¹) ^ (k + 1) := by
    intro k
    dsimp only [p]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (hc_bounds k).1]
    have hmk : ‖ContinuousMultilinearMap.mkPiAlgebraFin ℝ k ℝ‖ ≤ 1 :=
      (ContinuousMultilinearMap.norm_mkPiAlgebraFin_le (𝕜 := ℝ) (n := k) (A := ℝ)).trans (by simp)
    calc c k * ‖ContinuousMultilinearMap.mkPiAlgebraFin ℝ k ℝ‖
        ≤ c k * 1 := mul_le_mul_of_nonneg_left hmk (hc_bounds k).1
      _ = c k := mul_one _
      _ ≤ (a⁻¹) ^ (k + 1) := (hc_bounds k).2
  have hrad : ENNReal.ofReal a ≤ p.radius := by
    refine le_of_forall_lt_imp_le_of_dense fun r' hr' => ?_
    have hr'_ne : r' ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hr' le_top)
    have hr'_lt : r'.toReal < a := by
      have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hr'
      rwa [ENNReal.toReal_ofReal ha_pos.le] at this
    have hbound : ∀ k : ℕ, ‖p k‖ * r'.toReal ^ k ≤ 1 / a := by
      intro k
      calc ‖p k‖ * r'.toReal ^ k
          ≤ (a⁻¹) ^ (k + 1) * r'.toReal ^ k :=
            mul_le_mul_of_nonneg_right (hp_norm k) (pow_nonneg ENNReal.toReal_nonneg k)
        _ = (1 / a) * (r'.toReal / a) ^ k := by rw [pow_succ, div_pow, inv_pow]; ring
        _ ≤ (1 / a) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact pow_le_one₀ (div_nonneg ENNReal.toReal_nonneg ha_pos.le)
              ((div_le_one ha_pos).mpr hr'_lt.le)
        _ = 1 / a := mul_one _
    rw [← ENNReal.coe_toNNReal hr'_ne]
    exact p.le_radius_of_bound (1 / a) hbound
  have hfps : HasFPowerSeriesOnBall (fun t => ∑' k : ℕ, (a - t) ^ k * c k) p a (ENNReal.ofReal a) :=
    { r_le := hrad
      r_pos := ENNReal.ofReal_pos.mpr ha_pos
      hasSum := fun {x} hx => by
        have hx_abs : |x| < a := by
          rw [Metric.mem_eball, edist_dist, ENNReal.ofReal_lt_ofReal_iff ha_pos,
              Real.dist_eq, sub_zero] at hx
          exact hx
        have hsum_k : Summable (fun k : ℕ => (-1 : ℝ) ^ k * c k * x ^ k) := by
          refine Summable.of_norm_bounded (g := fun k => (1 / a) * (|x| / a) ^ k)
            ((summable_geometric_of_lt_one (by positivity) ((div_lt_one ha_pos).mpr hx_abs)).mul_left _)
            (fun k => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_nonneg (hc_bounds k).1, abs_pow]
          calc c k * |x| ^ k ≤ (a⁻¹) ^ (k + 1) * |x| ^ k :=
                mul_le_mul_of_nonneg_right (hc_bounds k).2 (pow_nonneg (abs_nonneg x) k)
            _ = (1 / a) * (|x| / a) ^ k := by rw [pow_succ, div_pow, inv_pow]; ring
        have hrew : (fun k : ℕ => p k (fun _ => x)) = (fun k : ℕ => (-x) ^ k * c k) := by
          ext k; rw [hp_apply k x, neg_eq_neg_one_mul, mul_pow]; ring
        have hM_eq : (∑' k : ℕ, (a - (a + x)) ^ k * c k) = ∑' k : ℕ, (-x) ^ k * c k := by
          congr 1; ext k; ring
        rw [hrew, hM_eq]
        refine (hsum_k.congr fun k => ?_).hasSum
        rw [neg_eq_neg_one_mul, mul_pow]; ring }
  have hsub : Set.Ioo (0 : ℝ) (2 * a) ⊆ Metric.eball a (ENNReal.ofReal a) := by
    intro t ht
    rw [Metric.mem_eball, edist_dist, ENNReal.ofReal_lt_ofReal_iff ha_pos, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact hfps.analyticOnNhd.mono hsub

/-- Main deterministic Moment-to-LogDet Convergence Theorem:
If `(1/n) ∑ λ_i^p → circMu r p` for all `p : ℕ`, then for EVERY `y > 0`,
`(1/(2n)) ∑ log(λ_i + y) → circRegPot r y`. -/
private lemma moment_to_logDet_tendsto {r y : ℝ} (hr : 0 ≤ r) (hy : 0 < y)
    (lam : ∀ n : ℕ, Fin n → ℝ) (hlam_nn : ∀ n i, 0 ≤ lam n i)
    (hmom : ∀ p : ℕ, Tendsto (fun n : ℕ => (1 / (n : ℝ)) * ∑ i : Fin n, (lam n i) ^ p)
      atTop (nhds (circMu r p))) :
    Tendsto (fun n : ℕ => (1 / (2 * (n : ℝ))) * ∑ i : Fin n, Real.log (lam n i + y))
      atTop (nhds (circRegPot r y)) := by
  let a : ℝ := max (32 * (r + 1)) (y + 1)
  have ha32 : 32 * (r + 1) ≤ a := le_max_left _ _
  have hya : y < a := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have ha_pos : 0 < a := by linarith
  have ha16 : 16 * (r + 1) < a := by linarith
  let c : ℕ → ℝ := fun k =>
    ∑' p : ℕ, (-1 : ℝ) ^ p * (Nat.choose (p + k) k : ℝ) * circMu r p / a ^ (p + k + 1)
  have hc_lim : ∀ k : ℕ,
      Tendsto (fun n : ℕ => (1 / (n : ℝ)) * ∑ i : Fin n, ((lam n i + a)⁻¹) ^ (k + 1))
        atTop (nhds (c k)) :=
    inv_pow_avg_tendsto hr ha32 lam hlam_nn hmom
  have hc_bounds : ∀ k : ℕ, 0 ≤ c k ∧ c k ≤ (a⁻¹) ^ (k + 1) := by
    intro k
    constructor
    · refine ge_of_tendsto (hc_lim k) ?_
      filter_upwards [eventually_ge_atTop 1] with n _
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by
        have := hlam_nn n i; positivity)
    · refine le_of_tendsto (hc_lim k) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hn)
      calc (1 / (n : ℝ)) * ∑ i : Fin n, ((lam n i + a)⁻¹) ^ (k + 1)
          ≤ (1 / (n : ℝ)) * ∑ _i : Fin n, (a⁻¹) ^ (k + 1) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
            exact pow_le_pow_left₀ (by have := hlam_nn n i; positivity)
              (inv_anti₀ ha_pos (by linarith [hlam_nn n i])) (k + 1)
        _ = (a⁻¹) ^ (k + 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hnR.ne']
  let L : ℝ → ℝ := fun t =>
    circRegPot r a - (1 / 2) * ∑' k : ℕ, ((a - t) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * c k
  let Mtilde : ℝ → ℝ := fun t => ∑' k : ℕ, (a - t) ^ k * c k
  -- Step 1: For every `t ∈ (0, a]`, `(1/(2n)) ∑ log(λ_i + t) → L t`
  have hL_lim : ∀ t : ℝ, 0 < t → t ≤ a →
      Tendsto (fun n : ℕ => (1 / (2 * (n : ℝ))) * ∑ i : Fin n, Real.log (lam n i + t))
        atTop (nhds (L t)) := by
    intro t ht hta
    let q : ℝ := 1 - t / a
    have hq0 : 0 ≤ q := by
      dsimp only [q]; rw [sub_nonneg, div_le_one ha_pos]; exact hta
    have hq1 : q < 1 := by
      dsimp only [q]; have : 0 < t / a := div_pos ht ha_pos; linarith
    have hterm_le : ∀ k : ℕ, ‖((a - t) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * c k‖ ≤ q * q ^ k := by
      intro k
      have h1 : 0 ≤ (a - t) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := div_nonneg (pow_nonneg (by linarith) _) (by positivity)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 (hc_bounds k).1)]
      have hK1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hck0 : 0 ≤ c k := (hc_bounds k).1
      have hck := (hc_bounds k).2
      calc ((a - t) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * c k
          ≤ ((a - t) ^ (k + 1) / 1) * (a⁻¹) ^ (k + 1) := by gcongr
        _ = ((a - t) / a) ^ (k + 1) := by rw [div_one, ← mul_pow, div_eq_mul_inv]
        _ = q * q ^ k := by
            have hqa : (a - t) / a = q := by dsimp only [q]; field_simp [ha_pos.ne']
            rw [hqa, pow_succ']
    have hsum_L : Summable (fun k : ℕ => ((a - t) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * c k) :=
      Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0 hq1).mul_left q) hterm_le
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htail_lim : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range K,
        ((a - t) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * c k)
        atTop (nhds (∑' k : ℕ, ((a - t) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * c k)) :=
      hsum_L.hasSum.tendsto_sum_nat
    have hq_lim : Tendsto (fun K : ℕ => (1 / 2) * (q ^ (K + 1) / (1 - q))) atTop (nhds 0) := by
      have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp (tendsto_add_atTop_nat 1)).div_const (1 - q)
      simpa using h.const_mul (1 / 2 : ℝ)
    obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp htail_lim) (ε / 2) (by linarith)
    obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.mp hq_lim) (ε / 4) (by linarith)
    let K : ℕ := max K₁ K₂
    have hK_tail : |∑ k ∈ Finset.range K, ((a - t) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * c k -
        ∑' k : ℕ, ((a - t) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * c k| < ε / 2 := by
      simpa [Real.dist_eq] using hK₁ K (le_max_left _ _)
    have hK_rem : (1 / 2) * (q ^ (K + 1) / (1 - q)) < ε / 4 := by
      have h := hK₂ K (le_max_right _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      exact h
    let approx : ℕ → ℝ := fun n =>
      (1 / (2 * (n : ℝ))) * ∑ i : Fin n, Real.log (lam n i + a) -
      (1 / 2) * ∑ k ∈ Finset.range K, ((a - t) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) *
        ((1 / (n : ℝ)) * ∑ i : Fin n, ((lam n i + a)⁻¹) ^ (k + 1))
    have happrox_lim : Tendsto approx atTop
        (nhds (circRegPot r a - (1 / 2) * ∑ k ∈ Finset.range K,
          ((a - t) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * c k)) := by
      refine (log_avg_tendsto_large hr ha16 lam hlam_nn hmom).sub ?_
      refine Tendsto.const_mul (1 / 2 : ℝ) ?_
      exact tendsto_finsetSum _ fun k _ => (hc_lim k).const_mul _
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp happrox_lim) (ε / 4) (by linarith)
    refine ⟨max N₁ 1, fun n hn => ?_⟩
    have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hn)
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have h1 := hN₁ n ((le_max_left _ _).trans hn)
    rw [Real.dist_eq] at h1 ⊢
    -- Bound `|(1/(2n)) ∑ log(λ_i + t) - approx n| ≤ (1/2) * q^(K+1)/(1 - q)`
    have hdiff_approx : |(1 / (2 * (n : ℝ))) * ∑ i : Fin n, Real.log (lam n i + t) - approx n| ≤
        (1 / 2) * (q ^ (K + 1) / (1 - q)) := by
      have hrew : approx n - (1 / (2 * (n : ℝ))) * ∑ i : Fin n, Real.log (lam n i + t) =
          (1 / (2 * (n : ℝ))) * ∑ i : Fin n,
            (-Real.log (1 - (a - t) / (lam n i + a)) -
              ∑ k ∈ Finset.range K, ((a - t) / (lam n i + a)) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
        dsimp only [approx]
        have hlog_eq : ∀ i : Fin n,
            Real.log (lam n i + a) - Real.log (lam n i + t) =
              -Real.log (1 - (a - t) / (lam n i + a)) := by
          intro i
          have hpa : 0 < lam n i + a := by linarith [hlam_nn n i]
          have hpt : 0 < lam n i + t := by linarith [hlam_nn n i]
          have hratio : 1 - (a - t) / (lam n i + a) = (lam n i + t) / (lam n i + a) := by
            field_simp [hpa.ne']; ring
          rw [hratio, Real.log_div hpt.ne' hpa.ne']; ring
        have hsum_k : (1 / 2) * ∑ k ∈ Finset.range K, ((a - t) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) *
            ((1 / (n : ℝ)) * ∑ i : Fin n, ((lam n i + a)⁻¹) ^ (k + 1)) =
            (1 / (2 * (n : ℝ))) * ∑ i : Fin n,
              ∑ k ∈ Finset.range K, ((a - t) / (lam n i + a)) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
          rw [div_pow, inv_pow]; ring
        rw [hsum_k]
        have hcomb : (1 / (2 * (n : ℝ))) * ∑ i : Fin n, Real.log (lam n i + a) -
            (1 / (2 * (n : ℝ))) * ∑ i : Fin n,
              (∑ k ∈ Finset.range K, ((a - t) / (lam n i + a)) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) -
            (1 / (2 * (n : ℝ))) * ∑ i : Fin n, Real.log (lam n i + t) =
            (1 / (2 * (n : ℝ))) * ∑ i : Fin n,
              ((Real.log (lam n i + a) - Real.log (lam n i + t)) -
                ∑ k ∈ Finset.range K, ((a - t) / (lam n i + a)) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
          rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          congr 1; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hcomb]
        congr 1; refine Finset.sum_congr rfl fun i _ => by rw [hlog_eq i]
      rw [abs_sub_comm, hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * (n : ℝ)))]
      have hterm_b : ∀ i : Fin n,
          0 ≤ -Real.log (1 - (a - t) / (lam n i + a)) -
            ∑ k ∈ Finset.range K, ((a - t) / (lam n i + a)) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) ∧
          -Real.log (1 - (a - t) / (lam n i + a)) -
            ∑ k ∈ Finset.range K, ((a - t) / (lam n i + a)) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) ≤
            q ^ (K + 1) / (1 - q) := by
        intro i
        have hu0 : 0 ≤ (a - t) / (lam n i + a) := div_nonneg (by linarith) (by linarith [hlam_nn n i])
        have huq : (a - t) / (lam n i + a) ≤ q := by
          have hqa : q = (a - t) / a := by dsimp only [q]; field_simp [ha_pos.ne']
          rw [hqa]
          exact div_le_div_of_nonneg_left (by linarith) ha_pos (by linarith [hlam_nn n i])
        exact neg_log_one_sub_remainder K hu0 huq hq1
      rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => (hterm_b i).1)]
      calc (1 / (2 * (n : ℝ))) * ∑ i : Fin n,
              (-Real.log (1 - (a - t) / (lam n i + a)) -
                ∑ k ∈ Finset.range K, ((a - t) / (lam n i + a)) ^ (k + 1) / ((k + 1 : ℕ) : ℝ))
          ≤ (1 / (2 * (n : ℝ))) * ∑ _i : Fin n, (q ^ (K + 1) / (1 - q)) := by
            gcongr with i _; exact (hterm_b i).2
        _ = (1 / 2) * (q ^ (K + 1) / (1 - q)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hnR.ne']
    have hL_diff : |(circRegPot r a - (1 / 2) * ∑ k ∈ Finset.range K,
        ((a - t) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * c k) - L t| < ε / 4 := by
      dsimp only [L]
      have hrew : circRegPot r a - (1 / 2) * ∑ k ∈ Finset.range K, ((a - t) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * c k -
          (circRegPot r a - (1 / 2) * ∑' k, ((a - t) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * c k) =
          -(1 / 2) * (∑ k ∈ Finset.range K, ((a - t) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * c k -
            ∑' k, ((a - t) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * c k) := by ring
      rw [hrew, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith
    have htri1 := abs_sub_le ((1 / (2 * (n : ℝ))) * ∑ i : Fin n, Real.log (lam n i + t)) (approx n) (L t)
    have htri2 := abs_sub_le (approx n) (circRegPot r a - (1 / 2) * ∑ k ∈ Finset.range K,
        ((a - t) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * c k) (L t)
    linarith
  -- Step 2 & 3: Derivative `L' = Mtilde / 2` and real analyticity of `Mtilde` on `(0, 2 * a)`
  have hL_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) (2 * a), HasDerivAt L (Mtilde t / 2) t :=
    hasDerivAt_potSeries ha_pos c hc_bounds
  have hM_analytic : AnalyticOnNhd ℝ Mtilde (Set.Ioo 0 (2 * a)) :=
    analyticOnNhd_stieltjesSeries ha_pos c hc_bounds
  -- Step 4: On `Set.Ioo (16 * (r + 1)) a`, `L t = circRegPot r t` hence `Mtilde t = stieltjesM r t`
  have hM_eq_open : ∀ t ∈ Set.Ioo (16 * (r + 1)) a, Mtilde t = stieltjesM r t := by
    intro t ht
    have hL_eq : Set.EqOn L (circRegPot r) (Set.Ioo (16 * (r + 1)) a) := by
      intro s hs
      have h1 := hL_lim s (by linarith [hs.1]) hs.2.le
      have h2 := log_avg_tendsto_large hr hs.1 lam hlam_nn hmom
      exact tendsto_nhds_unique h1 h2
    have hd1 : HasDerivAt L (Mtilde t / 2) t :=
      hL_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hd2 : HasDerivAt (circRegPot r) (stieltjesM r t / 2) t :=
      hasDerivAt_circRegPot hr (by linarith [ht.1])
    have hev : L =ᶠ[𝓝 t] circRegPot r :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) hL_eq
    have hd1' : HasDerivAt (circRegPot r) (Mtilde t / 2) t := hd1.congr_of_eventuallyEq hev.symm
    have heq := hd1'.unique hd2
    linarith
  -- Step 5: Identity theorem on `P(t) = t * Mtilde t * (1 + Mtilde t)^2 + r * Mtilde t - (1 + Mtilde t)`
  let P : ℝ → ℝ := fun t =>
    t * Mtilde t * (1 + Mtilde t) ^ 2 + r * Mtilde t - (1 + Mtilde t)
  have hP_analytic : AnalyticOnNhd ℝ P (Set.Ioo 0 (2 * a)) := by
    have hid : AnalyticOnNhd ℝ (fun t : ℝ => t) (Set.Ioo 0 (2 * a)) := analyticOnNhd_id
    have h1 : AnalyticOnNhd ℝ (fun _ : ℝ => (1 : ℝ)) (Set.Ioo 0 (2 * a)) := analyticOnNhd_const
    have hr_c : AnalyticOnNhd ℝ (fun _ : ℝ => r) (Set.Ioo 0 (2 * a)) := analyticOnNhd_const
    exact (((hid.mul hM_analytic).mul ((h1.add hM_analytic).pow 2)).add (hr_c.mul hM_analytic)).sub
      (h1.add hM_analytic)
  have hP_zero_Ioo : Set.EqOn P 0 (Set.Ioo 0 (2 * a)) := by
    let z₀ : ℝ := (16 * (r + 1) + a) / 2
    have hz₀_sub : z₀ ∈ Set.Ioo (16 * (r + 1)) a := ⟨by dsimp only [z₀]; linarith, by dsimp only [z₀]; linarith⟩
    have hz₀_mem : z₀ ∈ Set.Ioo (0 : ℝ) (2 * a) := ⟨by linarith [hz₀_sub.1], by linarith [hz₀_sub.2]⟩
    refine hP_analytic.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_Ioo hz₀_mem ?_
    refine Filter.Eventually.frequently ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hz₀_sub)] with t ht
    have hmt : Mtilde t = stieltjesM r t := hM_eq_open t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have heq := stieltjesM_eq hr ht_pos
    have hm1 : 0 < 1 + stieltjesM r t := by linarith [stieltjesM_pos hr ht_pos]
    dsimp only [P]
    rw [hmt]
    have hmul := congrArg (fun x => x * (1 + stieltjesM r t)) heq
    rw [add_mul, div_mul_cancel₀ _ hm1.ne', one_mul] at hmul
    nlinarith
  -- Step 6: On `(0, a]`, `Mtilde t = stieltjesM r t`, so `L y = circRegPot r y`
  have hM_eq_all : ∀ t ∈ Set.Ioc (0 : ℝ) a, Mtilde t = stieltjesM r t := by
    intro t ht
    have hP0 : P t = 0 := hP_zero_Ioo ⟨ht.1, by linarith [ht.2]⟩
    have hM_nn : 0 ≤ Mtilde t :=
      tsum_nonneg fun k => mul_nonneg (pow_nonneg (by linarith [ht.2]) k) (hc_bounds k).1
    have hM_pos : 0 < Mtilde t := by
      rcases eq_or_lt_of_le hM_nn with h0 | hpos
      · exfalso; dsimp only [P] at hP0; rw [← h0] at hP0; norm_num at hP0
      · exact hpos
    have hm1 : 0 < 1 + Mtilde t := by linarith
    refine stieltjesM_unique hr ht.1 hM_pos ?_
    dsimp only [P] at hP0
    have hmul : (t * Mtilde t * (1 + Mtilde t) + r * Mtilde t / (1 + Mtilde t)) * (1 + Mtilde t) =
        1 * (1 + Mtilde t) := by
      rw [add_mul, div_mul_cancel₀ _ hm1.ne', one_mul]; nlinarith
    exact mul_right_cancel₀ hm1.ne' hmul
  have hLy : L y = circRegPot r y := by
    have hLa : L a = circRegPot r a := by simp [L]
    have hderiv0 : ∀ t ∈ Set.Icc y a, HasDerivAt (fun s => L s - circRegPot r s) 0 t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hy ht.1
      have hd1 := hL_deriv t ⟨ht_pos, by linarith [ht.2]⟩
      have hd2 := hasDerivAt_circRegPot hr ht_pos
      have hm := hM_eq_all t ⟨ht_pos, ht.2⟩
      simpa [hm] using hd1.fun_sub hd2
    have hconst := (convex_Icc y a).is_const_of_fderivWithin_eq_zero
      (fun t ht => (hderiv0 t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [((hderiv0 t ht).hasDerivWithinAt.hasFDerivWithinAt).fderivWithin
          (uniqueDiffOn_Icc hya t ht)]
        simp) (Set.left_mem_Icc.mpr hya.le) (Set.right_mem_Icc.mpr hya.le)
    linarith
  rw [← hLy]
  exact hL_lim y hy hya.le

/-! ### Section 3: Non-crossing pair partitions & exact combinatorial moment identity -/

/-- Number of non-crossing pair partitions of a `List Bool` pairing opposite symbols. -/
private def ncPairCount : List Bool → ℕ
  | [] => 1
  | b :: rest =>
    ∑ j : Fin rest.length,
      if rest.get j ≠ b then
        ncPairCount (rest.take j.1) * ncPairCount (rest.drop (j.1 + 1))
      else 0
termination_by l => l.length
decreasing_by
  · simp only [List.length_take, List.length_cons]
    have := j.2; omega
  · simp only [List.length_drop, List.length_cons]
    have := j.2; omega

private lemma ncPairCount_nil : ncPairCount [] = 1 := by simp [ncPairCount]

private lemma ncPairCount_cons (b : Bool) (rest : List Bool) :
    ncPairCount (b :: rest) =
      ∑ j : Fin rest.length,
        if rest.get j ≠ b then
          ncPairCount (rest.take j.1) * ncPairCount (rest.drop (j.1 + 1))
        else 0 := by
  rw [ncPairCount]

/-- Alternating list of booleans of length `k` starting with `b`. -/
private def altSeq (b : Bool) : ℕ → List Bool
  | 0 => []
  | k + 1 => b :: altSeq (!b) k

private lemma altSeq_length (b : Bool) (k : ℕ) : (altSeq b k).length = k := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih => simp [altSeq, ih]

private lemma altSeq_get (b : Bool) : ∀ (k : ℕ) (j : Fin (altSeq b k).length),
    (altSeq b k).get j = if j.1 % 2 = 0 then b else !b := by
  intro k
  induction k generalizing b with
  | zero => intro j; exact Fin.elim0 j
  | succ k ih =>
    intro j
    cases j using Fin.cases with
    | zero => simp [altSeq]
    | succ m =>
      have h := ih (!b) ⟨m.1, by have := m.2; simp [altSeq_length] at this ⊢; exact this⟩
      simp only [altSeq, List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ] at h ⊢
      rw [h]
      by_cases hm : m.1 % 2 = 0
      · have hm1 : (m.1 + 1) % 2 ≠ 0 := by omega
        simp [hm, hm1]
      · have hm1 : (m.1 + 1) % 2 = 0 := by omega
        simp [hm, hm1]

private lemma altSeq_take (b : Bool) : ∀ (k i : ℕ), i ≤ k →
    (altSeq b k).take i = altSeq b i := by
  intro k
  induction k generalizing b with
  | zero => intro i hi; obtain rfl : i = 0 := Nat.le_zero.mp hi; rfl
  | succ k ih =>
    intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      simp only [altSeq, List.take_succ_cons]
      congr 1
      exact ih (!b) i (by omega)

private lemma altSeq_drop (b : Bool) : ∀ (k i : ℕ), i ≤ k →
    (altSeq b k).drop i = altSeq (if i % 2 = 0 then b else !b) (k - i) := by
  intro k
  induction k generalizing b with
  | zero => intro i hi; obtain rfl : i = 0 := Nat.le_zero.mp hi; rfl
  | succ k ih =>
    intro i hi
    cases i with
    | zero => simp [altSeq]
    | succ i =>
      simp only [altSeq, List.drop_succ_cons, Nat.succ_sub_succ_eq_sub]
      rw [ih (!b) i (by omega)]
      by_cases hi2 : i % 2 = 0
      · have : (i + 1) % 2 ≠ 0 := by omega
        simp [hi2, this]
      · have : (i + 1) % 2 = 0 := by omega
        simp [hi2, this]

/-- Product of `A` (`false`) and `Aᴴ` (`true`) along a `List Bool`. -/
private def matWord {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : List Bool → Matrix (Fin n) (Fin n) ℂ
  | [] => 1
  | b :: rest => (if b then Aᴴ else A) * matWord A rest

/-- Product of `(A - z • 1)` (`false`) and `(Aᴴ - star z • 1)` (`true`) along a `List Bool`. -/
private def evalProd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) : List Bool → Matrix (Fin n) (Fin n) ℂ
  | [] => 1
  | b :: rest => (if b then Aᴴ - star z • 1 else A - z • 1) * evalProd A z rest

private lemma evalProd_altSeq_two_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) (p : ℕ) :
    evalProd A z (altSeq true (2 * p)) = ((A - z • 1)ᴴ * (A - z • 1)) ^ p := by
  induction p with
  | zero => simp [altSeq, evalProd]
  | succ k ih =>
    have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h2, altSeq, altSeq, evalProd, evalProd, Bool.not_true, Bool.not_false, ih]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    have hconj : (A - z • 1)ᴴ = Aᴴ - star z • 1 := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    rw [hconj, pow_succ', Matrix.mul_assoc]

/-- Expansion of `evalProd A z w` into scalar-weighted `List Bool` monomials. -/
private def expandWord (z : ℂ) : List Bool → List (ℂ × List Bool)
  | [] => [(1, [])]
  | b :: rest =>
    (expandWord z rest).map (fun p => (p.1, b :: p.2)) ++
    (expandWord z rest).map (fun p => ((if b then -star z else -z) * p.1, p.2))

private lemma evalProd_eq_expandWord {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) (w : List Bool) :
    evalProd A z w = ((expandWord z w).map (fun p => p.1 • matWord A p.2)).sum := by
  induction w with
  | nil => simp [evalProd, expandWord, matWord]
  | cons b rest ih =>
    rw [evalProd, ih, expandWord, List.map_append, List.sum_append, List.map_map, List.map_map]
    have h1 : (if b then Aᴴ - star z • 1 else A - z • 1) =
        (if b then Aᴴ else A) + (if b then -star z else -z) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      cases b <;> simp [sub_eq_add_neg]
    rw [h1, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
    have hleft : (if b then Aᴴ else A) *
        ((expandWord z rest).map (fun p => p.1 • matWord A p.2)).sum =
        ((expandWord z rest).map ((fun p => p.1 • matWord A p.2) ∘ fun p => (p.1, b :: p.2))).sum := by
      induction (expandWord z rest) with
      | nil => simp
      | cons hd tl iht =>
        simp only [List.map_cons, List.sum_cons, Matrix.mul_add, Function.comp_apply] at iht ⊢
        rw [iht, Matrix.mul_smul, matWord]
    have hright : (if b then -star z else -z) •
        ((expandWord z rest).map (fun p => p.1 • matWord A p.2)).sum =
        ((expandWord z rest).map ((fun p => p.1 • matWord A p.2) ∘
          fun p => ((if b then -star z else -z) * p.1, p.2))).sum := by
      induction (expandWord z rest) with
      | nil => simp
      | cons hd tl iht =>
        simp only [List.map_cons, List.sum_cons, smul_add, Function.comp_apply] at iht ⊢
        rw [iht, smul_smul]
    rw [hleft, hright]

/-- Generalized splitting identity for `expandWord` against any pair of functions `F, G`. -/
private lemma sum_split_expandWord (z : ℂ) (b : Bool) (rest : List Bool) :
    ∀ (F G : List Bool → ℂ),
      ((expandWord z rest).map (fun p => p.1 *
        ∑ k : Fin p.2.length,
          if p.2.get k ≠ b then F (p.2.take k.1) * G (p.2.drop (k.1 + 1)) else 0)).sum =
      ∑ j : Fin rest.length,
        if rest.get j ≠ b then
          ((expandWord z (rest.take j.1)).map (fun p => p.1 * F p.2)).sum *
          ((expandWord z (rest.drop (j.1 + 1))).map (fun p => p.1 * G p.2)).sum
        else 0 := by
  induction rest with
  | nil =>
    intro F G
    simp [expandWord]
  | cons a tl ih =>
    intro F G
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero,
      List.take_zero, List.drop_succ_cons, List.drop_zero, Fin.val_succ, List.getElem_cons_succ,
      List.take_succ_cons]
    rw [show expandWord z (a :: tl) = (expandWord z tl).map (fun p => (p.1, a :: p.2)) ++
        (expandWord z tl).map (fun p => ((if a then -star z else -z) * p.1, p.2)) from rfl,
        List.map_append, List.sum_append, List.map_map, List.map_map]
    -- Second part: scalar `c_a` branch
    have h2 : ((expandWord z tl).map
        ((fun p : ℂ × List Bool => p.1 *
            ∑ k : Fin p.2.length,
              if p.2.get k ≠ b then F (p.2.take k.1) * G (p.2.drop (k.1 + 1)) else 0) ∘
          fun p => ((if a then -star z else -z) * p.1, p.2))).sum =
        ∑ m : Fin tl.length,
          if tl.get m ≠ b then
            ((if a then -star z else -z) *
              ((expandWord z (tl.take m.1)).map (fun p => p.1 * F p.2)).sum) *
            ((expandWord z (tl.drop (m.1 + 1))).map (fun p => p.1 * G p.2)).sum
          else 0 := by
      have hmul : ((expandWord z tl).map
          ((fun p : ℂ × List Bool => p.1 *
              ∑ k : Fin p.2.length,
                if p.2.get k ≠ b then F (p.2.take k.1) * G (p.2.drop (k.1 + 1)) else 0) ∘
            fun p => ((if a then -star z else -z) * p.1, p.2))).sum =
          (if a then -star z else -z) *
          ((expandWord z tl).map (fun p => p.1 *
            ∑ k : Fin p.2.length,
              if p.2.get k ≠ b then F (p.2.take k.1) * G (p.2.drop (k.1 + 1)) else 0)).sum := by
        induction (expandWord z tl) with
        | nil => simp
        | cons hd tll iht =>
          simp only [List.map_cons, List.sum_cons, Function.comp_apply, mul_add] at iht ⊢
          rw [iht]; ring
      rw [hmul, ih F G, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs <;> ring
    -- First part: `a :: p.2` branch splits into `k = 0` and `k = m.succ`
    have h1 : ((expandWord z tl).map
        ((fun p : ℂ × List Bool => p.1 *
            ∑ k : Fin p.2.length,
              if p.2.get k ≠ b then F (p.2.take k.1) * G (p.2.drop (k.1 + 1)) else 0) ∘
          fun p => (p.1, a :: p.2))).sum =
        (if a ≠ b then
          ((expandWord z []).map (fun p => p.1 * F p.2)).sum *
          ((expandWord z tl).map (fun p => p.1 * G p.2)).sum
        else 0) +
        ∑ m : Fin tl.length,
          if tl.get m ≠ b then
            ((expandWord z (tl.take m.1)).map (fun p => p.1 * F (a :: p.2))).sum *
            ((expandWord z (tl.drop (m.1 + 1))).map (fun p => p.1 * G p.2)).sum
          else 0 := by
      have hhead : ∀ hd : ℂ × List Bool,
          hd.1 * ∑ k : Fin (a :: hd.2).length,
            (if (a :: hd.2).get k ≠ b then F ((a :: hd.2).take k.1) * G ((a :: hd.2).drop (k.1 + 1)) else 0) =
          (if a ≠ b then F [] * (hd.1 * G hd.2) else 0) +
          hd.1 * ∑ k : Fin hd.2.length,
            (if hd.2.get k ≠ b then F (a :: hd.2.take k.1) * G (hd.2.drop (k.1 + 1)) else 0) := by
        intro hd
        simp only [List.length_cons]
        rw [Fin.sum_univ_succ]
        simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero,
          List.take_zero, List.drop_succ_cons, List.drop_zero, Fin.val_succ,
          List.getElem_cons_succ, List.take_succ_cons]
        by_cases hab : a ≠ b
        · simp only [if_pos hab]; ring
        · simp only [if_neg hab]; ring
      have hsplit_list : ∀ L : List (ℂ × List Bool),
          (L.map (fun p => p.1 *
            ∑ k : Fin (a :: p.2).length,
              if (a :: p.2).get k ≠ b then F ((a :: p.2).take k.1) * G ((a :: p.2).drop (k.1 + 1)) else 0)).sum =
          (if a ≠ b then F [] * (L.map (fun p => p.1 * G p.2)).sum else 0) +
          (L.map (fun p => p.1 *
            ∑ k : Fin p.2.length,
              if p.2.get k ≠ b then F (a :: p.2.take k.1) * G (p.2.drop (k.1 + 1)) else 0)).sum := by
        intro L
        induction L with
        | nil => simp
        | cons hd tll iht =>
          simp only [List.map_cons, List.sum_cons]
          rw [hhead hd, iht]
          by_cases hab : a ≠ b
          · simp only [if_pos hab]; ring
          · simp only [if_neg hab]; ring
      have h1' := hsplit_list (expandWord z tl)
      have hcomp_eq : ((expandWord z tl).map
          ((fun p : ℂ × List Bool => p.1 *
              ∑ k : Fin p.2.length,
                if p.2.get k ≠ b then F (p.2.take k.1) * G (p.2.drop (k.1 + 1)) else 0) ∘
            fun p => (p.1, a :: p.2))).sum =
          ((expandWord z tl).map (fun p => p.1 *
            ∑ k : Fin (a :: p.2).length,
              if (a :: p.2).get k ≠ b then F ((a :: p.2).take k.1) * G ((a :: p.2).drop (k.1 + 1)) else 0)).sum := rfl
      rw [hcomp_eq, h1', ih (fun u => F (a :: u)) G]
      simp [expandWord]
    simp only [List.get_eq_getElem] at h1 h2
    rw [h1, h2, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : tl[m.1] ≠ b
    · simp only [if_pos hm]
      rw [expandWord, List.map_append, List.sum_append, List.map_map, List.map_map, add_mul]
      congr 1
      have hsmul : ((expandWord z (tl.take m.1)).map
          ((fun p : ℂ × List Bool => p.1 * F p.2) ∘
            fun p => ((if a then -star z else -z) * p.1, p.2))).sum =
          (if a then -star z else -z) *
          ((expandWord z (tl.take m.1)).map (fun p => p.1 * F p.2)).sum := by
        induction (expandWord z (tl.take m.1)) with
        | nil => simp
        | cons hd tll iht =>
          simp only [List.map_cons, List.sum_cons, Function.comp_apply, mul_add] at iht ⊢
          rw [iht]; ring
      rw [hsmul]
    · simp only [if_neg hm, add_zero]

/-- Circular `*`-moment evaluation of a formal product of `(A - z I)` and `(Aᴴ - z̄ I)`. -/
private def circEval (z : ℂ) (w : List Bool) : ℂ :=
  ((expandWord z w).map (fun p => p.1 * (ncPairCount p.2 : ℂ))).sum

private lemma circEval_nil (z : ℂ) : circEval z [] = 1 := by
  simp [circEval, expandWord, ncPairCount_nil]

private lemma circEval_cons (z : ℂ) (b : Bool) (rest : List Bool) :
    circEval z (b :: rest) =
      (if b then -star z else -z) * circEval z rest +
      ∑ j : Fin rest.length,
        if rest.get j ≠ b then
          circEval z (rest.take j.1) * circEval z (rest.drop (j.1 + 1))
        else 0 := by
  unfold circEval
  rw [expandWord, List.map_append, List.sum_append, List.map_map, List.map_map]
  have hscalar : ((expandWord z rest).map
      ((fun p : ℂ × List Bool => p.1 * (ncPairCount p.2 : ℂ)) ∘
        fun p => ((if b then -star z else -z) * p.1, p.2))).sum =
      (if b then -star z else -z) *
        ((expandWord z rest).map (fun p => p.1 * (ncPairCount p.2 : ℂ))).sum := by
    induction (expandWord z rest) with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply, mul_add] at ih ⊢
      rw [ih]; ring
  rw [hscalar, add_comm]
  congr 1
  have hrew : ((expandWord z rest).map
      ((fun p : ℂ × List Bool => p.1 * (ncPairCount p.2 : ℂ)) ∘ fun p => (p.1, b :: p.2))).sum =
      ((expandWord z rest).map (fun p => p.1 *
        ∑ k : Fin p.2.length,
          if p.2.get k ≠ b then
            (ncPairCount (p.2.take k.1) : ℂ) * (ncPairCount (p.2.drop (k.1 + 1)) : ℂ)
          else 0)).sum := by
    congr 1
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, ncPairCount_cons, Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  rw [hrew]
  exact sum_split_expandWord z b rest (fun u => (ncPairCount u : ℂ)) (fun u => (ncPairCount u : ℂ))

/-- Exact recurrence matching `circEval z (altSeq b k)` with `circMu` and `circBeta`. -/
private lemma circEval_altSeq (z : ℂ) :
    ∀ k : ℕ,
      (∀ b : Bool, circEval z (altSeq b (2 * k)) = ((circMuBeta (‖z‖ ^ 2) k).1 : ℂ)) ∧
      (∀ b : Bool, circEval z (altSeq b (2 * k + 1)) =
        (if b then -star z else -z) * ((circMuBeta (‖z‖ ^ 2) k).2 : ℂ)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      constructor
      · intro b; simp [altSeq, circEval_nil, circMuBeta]
      · intro b
        simp only [altSeq, circEval_cons, circEval_nil, circMuBeta,
          List.length_nil, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Complex.ofReal_one,
          mul_one]
    | succ p =>
      -- Step 1: even case `2 * (p + 1) = (2 * p + 1) + 1`
      have heven : ∀ b : Bool, circEval z (altSeq b (2 * (p + 1))) =
          ((circMuBeta (‖z‖ ^ 2) (p + 1)).1 : ℂ) := by
        intro b
        have hlen : 2 * (p + 1) = (2 * p + 1) + 1 := by omega
        rw [hlen, altSeq, circEval_cons]
        have hfirst : (if b then -star z else -z) * circEval z (altSeq (!b) (2 * p + 1)) =
            ((‖z‖ ^ 2 : ℝ) : ℂ) * ((circMuBeta (‖z‖ ^ 2) p).2 : ℂ) := by
          rw [(ih p (Nat.lt_succ_self p)).2 (!b)]
          have hnorm : (if b then -star z else -z) * (if !b then -star z else -z) = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
            cases b
            · simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true, neg_mul_neg,
                Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
            · simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false, neg_mul_neg,
                Complex.star_def]
              rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          rw [← mul_assoc, hnorm]
        rw [hfirst]
        -- Compute the sum over `j : Fin (altSeq (!b) (2 * p + 1)).length`
        have hsum : (∑ j : Fin (altSeq (!b) (2 * p + 1)).length,
            if (altSeq (!b) (2 * p + 1)).get j ≠ b then
              circEval z ((altSeq (!b) (2 * p + 1)).take j.1) *
              circEval z ((altSeq (!b) (2 * p + 1)).drop (j.1 + 1))
            else 0) =
            ∑ q : Fin (p + 1),
              ((circMuBeta (‖z‖ ^ 2) q.1).1 : ℂ) * ((circMuBeta (‖z‖ ^ 2) (p - q.1)).1 : ℂ) := by
          -- Reindex `j` by `Fin (2 * p + 1)`
          have hL : (altSeq (!b) (2 * p + 1)).length = 2 * p + 1 := altSeq_length (!b) (2 * p + 1)
          let e : Fin (2 * p + 1) ≃ Fin (altSeq (!b) (2 * p + 1)).length := finCongr hL.symm
          rw [← Equiv.sum_comp e]
          -- Only even `j = 2 * q` contribute
          let f : Fin (2 * p + 1) → ℂ := fun j =>
            if (altSeq (!b) (2 * p + 1)).get (e j) ≠ b then
              circEval z ((altSeq (!b) (2 * p + 1)).take j.1) *
              circEval z ((altSeq (!b) (2 * p + 1)).drop (j.1 + 1))
            else 0
          change ∑ j : Fin (2 * p + 1), f j = _
          have hf_val : ∀ j : Fin (2 * p + 1), f j =
              if j.1 % 2 = 0 then
                ((circMuBeta (‖z‖ ^ 2) (j.1 / 2)).1 : ℂ) *
                ((circMuBeta (‖z‖ ^ 2) (p - j.1 / 2)).1 : ℂ)
              else 0 := by
            intro j
            dsimp only [f]
            have hget := altSeq_get (!b) (2 * p + 1) (e j)
            have hval : (e j).1 = j.1 := by simp [e]
            rw [hget, hval]
            by_cases hj : j.1 % 2 = 0
            · simp only [hj, ite_true, ne_eq, Bool.not_eq_self, not_false_eq_true]
              rw [altSeq_take (!b) (2 * p + 1) j.1 (by omega),
                  altSeq_drop (!b) (2 * p + 1) (j.1 + 1) (by omega)]
              have hq : j.1 = 2 * (j.1 / 2) := by omega
              have hr : 2 * p + 1 - (j.1 + 1) = 2 * (p - j.1 / 2) := by omega
              rw [hr]
              have ht1 : circEval z (altSeq (!b) j.1) = ((circMuBeta (‖z‖ ^ 2) (j.1 / 2)).1 : ℂ) := by
                conv_lhs => rw [hq]
                exact (ih (j.1 / 2) (by omega)).1 (!b)
              rw [ht1, (ih (p - j.1 / 2) (by omega)).1 _]
            · simp only [hj, ite_false, Bool.not_not, ne_eq, not_true_eq_false]
          simp_rw [hf_val]
          rw [← Finset.sum_filter]
          symm
          refine Finset.sum_nbij (fun q : Fin (p + 1) => (⟨2 * q.1, by omega⟩ : Fin (2 * p + 1))) ?_ ?_ ?_ ?_
          · intro q _
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          · intro q₁ _ q₂ _ h
            ext; have := congrArg Fin.val h; dsimp at this; omega
          · intro j hj
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact ⟨⟨j.1 / 2, by omega⟩, Finset.mem_univ _, by ext; dsimp; omega⟩
          · intro q _
            have hq : 2 * q.1 / 2 = q.1 := by omega
            simp [hq]
        rw [hsum]
        simp [circMuBeta]
      -- Step 2: odd case `2 * (p + 1) + 1`
      have hodd : ∀ b : Bool, circEval z (altSeq b (2 * (p + 1) + 1)) =
          (if b then -star z else -z) * ((circMuBeta (‖z‖ ^ 2) (p + 1)).2 : ℂ) := by
        intro b
        rw [altSeq, circEval_cons, heven (!b)]
        have hsum : (∑ j : Fin (altSeq (!b) (2 * (p + 1))).length,
            if (altSeq (!b) (2 * (p + 1))).get j ≠ b then
              circEval z ((altSeq (!b) (2 * (p + 1))).take j.1) *
              circEval z ((altSeq (!b) (2 * (p + 1))).drop (j.1 + 1))
            else 0) =
            (if b then -star z else -z) *
              ∑ q : Fin (p + 1),
                ((circMuBeta (‖z‖ ^ 2) q.1).1 : ℂ) * ((circMuBeta (‖z‖ ^ 2) (p - q.1)).2 : ℂ) := by
          have hL : (altSeq (!b) (2 * (p + 1))).length = 2 * (p + 1) := altSeq_length (!b) (2 * (p + 1))
          let e : Fin (2 * (p + 1)) ≃ Fin (altSeq (!b) (2 * (p + 1))).length := finCongr hL.symm
          rw [← Equiv.sum_comp e]
          let f : Fin (2 * (p + 1)) → ℂ := fun j =>
            if (altSeq (!b) (2 * (p + 1))).get (e j) ≠ b then
              circEval z ((altSeq (!b) (2 * (p + 1))).take j.1) *
              circEval z ((altSeq (!b) (2 * (p + 1))).drop (j.1 + 1))
            else 0
          change ∑ j : Fin (2 * (p + 1)), f j = _
          have hf_val : ∀ j : Fin (2 * (p + 1)), f j =
              if j.1 % 2 = 0 then
                (if b then -star z else -z) *
                (((circMuBeta (‖z‖ ^ 2) (j.1 / 2)).1 : ℂ) *
                 ((circMuBeta (‖z‖ ^ 2) (p - j.1 / 2)).2 : ℂ))
              else 0 := by
            intro j
            dsimp only [f]
            have hget := altSeq_get (!b) (2 * (p + 1)) (e j)
            have hval : (e j).1 = j.1 := by simp [e]
            rw [hget, hval]
            by_cases hj : j.1 % 2 = 0
            · simp only [hj, ite_true, ne_eq, Bool.not_eq_self, not_false_eq_true]
              rw [altSeq_take (!b) (2 * (p + 1)) j.1 (by omega),
                  altSeq_drop (!b) (2 * (p + 1)) (j.1 + 1) (by omega)]
              have hq : j.1 = 2 * (j.1 / 2) := by omega
              have hr : 2 * (p + 1) - (j.1 + 1) = 2 * (p - j.1 / 2) + 1 := by omega
              have hodd1 : (j.1 + 1) % 2 ≠ 0 := by omega
              rw [hr, if_neg hodd1, Bool.not_not]
              have ht1 : circEval z (altSeq (!b) j.1) = ((circMuBeta (‖z‖ ^ 2) (j.1 / 2)).1 : ℂ) := by
                conv_lhs => rw [hq]
                exact (ih (j.1 / 2) (by omega)).1 (!b)
              rw [ht1, (ih (p - j.1 / 2) (by omega)).2 b]
              ring
            · simp only [hj, ite_false, Bool.not_not, ne_eq, not_true_eq_false]
          simp_rw [hf_val]
          rw [← Finset.sum_filter, Finset.mul_sum]
          symm
          refine Finset.sum_nbij (fun q : Fin (p + 1) => (⟨2 * q.1, by omega⟩ : Fin (2 * (p + 1)))) ?_ ?_ ?_ ?_
          · intro q _
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · intro q₁ _ q₂ _ h
            ext; have := congrArg Fin.val h; dsimp at this; omega
          · intro j hj
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact ⟨⟨j.1 / 2, by omega⟩, Finset.mem_univ _, by ext; dsimp; omega⟩
          · intro q _
            have hq : 2 * q.1 / 2 = q.1 := by omega
            simp [hq]
        rw [hsum]
        simp only [circMuBeta, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul]
        ring
      exact ⟨heven, hodd⟩

/-! ### Section 5: Borel-Cantelli concentration, `L² → L^∞` truncation + SLLN, and assembly -/

/-- Real-valued normalized trace `(1/n) Re tr(M_n^w)` along a `*`-word `w : List Bool`. -/
private noncomputable def normWordTrace (x y : ℤ → ℝ) (n : ℕ) (w : List Bool) : ℝ :=
  (1 / (n : ℝ)) * ((matWord (scaledM x y n) w).trace).re

/-- `H1` (Mukherjee Theorem 3.1): Expected `*`-moment convergence of bounded i.i.d.
nonsymmetric Toeplitz–Hankel Schur–Hadamard products to a circular variable. -/
def H1 : Prop :=
  ∀ (Ω : Type) [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (x y : ℤ → Ω → ℝ) (B : ℝ),
    (∀ a, Measurable (x a)) → (∀ b, Measurable (y b)) →
    iIndepFun (fun i : ℤ ⊕ ℤ => Sum.elim x y i) volume →
    (∀ a b, IdentDistrib (x a) (x b) volume volume) →
    (∀ a b, IdentDistrib (y a) (y b) volume volume) →
    (∀ a ω, |x a ω| ≤ B) → (∀ b ω, |y b ω| ≤ B) →
    (∀ a, ∫ ω, x a ω = 0 ∧ ∫ ω, (x a ω) ^ 2 = 1) →
    (∀ b, ∫ ω, y b ω = 0 ∧ ∫ ω, (y b ω) ^ 2 = 1) →
    ∀ w : List Bool,
      Tendsto (fun n : ℕ => ∫ ω,
        (1 / (n : ℝ)) *
          (((w.map (fun (b : Bool) =>
            let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
              (((1 / Real.sqrt (n : ℝ)) *
                (x (((i : ℕ) + 1 : ℤ) - ((j : ℕ) + 1 : ℤ)) ω *
                 y (((i : ℕ) + 1 : ℤ) + ((j : ℕ) + 1 : ℤ)) ω) : ℝ) : ℂ)
            if b then Mᴴ else M)).prod).trace).re)
        atTop (nhds (Fintype.card { f : Fin w.length → Fin w.length //
          (∀ i, f (f i) = i) ∧ (∀ i, f i ≠ i) ∧ (∀ i, w.get (f i) ≠ w.get i) ∧
          (∀ i j, i < j → j < f i → i < f j ∧ f j < f i) } : ℝ))

/-- `H2` (Mukherjee Lemma 3.5): Fourth central moment bound `O(n^{-2})` for normalized
`*`-monomial traces of bounded i.i.d. nonsymmetric Toeplitz–Hankel Schur–Hadamard products. -/
def H2 : Prop :=
  ∀ (Ω : Type) [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (x y : ℤ → Ω → ℝ) (B : ℝ),
    (∀ a, Measurable (x a)) → (∀ b, Measurable (y b)) →
    iIndepFun (fun i : ℤ ⊕ ℤ => Sum.elim x y i) volume →
    (∀ a b, IdentDistrib (x a) (x b) volume volume) →
    (∀ a b, IdentDistrib (y a) (y b) volume volume) →
    (∀ a ω, |x a ω| ≤ B) → (∀ b ω, |y b ω| ≤ B) →
    (∀ a, ∫ ω, x a ω = 0 ∧ ∫ ω, (x a ω) ^ 2 = 1) →
    (∀ b, ∫ ω, y b ω = 0 ∧ ∫ ω, (y b ω) ^ 2 = 1) →
    ∀ w : List Bool,
      ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
        let T : Ω → ℝ := fun ω =>
          (1 / (n : ℝ)) *
            (((w.map (fun (b : Bool) =>
              let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
                (((1 / Real.sqrt (n : ℝ)) *
                  (x (((i : ℕ) + 1 : ℤ) - ((j : ℕ) + 1 : ℤ)) ω *
                   y (((i : ℕ) + 1 : ℤ) + ((j : ℕ) + 1 : ℤ)) ω) : ℝ) : ℂ)
              if b then Mᴴ else M)).prod).trace).re
        ∫ ω, (T ω - ∫ ω', T ω') ^ 4 ≤ C / (n : ℝ) ^ 2

section

private lemma matWord_eq_list_prod {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (w : List Bool) :
    (w.map (fun b => if b then Aᴴ else A)).prod = matWord A w := by
  induction w with
  | nil => rfl
  | cons b rest ih => simp [matWord, ih]

private abbrev NCMatch (w : List Bool) : Type :=
  { f : Fin w.length → Fin w.length //
    (∀ i, f (f i) = i) ∧ (∀ i, f i ≠ i) ∧ (∀ i, w.get (f i) ≠ w.get i) ∧
    (∀ i j, i < j → j < f i → i < f j ∧ f j < f i) }

private abbrev NCMatchSplit (b : Bool) (rest : List Bool) : Type :=
  Σ j : { j : Fin rest.length // rest.get j ≠ b },
    NCMatch (rest.take j.1.1) × NCMatch (rest.drop (j.1.1 + 1))

private def ncMatchToS (b : Bool) (rest : List Bool) (x : NCMatch (b :: rest)) :
    NCMatchSplit b rest :=
    let f : Fin (b :: rest).length → Fin (b :: rest).length := x.1
    have hf_inv : ∀ i, f (f i) = i := x.2.1
    have hf_ne : ∀ i, f i ≠ i := x.2.2.1
    have hf_opp : ∀ i, (b :: rest).get (f i) ≠ (b :: rest).get i := x.2.2.2.1
    have hf_nc : ∀ i k, i < k → k < f i → i < f k ∧ f k < f i := x.2.2.2.2
    let z0 : Fin (b :: rest).length := ⟨0, Nat.succ_pos _⟩
    have hz0 : z0.1 = 0 := rfl
    have hz0_pos : 0 < (f z0).1 := by
      have hne := hf_ne z0
      by_contra h0; push Not at h0
      exact hne (Fin.ext (by omega))
    let j : Fin rest.length := ⟨(f z0).1 - 1, by
      have h2 : (f z0).1 < rest.length + 1 := (f z0).2
      omega⟩
    have hj_eq : (f z0).1 = j.1 + 1 := by dsimp only [j]; omega
    have hj_opp : rest.get j ≠ b := by
      have h := hf_opp z0
      have hget0 : (b :: rest).get z0 = b := rfl
      have hget1 : (b :: rest).get (f z0) = rest.get j := by
        simp only [List.get_eq_getElem]
        have h1 : (b :: rest)[(f z0).1]'((f z0).2) = (b :: rest)[j.1 + 1]'(Nat.succ_lt_succ j.2) := by
          congr 1
        rw [h1, List.getElem_cons_succ]
      rwa [hget0, hget1] at h
    have hlen1 : (rest.take j.1).length = j.1 := by
      rw [List.length_take]; exact Nat.min_eq_left j.2.le
    have hlen2 : (rest.drop (j.1 + 1)).length = rest.length - (j.1 + 1) := List.length_drop
    let lift1 : Fin (rest.take j.1).length → Fin (b :: rest).length := fun u =>
      ⟨u.1 + 1, by
        have hu : u.1 < j.1 := lt_of_lt_of_eq u.2 hlen1
        have hj2 : j.1 < rest.length := j.2
        change u.1 + 1 < rest.length + 1; omega⟩
    have hclosed1 : ∀ u : Fin (rest.take j.1).length,
        0 < (f (lift1 u)).1 ∧ (f (lift1 u)).1 < j.1 + 1 := by
      intro u
      have hu : u.1 < j.1 := lt_of_lt_of_eq u.2 hlen1
      have hu1 : z0 < lift1 u := Fin.lt_def.mpr (by dsimp [lift1]; omega)
      have hu2 : lift1 u < f z0 := Fin.lt_def.mpr (by dsimp [lift1]; omega)
      have hnc := hf_nc z0 (lift1 u) hu1 hu2
      have h1 := Fin.lt_def.mp hnc.1
      have h2 := Fin.lt_def.mp hnc.2
      exact ⟨by omega, by omega⟩
    let f1 : Fin (rest.take j.1).length → Fin (rest.take j.1).length := fun u =>
      ⟨(f (lift1 u)).1 - 1, lt_of_lt_of_eq (by have := hclosed1 u; omega) hlen1.symm⟩
    have hf1_eq : ∀ u, lift1 (f1 u) = f (lift1 u) := fun u => by
      ext; dsimp only [lift1, f1]; have hcl := (hclosed1 u).1; dsimp only [lift1] at hcl; omega
    have hf1_props : (∀ u, f1 (f1 u) = u) ∧ (∀ u, f1 u ≠ u) ∧
        (∀ u, (rest.take j.1).get (f1 u) ≠ (rest.take j.1).get u) ∧
        (∀ u v, u < v → v < f1 u → u < f1 v ∧ f1 v < f1 u) := by
      refine ⟨fun u => ?_, fun u h => ?_, fun u => ?_, fun u v huv hvf => ?_⟩
      · ext; dsimp only [f1]; rw [hf1_eq u, hf_inv (lift1 u)]; dsimp [lift1]
      · exact hf_ne (lift1 u) (by rw [← hf1_eq u, h])
      · have h := hf_opp (lift1 u)
        rw [← hf1_eq u] at h
        have hget : ∀ x : Fin (rest.take j.1).length, (b :: rest).get (lift1 x) = (rest.take j.1).get x := by
          intro x; simp [lift1, List.get_eq_getElem]
        rwa [hget (f1 u), hget u] at h
      · have h1 : lift1 u < lift1 v := Fin.lt_def.mpr (by dsimp [lift1]; have := Fin.lt_def.mp huv; omega)
        have h2 : lift1 v < f (lift1 u) := by
          rw [← hf1_eq u]; exact Fin.lt_def.mpr (by dsimp [lift1]; have := Fin.lt_def.mp hvf; omega)
        have hnc := hf_nc (lift1 u) (lift1 v) h1 h2
        rw [← hf1_eq u, ← hf1_eq v] at hnc
        have hnc1 := Fin.lt_def.mp hnc.1
        have hnc2 := Fin.lt_def.mp hnc.2
        dsimp [lift1] at hnc1 hnc2
        exact ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
    let lift2 : Fin (rest.drop (j.1 + 1)).length → Fin (b :: rest).length := fun u =>
      ⟨u.1 + j.1 + 2, by
        have hu : u.1 < rest.length - (j.1 + 1) := lt_of_lt_of_eq u.2 hlen2
        change u.1 + j.1 + 2 < rest.length + 1; omega⟩
    have hclosed2 : ∀ u : Fin (rest.drop (j.1 + 1)).length, j.1 + 2 ≤ (f (lift2 u)).1 := by
      intro u
      by_contra hlt; push Not at hlt
      by_cases h0 : (f (lift2 u)).1 = 0
      · have heq : f (lift2 u) = z0 := Fin.ext (by omega)
        have := congrArg f heq
        rw [hf_inv] at this
        have hval := congrArg Fin.val this
        dsimp [lift2] at hval; omega
      · by_cases hj1 : (f (lift2 u)).1 = j.1 + 1
        · have heq : f (lift2 u) = f z0 := Fin.ext (by omega)
          have := congrArg f heq
          rw [hf_inv, hf_inv] at this
          have hval := congrArg Fin.val this
          dsimp [lift2] at hval; omega
        · have h1 : z0 < f (lift2 u) := Fin.lt_def.mpr (by omega)
          have h2 : f (lift2 u) < f z0 := Fin.lt_def.mpr (by omega)
          have hnc := hf_nc z0 (f (lift2 u)) h1 h2
          rw [hf_inv] at hnc
          have hval := Fin.lt_def.mp hnc.2
          dsimp [lift2] at hval; omega
    let f2 : Fin (rest.drop (j.1 + 1)).length → Fin (rest.drop (j.1 + 1)).length := fun u =>
      ⟨(f (lift2 u)).1 - (j.1 + 2), lt_of_lt_of_eq (by
        have hcl := hclosed2 u
        have h2 : (f (lift2 u)).1 < rest.length + 1 := (f (lift2 u)).2; omega) hlen2.symm⟩
    have hf2_eq : ∀ u, lift2 (f2 u) = f (lift2 u) := fun u => by
      ext; dsimp only [lift2, f2]; have hcl := hclosed2 u; dsimp only [lift2] at hcl; omega
    have hf2_props : (∀ u, f2 (f2 u) = u) ∧ (∀ u, f2 u ≠ u) ∧
        (∀ u, (rest.drop (j.1 + 1)).get (f2 u) ≠ (rest.drop (j.1 + 1)).get u) ∧
        (∀ u v, u < v → v < f2 u → u < f2 v ∧ f2 v < f2 u) := by
      refine ⟨fun u => ?_, fun u h => ?_, fun u => ?_, fun u v huv hvf => ?_⟩
      · ext; dsimp only [f2]; rw [hf2_eq u, hf_inv (lift2 u)]; dsimp [lift2]; omega
      · exact hf_ne (lift2 u) (by rw [← hf2_eq u, h])
      · have h := hf_opp (lift2 u)
        rw [← hf2_eq u] at h
        have hget : ∀ x : Fin (rest.drop (j.1 + 1)).length,
            (b :: rest).get (lift2 x) = (rest.drop (j.1 + 1)).get x := by
          intro x
          have hx : x.1 < rest.length - (j.1 + 1) := lt_of_lt_of_eq x.2 hlen2
          simp only [List.get_eq_getElem, List.getElem_drop, lift2]
          have h1 : (b :: rest)[x.1 + j.1 + 2]'(by change _ < rest.length + 1; omega) =
              (b :: rest)[(j.1 + 1 + x.1) + 1]'(by change _ < rest.length + 1; omega) := by
            congr 1; omega
          rw [h1, List.getElem_cons_succ]
        rwa [hget (f2 u), hget u] at h
      · have h1 : lift2 u < lift2 v := Fin.lt_def.mpr (by dsimp [lift2]; have := Fin.lt_def.mp huv; omega)
        have h2 : lift2 v < f (lift2 u) := by
          rw [← hf2_eq u]; exact Fin.lt_def.mpr (by dsimp [lift2]; have := Fin.lt_def.mp hvf; omega)
        have hnc := hf_nc (lift2 u) (lift2 v) h1 h2
        rw [← hf2_eq u, ← hf2_eq v] at hnc
        have hnc1 := Fin.lt_def.mp hnc.1
        have hnc2 := Fin.lt_def.mp hnc.2
        dsimp [lift2] at hnc1 hnc2
        exact ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
    ⟨⟨j, hj_opp⟩, ⟨f1, hf1_props⟩, ⟨f2, hf2_props⟩⟩

private def ncMatchFromS (b : Bool) (rest : List Bool) (s : NCMatchSplit b rest) :
    NCMatch (b :: rest) :=
    let j := s.1.1
    have hj_opp : rest.get j ≠ b := s.1.2
    let f1 : Fin (rest.take j.1).length → Fin (rest.take j.1).length := s.2.1.1
    have hf1_inv : ∀ i, f1 (f1 i) = i := s.2.1.2.1
    have hf1_ne : ∀ i, f1 i ≠ i := s.2.1.2.2.1
    have hf1_opp : ∀ i, (rest.take j.1).get (f1 i) ≠ (rest.take j.1).get i := s.2.1.2.2.2.1
    have hf1_nc : ∀ i k, i < k → k < f1 i → i < f1 k ∧ f1 k < f1 i := s.2.1.2.2.2.2
    let f2 : Fin (rest.drop (j.1 + 1)).length → Fin (rest.drop (j.1 + 1)).length := s.2.2.1
    have hf2_inv : ∀ i, f2 (f2 i) = i := s.2.2.2.1
    have hf2_ne : ∀ i, f2 i ≠ i := s.2.2.2.2.1
    have hf2_opp : ∀ i, (rest.drop (j.1 + 1)).get (f2 i) ≠ (rest.drop (j.1 + 1)).get i := s.2.2.2.2.2.1
    have hf2_nc : ∀ i k, i < k → k < f2 i → i < f2 k ∧ f2 k < f2 i := s.2.2.2.2.2.2
    have hlen1 : (rest.take j.1).length = j.1 := by
      rw [List.length_take]; exact Nat.min_eq_left j.2.le
    have hlen2 : (rest.drop (j.1 + 1)).length = rest.length - (j.1 + 1) := List.length_drop
    let f : Fin (b :: rest).length → Fin (b :: rest).length := fun k =>
      if h0 : k.1 = 0 then ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
      else if hj : k.1 = j.1 + 1 then ⟨0, Nat.succ_pos _⟩
      else if h1 : k.1 ≤ j.1 then
        let u : Fin (rest.take j.1).length := ⟨k.1 - 1, by rw [hlen1]; omega⟩
        ⟨(f1 u).1 + 1, by
          have hu : (f1 u).1 < j.1 := lt_of_lt_of_eq (f1 u).2 hlen1
          have hj2 : j.1 < rest.length := j.2
          change (f1 u).1 + 1 < rest.length + 1; omega⟩
      else
        let u : Fin (rest.drop (j.1 + 1)).length := ⟨k.1 - (j.1 + 2), by
          have hk2 : k.1 < rest.length + 1 := k.2
          rw [hlen2]; omega⟩
        ⟨(f2 u).1 + j.1 + 2, by
          have hu : (f2 u).1 < rest.length - (j.1 + 1) := lt_of_lt_of_eq (f2 u).2 hlen2
          change (f2 u).1 + j.1 + 2 < rest.length + 1; omega⟩
    have hf_inv : ∀ k, f (f k) = k := by
      intro k
      by_cases h0 : k.1 = 0
      · have hfk : f k = ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ := by dsimp only [f]; rw [dif_pos h0]
        rw [hfk]; dsimp only [f]
        have ha : ¬ (j.1 + 1 = 0) := by omega
        rw [dif_neg ha, dif_pos rfl]
        ext; dsimp; omega
      · by_cases hj : k.1 = j.1 + 1
        · have hfk : f k = ⟨0, Nat.succ_pos _⟩ := by dsimp only [f]; rw [dif_neg h0, dif_pos hj]
          rw [hfk]; dsimp only [f]; rw [dif_pos rfl]
          ext; dsimp; omega
        · by_cases h1 : k.1 ≤ j.1
          · let u : Fin (rest.take j.1).length := ⟨k.1 - 1, by rw [hlen1]; omega⟩
            have hlt : (f1 u).1 < j.1 := lt_of_lt_of_eq (f1 u).2 hlen1
            have hfk : f k = ⟨(f1 u).1 + 1, by have hj2 : j.1 < rest.length := j.2; change _ < rest.length + 1; omega⟩ := by
              dsimp only [f]; rw [dif_neg h0, dif_neg hj, dif_pos h1]
            rw [hfk]; dsimp only [f]
            have ha : ¬ ((f1 u).1 + 1 = 0) := by omega
            have hb : ¬ ((f1 u).1 + 1 = j.1 + 1) := by omega
            have hc : (f1 u).1 + 1 ≤ j.1 := by omega
            rw [dif_neg ha, dif_neg hb, dif_pos hc]
            ext; dsimp only
            have heq : (⟨(f1 u).1 + 1 - 1, lt_of_lt_of_eq (by omega) hlen1.symm⟩ :
                Fin (rest.take j.1).length) = f1 u := by ext; dsimp
            rw [heq, hf1_inv u]; dsimp [u]; omega
          · let u : Fin (rest.drop (j.1 + 1)).length := ⟨k.1 - (j.1 + 2), by
              have hk2 : k.1 < rest.length + 1 := k.2; rw [hlen2]; omega⟩
            have hlt : (f2 u).1 < rest.length - (j.1 + 1) := lt_of_lt_of_eq (f2 u).2 hlen2
            have hfk : f k = ⟨(f2 u).1 + j.1 + 2, by change _ < rest.length + 1; omega⟩ := by
              dsimp only [f]; rw [dif_neg h0, dif_neg hj, dif_neg h1]
            rw [hfk]; dsimp only [f]
            have ha : ¬ ((f2 u).1 + j.1 + 2 = 0) := by omega
            have hb : ¬ ((f2 u).1 + j.1 + 2 = j.1 + 1) := by omega
            have hc : ¬ ((f2 u).1 + j.1 + 2 ≤ j.1) := by omega
            rw [dif_neg ha, dif_neg hb, dif_neg hc]
            ext; dsimp only
            have heq : (⟨(f2 u).1 + j.1 + 2 - (j.1 + 2), lt_of_lt_of_eq (by omega) hlen2.symm⟩ :
                Fin (rest.drop (j.1 + 1)).length) = f2 u := by ext; dsimp; omega
            rw [heq, hf2_inv u]; dsimp [u]; omega
    have hf_ne : ∀ k, f k ≠ k := by
      intro k hk
      have hval := congrArg Fin.val hk
      dsimp only [f] at hval
      split_ifs at hval with h0 hj h1
      · dsimp at hval; omega
      · dsimp at hval; omega
      · dsimp at hval
        exact hf1_ne ⟨k.1 - 1, by rw [hlen1]; omega⟩ (Fin.ext (by dsimp; omega))
      · dsimp at hval
        exact hf2_ne ⟨k.1 - (j.1 + 2), by have hk2 : k.1 < rest.length + 1 := k.2; rw [hlen2]; omega⟩
          (Fin.ext (by dsimp; omega))
    have hf_opp : ∀ k, (b :: rest).get (f k) ≠ (b :: rest).get k := by
      intro k
      dsimp only [f]
      split_ifs with h0 hj h1
      · simp only [List.get_eq_getElem, h0, List.getElem_cons_zero, List.getElem_cons_succ]
        simpa [List.get_eq_getElem] using hj_opp
      · simp only [List.get_eq_getElem, hj, List.getElem_cons_zero, List.getElem_cons_succ]
        simpa [List.get_eq_getElem] using hj_opp.symm
      · let u : Fin (rest.take j.1).length := ⟨k.1 - 1, by rw [hlen1]; omega⟩
        have h := hf1_opp u
        simp only [List.get_eq_getElem, List.getElem_take] at h
        simp only [List.get_eq_getElem, List.getElem_cons_succ]
        have hr : (b :: rest)[k.1]'k.2 = rest[k.1 - 1]'(by have := j.2; omega) := by
          have h1' : (b :: rest)[k.1]'k.2 = (b :: rest)[(k.1 - 1) + 1]'(by have := j.2; change _ < rest.length + 1; omega) := by
            congr 1; omega
          rw [h1', List.getElem_cons_succ]
        rwa [hr]
      · let u : Fin (rest.drop (j.1 + 1)).length := ⟨k.1 - (j.1 + 2), by
          have hk2 : k.1 < rest.length + 1 := k.2; rw [hlen2]; omega⟩
        have h := hf2_opp u
        simp only [List.get_eq_getElem, List.getElem_drop] at h
        simp only [List.get_eq_getElem]
        have hu2 : (f2 u).1 < rest.length - (j.1 + 1) := lt_of_lt_of_eq (f2 u).2 hlen2
        have hk2 : k.1 < rest.length + 1 := k.2
        have hl : (b :: rest)[(f2 u).1 + j.1 + 2]'(by change _ < rest.length + 1; omega) =
            rest[j.1 + 1 + (f2 u).1]'(by omega) := by
          have h1' : (b :: rest)[(f2 u).1 + j.1 + 2]'(by change _ < rest.length + 1; omega) =
              (b :: rest)[(j.1 + 1 + (f2 u).1) + 1]'(by change _ < rest.length + 1; omega) := by
            congr 1; omega
          rw [h1', List.getElem_cons_succ]
        have hr : (b :: rest)[k.1]'k.2 = rest[j.1 + 1 + (k.1 - (j.1 + 2))]'(by omega) := by
          have h1' : (b :: rest)[k.1]'k.2 =
              (b :: rest)[(j.1 + 1 + (k.1 - (j.1 + 2))) + 1]'(by change _ < rest.length + 1; omega) := by
            congr 1; omega
          rw [h1', List.getElem_cons_succ]
        rwa [hl, hr]
    have hf_nc : ∀ k l, k < l → l < f k → k < f l ∧ f l < f k := by
      intro k l hkl hlf
      have hkl' : k.1 < l.1 := Fin.lt_def.mp hkl
      have hlf' : l.1 < (f k).1 := Fin.lt_def.mp hlf
      dsimp only [f] at hlf' ⊢
      split_ifs at hlf' with h0 hj h1
      · dsimp only at hlf'
        have hl0 : ¬ (l.1 = 0) := by omega
        have hlj : ¬ (l.1 = j.1 + 1) := by omega
        have hl1 : l.1 ≤ j.1 := by omega
        rw [dif_neg hl0, dif_neg hlj, dif_pos hl1, dif_pos h0]
        let ul : Fin (rest.take j.1).length := ⟨l.1 - 1, by rw [hlen1]; omega⟩
        have hlt : (f1 ul).1 < j.1 := lt_of_lt_of_eq (f1 ul).2 hlen1
        dsimp only [ul] at hlt
        exact ⟨Fin.lt_def.mpr (by dsimp only; omega), Fin.lt_def.mpr (by dsimp only; omega)⟩
      · dsimp only at hlf'; omega
      · dsimp only at hlf'
        let uk : Fin (rest.take j.1).length := ⟨k.1 - 1, by rw [hlen1]; omega⟩
        have hlt : (f1 uk).1 < j.1 := lt_of_lt_of_eq (f1 uk).2 hlen1
        dsimp only [uk] at hlt
        have hl0 : ¬ (l.1 = 0) := by omega
        have hlj : ¬ (l.1 = j.1 + 1) := by omega
        have hl1 : l.1 ≤ j.1 := by omega
        rw [dif_neg hl0, dif_neg hlj, dif_pos hl1, dif_neg h0, dif_neg hj, dif_pos h1]
        let ul : Fin (rest.take j.1).length := ⟨l.1 - 1, by rw [hlen1]; omega⟩
        have hnc := hf1_nc uk ul
          (Fin.lt_def.mpr (by dsimp only [uk, ul]; omega))
          (Fin.lt_def.mpr (by dsimp only [uk, ul]; omega))
        have hnc1 := Fin.lt_def.mp hnc.1
        have hnc2 := Fin.lt_def.mp hnc.2
        dsimp only [uk, ul] at hnc1 hnc2
        exact ⟨Fin.lt_def.mpr (by dsimp only; omega), Fin.lt_def.mpr (by dsimp only; omega)⟩
      · dsimp only at hlf'
        have hl0 : ¬ (l.1 = 0) := by omega
        have hlj : ¬ (l.1 = j.1 + 1) := by omega
        have hl1 : ¬ (l.1 ≤ j.1) := by omega
        rw [dif_neg hl0, dif_neg hlj, dif_neg hl1, dif_neg h0, dif_neg hj, dif_neg h1]
        let uk : Fin (rest.drop (j.1 + 1)).length := ⟨k.1 - (j.1 + 2), by
          have hk2 : k.1 < rest.length + 1 := k.2; rw [hlen2]; omega⟩
        let ul : Fin (rest.drop (j.1 + 1)).length := ⟨l.1 - (j.1 + 2), by
          have hl2 : l.1 < rest.length + 1 := l.2; rw [hlen2]; omega⟩
        have hnc := hf2_nc uk ul
          (Fin.lt_def.mpr (by dsimp only [uk, ul]; omega))
          (Fin.lt_def.mpr (by dsimp only [uk, ul]; omega))
        have hnc1 := Fin.lt_def.mp hnc.1
        have hnc2 := Fin.lt_def.mp hnc.2
        dsimp only [uk, ul] at hnc1 hnc2
        exact ⟨Fin.lt_def.mpr (by dsimp only; omega), Fin.lt_def.mpr (by dsimp only; omega)⟩
    ⟨f, hf_inv, hf_ne, hf_opp, hf_nc⟩

private lemma ncMatch_leftInv (b : Bool) (rest : List Bool) :
    Function.LeftInverse (ncMatchFromS b rest) (ncMatchToS b rest) := by
  rintro ⟨f, hf_inv, hf_ne, hf_opp, hf_nc⟩
  apply Subtype.ext
  funext k
  let z0 : Fin (b :: rest).length := ⟨0, Nat.succ_pos _⟩
  have hz0 : z0.1 = 0 := rfl
  have hz0_pos : 0 < (f z0).1 := by
    by_contra h0; push Not at h0
    exact hf_ne z0 (Fin.ext (by omega))
  dsimp only [ncMatchFromS, ncMatchToS, letFun]
  by_cases h0 : k.1 = 0
  · rw [dif_pos h0]
    ext; dsimp only [z0] at hz0_pos ⊢
    have hk : k = ⟨0, Nat.succ_pos _⟩ := Fin.ext h0
    rw [hk]; omega
  · by_cases hj : k.1 = (f z0).1 - 1 + 1
    · rw [dif_neg h0, dif_pos hj]
      ext; dsimp only [z0] at hj hz0_pos ⊢
      have hk : k = f ⟨0, Nat.succ_pos _⟩ := Fin.ext (by omega)
      rw [hk, hf_inv]
    · by_cases h1 : k.1 ≤ (f z0).1 - 1
      · rw [dif_neg h0, dif_neg hj, dif_pos h1]
        ext; dsimp only [z0] at h1 hz0_pos ⊢
        have harg : (⟨k.1 - 1 + 1, by have hk2 : k.1 < rest.length + 1 := k.2; change _ < rest.length + 1; omega⟩ :
            Fin (b :: rest).length) = k := Fin.ext (by dsimp only; omega)
        have hlt : 0 < (f k).1 := by
          have hnc := hf_nc ⟨0, Nat.succ_pos _⟩ k (Fin.lt_def.mpr (by dsimp only; omega))
            (Fin.lt_def.mpr (by omega))
          have h1' := Fin.lt_def.mp hnc.1; dsimp only at h1'; omega
        rw [harg]; omega
      · rw [dif_neg h0, dif_neg hj, dif_neg h1]
        ext; dsimp only [z0] at hj h1 hz0_pos ⊢
        have harg : (⟨k.1 - ((f ⟨0, Nat.succ_pos _⟩).1 - 1 + 2) + ((f ⟨0, Nat.succ_pos _⟩).1 - 1) + 2,
            by have hk2 : k.1 < rest.length + 1 := k.2; change _ < rest.length + 1; omega⟩ :
            Fin (b :: rest).length) = k := Fin.ext (by dsimp only; omega)
        have hge : (f ⟨0, Nat.succ_pos _⟩).1 - 1 + 2 ≤ (f k).1 := by
          by_contra hlt; push Not at hlt
          by_cases hf0 : (f k).1 = 0
          · have := congrArg f (Fin.ext hf0 : f k = ⟨0, Nat.succ_pos _⟩)
            rw [hf_inv] at this; have := congrArg Fin.val this; omega
          · by_cases hfj : (f k).1 = (f ⟨0, Nat.succ_pos _⟩).1
            · have := congrArg f (Fin.ext hfj : f k = f ⟨0, Nat.succ_pos _⟩)
              rw [hf_inv, hf_inv] at this; have := congrArg Fin.val this; dsimp only at this; omega
            · have hnc := hf_nc ⟨0, Nat.succ_pos _⟩ (f k) (Fin.lt_def.mpr (by dsimp only; omega))
                (Fin.lt_def.mpr (by omega))
              rw [hf_inv] at hnc; have := Fin.lt_def.mp hnc.2; omega
        rw [harg]; omega

private lemma ncMatch_rightInv (b : Bool) (rest : List Bool) :
    Function.RightInverse (ncMatchFromS b rest) (ncMatchToS b rest) := by
  rintro ⟨⟨j, hj_opp⟩, ⟨f1, hf1⟩, ⟨f2, hf2⟩⟩
  have hlen1 : (rest.take j.1).length = j.1 := by
    rw [List.length_take]; exact Nat.min_eq_left j.2.le
  have hj_eq : (ncMatchToS b rest (ncMatchFromS b rest ⟨⟨j, hj_opp⟩, ⟨f1, hf1⟩, ⟨f2, hf2⟩⟩)).1 =
      ⟨j, hj_opp⟩ := by
    ext; dsimp only [ncMatchToS, ncMatchFromS, letFun]; simp only [dif_pos trivial]; omega
  refine Sigma.ext hj_eq ?_
  dsimp only [ncMatchToS, ncMatchFromS, letFun]
  simp only [dif_pos trivial]
  refine heq_of_eq ?_
  refine Prod.ext (Subtype.ext (funext fun u => ?_)) (Subtype.ext (funext fun u => ?_))
  · ext; dsimp only
    have hu_lt : u.1 < j.1 := lt_of_lt_of_eq u.2 hlen1
    have h1 : ¬ (u.1 + 1 = 0) := by omega
    have h2 : ¬ (u.1 + 1 = j.1 + 1) := by omega
    have h3 : u.1 + 1 ≤ j.1 := by omega
    rw [dif_neg h1, dif_neg h2, dif_pos h3, Fin.val_mk]
    have hfeq : ∀ p : u.1 + 1 - 1 < (rest.take j.1).length,
        (f1 ⟨u.1 + 1 - 1, p⟩).1 = (f1 u).1 :=
      fun p => congrArg (fun v => (f1 v).1) (Fin.ext (by dsimp only; omega))
    rw [hfeq]; omega
  · ext; dsimp only
    have h1 : ¬ (u.1 + (j.1 + 1 - 1) + 2 = 0) := by omega
    have h2 : ¬ (u.1 + (j.1 + 1 - 1) + 2 = j.1 + 1) := by omega
    have h3 : ¬ (u.1 + (j.1 + 1 - 1) + 2 ≤ j.1) := by omega
    rw [dif_neg h1, dif_neg h2, dif_neg h3, Fin.val_mk]
    refine (show ∀ x : ℕ, x = (f2 u).1 → x + j.1 + 2 - (j.1 + 1 - 1 + 2) = (f2 u).1 by intro x hx; omega) _ ?_
    exact congrArg (fun v => (f2 v).1) (Fin.ext (by dsimp only; omega))

private lemma card_ncMatch_eq_ncPairCount : ∀ w : List Bool,
    Fintype.card { f : Fin w.length → Fin w.length //
      (∀ i, f (f i) = i) ∧ (∀ i, f i ≠ i) ∧ (∀ i, w.get (f i) ≠ w.get i) ∧
      (∀ i j, i < j → j < f i → i < f j ∧ f j < f i) } = ncPairCount w := by
  classical
  intro w
  suffices h : ∀ m : ℕ, ∀ u : List Bool, u.length = m → Fintype.card (NCMatch u) = ncPairCount u by
    simpa [NCMatch] using h w.length w rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro u hu
    cases u with
    | nil =>
      rw [ncPairCount_nil]
      have huniq : Unique (NCMatch []) :=
        { default := ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
          uniq := fun x => Subtype.ext (funext fun i => i.elim0) }
      exact Fintype.card_unique
    | cons b rest =>
      rw [ncPairCount_cons]
      let e : NCMatch (b :: rest) ≃ NCMatchSplit b rest :=
        ⟨ncMatchToS b rest, ncMatchFromS b rest, ncMatch_leftInv b rest, ncMatch_rightInv b rest⟩
      rw [Fintype.card_congr e]
      dsimp only [NCMatchSplit]
      rw [Fintype.card_sigma]
      have hterm : ∀ j : { j : Fin rest.length // rest.get j ≠ b },
          Fintype.card (NCMatch (rest.take j.1.1) × NCMatch (rest.drop (j.1.1 + 1))) =
          ncPairCount (rest.take j.1.1) * ncPairCount (rest.drop (j.1.1 + 1)) := by
        intro j
        rw [Fintype.card_prod]
        have hlt1 : (rest.take j.1.1).length < m := by
          rw [List.length_take]; simp only [List.length_cons] at hu; have := j.1.2; omega
        have hlt2 : (rest.drop (j.1.1 + 1)).length < m := by
          rw [List.length_drop]; simp only [List.length_cons] at hu; have := j.1.2; omega
        rw [ih _ hlt1 _ rfl, ih _ hlt2 _ rfl]
      simp_rw [hterm]
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype (Finset.univ.filter fun j : Fin rest.length => rest.get j ≠ b)
        (fun j => by simp) (fun j : Fin rest.length =>
          ncPairCount (rest.take j.1) * ncPairCount (rest.drop (j.1 + 1)))).symm

private lemma matWord_im_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j, (A i j).im = 0) (w : List Bool) :
    ∀ i j, (matWord A w i j).im = 0 := by
  induction w with
  | nil =>
    intro i j
    by_cases hij : i = j <;> simp [matWord, Matrix.one_apply, hij]
  | cons b rest ih =>
    intro i j
    simp only [matWord, Matrix.mul_apply, Complex.im_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hb : ((if b then Aᴴ else A) i k).im = 0 := by
      cases b
      · exact hA i k
      · simp [Matrix.conjTranspose_apply, hA k i]
    rw [Complex.mul_im, hb, ih k j]
    ring

private lemma matWord_scaledM_trace_im_zero (x y : ℤ → ℝ) (n : ℕ) (w : List Bool) :
    ((matWord (scaledM x y n) w).trace).im = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  exact matWord_im_zero (fun a b => by simp [scaledM]) w i i

private lemma measurable_matWord_entry {Ω : Type} [MeasureSpace Ω]
    {x y : ℤ → Ω → ℝ} (hmx : ∀ a, Measurable (x a)) (hmy : ∀ b, Measurable (y b))
    (n : ℕ) (w : List Bool) :
    ∀ i j : Fin n, Measurable (fun ω => matWord (scaledM (fun a => x a ω) (fun b => y b ω) n) w i j) := by
  have hmA : ∀ i j : Fin n, Measurable (fun ω => scaledM (fun a => x a ω) (fun b => y b ω) n i j) := by
    intro i j
    unfold scaledM
    exact Complex.continuous_ofReal.measurable.comp
      (measurable_const.mul ((hmx _).mul (hmy _)))
  induction w with
  | nil =>
    intro i j; simp only [matWord]; exact measurable_const
  | cons b rest ih =>
    intro i j
    simp only [matWord, Matrix.mul_apply]
    refine Finset.measurable_sum Finset.univ fun k _ => ?_
    have hmb : Measurable (fun ω => (if b then (scaledM (fun a => x a ω) (fun b => y b ω) n)ᴴ
        else scaledM (fun a => x a ω) (fun b => y b ω) n) i k) := by
      cases b
      · exact hmA i k
      · simpa [Matrix.conjTranspose_apply, Function.comp_def] using Complex.continuous_conj.measurable.comp (hmA k i)
    exact hmb.mul (ih k j)

private lemma measurable_normWordTrace {Ω : Type} [MeasureSpace Ω]
    {x y : ℤ → Ω → ℝ} (hmx : ∀ a, Measurable (x a)) (hmy : ∀ b, Measurable (y b))
    (n : ℕ) (w : List Bool) :
    Measurable (fun ω => normWordTrace (fun a => x a ω) (fun b => y b ω) n w) := by
  unfold normWordTrace
  refine measurable_const.mul (Complex.continuous_re.measurable.comp ?_)
  simp only [Matrix.trace, Matrix.diag_apply]
  exact Finset.measurable_sum Finset.univ fun i _ => measurable_matWord_entry hmx hmy n w i i

private lemma bounded_matWord_entry {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ i j, ‖A i j‖ ≤ M) (w : List Bool) :
    ∀ i j, ‖matWord A w i j‖ ≤ ((n : ℝ) * M) ^ w.length := by
  induction w with
  | nil =>
    intro i j
    by_cases hij : i = j <;> simp [matWord, Matrix.one_apply, hij]
  | cons b rest ih =>
    intro i j
    simp only [matWord, Matrix.mul_apply, List.length_cons, pow_succ']
    calc ‖∑ k : Fin n, (if b then Aᴴ else A) i k * matWord A rest k j‖
        ≤ ∑ k : Fin n, ‖(if b then Aᴴ else A) i k * matWord A rest k j‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin n, M * ((n : ℝ) * M) ^ rest.length := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul]
          have hb : ‖(if b then Aᴴ else A) i k‖ ≤ M := by
            cases b
            · exact hA i k
            · simpa [Matrix.conjTranspose_apply] using hA k i
          exact mul_le_mul hb (ih k j) (norm_nonneg _) hM
      _ = (n : ℝ) * M * ((n : ℝ) * M) ^ rest.length := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma integrable_normWordTrace_pow4 {Ω : Type} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    {x y : ℤ → Ω → ℝ} {B : ℝ}
    (hmx : ∀ a, Measurable (x a)) (hmy : ∀ b, Measurable (y b))
    (hbx : ∀ a ω, |x a ω| ≤ B) (hby : ∀ b ω, |y b ω| ≤ B)
    (n : ℕ) (w : List Bool) (c : ℝ) :
    Integrable (fun ω => (normWordTrace (fun a => x a ω) (fun b => y b ω) n w - c) ^ 4) volume := by
  let B' : ℝ := max B 0
  have hB : 0 ≤ B' := le_max_right B 0
  let M : ℝ := (1 / Real.sqrt n) * (B' * B')
  have hM : 0 ≤ M := by positivity
  have hbd : ∀ ω, |normWordTrace (fun a => x a ω) (fun b => y b ω) n w| ≤
      ((n : ℝ) * M) ^ w.length := by
    intro ω
    unfold normWordTrace
    have hA : ∀ i j : Fin n, ‖scaledM (fun a => x a ω) (fun b => y b ω) n i j‖ ≤ M := by
      intro i j
      simp only [scaledM, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt n)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul ((hbx _ ω).trans (le_max_left B 0)) ((hby _ ω).trans (le_max_left B 0)) (abs_nonneg _) hB)
        (by positivity)
    have htr : |((matWord (scaledM (fun a => x a ω) (fun b => y b ω) n) w).trace).re| ≤
        (n : ℝ) * ((n : ℝ) * M) ^ w.length := by
      calc |((matWord (scaledM (fun a => x a ω) (fun b => y b ω) n) w).trace).re|
          ≤ ‖(matWord (scaledM (fun a => x a ω) (fun b => y b ω) n) w).trace‖ :=
            Complex.abs_re_le_norm _
        _ ≤ ∑ i : Fin n, ‖matWord (scaledM (fun a => x a ω) (fun b => y b ω) n) w i i‖ := by
            simp only [Matrix.trace, Matrix.diag_apply]; exact norm_sum_le _ _
        _ ≤ ∑ _i : Fin n, ((n : ℝ) * M) ^ w.length :=
            Finset.sum_le_sum fun i _ => bounded_matWord_entry hM hA w i i
        _ = (n : ℝ) * ((n : ℝ) * M) ^ w.length := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))]
    by_cases hn : n = 0
    · subst hn; simp
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      calc (1 / (n : ℝ)) * |((matWord (scaledM (fun a => x a ω) (fun b => y b ω) n) w).trace).re|
          ≤ (1 / (n : ℝ)) * ((n : ℝ) * ((n : ℝ) * M) ^ w.length) :=
            mul_le_mul_of_nonneg_left htr (by positivity)
        _ = ((n : ℝ) * M) ^ w.length := by field_simp [hn_pos.ne']
  refine Integrable.of_bound
    (((measurable_normWordTrace hmx hmy n w).sub measurable_const).pow_const 4).aestronglyMeasurable
    ((((n : ℝ) * M) ^ w.length + |c|) ^ 4) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  have h1 : |normWordTrace (fun a => x a ω) (fun b => y b ω) n w - c| ≤
      ((n : ℝ) * M) ^ w.length + |c| :=
    (abs_sub _ _).trans (add_le_add (hbd ω) le_rfl)
  exact pow_le_pow_left₀ (abs_nonneg _) h1 4

/-- Borel-Cantelli upgrade from `H1` (expectation) + `H2` (fourth moment `O(n^{-2})`)
to almost sure `*`-convergence for all words `w : List Bool`. -/
private lemma ae_word_trace_tendsto_of_H1_H2 {Ω : Type} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    (h1 : H1) (h2 : H2)
    {x y : ℤ → Ω → ℝ} {B : ℝ}
    (hmx : ∀ a, Measurable (x a)) (hmy : ∀ b, Measurable (y b))
    (hind : iIndepFun (fun i : ℤ ⊕ ℤ => Sum.elim x y i) volume)
    (hidx : ∀ a b, IdentDistrib (x a) (x b) volume volume)
    (hidy : ∀ a b, IdentDistrib (y a) (y b) volume volume)
    (hbx : ∀ a ω, |x a ω| ≤ B) (hby : ∀ b ω, |y b ω| ≤ B)
    (hmomx : ∀ a, ∫ ω, x a ω = 0 ∧ ∫ ω, (x a ω) ^ 2 = 1)
    (hmomy : ∀ b, ∫ ω, y b ω = 0 ∧ ∫ ω, (y b ω) ^ 2 = 1) :
    ∀ᵐ ω, ∀ w : List Bool,
      Tendsto (fun n : ℕ => normWordTrace (fun a => x a ω) (fun b => y b ω) n w)
        atTop (nhds (ncPairCount w : ℝ)) := by
  rw [ae_all_iff]
  intro w
  have hexp0 := h1 Ω x y B hmx hmy hind hidx hidy hbx hby hmomx hmomy w
  have hexp : Tendsto (fun n : ℕ => ∫ ω, normWordTrace (fun a => x a ω) (fun b => y b ω) n w)
      atTop (nhds (ncPairCount w : ℝ)) := by
    rw [← card_ncMatch_eq_ncPairCount w]
    refine hexp0.congr fun n => ?_
    congr 1; ext ω
    have hM : (Matrix.of fun i j : Fin n =>
        (((1 / Real.sqrt (n : ℝ)) *
          (x (((i : ℕ) + 1 : ℤ) - ((j : ℕ) + 1 : ℤ)) ω *
           y (((i : ℕ) + 1 : ℤ) + ((j : ℕ) + 1 : ℤ)) ω) : ℝ) : ℂ)) =
        scaledM (fun a => x a ω) (fun b => y b ω) n := by ext i j; rfl
    unfold normWordTrace
    simp only [hM]
    rw [matWord_eq_list_prod]
  obtain ⟨C, hC0⟩ := h2 Ω x y B hmx hmy hind hidx hidy hbx hby hmomx hmomy w
  have hC : ∀ n : ℕ, 1 ≤ n →
      ∫ ω, (normWordTrace (fun a => x a ω) (fun b => y b ω) n w -
        ∫ ω', normWordTrace (fun a => x a ω') (fun b => y b ω') n w) ^ 4 ≤
        C / (n : ℝ) ^ 2 := by
    intro n hn
    have h := hC0 n hn
    have hT : ∀ ω, (1 / (n : ℝ)) *
        (((w.map (fun (b : Bool) =>
          let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
            (((1 / Real.sqrt (n : ℝ)) *
              (x (((i : ℕ) + 1 : ℤ) - ((j : ℕ) + 1 : ℤ)) ω *
               y (((i : ℕ) + 1 : ℤ) + ((j : ℕ) + 1 : ℤ)) ω) : ℝ) : ℂ)
          if b then Mᴴ else M)).prod).trace).re =
        normWordTrace (fun a => x a ω) (fun b => y b ω) n w := fun ω => by
      have hM : (Matrix.of fun i j : Fin n =>
          (((1 / Real.sqrt (n : ℝ)) *
            (x (((i : ℕ) + 1 : ℤ) - ((j : ℕ) + 1 : ℤ)) ω *
             y (((i : ℕ) + 1 : ℤ) + ((j : ℕ) + 1 : ℤ)) ω) : ℝ) : ℂ)) =
          scaledM (fun a => x a ω) (fun b => y b ω) n := by ext i j; rfl
      unfold normWordTrace
      simp only [hM]
      rw [matWord_eq_list_prod]
    simpa only [hT] using h
  let μn : ℕ → ℝ := fun n => ∫ ω, normWordTrace (fun a => x a ω) (fun b => y b ω) n w
  let f : ℕ → Ω → ℝ := fun n ω => normWordTrace (fun a => x a ω) (fun b => y b ω) n w - μn n
  have hfm : ∀ n, Measurable (f n) := fun n => (measurable_normWordTrace hmx hmy n w).sub measurable_const
  have hlint_lt : (∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal ((f (n + 1) ω) ^ 4)) < ⊤ := by
    rw [lintegral_tsum (fun n => (((hfm (n + 1)).pow_const 4).ennreal_ofReal).aemeasurable)]
    have hle : ∀ n : ℕ, ∫⁻ ω, ENNReal.ofReal ((f (n + 1) ω) ^ 4) ≤
        ENNReal.ofReal (max C 0 / (((n + 1 : ℕ) : ℝ) ^ 2)) := by
      intro n
      have hint := integrable_normWordTrace_pow4 hmx hmy hbx hby (n + 1) w (μn (n + 1))
      rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω => by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      exact (hC (n + 1) (Nat.succ_pos n)).trans
        (div_le_div_of_nonneg_right (le_max_left C 0) (by positivity))
    have hsum_real : Summable (fun n : ℕ => max C 0 / (((n + 1 : ℕ) : ℝ) ^ 2)) := by
      have h2 : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := by
        simp [Real.summable_nat_pow_inv]
      have h3 := (h2.comp_injective Nat.succ_injective).mul_left (max C 0)
      simpa [div_eq_mul_inv] using h3
    calc ∑' n : ℕ, ∫⁻ ω, ENNReal.ofReal ((f (n + 1) ω) ^ 4)
        ≤ ∑' n : ℕ, ENNReal.ofReal (max C 0 / (((n + 1 : ℕ) : ℝ) ^ 2)) := ENNReal.tsum_le_tsum hle
      _ = ENNReal.ofReal (∑' n : ℕ, max C 0 / (((n + 1 : ℕ) : ℝ) ^ 2)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum_real).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hae_fin : ∀ᵐ ω, (∑' n : ℕ, ENNReal.ofReal ((f (n + 1) ω) ^ 4)) < ⊤ :=
    ae_lt_top (Measurable.tsum fun n => ((hfm (n + 1)).pow_const 4).ennreal_ofReal) hlint_lt.ne
  filter_upwards [hae_fin] with ω hω
  have hsum_f4 : Summable (fun n : ℕ => (f (n + 1) ω) ^ 4) := by
    have hto := ENNReal.summable_toReal hω.ne
    exact hto.congr fun n => ENNReal.toReal_ofReal (by positivity)
  have hpow4_0 : Tendsto (fun n : ℕ => (f (n + 1) ω) ^ 4) atTop (nhds 0) :=
    hsum_f4.tendsto_atTop_zero
  have hf_shift : Tendsto (fun n : ℕ => f (n + 1) ω) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop] at hpow4_0 ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hpow4_0 (ε ^ 4) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    rw [Real.dist_eq, sub_zero]
    by_contra hge; push Not at hge
    have h4 : ε ^ 4 ≤ |f (n + 1) ω| ^ 4 := pow_le_pow_left₀ hε.le hge 4
    have habs4 : |f (n + 1) ω| ^ 4 = (f (n + 1) ω) ^ 4 := by
      rw [← abs_pow, abs_of_nonneg (by positivity)]
    linarith
  have hf0 : Tendsto (fun n : ℕ => f n ω) atTop (nhds 0) :=
    (tendsto_add_atTop_iff_nat 1).mp hf_shift
  have hadd := hf0.add hexp
  simpa [f, μn, sub_add_cancel] using hadd

/-- Pointwise transfer: if `normWordTrace x y n w → ncPairCount w` for all `w : List Bool`,
then for EVERY `z : ℂ` and EVERY `y > 0`, the regularized log-determinant converges to `circRegPot (‖z‖²) y`. -/
private lemma regLogDet_tendsto_of_word_traces {x y : ℤ → ℝ}
    (hword : ∀ w : List Bool, Tendsto (fun n : ℕ => normWordTrace x y n w) atTop (nhds (ncPairCount w : ℝ)))
    (z : ℂ) {ηsq : ℝ} (hη : 0 < ηsq) :
    Tendsto (fun n : ℕ =>
        (1 / (2 * (n : ℝ))) * Real.log ((((scaledM x y n - z • 1)ᴴ * (scaledM x y n - z • 1) +
          (ηsq : ℂ) • 1).det).re))
      atTop (nhds (circRegPot (‖z‖ ^ 2) ηsq)) := by
  -- Step 1: Complex normalized word traces converge to `(ncPairCount w : ℂ)`
  have hwordC : ∀ w : List Bool,
      Tendsto (fun n : ℕ => ((1 / (n : ℝ)) : ℂ) * (matWord (scaledM x y n) w).trace)
        atTop (nhds (ncPairCount w : ℂ)) := by
    intro w
    have h1 := (Complex.continuous_ofReal.tendsto (ncPairCount w : ℝ)).comp (hword w)
    refine h1.congr fun n => ?_
    simp only [Function.comp_apply, normWordTrace, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_natCast]
    congr 1
    exact Complex.ext (by simp) (by simp [matWord_scaledM_trace_im_zero])
  -- Step 2: Eigenvalue moments `(1/n) ∑ λ_i^p → circMu (‖z‖²) p`
  let lam : ∀ n : ℕ, Fin n → ℝ := fun n =>
    (isHermitian_conjTranspose_mul_self (scaledM x y n - z • 1)).eigenvalues
  have hlam_nn : ∀ n i, 0 ≤ lam n i := fun n i =>
    eigenvalues_conjTranspose_mul_self_nonneg (scaledM x y n - z • 1) i
  have hmom : ∀ p : ℕ, Tendsto (fun n : ℕ => (1 / (n : ℝ)) * ∑ i : Fin n, (lam n i) ^ p)
      atTop (nhds (circMu (‖z‖ ^ 2) p)) := by
    intro p
    have hexp_lim : Tendsto (fun n : ℕ =>
        ((1 / (n : ℝ)) : ℂ) * (((scaledM x y n - z • 1)ᴴ * (scaledM x y n - z • 1)) ^ p).trace)
        atTop (nhds (circEval z (altSeq true (2 * p)))) := by
      have hrew : ∀ n : ℕ,
          ((1 / (n : ℝ)) : ℂ) * (((scaledM x y n - z • 1)ᴴ * (scaledM x y n - z • 1)) ^ p).trace =
          ((expandWord z (altSeq true (2 * p))).map
            (fun q => q.1 * (((1 / (n : ℝ)) : ℂ) * (matWord (scaledM x y n) q.2).trace))).sum := by
        intro n
        rw [← evalProd_altSeq_two_mul, evalProd_eq_expandWord]
        have htrace_list : ∀ L : List (ℂ × List Bool),
            ((1 / (n : ℝ)) : ℂ) * ((L.map (fun q => q.1 • matWord (scaledM x y n) q.2)).sum).trace =
            (L.map (fun q => q.1 * (((1 / (n : ℝ)) : ℂ) * (matWord (scaledM x y n) q.2).trace))).sum := by
          intro L
          induction L with
          | nil => simp
          | cons hd tl ih =>
            simp only [List.map_cons, List.sum_cons, Matrix.trace_add, Matrix.trace_smul,
              smul_eq_mul, mul_add] at ih ⊢
            rw [← ih]; ring
        exact htrace_list _
      simp_rw [hrew]
      unfold circEval
      -- Tendsto of finite list sum
      have hlist_tendsto : ∀ L : List (ℂ × List Bool),
          Tendsto (fun n : ℕ => (L.map (fun q => q.1 * (((1 / (n : ℝ)) : ℂ) * (matWord (scaledM x y n) q.2).trace))).sum)
            atTop (nhds ((L.map (fun q => q.1 * (ncPairCount q.2 : ℂ))).sum)) := by
        intro L
        induction L with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons]
          exact ((hwordC hd.2).const_mul hd.1).add ih
      exact hlist_tendsto _
    have hre := (Complex.continuous_re.tendsto _).comp hexp_lim
    have heq_mu : (circEval z (altSeq true (2 * p))).re = circMu (‖z‖ ^ 2) p := by
      rw [(circEval_altSeq z p).1 true, Complex.ofReal_re]
      rfl
    rw [heq_mu] at hre
    refine hre.congr fun n => ?_
    have h1n : (1 : ℂ) / ((n : ℝ) : ℂ) = (((1 / (n : ℝ) : ℝ)) : ℂ) := by push_cast; rfl
    rw [Function.comp_apply, h1n, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, trace_pow_conjTranspose_mul_self]
  -- Step 3: Apply deterministic `moment_to_logDet_tendsto`
  have hdet_lim := moment_to_logDet_tendsto (sq_nonneg ‖z‖) hη lam hlam_nn hmom
  refine hdet_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [regMat_det_re_eq_prod]
  rw [Real.log_prod fun i _ => (add_pos_of_nonneg_of_pos (hlam_nn n i) hη).ne']

/-- Truncation function at level `L`. -/
private noncomputable def truncFun (L : ℕ) (t : ℝ) : ℝ :=
  if |t| ≤ (L : ℝ) then t else 0

private lemma measurable_truncFun (L : ℕ) : Measurable (truncFun L) := by
  unfold truncFun
  exact Measurable.ite (measurableSet_le measurable_abs measurable_const) measurable_id measurable_const

private lemma abs_truncFun_le (L : ℕ) (t : ℝ) : |truncFun L t| ≤ (L : ℝ) := by
  unfold truncFun
  split_ifs with h
  · exact h
  · simp

private lemma abs_truncFun_le_abs (L : ℕ) (t : ℝ) : |truncFun L t| ≤ |t| := by
  unfold truncFun
  split_ifs
  · exact le_rfl
  · simp

/-- `L²` truncation convergence for a single `MemLp 2` variable with mean `0` and variance `1`. -/
private lemma trunc_stats_tendsto {Ω : Type} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    {X : Ω → ℝ} (hXm : Measurable X) (hX2 : MemLp X 2 volume)
    (hXmean : ∫ ω, X ω = 0) (hXvar : ∫ ω, (X ω) ^ 2 = 1) :
    Tendsto (fun L : ℕ => ∫ ω, truncFun L (X ω)) atTop (nhds 0) ∧
    Tendsto (fun L : ℕ => ∫ ω, (truncFun L (X ω)) ^ 2) atTop (nhds 1) := by
  have hX1 : Integrable X volume := hX2.integrable one_le_two
  have hXsq : Integrable (fun ω => (X ω) ^ 2) volume := hX2.integrable_sq
  constructor
  · rw [← hXmean]
    refine tendsto_integral_of_dominated_convergence (fun ω => |X ω|)
      (fun L => ((measurable_truncFun L).comp hXm).aestronglyMeasurable) hX1.abs
      (fun L => ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using abs_truncFun_le_abs L (X ω))
      (ae_of_all _ fun ω => ?_)
    refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |X ω|) fun L hL => ?_
    unfold truncFun
    rw [if_pos ((Nat.le_ceil |X ω|).trans (Nat.cast_le.mpr hL))]
  · rw [← hXvar]
    refine tendsto_integral_of_dominated_convergence (fun ω => (X ω) ^ 2)
      (fun L => (((measurable_truncFun L).comp hXm).pow_const 2).aestronglyMeasurable) hXsq
      (fun L => ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (truncFun L (X ω)), ← sq_abs (X ω)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncFun_le_abs L (X ω)) 2)
      (ae_of_all _ fun ω => ?_)
    refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |X ω|) fun L hL => ?_
    unfold truncFun
    rw [if_pos ((Nat.le_ceil |X ω|).trans (Nat.cast_le.mpr hL))]

/-- Deterministic double-counting inequality for nonnegative Toeplitz–Hankel product sums. -/
private lemma double_sum_toeplitz_hankel_le {n : ℕ} (hn1 : 1 ≤ n) {a b : ℤ → ℝ} {MA MB : ℝ}
    (ha_nn : ∀ k, 0 ≤ a k) (hb_nn : ∀ k, 0 ≤ b k) (hMA : 0 ≤ MA) (_hMB : 0 ≤ MB)
    (h1 : (∑ k ∈ Finset.range n, a (k : ℤ)) / (n : ℝ) ≤ MA)
    (h2 : (∑ k ∈ Finset.range n, a (-((k : ℤ) + 1))) / (n : ℝ) ≤ MA)
    (h3 : (∑ k ∈ Finset.range (2 * n), b ((k : ℤ) + 2)) / ((2 * n : ℕ) : ℝ) ≤ MB) :
    (1 / ((n : ℝ) ^ 2)) * ∑ i : Fin n, ∑ j : Fin n,
      a (((i : ℕ) + 1 : ℤ) - ((j : ℕ) + 1 : ℤ)) *
      b (((i : ℕ) + 1 : ℤ) + ((j : ℕ) + 1 : ℤ)) ≤ 4 * MA * MB := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hn1)
  let SA : Finset ℤ := (Finset.range n).image (fun k : ℕ => (k : ℤ)) ∪
    (Finset.range n).image (fun k : ℕ => -((k : ℤ) + 1))
  let SB : Finset ℤ := (Finset.range (2 * n)).image (fun k : ℕ => (k : ℤ) + 2)
  let φ : Fin n × Fin n → ℤ × ℤ := fun ij =>
    (((ij.1 : ℕ) + 1 : ℤ) - ((ij.2 : ℕ) + 1 : ℤ), ((ij.1 : ℕ) + 1 : ℤ) + ((ij.2 : ℕ) + 1 : ℤ))
  have hinj : Function.Injective φ := by
    intro u v huv
    have hfst : ((u.1 : ℕ) + 1 : ℤ) - ((u.2 : ℕ) + 1 : ℤ) =
        ((v.1 : ℕ) + 1 : ℤ) - ((v.2 : ℕ) + 1 : ℤ) := congrArg Prod.fst huv
    have hsnd : ((u.1 : ℕ) + 1 : ℤ) + ((u.2 : ℕ) + 1 : ℤ) =
        ((v.1 : ℕ) + 1 : ℤ) + ((v.2 : ℕ) + 1 : ℤ) := congrArg Prod.snd huv
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hsub : (Finset.univ : Finset (Fin n × Fin n)).image φ ⊆ SA ×ˢ SB := by
    intro ab hab
    rcases Finset.mem_image.mp hab with ⟨⟨i, j⟩, _, rfl⟩
    dsimp only [φ]
    rw [Finset.mem_product]
    constructor
    · rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      by_cases hij : j.1 ≤ i.1
      · left; exact ⟨i.1 - j.1, Finset.mem_range.mpr (by omega), by omega⟩
      · right; exact ⟨j.1 - i.1 - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · rw [Finset.mem_image]
      exact ⟨i.1 + j.1, Finset.mem_range.mpr (by omega), by omega⟩
  have hdouble : ∑ i : Fin n, ∑ j : Fin n,
      a (((i : ℕ) + 1 : ℤ) - ((j : ℕ) + 1 : ℤ)) *
      b (((i : ℕ) + 1 : ℤ) + ((j : ℕ) + 1 : ℤ)) ≤
      (∑ x ∈ SA, a x) * (∑ y ∈ SB, b y) := by
    have hprod_sum : (∑ x ∈ SA, a x) * (∑ y ∈ SB, b y) =
        ∑ xy ∈ SA ×ˢ SB, a xy.1 * b xy.2 := by
      rw [Finset.sum_mul, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
    rw [hprod_sum, ← Fintype.sum_prod_type']
    calc ∑ ij : Fin n × Fin n, a (φ ij).1 * b (φ ij).2
        = ∑ xy ∈ (Finset.univ : Finset (Fin n × Fin n)).image φ, a xy.1 * b xy.2 :=
          (Finset.sum_image (f := fun xy : ℤ × ℤ => a xy.1 * b xy.2) (fun u _ v _ h => hinj h)).symm
      _ ≤ ∑ xy ∈ SA ×ˢ SB, a xy.1 * b xy.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun xy _ _ => mul_nonneg (ha_nn _) (hb_nn _)
  have hSA_le : ∑ x ∈ SA, a x ≤ 2 * (n : ℝ) * MA := by
    have h1' : ∑ k ∈ Finset.range n, a (k : ℤ) ≤ (n : ℝ) * MA := by
      have := (div_le_iff₀ hn_pos).mp h1; linarith
    have h2' : ∑ k ∈ Finset.range n, a (-((k : ℤ) + 1)) ≤ (n : ℝ) * MA := by
      have := (div_le_iff₀ hn_pos).mp h2; linarith
    have hdisj : Disjoint ((Finset.range n).image (fun k : ℕ => (k : ℤ)))
        ((Finset.range n).image (fun k : ℕ => -((k : ℤ) + 1))) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨k1, _, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨k2, _, h⟩
      omega
    calc ∑ x ∈ SA, a x
        = (∑ x ∈ (Finset.range n).image (fun k : ℕ => (k : ℤ)), a x) +
          (∑ x ∈ (Finset.range n).image (fun k : ℕ => -((k : ℤ) + 1)), a x) :=
          Finset.sum_union hdisj
      _ = (∑ k ∈ Finset.range n, a (k : ℤ)) + (∑ k ∈ Finset.range n, a (-((k : ℤ) + 1))) := by
          rw [Finset.sum_image (fun _ _ _ _ h => by omega),
              Finset.sum_image (fun _ _ _ _ h => by omega)]
      _ ≤ 2 * (n : ℝ) * MA := by linarith
  have hSB_le : ∑ y ∈ SB, b y ≤ 2 * (n : ℝ) * MB := by
    have h2n : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by positivity
    have h3' : ∑ k ∈ Finset.range (2 * n), b ((k : ℤ) + 2) ≤ ((2 * n : ℕ) : ℝ) * MB := by
      have := (div_le_iff₀ h2n).mp h3; linarith
    rw [Finset.sum_image (fun _ _ _ _ h => by omega)]
    simpa [Nat.cast_mul] using h3'
  have hSB_nn : 0 ≤ ∑ y ∈ SB, b y := Finset.sum_nonneg fun y _ => hb_nn y
  calc (1 / ((n : ℝ) ^ 2)) * ∑ i : Fin n, ∑ j : Fin n,
          a (((i : ℕ) + 1 : ℤ) - ((j : ℕ) + 1 : ℤ)) *
          b (((i : ℕ) + 1 : ℤ) + ((j : ℕ) + 1 : ℤ))
      ≤ (1 / ((n : ℝ) ^ 2)) * ((∑ x ∈ SA, a x) * (∑ y ∈ SB, b y)) :=
        mul_le_mul_of_nonneg_left hdouble (by positivity)
    _ ≤ (1 / ((n : ℝ) ^ 2)) * ((2 * (n : ℝ) * MA) * (2 * (n : ℝ) * MB)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hSA_le hSB_le hSB_nn (by positivity)) (by positivity)
    _ = 4 * MA * MB := by field_simp [hn_pos.ne']; ring

/-- Strong Law of Large Numbers along an injective index map `idx : ℕ → ℤ`. -/
private lemma slln_indexed_ev {Ω : Type} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    {A : ℤ → Ω → ℝ}
    (idx : ℕ → ℤ) (hidx_inj : Function.Injective idx)
    (hA_int : Integrable (A 0) volume)
    (hA_ind : Pairwise (Function.onFun (fun f g => IndepFun f g volume) A))
    (hA_id : ∀ a, IdentDistrib (A a) (A 0) volume volume) :
    ∀ᵐ ω, Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, A (idx k) ω) / (n : ℝ))
      atTop (nhds (∫ ω', A 0 ω')) := by
  have hs := ProbabilityTheory.strong_law_ae_real (fun k : ℕ => A (idx k))
    ((hA_id (idx 0)).integrable_iff.mpr hA_int)
    (fun i j hij => hA_ind (fun heq => hij (hidx_inj heq)))
    (fun k => (hA_id (idx k)).trans (hA_id (idx 0)).symm)
  rwa [(hA_id (idx 0)).integral_eq] at hs

/-- Strong Law of Large Numbers bound on the normalized Toeplitz–Hankel product sum
`(1/n^2) ∑_{i,j < n} A_{i-j} B_{i+j+2}` for nonnegative i.i.d. `L¹` sequences `A, B`. -/
private lemma slln_toeplitz_hankel_prod {Ω : Type} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    {A B : ℤ → Ω → ℝ} {η : ℝ} (hη : 0 < η)
    (hA_nn : ∀ a ω, 0 ≤ A a ω) (hB_nn : ∀ b ω, 0 ≤ B b ω)
    (hA_int : Integrable (A 0) volume) (hB_int : Integrable (B 0) volume)
    (hA_ind : Pairwise (Function.onFun (fun f g => IndepFun f g volume) A))
    (hB_ind : Pairwise (Function.onFun (fun f g => IndepFun f g volume) B))
    (hA_id : ∀ a, IdentDistrib (A a) (A 0) volume volume)
    (hB_id : ∀ b, IdentDistrib (B b) (B 0) volume volume) :
    ∀ᵐ ω, ∀ᶠ n : ℕ in atTop,
      (1 / ((n : ℝ) ^ 2)) * ∑ i : Fin n, ∑ j : Fin n,
        A (((i : ℕ) + 1 : ℤ) - ((j : ℕ) + 1 : ℤ)) ω *
        B (((i : ℕ) + 1 : ℤ) + ((j : ℕ) + 1 : ℤ)) ω ≤
      4 * ((∫ ω', A 0 ω') + η) * ((∫ ω', B 0 ω') + η) := by
  have hslln_Apos := slln_indexed_ev (fun k : ℕ => (k : ℤ)) (fun _ _ h => by dsimp only at h; omega) hA_int hA_ind hA_id
  have hslln_Aneg := slln_indexed_ev (fun k : ℕ => -((k : ℤ) + 1)) (fun _ _ h => by dsimp only at h; omega) hA_int hA_ind hA_id
  have hslln_B := slln_indexed_ev (fun k : ℕ => (k : ℤ) + 2) (fun _ _ h => by dsimp only at h; omega) hB_int hB_ind hB_id
  let mA : ℝ := ∫ ω', A 0 ω'
  let mB : ℝ := ∫ ω', B 0 ω'
  have hA_mean_nn : 0 ≤ mA := integral_nonneg fun ω' => hA_nn 0 ω'
  have hB_mean_nn : 0 ≤ mB := integral_nonneg fun ω' => hB_nn 0 ω'
  have h2_atTop : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
  filter_upwards [hslln_Apos, hslln_Aneg, hslln_B] with ω hAp hAn hB
  have hB2 : Tendsto (fun n : ℕ => (∑ k ∈ Finset.range (2 * n), B ((k : ℤ) + 2) ω) / ((2 * n : ℕ) : ℝ))
      atTop (nhds mB) := hB.comp h2_atTop
  have hAp_ev : ∀ᶠ n : ℕ in atTop,
      (∑ k ∈ Finset.range n, A (k : ℤ) ω) / (n : ℝ) ≤ mA + η :=
    (hAp.eventually (gt_mem_nhds (lt_add_of_pos_right mA hη))).mono fun _ h => h.le
  have hAn_ev : ∀ᶠ n : ℕ in atTop,
      (∑ k ∈ Finset.range n, A (-((k : ℤ) + 1)) ω) / (n : ℝ) ≤ mA + η :=
    (hAn.eventually (gt_mem_nhds (lt_add_of_pos_right mA hη))).mono fun _ h => h.le
  have hB2_ev : ∀ᶠ n : ℕ in atTop,
      (∑ k ∈ Finset.range (2 * n), B ((k : ℤ) + 2) ω) / ((2 * n : ℕ) : ℝ) ≤ mB + η :=
    (hB2.eventually (gt_mem_nhds (lt_add_of_pos_right mB hη))).mono fun _ h => h.le
  filter_upwards [hAp_ev, hAn_ev, hB2_ev, eventually_ge_atTop 1] with n h1 h2 h3 hn1
  exact double_sum_toeplitz_hankel_le hn1 (fun k => hA_nn k ω) (fun k => hB_nn k ω)
    (add_nonneg hA_mean_nn hη.le) (add_nonneg hB_mean_nn hη.le) h1 h2 h3

end

/-- Main reduction theorem: `H1` (expectation `*`-convergence) and `H2` (fourth central moment
bound) for bounded i.i.d. entries imply `OMA.R_arxiv_2008_05916_R2.H1` (regularized Hermitized
log-potential convergence for arbitrary `L²` i.i.d. entries). -/
theorem main : H1 → H2 → OMA.R_arxiv_2008_05916_R2.H1 := by
  intro h1 h2 Ω _ _ x y hmx hmy hind hidx hidy hLpx hLpy
  -- Extract truncation statistics as `L → ∞`
  have htx := trunc_stats_tendsto (hmx 0) (hLpx 0).1 (hLpx 0).2.1 (hLpx 0).2.2
  have hty := trunc_stats_tendsto (hmy 0) (hLpy 0).1 (hLpy 0).2.1 (hLpy 0).2.2
  let μx : ℕ → ℝ := fun L => ∫ ω, truncFun L (x 0 ω)
  let μy : ℕ → ℝ := fun L => ∫ ω, truncFun L (y 0 ω)
  let vx : ℕ → ℝ := fun L => ∫ ω, (truncFun L (x 0 ω)) ^ 2
  let vy : ℕ → ℝ := fun L => ∫ ω, (truncFun L (y 0 ω)) ^ 2
  let σxSq : ℕ → ℝ := fun L => vx L - (μx L) ^ 2
  let σySq : ℕ → ℝ := fun L => vy L - (μy L) ^ 2
  have hσx_lim : Tendsto σxSq atTop (nhds 1) := by
    simpa using htx.2.sub (htx.1.pow 2)
  have hσy_lim : Tendsto σySq atTop (nhds 1) := by
    simpa using hty.2.sub (hty.1.pow 2)
  -- Pick `L₀` so `1/2 < σxSq L` and `1/2 < σySq L` for all `L ≥ L₀`
  obtain ⟨Lx, hLx⟩ :=
    Filter.eventually_atTop.mp (hσx_lim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  obtain ⟨Ly, hLy⟩ :=
    Filter.eventually_atTop.mp (hσy_lim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  let L₀ : ℕ := max Lx Ly
  have hσx_pos : ∀ L ≥ L₀, 0 < σxSq L := fun L hL => by
    have := hLx L ((le_max_left _ _).trans hL); linarith
  have hσy_pos : ∀ L ≥ L₀, 0 < σySq L := fun L hL => by
    have := hLy L ((le_max_right _ _).trans hL); linarith
  -- Define re-centered, re-scaled bounded truncations `xhat L, yhat L`
  let fX : ℕ → ℝ → ℝ := fun L t => (truncFun L t - μx L) / Real.sqrt (σxSq L)
  let fY : ℕ → ℝ → ℝ := fun L t => (truncFun L t - μy L) / Real.sqrt (σySq L)
  let xhat : ℕ → ℤ → Ω → ℝ := fun L a ω => fX L (x a ω)
  let yhat : ℕ → ℤ → Ω → ℝ := fun L b ω => fY L (y b ω)
  have hm_fX : ∀ L, Measurable (fX L) := fun L =>
    ((measurable_truncFun L).sub measurable_const).div_const _
  have hm_fY : ∀ L, Measurable (fY L) := fun L =>
    ((measurable_truncFun L).sub measurable_const).div_const _
  -- Compute `L²` truncation errors `δx L, δy L → 0`
  let δx : ℕ → ℝ := fun L => ∫ ω, (x 0 ω - xhat L 0 ω) ^ 2
  let δy : ℕ → ℝ := fun L => ∫ ω, (y 0 ω - yhat L 0 ω) ^ 2
  -- Show moments of `xhat L` and `yhat L` for `L ≥ L₀`
  have h_xhat_props : ∀ L ≥ L₀,
      (∀ a, ∫ ω, xhat L a ω = 0 ∧ ∫ ω, (xhat L a ω) ^ 2 = 1) ∧
      δx L = 2 - 2 * vx L / Real.sqrt (σxSq L) := by
    intro L hL
    have hs_pos : 0 < Real.sqrt (σxSq L) := Real.sqrt_pos.mpr (hσx_pos L hL)
    have htr_int : Integrable (fun ω => truncFun L (x 0 ω)) volume :=
      Integrable.of_bound ((measurable_truncFun L).comp (hmx 0)).aestronglyMeasurable (L : ℝ)
        (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using abs_truncFun_le L (x 0 ω))
    have htr2_int : Integrable (fun ω => (truncFun L (x 0 ω)) ^ 2) volume :=
      Integrable.of_bound (((measurable_truncFun L).comp (hmx 0)).pow_const 2).aestronglyMeasurable
        ((L : ℝ) ^ 2) (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncFun_le L (x 0 ω)) 2)
    have h0_mean : ∫ ω, xhat L 0 ω = 0 := by
      dsimp only [xhat, fX]
      rw [integral_div, integral_sub htr_int (integrable_const _), integral_const]
      simp [μx]
    have h0_var : ∫ ω, (xhat L 0 ω) ^ 2 = 1 := by
      dsimp only [xhat, fX]
      have hrew : (fun ω => ((truncFun L (x 0 ω) - μx L) / Real.sqrt (σxSq L)) ^ 2) =
          (fun ω => ((truncFun L (x 0 ω)) ^ 2 - (2 * μx L) * truncFun L (x 0 ω) + (μx L) ^ 2) / σxSq L) := by
        ext ω; rw [div_pow, Real.sq_sqrt (hσx_pos L hL).le]; ring
      have h12 : Integrable (fun ω => (truncFun L (x 0 ω)) ^ 2 - (2 * μx L) * truncFun L (x 0 ω)) volume :=
        htr2_int.sub (htr_int.const_mul _)
      rw [hrew, integral_div, integral_add h12 (integrable_const _),
          integral_sub htr2_int (htr_int.const_mul _), integral_const_mul, integral_const]
      simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
      change (vx L - 2 * μx L * μx L + (μx L) ^ 2) / σxSq L = 1
      dsimp only [σxSq]
      have hne : (vx L - (μx L) ^ 2) ≠ 0 := (hσx_pos L hL).ne'
      field_simp [hne]; ring
    have hδ : δx L = 2 - 2 * vx L / Real.sqrt (σxSq L) := by
      dsimp only [δx]
      have hX1 : Integrable (x 0) volume := (hLpx 0).1.integrable one_le_two
      have hX2 : Integrable (fun ω => (x 0 ω) ^ 2) volume := (hLpx 0).1.integrable_sq
      have hxh2 : Integrable (fun ω => (xhat L 0 ω) ^ 2) volume :=
        Integrable.of_bound (((hm_fX L).comp (hmx 0)).pow_const 2).aestronglyMeasurable
          ((((L : ℝ) + |μx L|) / Real.sqrt (σxSq L)) ^ 2) (ae_of_all _ fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            have h1 : |xhat L 0 ω| ≤ ((L : ℝ) + |μx L|) / Real.sqrt (σxSq L) := by
              dsimp only [xhat, fX]
              rw [abs_div, abs_of_pos hs_pos]
              exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (abs_truncFun_le L _) le_rfl)) hs_pos.le
            exact pow_le_pow_left₀ (abs_nonneg _) h1 2)
      have hcross_eq : ∀ ω, x 0 ω * xhat L 0 ω =
          ((truncFun L (x 0 ω)) ^ 2 - μx L * x 0 ω) / Real.sqrt (σxSq L) := by
        intro ω
        dsimp only [xhat, fX, truncFun]
        split_ifs <;> ring
      have hcross_int : Integrable (fun ω => x 0 ω * xhat L 0 ω) volume := by
        simp_rw [hcross_eq]
        exact (htr2_int.sub (hX1.const_mul _)).div_const _
      have hexp : (fun ω => (x 0 ω - xhat L 0 ω) ^ 2) =
          (fun ω => (x 0 ω) ^ 2 - 2 * (x 0 ω * xhat L 0 ω) + (xhat L 0 ω) ^ 2) := by
        ext ω; ring
      have h12' : Integrable (fun ω => (x 0 ω) ^ 2 - 2 * (x 0 ω * xhat L 0 ω)) volume :=
        hX2.sub (hcross_int.const_mul 2)
      rw [hexp, integral_add h12' hxh2,
          integral_sub hX2 (hcross_int.const_mul 2), integral_const_mul,
          (hLpx 0).2.2, h0_var]
      have hcross_val : ∫ ω, x 0 ω * xhat L 0 ω = vx L / Real.sqrt (σxSq L) := by
        simp_rw [hcross_eq]
        rw [integral_div, integral_sub htr2_int (hX1.const_mul _), integral_const_mul, (hLpx 0).2.1]
        simp [vx]
      rw [hcross_val]; ring
    refine ⟨fun a => ?_, hδ⟩
    have hid : IdentDistrib (xhat L a) (xhat L 0) volume volume := (hidx a 0).comp (hm_fX L)
    exact ⟨hid.integral_eq.trans h0_mean, (hid.comp (measurable_id.pow_const 2)).integral_eq.trans h0_var⟩
  have h_yhat_props : ∀ L ≥ L₀,
      (∀ b, ∫ ω, yhat L b ω = 0 ∧ ∫ ω, (yhat L b ω) ^ 2 = 1) ∧
      δy L = 2 - 2 * vy L / Real.sqrt (σySq L) := by
    intro L hL
    have hs_pos : 0 < Real.sqrt (σySq L) := Real.sqrt_pos.mpr (hσy_pos L hL)
    have htr_int : Integrable (fun ω => truncFun L (y 0 ω)) volume :=
      Integrable.of_bound ((measurable_truncFun L).comp (hmy 0)).aestronglyMeasurable (L : ℝ)
        (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using abs_truncFun_le L (y 0 ω))
    have htr2_int : Integrable (fun ω => (truncFun L (y 0 ω)) ^ 2) volume :=
      Integrable.of_bound (((measurable_truncFun L).comp (hmy 0)).pow_const 2).aestronglyMeasurable
        ((L : ℝ) ^ 2) (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncFun_le L (y 0 ω)) 2)
    have h0_mean : ∫ ω, yhat L 0 ω = 0 := by
      dsimp only [yhat, fY]
      rw [integral_div, integral_sub htr_int (integrable_const _), integral_const]
      simp [μy]
    have h0_var : ∫ ω, (yhat L 0 ω) ^ 2 = 1 := by
      dsimp only [yhat, fY]
      have hrew : (fun ω => ((truncFun L (y 0 ω) - μy L) / Real.sqrt (σySq L)) ^ 2) =
          (fun ω => ((truncFun L (y 0 ω)) ^ 2 - (2 * μy L) * truncFun L (y 0 ω) + (μy L) ^ 2) / σySq L) := by
        ext ω; rw [div_pow, Real.sq_sqrt (hσy_pos L hL).le]; ring
      have h12 : Integrable (fun ω => (truncFun L (y 0 ω)) ^ 2 - (2 * μy L) * truncFun L (y 0 ω)) volume :=
        htr2_int.sub (htr_int.const_mul _)
      rw [hrew, integral_div, integral_add h12 (integrable_const _),
          integral_sub htr2_int (htr_int.const_mul _), integral_const_mul, integral_const]
      simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
      change (vy L - 2 * μy L * μy L + (μy L) ^ 2) / σySq L = 1
      dsimp only [σySq]
      have hne : (vy L - (μy L) ^ 2) ≠ 0 := (hσy_pos L hL).ne'
      field_simp [hne]; ring
    have hδ : δy L = 2 - 2 * vy L / Real.sqrt (σySq L) := by
      dsimp only [δy]
      have hY1 : Integrable (y 0) volume := (hLpy 0).1.integrable one_le_two
      have hY2 : Integrable (fun ω => (y 0 ω) ^ 2) volume := (hLpy 0).1.integrable_sq
      have hyh2 : Integrable (fun ω => (yhat L 0 ω) ^ 2) volume :=
        Integrable.of_bound (((hm_fY L).comp (hmy 0)).pow_const 2).aestronglyMeasurable
          ((((L : ℝ) + |μy L|) / Real.sqrt (σySq L)) ^ 2) (ae_of_all _ fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            have h1 : |yhat L 0 ω| ≤ ((L : ℝ) + |μy L|) / Real.sqrt (σySq L) := by
              dsimp only [yhat, fY]
              rw [abs_div, abs_of_pos hs_pos]
              exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (abs_truncFun_le L _) le_rfl)) hs_pos.le
            exact pow_le_pow_left₀ (abs_nonneg _) h1 2)
      have hcross_eq : ∀ ω, y 0 ω * yhat L 0 ω =
          ((truncFun L (y 0 ω)) ^ 2 - μy L * y 0 ω) / Real.sqrt (σySq L) := by
        intro ω
        dsimp only [yhat, fY, truncFun]
        split_ifs <;> ring
      have hcross_int : Integrable (fun ω => y 0 ω * yhat L 0 ω) volume := by
        simp_rw [hcross_eq]
        exact (htr2_int.sub (hY1.const_mul _)).div_const _
      have hexp : (fun ω => (y 0 ω - yhat L 0 ω) ^ 2) =
          (fun ω => (y 0 ω) ^ 2 - 2 * (y 0 ω * yhat L 0 ω) + (yhat L 0 ω) ^ 2) := by
        ext ω; ring
      have h12' : Integrable (fun ω => (y 0 ω) ^ 2 - 2 * (y 0 ω * yhat L 0 ω)) volume :=
        hY2.sub (hcross_int.const_mul 2)
      rw [hexp, integral_add h12' hyh2,
          integral_sub hY2 (hcross_int.const_mul 2), integral_const_mul,
          (hLpy 0).2.2, h0_var]
      have hcross_val : ∫ ω, y 0 ω * yhat L 0 ω = vy L / Real.sqrt (σySq L) := by
        simp_rw [hcross_eq]
        rw [integral_div, integral_sub htr2_int (hY1.const_mul _), integral_const_mul, (hLpy 0).2.1]
        simp [vy]
      rw [hcross_val]; ring
    refine ⟨fun b => ?_, hδ⟩
    have hid : IdentDistrib (yhat L b) (yhat L 0) volume volume := (hidy b 0).comp (hm_fY L)
    exact ⟨hid.integral_eq.trans h0_mean, (hid.comp (measurable_id.pow_const 2)).integral_eq.trans h0_var⟩
  have hδx_lim : Tendsto δx atTop (nhds 0) := by
    have h1 : Tendsto (fun L : ℕ => 2 - 2 * vx L / Real.sqrt (σxSq L)) atTop (nhds 0) := by
      have hsqrt : Tendsto (fun L : ℕ => Real.sqrt (σxSq L)) atTop (nhds 1) := by
        simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp hσx_lim
      have hdiv := ((tendsto_const_nhds (x := (2 : ℝ))).mul htx.2).div hsqrt one_ne_zero
      change Tendsto (fun L => 2 * vx L / Real.sqrt (σxSq L)) atTop (nhds ((2 * 1) / 1)) at hdiv
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub hdiv
    exact h1.congr' (Filter.eventually_atTop.mpr ⟨L₀, fun L hL => (h_xhat_props L hL).2.symm⟩)
  have hδy_lim : Tendsto δy atTop (nhds 0) := by
    have h1 : Tendsto (fun L : ℕ => 2 - 2 * vy L / Real.sqrt (σySq L)) atTop (nhds 0) := by
      have hsqrt : Tendsto (fun L : ℕ => Real.sqrt (σySq L)) atTop (nhds 1) := by
        simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp hσy_lim
      have hdiv := ((tendsto_const_nhds (x := (2 : ℝ))).mul hty.2).div hsqrt one_ne_zero
      change Tendsto (fun L => 2 * vy L / Real.sqrt (σySq L)) atTop (nhds ((2 * 1) / 1)) at hdiv
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub hdiv
    exact h1.congr' (Filter.eventually_atTop.mpr ⟨L₀, fun L hL => (h_yhat_props L hL).2.symm⟩)
  -- Almost sure `*`-convergence AND SLLN Frobenius error bound for every `L ≥ L₀`
  let errBd : ℕ → ℝ := fun L =>
    8 * (δx L + 1 / ((L : ℝ) + 1)) * (1 + 1 / ((L : ℝ) + 1)) +
    8 * (1 + 1 / ((L : ℝ) + 1)) * (δy L + 1 / ((L : ℝ) + 1))
  have herrBd_lim : Tendsto errBd atTop (nhds 0) := by
    have hinv : Tendsto (fun L : ℕ => 1 / ((L : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 := ((tendsto_const_nhds (x := (8 : ℝ))).mul (hδx_lim.add hinv)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add hinv)
    have h2 := ((tendsto_const_nhds (x := (8 : ℝ))).mul ((tendsto_const_nhds (x := (1 : ℝ))).add hinv)).mul
      (hδy_lim.add hinv)
    simpa [errBd] using h1.add h2
  have hae_trunc : ∀ᵐ ω, ∀ L : ℕ, L ≥ L₀ →
      (∀ w : List Bool, Tendsto (fun n : ℕ => normWordTrace (fun a => xhat L a ω) (fun b => yhat L b ω) n w)
        atTop (nhds (ncPairCount w : ℝ))) ∧
      (∀ᶠ n : ℕ in atTop,
        (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n,
          ‖scaledM (fun a => x a ω) (fun b => y b ω) n i j -
           scaledM (fun a => xhat L a ω) (fun b => yhat L b ω) n i j‖ ^ 2 ≤
        errBd L) := by
    rw [ae_all_iff]
    intro L
    by_cases hL : L ≥ L₀
    · have hsx_pos : 0 < Real.sqrt (σxSq L) := Real.sqrt_pos.mpr (hσx_pos L hL)
      have hsy_pos : 0 < Real.sqrt (σySq L) := Real.sqrt_pos.mpr (hσy_pos L hL)
      let BL : ℝ := max (((L : ℝ) + |μx L|) / Real.sqrt (σxSq L)) (((L : ℝ) + |μy L|) / Real.sqrt (σySq L))
      have hbxL : ∀ a ω, |xhat L a ω| ≤ BL := fun a ω => by
        refine le_trans ?_ (le_max_left _ _)
        dsimp only [xhat, fX]
        rw [abs_div, abs_of_pos hsx_pos]
        exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (abs_truncFun_le L _) le_rfl)) hsx_pos.le
      have hbyL : ∀ b ω, |yhat L b ω| ≤ BL := fun b ω => by
        refine le_trans ?_ (le_max_right _ _)
        dsimp only [yhat, fY]
        rw [abs_div, abs_of_pos hsy_pos]
        exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (abs_truncFun_le L _) le_rfl)) hsy_pos.le
      have hindL : iIndepFun (fun i : ℤ ⊕ ℤ => Sum.elim (xhat L) (yhat L) i) volume := by
        have hcomp := hind.comp (fun i : ℤ ⊕ ℤ => Sum.elim (fun _ => fX L) (fun _ => fY L) i)
          (fun i => by cases i with | inl _ => exact hm_fX L | inr _ => exact hm_fY L)
        convert hcomp using 1
        ext i ω; cases i <;> rfl
      have hae_word := ae_word_trace_tendsto_of_H1_H2 h1 h2
        (fun a => (hm_fX L).comp (hmx a)) (fun b => (hm_fY L).comp (hmy b))
        hindL (fun a b => (hidx a b).comp (hm_fX L)) (fun a b => (hidy a b).comp (hm_fY L))
        hbxL hbyL (h_xhat_props L hL).1 (h_yhat_props L hL).1
      -- SLLN on term 1: `(x - xhat)^2` and `y^2`
      let gXdiff : ℝ → ℝ := fun t => (t - fX L t) ^ 2
      let gYdiff : ℝ → ℝ := fun t => (t - fY L t) ^ 2
      let gSq : ℝ → ℝ := fun t => t ^ 2
      have hm_gXd : Measurable gXdiff := (measurable_id.sub (hm_fX L)).pow_const 2
      have hm_gYd : Measurable gYdiff := (measurable_id.sub (hm_fY L)).pow_const 2
      have hm_gSq : Measurable gSq := measurable_id.pow_const 2
      have hint_Xd : Integrable (fun ω => (x 0 ω - xhat L 0 ω) ^ 2) volume := by
        have hX2 := (hLpx 0).1.integrable_sq
        have hxh2 : Integrable (fun ω => (xhat L 0 ω) ^ 2) volume :=
          Integrable.of_bound (((hm_fX L).comp (hmx 0)).pow_const 2).aestronglyMeasurable (BL ^ 2)
            (ae_of_all _ fun ω => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hbxL 0 ω) 2)
        refine Integrable.mono' ((hX2.add hxh2).const_mul 2)
          ((hm_gXd.comp (hmx 0)).aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        simp only [Pi.add_apply]
        nlinarith [sq_nonneg (x 0 ω + xhat L 0 ω)]
      have hint_Yd : Integrable (fun ω => (y 0 ω - yhat L 0 ω) ^ 2) volume := by
        have hY2 := (hLpy 0).1.integrable_sq
        have hyh2 : Integrable (fun ω => (yhat L 0 ω) ^ 2) volume :=
          Integrable.of_bound (((hm_fY L).comp (hmy 0)).pow_const 2).aestronglyMeasurable (BL ^ 2)
            (ae_of_all _ fun ω => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hbyL 0 ω) 2)
        refine Integrable.mono' ((hY2.add hyh2).const_mul 2)
          ((hm_gYd.comp (hmy 0)).aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        simp only [Pi.add_apply]
        nlinarith [sq_nonneg (y 0 ω + yhat L 0 ω)]
      have hint_xh2 : Integrable (fun ω => (xhat L 0 ω) ^ 2) volume :=
        Integrable.of_bound (((hm_fX L).comp (hmx 0)).pow_const 2).aestronglyMeasurable (BL ^ 2)
          (ae_of_all _ fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hbxL 0 ω) 2)
      have hae_slln1 := slln_toeplitz_hankel_prod (η := 1 / ((L : ℝ) + 1)) (by positivity)
        (A := fun a ω => (x a ω - xhat L a ω) ^ 2) (B := fun b ω => (y b ω) ^ 2)
        (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _) hint_Xd (hLpy 0).1.integrable_sq
        (fun a b hab => (hind.indepFun (show Sum.inl a ≠ Sum.inl b by simp [hab])).comp hm_gXd hm_gXd)
        (fun a b hab => (hind.indepFun (show Sum.inr a ≠ Sum.inr b by simp [hab])).comp hm_gSq hm_gSq)
        (fun a => (hidx a 0).comp hm_gXd) (fun b => (hidy b 0).comp hm_gSq)
      have hae_slln2 := slln_toeplitz_hankel_prod (η := 1 / ((L : ℝ) + 1)) (by positivity)
        (A := fun a ω => (xhat L a ω) ^ 2) (B := fun b ω => (y b ω - yhat L b ω) ^ 2)
        (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _) hint_xh2 hint_Yd
        (fun a b hab => (hind.indepFun (show Sum.inl a ≠ Sum.inl b by simp [hab])).comp
          (hm_gSq.comp (hm_fX L)) (hm_gSq.comp (hm_fX L)))
        (fun a b hab => (hind.indepFun (show Sum.inr a ≠ Sum.inr b by simp [hab])).comp hm_gYd hm_gYd)
        (fun a => (hidx a 0).comp (hm_gSq.comp (hm_fX L))) (fun b => (hidy b 0).comp hm_gYd)
      filter_upwards [hae_word, hae_slln1, hae_slln2] with ω hword hs1 hs2 _
      refine ⟨hword, ?_⟩
      filter_upwards [hs1, hs2, eventually_ge_atTop 1] with n hn1 hn2 hnge1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hnge1)
      -- Pointwise entry bound `(a*b - a'*b')^2 ≤ 2*(a - a')^2*b^2 + 2*(a')^2*(b - b')^2`
      have hentry : ∀ i j : Fin n,
          ‖scaledM (fun a => x a ω) (fun b => y b ω) n i j -
           scaledM (fun a => xhat L a ω) (fun b => yhat L b ω) n i j‖ ^ 2 ≤
          (2 / (n : ℝ)) * ((x (((i : ℕ) + 1 : ℤ) - ((j : ℕ) + 1 : ℤ)) ω -
              xhat L (((i : ℕ) + 1 : ℤ) - ((j : ℕ) + 1 : ℤ)) ω) ^ 2 *
            (y (((i : ℕ) + 1 : ℤ) + ((j : ℕ) + 1 : ℤ)) ω) ^ 2 +
            (xhat L (((i : ℕ) + 1 : ℤ) - ((j : ℕ) + 1 : ℤ)) ω) ^ 2 *
            (y (((i : ℕ) + 1 : ℤ) + ((j : ℕ) + 1 : ℤ)) ω -
              yhat L (((i : ℕ) + 1 : ℤ) + ((j : ℕ) + 1 : ℤ)) ω) ^ 2) := by
        intro i j
        unfold scaledM
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← mul_sub, mul_pow,
            div_pow, one_pow, Real.sq_sqrt hn_pos.le]
        have hdecomp : x (((i : ℕ) + 1 : ℤ) - ((j : ℕ) + 1 : ℤ)) ω *
              y (((i : ℕ) + 1 : ℤ) + ((j : ℕ) + 1 : ℤ)) ω -
            xhat L (((i : ℕ) + 1 : ℤ) - ((j : ℕ) + 1 : ℤ)) ω *
              yhat L (((i : ℕ) + 1 : ℤ) + ((j : ℕ) + 1 : ℤ)) ω =
            (x (((i : ℕ) + 1 : ℤ) - ((j : ℕ) + 1 : ℤ)) ω -
              xhat L (((i : ℕ) + 1 : ℤ) - ((j : ℕ) + 1 : ℤ)) ω) *
              y (((i : ℕ) + 1 : ℤ) + ((j : ℕ) + 1 : ℤ)) ω +
            xhat L (((i : ℕ) + 1 : ℤ) - ((j : ℕ) + 1 : ℤ)) ω *
              (y (((i : ℕ) + 1 : ℤ) + ((j : ℕ) + 1 : ℤ)) ω -
                yhat L (((i : ℕ) + 1 : ℤ) + ((j : ℕ) + 1 : ℤ)) ω) := by ring
        rw [hdecomp]
        have h2sq : ∀ u v : ℝ, (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := fun u v => by nlinarith [sq_nonneg (u - v)]
        calc (1 / (n : ℝ)) * _ ^ 2
            ≤ (1 / (n : ℝ)) * (2 * (_ ^ 2 + _ ^ 2)) :=
              mul_le_mul_of_nonneg_left (h2sq _ _) (by positivity)
          _ = _ := by rw [mul_pow, mul_pow]; ring
      have hsum_le : (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n,
          ‖scaledM (fun a => x a ω) (fun b => y b ω) n i j -
           scaledM (fun a => xhat L a ω) (fun b => yhat L b ω) n i j‖ ^ 2 ≤
          2 * ((1 / ((n : ℝ) ^ 2)) * ∑ i : Fin n, ∑ j : Fin n,
            (x (((i : ℕ) + 1 : ℤ) - ((j : ℕ) + 1 : ℤ)) ω -
              xhat L (((i : ℕ) + 1 : ℤ) - ((j : ℕ) + 1 : ℤ)) ω) ^ 2 *
            (y (((i : ℕ) + 1 : ℤ) + ((j : ℕ) + 1 : ℤ)) ω) ^ 2) +
          2 * ((1 / ((n : ℝ) ^ 2)) * ∑ i : Fin n, ∑ j : Fin n,
            (xhat L (((i : ℕ) + 1 : ℤ) - ((j : ℕ) + 1 : ℤ)) ω) ^ 2 *
            (y (((i : ℕ) + 1 : ℤ) + ((j : ℕ) + 1 : ℤ)) ω -
              yhat L (((i : ℕ) + 1 : ℤ) + ((j : ℕ) + 1 : ℤ)) ω) ^ 2) := by
        calc (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, _
            ≤ (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n,
                (2 / (n : ℝ)) * ((x (((i : ℕ) + 1 : ℤ) - ((j : ℕ) + 1 : ℤ)) ω -
                    xhat L (((i : ℕ) + 1 : ℤ) - ((j : ℕ) + 1 : ℤ)) ω) ^ 2 *
                  (y (((i : ℕ) + 1 : ℤ) + ((j : ℕ) + 1 : ℤ)) ω) ^ 2 +
                  (xhat L (((i : ℕ) + 1 : ℤ) - ((j : ℕ) + 1 : ℤ)) ω) ^ 2 *
                  (y (((i : ℕ) + 1 : ℤ) + ((j : ℕ) + 1 : ℤ)) ω -
                    yhat L (((i : ℕ) + 1 : ℤ) + ((j : ℕ) + 1 : ℤ)) ω) ^ 2) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
                Finset.sum_le_sum fun j _ => hentry i j) (by positivity)
          _ = _ := by
              simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
              ring
      rw [(hLpy 0).2.2] at hn1
      rw [(h_xhat_props L hL).1 0 |>.2] at hn2
      dsimp only [errBd]
      linarith
    · exact ae_of_all _ fun _ hL' => absurd hL' hL
  -- Assemble the final statement for EVERY `z : ℂ` (hence a.e. on `closedBall 0 2`)
  refine ae_of_all _ fun z => ?_
  filter_upwards [hae_trunc] with ω hω
  intro k
  have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  -- Step 1: `circRegPot (‖z‖²) (1/(m+1)²) → circPot z`
  have hpot_eq : (if ‖z‖ ^ 2 ≤ 1 then (‖z‖ ^ 2 - 1) / 2 else Real.log (‖z‖ ^ 2) / 2) =
      (if ‖z‖ ≤ 1 then (‖z‖ ^ 2 - 1) / 2 else Real.log ‖z‖) := by
    by_cases hz : ‖z‖ ≤ 1
    · have hz2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
      rw [if_pos hz2, if_pos hz]
    · have hz2 : ¬ (‖z‖ ^ 2 ≤ 1) := by push Not at hz ⊢; nlinarith [norm_nonneg z]
      rw [if_neg hz2, if_neg hz, Real.log_pow]; ring
  have hreg_lim : Tendsto (fun m : ℕ => circRegPot (‖z‖ ^ 2) (1 / (((m : ℝ) + 1) ^ 2)))
      atTop (nhds (if ‖z‖ ≤ 1 then (‖z‖ ^ 2 - 1) / 2 else Real.log ‖z‖)) := by
    rw [← hpot_eq]
    refine (tendsto_circRegPot_zero (sq_nonneg ‖z‖)).comp ?_
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun m => Set.mem_Ioi.mpr (by positivity)⟩
    have hpow : Tendsto (fun m : ℕ => (((m : ℝ) + 1) ^ 2)) atTop atTop :=
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact tendsto_const_nhds.div_atTop hpow
  obtain ⟨m₀, hm₀⟩ := (Metric.tendsto_atTop.mp hreg_lim) (1 / (3 * ((k : ℝ) + 1))) (by positivity)
  refine ⟨m₀, fun m hm => ?_⟩
  have hdiff3 : |circRegPot (‖z‖ ^ 2) (1 / (((m : ℝ) + 1) ^ 2)) -
      (if ‖z‖ ≤ 1 then (‖z‖ ^ 2 - 1) / 2 else Real.log ‖z‖)| < 1 / (3 * ((k : ℝ) + 1)) := by
    simpa [Real.dist_eq] using hm₀ m hm
  -- Step 2: Pick truncation level `L ≥ L₀` so Lipschitz error `< 1 / (3 * (k + 1))`
  let η : ℝ := 1 / ((m : ℝ) + 1)
  have hη_pos : 0 < η := by positivity
  have hηsq : 1 / (((m : ℝ) + 1) ^ 2) = η ^ 2 := by dsimp only [η]; rw [div_pow, one_pow]
  have herr_sqrt : Tendsto (fun L : ℕ => (1 / η) * Real.sqrt (errBd L)) atTop (nhds 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp herrBd_lim
    simpa using h.const_mul (1 / η)
  obtain ⟨L₁, hL₁⟩ := (Metric.tendsto_atTop.mp herr_sqrt) (1 / (3 * ((k : ℝ) + 1))) (by positivity)
  let L : ℕ := max L₀ L₁
  have hL_ge0 : L ≥ L₀ := le_max_left _ _
  have hL_lip : (1 / η) * Real.sqrt (errBd L) < 1 / (3 * ((k : ℝ) + 1)) := by
    have h := hL₁ L (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  -- Step 3: Combine `*`-convergence of truncated matrix and Lipschitz closeness
  rcases hω L hL_ge0 with ⟨hwordL, hfrobL⟩
  have hlimL := regLogDet_tendsto_of_word_traces hwordL z (by positivity : 0 < 1 / (((m : ℝ) + 1) ^ 2))
  have hlimL_ev : ∀ᶠ n : ℕ in atTop,
      |(1 / (2 * (n : ℝ))) * Real.log ((((scaledM (fun a => xhat L a ω) (fun b => yhat L b ω) n - z • 1)ᴴ *
          (scaledM (fun a => xhat L a ω) (fun b => yhat L b ω) n - z • 1) +
          (((1 / (((m : ℝ) + 1) ^ 2) : ℝ) : ℂ) • 1)).det).re) -
        circRegPot (‖z‖ ^ 2) (1 / (((m : ℝ) + 1) ^ 2))| < 1 / (3 * ((k : ℝ) + 1)) := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlimL) (1 / (3 * ((k : ℝ) + 1))) (by positivity)
    exact Filter.eventually_atTop.mpr ⟨N, fun n hn => by simpa [Real.dist_eq] using hN n hn⟩
  filter_upwards [hfrobL, hlimL_ev, eventually_ge_atTop 1] with n hfn hln hn1
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one hn1
  have hlip := regLogDet_lipschitz hn_pos (by positivity : 0 < 1 / (((m : ℝ) + 1) ^ 2))
    (scaledM (fun a => x a ω) (fun b => y b ω) n - z • 1)
    (scaledM (fun a => xhat L a ω) (fun b => yhat L b ω) n - z • 1)
  have hsub_eq : ∀ i j : Fin n,
      (scaledM (fun a => x a ω) (fun b => y b ω) n - z • 1) i j -
      (scaledM (fun a => xhat L a ω) (fun b => yhat L b ω) n - z • 1) i j =
      scaledM (fun a => x a ω) (fun b => y b ω) n i j -
      scaledM (fun a => xhat L a ω) (fun b => yhat L b ω) n i j := by
    intro i j; simp [Matrix.sub_apply]
  simp_rw [hsub_eq] at hlip
  have hsqrt_η : Real.sqrt (1 / (((m : ℝ) + 1) ^ 2)) = η := by
    rw [hηsq, Real.sqrt_sq hη_pos.le]
  rw [hsqrt_η] at hlip
  have hdiff1 : |(1 / (2 * (n : ℝ))) * Real.log ((((scaledM (fun a => x a ω) (fun b => y b ω) n - z • 1)ᴴ *
        (scaledM (fun a => x a ω) (fun b => y b ω) n - z • 1) +
        (((1 / (((m : ℝ) + 1) ^ 2) : ℝ) : ℂ) • 1)).det).re) -
      (1 / (2 * (n : ℝ))) * Real.log ((((scaledM (fun a => xhat L a ω) (fun b => yhat L b ω) n - z • 1)ᴴ *
        (scaledM (fun a => xhat L a ω) (fun b => yhat L b ω) n - z • 1) +
        (((1 / (((m : ℝ) + 1) ^ 2) : ℝ) : ℂ) • 1)).det).re)| < 1 / (3 * ((k : ℝ) + 1)) := by
    calc _ ≤ (1 / η) * Real.sqrt ((1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n,
              ‖scaledM (fun a => x a ω) (fun b => y b ω) n i j -
               scaledM (fun a => xhat L a ω) (fun b => yhat L b ω) n i j‖ ^ 2) := hlip
      _ ≤ (1 / η) * Real.sqrt (errBd L) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfn) (by positivity)
      _ < 1 / (3 * ((k : ℝ) + 1)) := hL_lip
  have htri1 := abs_sub_le
    ((1 / (2 * (n : ℝ))) * Real.log ((((scaledM (fun a => x a ω) (fun b => y b ω) n - z • 1)ᴴ *
        (scaledM (fun a => x a ω) (fun b => y b ω) n - z • 1) +
        (((1 / (((m : ℝ) + 1) ^ 2) : ℝ) : ℂ) • 1)).det).re))
    ((1 / (2 * (n : ℝ))) * Real.log ((((scaledM (fun a => xhat L a ω) (fun b => yhat L b ω) n - z • 1)ᴴ *
        (scaledM (fun a => xhat L a ω) (fun b => yhat L b ω) n - z • 1) +
        (((1 / (((m : ℝ) + 1) ^ 2) : ℝ) : ℂ) • 1)).det).re))
    (if ‖z‖ ≤ 1 then (‖z‖ ^ 2 - 1) / 2 else Real.log ‖z‖)
  have htri2 := abs_sub_le
    ((1 / (2 * (n : ℝ))) * Real.log ((((scaledM (fun a => xhat L a ω) (fun b => yhat L b ω) n - z • 1)ᴴ *
        (scaledM (fun a => xhat L a ω) (fun b => yhat L b ω) n - z • 1) +
        (((1 / (((m : ℝ) + 1) ^ 2) : ℝ) : ℂ) • 1)).det).re))
    (circRegPot (‖z‖ ^ 2) (1 / (((m : ℝ) + 1) ^ 2)))
    (if ‖z‖ ≤ 1 then (‖z‖ ^ 2 - 1) / 2 else Real.log ‖z‖)
  have h3eq : 1 / (3 * ((k : ℝ) + 1)) + 1 / (3 * ((k : ℝ) + 1)) + 1 / (3 * ((k : ℝ) + 1)) =
      1 / ((k : ℝ) + 1) := by
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hk1]; ring
  linarith

end OMA.R_arxiv_2008_05916_R2_H1_R1
