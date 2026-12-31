import OMAStatements.S_arxiv_2501_17488_c2

/-!
Self-contained proof of `OMA.S_arxiv_2501_17488_c2.main`:
* Part 1: parent Lemma 4.2 (one-step optimistic extragradient regret bound on `closedBall 0 D`).
* Part 2: Lemma 4.1 (O2NC conversion with midpoint Taylor remainder `13/24 < 1`),
  Proposition C.1 (first-order optimality equivalence between implicit and explicit trust-region
  updates), Lemma 4.3 (`K`-shifting regret `≤ 5 (m + 1) L K D³`), and Theorem 4.1 (NALEN).
* Part 3: Lemma 5.2 (cubic regularization `d(y) = ‖y‖³/3` is `2`-Hessian-Lipschitz and satisfies
  cubic strong monotonicity / gradient dominance) and Lemma 5.3 (MS oracle sub-solver).
* Part 4: Lemma 5.1 (OptANPE / Carmon et al. 2022 Theorem 1 with `s = α = 2`, proved via a
  height-pairing injection on `log₂(λ'_t / λ'_0)` and weighted AM-GM) and Theorem 5.1 (CALEN).
* Part 5: Lemma 6.1 (secular curve continuity, antitonicity, and convexity via spectral
  decomposition, KKT conditions for TR and CRN minimizers, and global optimality from a root).
-/

namespace Arxiv250117488Proof

open scoped InnerProductSpace Matrix BigOperators
open OMA.S_arxiv_2501_17488_c2

/-! ### Part 1: Basic Euclidean / first-order optimality helpers and Lemma 4.2 -/

lemma inner_gradE {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (x v : EuclideanSpace ℝ (Fin d)) :
    ⟪gradE f x, v⟫_ℝ = fderiv ℝ f x v := by
  simp [gradE]

lemma sum_range_sub_rev (g : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (g i - g (i + 1)) = g 0 - g n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

lemma hasFDerivAt_inner_const {d : ℕ} (g x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => ⟪g, y⟫_ℝ)
      (InnerProductSpace.toDual ℝ _ g) x :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) g).hasFDerivAt

lemma hasFDerivAt_inner_right_const {d : ℕ} (u x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => ⟪y, u⟫_ℝ)
      (InnerProductSpace.toDual ℝ _ u) x :=
  ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) u).hasFDerivAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => real_inner_comm u y)

lemma hasFDerivAt_norm_sub_sq {d : ℕ} (v x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => ‖y - v‖ ^ 2)
      ((2 : ℝ) • InnerProductSpace.toDual ℝ _ (x - v)) x := by
  have hs : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => y - v)
      (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).sub_const v
  refine ((hs.inner ℝ hs).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => (real_inner_self_eq_norm_sq (y - v)).symm)).congr_fderiv ?_
  ext w; simp [inner_sub_left, inner_sub_right]; rw [real_inner_comm w x, real_inner_comm w v]; ring

lemma hasFDerivAt_norm_sq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2)
      ((2 : ℝ) • InnerProductSpace.toDual ℝ _ x) x := by
  simpa using hasFDerivAt_norm_sub_sq (0 : EuclideanSpace ℝ (Fin d)) x

lemma hasFDerivAt_norm_of_ne_zero {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖)
      ((1 / ‖x‖) • InnerProductSpace.toDual ℝ _ x) x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hc := (Real.hasDerivAt_sqrt (sq_pos_of_pos hpos).ne').comp_hasFDerivAt x (hasFDerivAt_norm_sq x)
  refine (hc.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => (Real.sqrt_sq (norm_nonneg y)).symm)).congr_fderiv ?_
  ext w; rw [Real.sqrt_sq hpos.le]; simp [InnerProductSpace.toDual_apply_apply]; field_simp [hpos.ne']

lemma hasFDerivAt_of_gradE {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) :
    HasFDerivAt f (InnerProductSpace.toDual ℝ _ (gradE f x)) x :=
  hf.hasFDerivAt.congr_fderiv (by ext w; simp [InnerProductSpace.toDual_apply_apply, inner_gradE])

lemma inv_convex_comb_le {t1 t2 α β : ℝ} (ht1 : 0 < t1) (ht2 : 0 < t2)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsum : α + β = 1) :
    (α * t1 + β * t2)⁻¹ ≤ α * t1⁻¹ + β * t2⁻¹ := by
  have hden : 0 < α * t1 + β * t2 := by
    by_cases hα0 : α = 0
    · subst hα0; simp at hsum; subst hsum; simpa using ht2
    · have : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0); positivity
  have hdiff : α * t1⁻¹ + β * t2⁻¹ - (α * t1 + β * t2)⁻¹ =
      α * β * (t1 - t2) ^ 2 / (t1 * t2 * (α * t1 + β * t2)) := by
    field_simp [ht1.ne', ht2.ne', hden.ne']
    linear_combination t1 * t2 * (α + β + 1) * hsum
  linarith [hdiff, show 0 ≤ α * β * (t1 - t2) ^ 2 / (t1 * t2 * (α * t1 + β * t2)) by positivity]

lemma hasDerivAt_comp_line {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (x w : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • w)) ⟪gradE f (x + t • w), w⟫_ℝ t := by
  have hl : HasDerivAt (fun s : ℝ => x + s • w) w t := by
    simpa using (hasDerivAt_id t).smul_const w |>.const_add x
  have hcomp := (hf (x + t • w)).hasFDerivAt.comp_hasDerivAt t hl
  rwa [← inner_gradE] at hcomp

lemma hasDerivAt_gradE_line {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hL : HessianLip f L) (x w : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s : ℝ => gradE f (x + s • w)) (hessE f (x + t • w) w) t := by
  have hdiff_grad : Differentiable ℝ (gradE f) := by
    have hfd : Differentiable ℝ (fderiv ℝ f) := (contDiff_succ_iff_fderiv.mp (show ContDiff ℝ ((1 : ℕ∞) + 1) f from hL.2.1)).2.2.differentiable (by decide)
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap.differentiable.comp hfd
  have hl : HasDerivAt (fun s : ℝ => x + s • w) w t := by
    simpa using (hasDerivAt_id t).smul_const w |>.const_add x
  exact (hdiff_grad (x + t • w)).hasFDerivAt.comp_hasDerivAt t hl

lemma hessE_symm {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hL : HessianLip f L) (x a b : EuclideanSpace ℝ (Fin d)) :
    ⟪hessE f x a, b⟫_ℝ = ⟪a, hessE f x b⟫_ℝ := by
  have hsym := (hL.2.1.contDiffAt (x := x)).isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ 2)
  have hcomp : ∀ u v, ⟪hessE f x u, v⟫_ℝ = fderiv ℝ (fderiv ℝ f) x u v := fun u v => by
    have h1 : gradE f = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap ∘ fderiv ℝ f := rfl
    have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
      ((contDiff_succ_iff_fderiv.mp (show ContDiff ℝ ((1 : ℕ∞) + 1) f from hL.2.1)).2.2.differentiable (by decide)) x
    have hder : hessE f x =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap.comp
          (fderiv ℝ (fderiv ℝ f) x) := by
      dsimp only [hessE]; rw [h1]
      exact (ContinuousLinearMap.hasFDerivAt _ |>.comp x hfd.hasFDerivAt).fderiv
    rw [hder]; simp [InnerProductSpace.toDual_symm_apply]
  rw [hcomp a b, real_inner_comm, hcomp b a]
  exact hsym.eq a b

lemma first_order_opt_of_isMinOn {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {x0 u : EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d)}
    (hX : Convex ℝ X) (hx0 : x0 ∈ X) (hu : u ∈ X)
    (hmin : IsMinOn φ X x0) (hdiff : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ g) x0) :
    0 ≤ ⟪g, u - x0⟫_ℝ := by
  have hline : HasDerivAt (fun t : ℝ => φ (x0 + t • (u - x0))) ⟪g, u - x0⟫_ℝ 0 := by
    have hl : HasDerivAt (fun t : ℝ => x0 + t • (u - x0)) (u - x0) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (u - x0) |>.const_add x0
    have hd : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ g) (x0 + (0 : ℝ) • (u - x0)) := by
      simpa using hdiff
    have hc := hd.comp_hasDerivAt 0 hl
    change HasDerivAt (fun t : ℝ => φ (x0 + t • (u - x0))) ((InnerProductSpace.toDual ℝ _ g) (u - x0)) 0 at hc
    rwa [InnerProductSpace.toDual_apply_apply] at hc
  have hnonneg : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 ≤ (φ (x0 + t • (u - x0)) - φ x0) / t := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    have hmem : x0 + t • (u - x0) ∈ X := by
      have h := hX hx0 hu (by linarith [ht.2] : 0 ≤ 1 - t) ht.1.le (by ring)
      have heq : x0 + t • (u - x0) = (1 - t) • x0 + t • u := by module
      rwa [heq]
    exact div_nonneg (sub_nonneg.mpr (hmin hmem)) ht.1.le
  have htend : Filter.Tendsto (fun t : ℝ => (φ (x0 + t • (u - x0)) - φ x0) / t)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds ⟪g, u - x0⟫_ℝ) := by
    have h := hline.tendsto_slope_zero_right
    refine h.congr fun t => ?_
    simp [smul_eq_mul, inv_mul_eq_div]
  exact ge_of_tendsto htend hnonneg

lemma hasFDerivAt_objective {d : ℕ} (η : ℝ) (g v x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (objective η g v)
      (InnerProductSpace.toDual ℝ _ (g + (1 / η) • (x - v))) x := by
  have hsum := (hasFDerivAt_inner_const g x).add ((hasFDerivAt_norm_sub_sq v x).const_mul (1 / (2 * η)))
  refine hsum.congr_fderiv ?_
  ext w
  simp [InnerProductSpace.toDual_apply_apply, inner_add_left, inner_smul_left]; ring

lemma objective_first_order_iff {d : ℕ} {η : ℝ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {g v Δ : EuclideanSpace ℝ (Fin d)}
    (hη : 0 < η) (hX : Convex ℝ X) (hΔ : Δ ∈ X) :
    IsMinOn (objective η g v) X Δ ↔
      ∀ u ∈ X, 0 ≤ ⟪η • g + (Δ - v), u - Δ⟫_ℝ := by
  constructor
  · intro hmin u hu
    have h1 := first_order_opt_of_isMinOn hX hΔ hu hmin (hasFDerivAt_objective η g v Δ)
    have h2 : η * ⟪g + (1 / η) • (Δ - v), u - Δ⟫_ℝ = ⟪η • g + (Δ - v), u - Δ⟫_ℝ := by
      rw [inner_add_left, inner_smul_left, inner_add_left, inner_smul_left]
      simp only [RCLike.conj_to_real]; field_simp [hη.ne']
    rw [← h2]; exact mul_nonneg hη.le h1
  · intro hvi u hu
    have h0 := hvi u hu
    have h1 : 0 ≤ ⟪g, u - Δ⟫_ℝ + (1 / η) * ⟪Δ - v, u - Δ⟫_ℝ := by
      have : ⟪g, u - Δ⟫_ℝ + (1 / η) * ⟪Δ - v, u - Δ⟫_ℝ = (1 / η) * ⟪η • g + (Δ - v), u - Δ⟫_ℝ := by
        rw [inner_add_left, inner_smul_left]; simp only [RCLike.conj_to_real]; field_simp [hη.ne']
      rw [this]; exact mul_nonneg (by positivity) h0
    have hsq : ‖u - v‖ ^ 2 = ‖Δ - v‖ ^ 2 + 2 * ⟪Δ - v, u - Δ⟫_ℝ + ‖u - Δ‖ ^ 2 := by
      have : u - v = (Δ - v) + (u - Δ) := by abel
      rw [this, norm_add_sq_real]
    show objective η g v Δ ≤ objective η g v u
    dsimp only [objective]
    have hlin : ⟪g, u⟫_ℝ = ⟪g, Δ⟫_ℝ + ⟪g, u - Δ⟫_ℝ := by
      conv_lhs => rw [show u = Δ + (u - Δ) by abel]
      rw [inner_add_right]
    rw [hlin, hsq]
    have hterm : 0 ≤ (1 / (2 * η)) * ‖u - Δ‖ ^ 2 := by positivity
    have hmul : (1 / (2 * η)) * (2 * ⟪Δ - v, u - Δ⟫_ℝ) = (1 / η) * ⟪Δ - v, u - Δ⟫_ℝ := by
      field_simp [hη.ne']
    linarith

lemma part1_eg_update {d : ℕ} {D η : ℝ} (hη : 0 < η)
    (g h v Δ w u : EuclideanSpace ℝ (Fin d))
    (hΔ : Δ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) D)
    (hw : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) D)
    (hu : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) D)
    (hminΔ : IsMinOn (objective η h v) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) D) Δ)
    (hminw : IsMinOn (objective η g v) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) D) w) :
    ⟪g, Δ - u⟫_ℝ ≤
      (1 / (2 * η)) * ‖u - v‖ ^ 2 - (1 / (2 * η)) * ‖u - w‖ ^ 2 +
      η * ‖h - g‖ ^ 2 - (1 / (2 * η)) * ‖Δ - v‖ ^ 2 -
      (1 / (4 * η)) * ‖Δ - w‖ ^ 2 := by
  have hconv : Convex ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) D) := convex_closedBall _ _
  have hvi1 := (objective_first_order_iff hη hconv hΔ).mp hminΔ w hw
  have hvi2 := (objective_first_order_iff hη hconv hw).mp hminw u hu
  have h1 : ⟪g, w - u⟫_ℝ ≤ (1 / η) * ⟪w - v, u - w⟫_ℝ := by
    rw [inner_add_left, inner_smul_left] at hvi2; simp only [RCLike.conj_to_real] at hvi2
    have hneg : ⟪g, u - w⟫_ℝ = -⟪g, w - u⟫_ℝ := by rw [← inner_neg_right, neg_sub]
    rw [hneg] at hvi2
    have hle : η * ⟪g, w - u⟫_ℝ ≤ ⟪w - v, u - w⟫_ℝ := by linarith
    have hm := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 1 / η)
    rwa [← mul_assoc, one_div_mul_cancel hη.ne', one_mul] at hm
  have h2 : ⟪h, Δ - w⟫_ℝ ≤ (1 / η) * ⟪Δ - v, w - Δ⟫_ℝ := by
    rw [inner_add_left, inner_smul_left] at hvi1; simp only [RCLike.conj_to_real] at hvi1
    have hneg : ⟪h, w - Δ⟫_ℝ = -⟪h, Δ - w⟫_ℝ := by rw [← inner_neg_right, neg_sub]
    rw [hneg] at hvi1
    have hle : η * ⟪h, Δ - w⟫_ℝ ≤ ⟪Δ - v, w - Δ⟫_ℝ := by linarith
    have hm := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 1 / η)
    rwa [← mul_assoc, one_div_mul_cancel hη.ne', one_mul] at hm
  have htp1 : 2 * ⟪w - v, u - w⟫_ℝ = ‖u - v‖ ^ 2 - ‖w - v‖ ^ 2 - ‖u - w‖ ^ 2 := by
    have : u - v = (w - v) + (u - w) := by abel
    rw [this, norm_add_sq_real]; ring
  have htp2 : 2 * ⟪Δ - v, w - Δ⟫_ℝ = ‖w - v‖ ^ 2 - ‖Δ - v‖ ^ 2 - ‖Δ - w‖ ^ 2 := by
    have : w - v = (Δ - v) + (w - Δ) := by abel
    rw [this, norm_add_sq_real, norm_sub_rev w Δ]; ring
  have hyoung : ⟪g - h, Δ - w⟫_ℝ ≤ η * ‖h - g‖ ^ 2 + (1 / (4 * η)) * ‖Δ - w‖ ^ 2 := by
    have hcs : ⟪g - h, Δ - w⟫_ℝ ≤ ‖g - h‖ * ‖Δ - w‖ := real_inner_le_norm _ _
    have h0 : 0 ≤ (2 * η * ‖h - g‖ - ‖Δ - w‖) ^ 2 := sq_nonneg _
    rw [norm_sub_rev g h] at hcs
    have hm := mul_le_mul_of_nonneg_left (show ‖h - g‖ * ‖Δ - w‖ ≤
      η * ‖h - g‖ ^ 2 * (4 * η) / (4 * η) + ‖Δ - w‖ ^ 2 / (4 * η) by
      field_simp [hη.ne']; nlinarith) one_pos.le
    field_simp [hη.ne'] at hm ⊢; nlinarith
  have hsplit : ⟪g, Δ - u⟫_ℝ = ⟪g, w - u⟫_ℝ + ⟪h, Δ - w⟫_ℝ + ⟪g - h, Δ - w⟫_ℝ := by
    have hd : Δ - u = (w - u) + (Δ - w) := by abel
    rw [hd, inner_add_right, inner_sub_left]; ring
  have h1' : ⟪g, w - u⟫_ℝ ≤ (1 / (2 * η)) * (‖u - v‖ ^ 2 - ‖w - v‖ ^ 2 - ‖u - w‖ ^ 2) := by
    rw [← htp1]; have : (1 / η) * ⟪w - v, u - w⟫_ℝ = (1 / (2 * η)) * (2 * ⟪w - v, u - w⟫_ℝ) := by field_simp [hη.ne']
    linarith
  have h2' : ⟪h, Δ - w⟫_ℝ ≤ (1 / (2 * η)) * (‖w - v‖ ^ 2 - ‖Δ - v‖ ^ 2 - ‖Δ - w‖ ^ 2) := by
    rw [← htp2]; have : (1 / η) * ⟪Δ - v, w - Δ⟫_ℝ = (1 / (2 * η)) * (2 * ⟪Δ - v, w - Δ⟫_ℝ) := by field_simp [hη.ne']
    linarith
  have hring : (1 / (2 * η)) * (‖u - v‖ ^ 2 - ‖w - v‖ ^ 2 - ‖u - w‖ ^ 2) +
      (1 / (2 * η)) * (‖w - v‖ ^ 2 - ‖Δ - v‖ ^ 2 - ‖Δ - w‖ ^ 2) +
      (η * ‖h - g‖ ^ 2 + (1 / (4 * η)) * ‖Δ - w‖ ^ 2) =
      (1 / (2 * η)) * ‖u - v‖ ^ 2 - (1 / (2 * η)) * ‖u - w‖ ^ 2 +
      η * ‖h - g‖ ^ 2 - (1 / (2 * η)) * ‖Δ - v‖ ^ 2 -
      (1 / (4 * η)) * ‖Δ - w‖ ^ 2 := by field_simp [hη.ne']; ring
  linarith

/-! ### Part 2: Taylor remainders for `HessianLip`, Lemma 4.1, Prop C.1, Lemma 4.3, Theorem 4.1 -/

lemma hessLip_grad_taylor {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hL : HessianLip f L) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖gradE f y - gradE f x - hessE f x (y - x)‖ ≤ (L / 2) * ‖y - x‖ ^ 2 := by
  let w := y - x
  let g : ℝ → EuclideanSpace ℝ (Fin d) := fun t => gradE f (x + t • w) - gradE f x - t • hessE f x w
  have hg_der : ∀ t : ℝ, HasDerivAt g ((hessE f (x + t • w) - hessE f x) w) t := fun t => by
    have h1 := hasDerivAt_gradE_line hL x w t
    have h2 : HasDerivAt (fun s : ℝ => s • hessE f x w) (hessE f x w) t := by
      simpa using (hasDerivAt_id t).smul_const (hessE f x w)
    exact ((h1.sub_const (gradE f x)).sub h2).congr_deriv (by simp [ContinuousLinearMap.sub_apply])
  have hcont_h : Continuous (hessE f) :=
    (LipschitzWith.of_dist_le_mul (K := ⟨L, hL.1.le⟩) fun a b => by
      rw [dist_eq_norm, dist_eq_norm]; exact hL.2.2 a b).continuous
  have hint : IntervalIntegrable (fun t : ℝ => (hessE f (x + t • w) - hessE f x) w) MeasureTheory.volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    exact ((hcont_h.comp (continuous_const.add (continuous_id.smul continuous_const))).sub continuous_const).clm_apply continuous_const
  have hftc : ∫ t in (0 : ℝ)..1, (hessE f (x + t • w) - hessE f x) w = g 1 - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg_der t) hint
  have hg1 : g 1 - g 0 = gradE f y - gradE f x - hessE f x (y - x) := by
    simp [g, w]
  rw [← hg1, ← hftc]
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(hessE f (x + t • w) - hessE f x) w‖ ≤ L * ‖w‖ ^ 2 * t := fun t ht => by
    calc ‖(hessE f (x + t • w) - hessE f x) w‖
        ≤ ‖hessE f (x + t • w) - hessE f x‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (L * ‖(x + t • w) - x‖) * ‖w‖ := mul_le_mul_of_nonneg_right (hL.2.2 _ _) (norm_nonneg _)
      _ = L * (|t| * ‖w‖) * ‖w‖ := by rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      _ = L * ‖w‖ ^ 2 * t := by rw [abs_of_nonneg ht.1]; ring
  calc ‖∫ t in (0 : ℝ)..1, (hessE f (x + t • w) - hessE f x) w‖
      ≤ ∫ t in (0 : ℝ)..1, ‖(hessE f (x + t • w) - hessE f x) w‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, L * ‖w‖ ^ 2 * t :=
        intervalIntegral.integral_mono_on zero_le_one hint.norm (Continuous.intervalIntegrable (by fun_prop) 0 1) hbd
    _ = (L / 2) * ‖w‖ ^ 2 := by
        rw [intervalIntegral.integral_const_mul, integral_id]; ring

lemma hessLip_cubic_taylor {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hL : HessianLip f L) (x y : EuclideanSpace ℝ (Fin d)) :
    |f y - f x - ⟪gradE f x, y - x⟫_ℝ - ((1 : ℝ) / 2) * ⟪hessE f x (y - x), y - x⟫_ℝ| ≤
      (L / 6) * ‖y - x‖ ^ 3 := by
  let w := y - x
  let φ : ℝ → ℝ := fun t =>
    f (x + t • w) - f x - t * ⟪gradE f x, w⟫_ℝ - (t ^ 2 / 2) * ⟪hessE f x w, w⟫_ℝ
  have hdiff : Differentiable ℝ f := hL.2.1.differentiable (by decide)
  have hφ_der : ∀ t : ℝ, HasDerivAt φ ⟪gradE f (x + t • w) - gradE f x - t • hessE f x w, w⟫_ℝ t := fun t => by
    have h1 := hasDerivAt_comp_line hdiff x w t
    have h2 : HasDerivAt (fun s : ℝ => s * ⟪gradE f x, w⟫_ℝ) ⟪gradE f x, w⟫_ℝ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪gradE f x, w⟫_ℝ
    have h3 : HasDerivAt (fun s : ℝ => (s ^ 2 / 2) * ⟪hessE f x w, w⟫_ℝ) (t * ⟪hessE f x w, w⟫_ℝ) t :=
      (((hasDerivAt_pow 2 t).div_const 2).mul_const ⟪hessE f x w, w⟫_ℝ).congr_deriv (by ring)
    exact (((h1.sub_const (f x)).sub h2).sub h3).congr_deriv (by
      rw [inner_sub_left, inner_sub_left, inner_smul_left]; simp)
  have hcont_g : Continuous (gradE f) :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap.continuous).comp
      ((contDiff_succ_iff_fderiv.mp (show ContDiff ℝ ((1 : ℕ∞) + 1) f from hL.2.1)).2.2.continuous)
  have hint : IntervalIntegrable (fun t : ℝ => ⟪gradE f (x + t • w) - gradE f x - t • hessE f x w, w⟫_ℝ)
      MeasureTheory.volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    exact (((hcont_g.comp (continuous_const.add (continuous_id.smul continuous_const))).sub continuous_const).sub
      (continuous_id.smul continuous_const)).inner continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hφ_der t) hint
  have hφ1 : φ 1 - φ 0 = f y - f x - ⟪gradE f x, y - x⟫_ℝ - ((1 : ℝ) / 2) * ⟪hessE f x (y - x), y - x⟫_ℝ := by
    simp [φ, w]
  rw [← hφ1, ← hftc]
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |⟪gradE f (x + t • w) - gradE f x - t • hessE f x w, w⟫_ℝ| ≤ (L / 2) * ‖w‖ ^ 3 * t ^ 2 := fun t ht => by
    have hgt := hessLip_grad_taylor hL x (x + t • w)
    rw [add_sub_cancel_left, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at hgt
    calc |⟪gradE f (x + t • w) - gradE f x - t • hessE f x w, w⟫_ℝ|
        ≤ ‖gradE f (x + t • w) - gradE f x - t • hessE f x w‖ * ‖w‖ := abs_real_inner_le_norm _ _
      _ ≤ (L / 2 * (t * ‖w‖) ^ 2) * ‖w‖ := mul_le_mul_of_nonneg_right hgt (norm_nonneg _)
      _ = (L / 2) * ‖w‖ ^ 3 * t ^ 2 := by ring
  calc |∫ t in (0 : ℝ)..1, ⟪gradE f (x + t • w) - gradE f x - t • hessE f x w, w⟫_ℝ|
      ≤ ∫ t in (0 : ℝ)..1, |⟪gradE f (x + t • w) - gradE f x - t • hessE f x w, w⟫_ℝ| :=
        by simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm (f := fun t : ℝ => ⟪gradE f (x + t • w) - gradE f x - t • hessE f x w, w⟫_ℝ) zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, (L / 2) * ‖w‖ ^ 3 * t ^ 2 :=
        intervalIntegral.integral_mono_on zero_le_one hint.abs (((continuous_const.mul (continuous_pow 2)) : Continuous fun t : ℝ => (L / 2) * ‖w‖ ^ 3 * t ^ 2).intervalIntegrable 0 1) hbd
    _ = (L / 6) * ‖w‖ ^ 3 := by
        rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring

lemma midpoint_descent_bound {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hL : HessianLip f L) (x Δ : EuclideanSpace ℝ (Fin d)) :
    ⟪gradE f (x + ((1 : ℝ) / 2) • Δ), Δ⟫_ℝ ≤
      f (x + Δ) - f x + (L / 24) * ‖Δ‖ ^ 3 := by
  let y := x + ((1 : ℝ) / 2) • Δ
  have h1 := hessLip_cubic_taylor hL y (x + Δ)
  have h2 := hessLip_cubic_taylor hL y x
  have hd1 : (x + Δ) - y = ((1 : ℝ) / 2) • Δ := by dsimp [y]; module
  have hd2 : x - y = (-(1 : ℝ) / 2) • Δ := by dsimp [y]; module
  rw [hd1, inner_smul_right, map_smul, inner_smul_left, inner_smul_right, norm_smul, Real.norm_eq_abs] at h1
  rw [hd2, inner_smul_right, map_smul, inner_smul_left, inner_smul_right, norm_smul, Real.norm_eq_abs] at h2
  simp only [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    show |-(1 : ℝ) / 2| = 1 / 2 by norm_num] at h1 h2
  have hb1 := (abs_le.mp h1).1
  have hb2 := (abs_le.mp h2).2
  norm_num at hb1 hb2
  linarith

lemma part2_o2nc_clean {d K T : ℕ} {L D fstar : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (x y Δ : ℕ → EuclideanSpace ℝ (Fin d))
    (hK : 0 < K) (hT : 0 < T) (hD : 0 < D) (hL : HessianLip f L) (hlow : ∀ w, fstar ≤ f w)
    (hstep : ∀ n < K * T,
      Δ (n + 1) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) D ∧
      y (n + 1) = x n + ((1 : ℝ) / 2) • Δ (n + 1) ∧
      x (n + 1) = x n + Δ (n + 1)) :
    let u : ℕ → EuclideanSpace ℝ (Fin d) := fun k =>
      let s := ∑ j ∈ Finset.range T, gradE f (y (k * T + j + 1))
      if s = 0 then 0 else (-(D / ‖s‖)) • s
    let ybar : ℕ → EuclideanSpace ℝ (Fin d) := fun k =>
      ((1 : ℝ) / T) • ∑ j ∈ Finset.range T, y (k * T + j + 1)
    ((1 : ℝ) / K) * ∑ k ∈ Finset.range K, ‖gradE f (ybar k)‖ ≤
      (f (x 0) - fstar) / (D * K * T) +
      shiftingRegret f K T y Δ u / (D * K * T) +
      L * (T : ℝ) ^ 2 * D ^ 2 := by
  intro u ybar
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hneg_desc : ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range T,
      (-⟪gradE f (y (k * T + j + 1)), Δ (k * T + j + 1)⟫_ℝ) ≤
      (f (x 0) - fstar) + (L / 24) * (K * T : ℝ) * D ^ 3 := by
    have hflat : ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range T,
        (-⟪gradE f (y (k * T + j + 1)), Δ (k * T + j + 1)⟫_ℝ) =
        ∑ n ∈ Finset.range (K * T), (-⟪gradE f (y (n + 1)), Δ (n + 1)⟫_ℝ) := by
      clear * -
      induction K with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]
    rw [hflat]
    have hpt : ∀ n < K * T,
        -⟪gradE f (y (n + 1)), Δ (n + 1)⟫_ℝ ≤
          f (x n) - f (x (n + 1)) + (L / 24) * D ^ 3 := fun n hn => by
      obtain ⟨hΔn, hyn, hxn⟩ := hstep n hn
      have hnd : ‖Δ (n + 1)‖ ≤ D := by simpa [Metric.mem_closedBall, dist_zero_right] using hΔn
      have h1 := hessLip_cubic_taylor hL (y (n + 1)) (x (n + 1))
      have h2 := hessLip_cubic_taylor hL (y (n + 1)) (x n)
      have hd1 : x (n + 1) - y (n + 1) = ((1 : ℝ) / 2) • Δ (n + 1) := by rw [hxn, hyn]; module
      have hd2 : x n - y (n + 1) = (-(1 : ℝ) / 2) • Δ (n + 1) := by rw [hyn]; module
      rw [hd1, inner_smul_right, map_smul, inner_smul_left, inner_smul_right, norm_smul, Real.norm_eq_abs] at h1
      rw [hd2, inner_smul_right, map_smul, inner_smul_left, inner_smul_right, norm_smul, Real.norm_eq_abs] at h2
      simp only [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), show |-(1 : ℝ) / 2| = 1 / 2 by norm_num] at h1 h2
      have hb1 := (abs_le.mp h1).2
      have hb2 := (abs_le.mp h2).1
      norm_num at hb1 hb2
      have hc : ‖Δ (n + 1)‖ ^ 3 ≤ D ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hnd 3
      linarith [mul_le_mul_of_nonneg_left hc (by linarith [hL.1] : 0 ≤ L / 24)]
    have htel : ∑ n ∈ Finset.range (K * T), (f (x n) - f (x (n + 1))) = f (x 0) - f (x (K * T)) :=
      sum_range_sub_rev (fun n => f (x n)) (K * T)
    calc ∑ n ∈ Finset.range (K * T), (-⟪gradE f (y (n + 1)), Δ (n + 1)⟫_ℝ)
        ≤ ∑ n ∈ Finset.range (K * T), (f (x n) - f (x (n + 1)) + (L / 24) * D ^ 3) :=
          Finset.sum_le_sum fun n hn => hpt n (Finset.mem_range.mp hn)
      _ = f (x 0) - f (x (K * T)) + (L / 24) * (K * T : ℝ) * D ^ 3 := by
          rw [Finset.sum_add_distrib, htel, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast; ring
      _ ≤ (f (x 0) - fstar) + (L / 24) * (K * T : ℝ) * D ^ 3 := by linarith [hlow (x (K * T))]
  have hD_sum_s : D * ∑ k ∈ Finset.range K, ‖∑ j ∈ Finset.range T, gradE f (y (k * T + j + 1))‖ ≤
      (f (x 0) - fstar) + shiftingRegret f K T y Δ u + (L / 24) * (K * T : ℝ) * D ^ 3 := by
    have heq_u : ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range T,
        (-⟪gradE f (y (k * T + j + 1)), u k⟫_ℝ) =
        D * ∑ k ∈ Finset.range K, ‖∑ j ∈ Finset.range T, gradE f (y (k * T + j + 1))‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      set s := ∑ j ∈ Finset.range T, gradE f (y (k * T + j + 1))
      rw [Finset.sum_neg_distrib, ← sum_inner, ← inner_neg_right]
      dsimp only [u]
      by_cases hs : s = 0
      · change ⟪s, -(if s = 0 then (0 : EuclideanSpace ℝ (Fin d)) else (-(D / ‖s‖)) • s)⟫_ℝ = D * ‖s‖
        simp [hs]
      · change ⟪s, -(if s = 0 then (0 : EuclideanSpace ℝ (Fin d)) else (-(D / ‖s‖)) • s)⟫_ℝ = D * ‖s‖
        rw [if_neg hs, neg_smul, neg_neg, inner_smul_right, real_inner_self_eq_norm_sq]
        have hn : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs
        field_simp [hn]
    have hsplit : shiftingRegret f K T y Δ u +
        ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range T, (-⟪gradE f (y (k * T + j + 1)), Δ (k * T + j + 1)⟫_ℝ) =
        ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range T, (-⟪gradE f (y (k * T + j + 1)), u k⟫_ℝ) := by
      dsimp only [shiftingRegret]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_sub_right]; ring
    linarith [hneg_desc, heq_u, hsplit]
  -- Bound ‖gradE f (ybar k) - (1/T) ∑ gradE f (y_{kT+j+1})‖ ≤ (L/2) T² D²
  have havg_err : ∀ k < K,
      T * ‖gradE f (ybar k)‖ ≤
        ‖∑ j ∈ Finset.range T, gradE f (y (k * T + j + 1))‖ + (L / 2) * (T : ℝ) ^ 3 * D ^ 2 := by
    intro k hk
    have hdiff_dist : ∀ j1 < T, ∀ j2 < T,
        ‖y (k * T + j1 + 1) - y (k * T + j2 + 1)‖ ≤ (T : ℝ) * D := by
      intro j1 hj1 j2 hj2
      have hsub_le : ∀ a b : ℕ, a ≤ b → b < T →
          ‖y (k * T + b + 1) - y (k * T + a + 1)‖ ≤ ((b - a : ℕ) : ℝ) * D := by
        intro a b hab hb
        induction hab with
        | refl => simp
        | @step c hac ih =>
          have h1 := hstep (k * T + c) (by nlinarith)
          have h2 := hstep (k * T + c + 1) (by nlinarith)
          have hd1 : ‖Δ (k * T + c + 1)‖ ≤ D := by simpa [Metric.mem_closedBall, dist_zero_right] using h1.1
          have hd2 : ‖Δ (k * T + c + 2)‖ ≤ D := by simpa [Metric.mem_closedBall, dist_zero_right] using h2.1
          have hdiff : y (k * T + (c + 1) + 1) - y (k * T + c + 1) =
              ((1 : ℝ) / 2) • Δ (k * T + c + 1) + ((1 : ℝ) / 2) • Δ (k * T + c + 2) := by
            have := h1.2.1; have := h1.2.2; have := h2.2.1
            rw [show k * T + (c + 1) + 1 = (k * T + c + 1) + 1 by omega]
            rw [h2.2.1, h1.2.2, h1.2.1]; module
          have hstep_bd : ‖y (k * T + (c + 1) + 1) - y (k * T + c + 1)‖ ≤ D := by
            rw [hdiff]
            calc ‖((1 : ℝ) / 2) • Δ (k * T + c + 1) + ((1 : ℝ) / 2) • Δ (k * T + c + 2)‖
                ≤ ‖((1 : ℝ) / 2) • Δ (k * T + c + 1)‖ + ‖((1 : ℝ) / 2) • Δ (k * T + c + 2)‖ := norm_add_le _ _
              _ = (1 / 2) * ‖Δ (k * T + c + 1)‖ + (1 / 2) * ‖Δ (k * T + c + 2)‖ := by
                  simp [norm_smul]
              _ ≤ D := by linarith
          calc ‖y (k * T + (c + 1) + 1) - y (k * T + a + 1)‖
              ≤ ‖y (k * T + (c + 1) + 1) - y (k * T + c + 1)‖ +
                ‖y (k * T + c + 1) - y (k * T + a + 1)‖ := by
                  simpa [sub_add_sub_cancel] using norm_add_le (y (k * T + (c + 1) + 1) - y (k * T + c + 1)) (y (k * T + c + 1) - y (k * T + a + 1))
            _ ≤ D + ((c - a : ℕ) : ℝ) * D := add_le_add hstep_bd (ih (by omega))
            _ = (((c + 1) - a : ℕ) : ℝ) * D := by
                rw [Nat.succ_sub hac]; push_cast; ring
      rcases le_total j2 j1 with h | h
      · calc ‖y (k * T + j1 + 1) - y (k * T + j2 + 1)‖
            ≤ ((j1 - j2 : ℕ) : ℝ) * D := hsub_le j2 j1 h hj1
          _ ≤ (T : ℝ) * D := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j1 - j2 ≤ T)) hD.le
      · rw [norm_sub_rev]
        calc ‖y (k * T + j2 + 1) - y (k * T + j1 + 1)‖
            ≤ ((j2 - j1 : ℕ) : ℝ) * D := hsub_le j1 j2 h hj2
          _ ≤ (T : ℝ) * D := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j2 - j1 ≤ T)) hD.le
    have hdist_bar : ∀ j < T, ‖y (k * T + j + 1) - ybar k‖ ≤ (T : ℝ) * D := fun j hj => by
      have heq : y (k * T + j + 1) - ybar k =
          ((1 : ℝ) / T) • ∑ j' ∈ Finset.range T, (y (k * T + j + 1) - y (k * T + j' + 1)) := by
        dsimp only [ybar]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div_mul_cancel hTr.ne', one_smul]
      rw [heq, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc ((1 : ℝ) / T) * ‖∑ j' ∈ Finset.range T, (y (k * T + j + 1) - y (k * T + j' + 1))‖
          ≤ ((1 : ℝ) / T) * ∑ j' ∈ Finset.range T, ‖y (k * T + j + 1) - y (k * T + j' + 1)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ ((1 : ℝ) / T) * ∑ _j' ∈ Finset.range T, ((T : ℝ) * D) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j' hj' => hdiff_dist j hj j' (Finset.mem_range.mp hj')) (by positivity)
        _ = (T : ℝ) * D := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hTr.ne']
    have hzero_sum : ∑ j ∈ Finset.range T, hessE f (ybar k) (y (k * T + j + 1) - ybar k) = 0 := by
      rw [← map_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range]
      dsimp only [ybar]
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_one_div_cancel hTr.ne', one_smul, sub_self, map_zero]
    have hsum_err : ‖(∑ j ∈ Finset.range T, gradE f (y (k * T + j + 1))) -
        (T : ℝ) • gradE f (ybar k)‖ ≤ (L / 2) * (T : ℝ) ^ 3 * D ^ 2 := by
      have hrew : (∑ j ∈ Finset.range T, gradE f (y (k * T + j + 1))) - (T : ℝ) • gradE f (ybar k) =
          ∑ j ∈ Finset.range T,
            (gradE f (y (k * T + j + 1)) - gradE f (ybar k) -
              hessE f (ybar k) (y (k * T + j + 1) - ybar k)) := by
        rw [Finset.sum_sub_distrib, hzero_sum, sub_zero, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ]
      rw [hrew]
      calc ‖∑ j ∈ Finset.range T,
            (gradE f (y (k * T + j + 1)) - gradE f (ybar k) -
              hessE f (ybar k) (y (k * T + j + 1) - ybar k))‖
          ≤ ∑ j ∈ Finset.range T,
            ‖gradE f (y (k * T + j + 1)) - gradE f (ybar k) -
              hessE f (ybar k) (y (k * T + j + 1) - ybar k)‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range T, (L / 2) * ‖y (k * T + j + 1) - ybar k‖ ^ 2 :=
            Finset.sum_le_sum fun j _ => hessLip_grad_taylor hL (ybar k) (y (k * T + j + 1))
        _ ≤ ∑ _j ∈ Finset.range T, (L / 2) * ((T : ℝ) * D) ^ 2 :=
            Finset.sum_le_sum fun j hj =>
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hdist_bar j (Finset.mem_range.mp hj)) 2) (by linarith [hL.1])
        _ = (L / 2) * (T : ℝ) ^ 3 * D ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have htri : ‖(T : ℝ) • gradE f (ybar k)‖ ≤
        ‖∑ j ∈ Finset.range T, gradE f (y (k * T + j + 1))‖ +
        ‖(∑ j ∈ Finset.range T, gradE f (y (k * T + j + 1))) - (T : ℝ) • gradE f (ybar k)‖ := by
      have : (T : ℝ) • gradE f (ybar k) =
          (∑ j ∈ Finset.range T, gradE f (y (k * T + j + 1))) -
          ((∑ j ∈ Finset.range T, gradE f (y (k * T + j + 1))) - (T : ℝ) • gradE f (ybar k)) := by abel
      conv_lhs => rw [this]
      exact norm_sub_le _ _
    rw [norm_smul, Real.norm_of_nonneg hTr.le] at htri
    linarith
  have hsum_bar : (T : ℝ) * ∑ k ∈ Finset.range K, ‖gradE f (ybar k)‖ ≤
      (∑ k ∈ Finset.range K, ‖∑ j ∈ Finset.range T, gradE f (y (k * T + j + 1))‖) +
      (L / 2) * (K : ℝ) * (T : ℝ) ^ 3 * D ^ 2 := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.range K, (T : ℝ) * ‖gradE f (ybar k)‖
        ≤ ∑ k ∈ Finset.range K, (‖∑ j ∈ Finset.range T, gradE f (y (k * T + j + 1))‖ +
            (L / 2) * (T : ℝ) ^ 3 * D ^ 2) :=
          Finset.sum_le_sum fun k hk => havg_err k (Finset.mem_range.mp hk)
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hpos : 0 < D * K * T := by positivity
  have hT2_ge1 : (1 : ℝ) ≤ (T : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ T := by exact_mod_cast hT
    nlinarith
  have h24_le : (L / 24) * ((K : ℝ) * (T : ℝ)) * D ^ 3 ≤ (L / 24) * (K : ℝ) * (T : ℝ) ^ 3 * D ^ 3 := by
    have hc : 0 ≤ (L / 24) * (K : ℝ) * (T : ℝ) * D ^ 3 := by have := hL.1; positivity
    nlinarith [hT2_ge1, hc]
  have hmul : D * (T : ℝ) * ∑ k ∈ Finset.range K, ‖gradE f (ybar k)‖ ≤
      (f (x 0) - fstar) + shiftingRegret f K T y Δ u +
      (L / 24 + L / 2) * (K : ℝ) * (T : ℝ) ^ 3 * D ^ 3 := by
    have h1 := mul_le_mul_of_nonneg_left hsum_bar hD.le
    linarith [h1, hD_sum_s, h24_le]
  have h13 : (L / 24 + L / 2) * (K : ℝ) * (T : ℝ) ^ 3 * D ^ 3 ≤ L * (K : ℝ) * (T : ℝ) ^ 3 * D ^ 3 := by
    nlinarith [hL.1, show 0 ≤ (K : ℝ) * (T : ℝ) ^ 3 * D ^ 3 by positivity]
  have hfin : (((1 : ℝ) / K) * ∑ k ∈ Finset.range K, ‖gradE f (ybar k)‖) * (D * K * T) ≤
      ((f (x 0) - fstar) / (D * K * T) + shiftingRegret f K T y Δ u / (D * K * T) +
        L * (T : ℝ) ^ 2 * D ^ 2) * (D * K * T) := by
    have hLHS : (((1 : ℝ) / K) * ∑ k ∈ Finset.range K, ‖gradE f (ybar k)‖) * (D * K * T) =
        D * (T : ℝ) * ∑ k ∈ Finset.range K, ‖gradE f (ybar k)‖ := by field_simp [hKr.ne']
    have hRHS : ((f (x 0) - fstar) / (D * K * T) + shiftingRegret f K T y Δ u / (D * K * T) +
        L * (T : ℝ) ^ 2 * D ^ 2) * (D * K * T) =
        (f (x 0) - fstar) + shiftingRegret f K T y Δ u + L * (K : ℝ) * (T : ℝ) ^ 3 * D ^ 3 := by
      field_simp [hpos.ne']
    rw [hLHS, hRHS]; linarith [hmul, h13]
  exact le_of_mul_le_mul_right hfin hpos

lemma hasFDerivAt_explObj {d : ℕ} {η : ℝ}
    {H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hsym : ∀ a b, ⟪H a, b⟫_ℝ = ⟪a, H b⟫_ℝ)
    (g Δn vn w : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun x => ⟪g, x⟫_ℝ + ((1 : ℝ) / 4) * ⟪H (x - Δn), x - Δn⟫_ℝ +
        (1 / (2 * η)) * ‖x - vn‖ ^ 2)
      (InnerProductSpace.toDual ℝ _ (g + ((1 : ℝ) / 2) • H (w - Δn) + (1 / η) • (w - vn))) w := by
  have h1 := hasFDerivAt_inner_const g w
  have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) => ⟪H (x - Δn), x - Δn⟫_ℝ)
      ((2 : ℝ) • InnerProductSpace.toDual ℝ _ (H (w - Δn))) w := by
    have hs : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) => x - Δn)
        (ContinuousLinearMap.id ℝ _) w := (hasFDerivAt_id w).sub_const Δn
    have hHs : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) => H (x - Δn)) H w :=
      (H.hasFDerivAt.comp w hs).congr_fderiv (by ext u; simp)
    refine (hHs.inner ℝ hs).congr_fderiv ?_
    ext u
    simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
    rw [real_inner_comm (w - Δn) (H u), ← hsym (w - Δn) u]; ring
  have h3 := hasFDerivAt_norm_sub_sq vn w
  refine ((h1.add (h2.const_mul (1 / 4))).add (h3.const_mul (1 / (2 * η)))).congr_fderiv ?_
  ext u; simp [InnerProductSpace.toDual_apply_apply, inner_add_left, inner_smul_left]; ring

lemma part2_impli_expli {d : ℕ} {η : ℝ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (g Δn vn Δ1 : EuclideanSpace ℝ (Fin d))
    (hη : 0 < η) (hX : Convex ℝ X) (hΔ1 : Δ1 ∈ X)
    (hsym : ∀ a b, ⟪H a, b⟫_ℝ = ⟪a, H b⟫_ℝ) :
    let h1 := g + (((1 : ℝ) / 2) • H (Δ1 - Δn))
    let explObj := fun w => ⟪g, w⟫_ℝ + ((1 : ℝ) / 4) * ⟪H (w - Δn), w - Δn⟫_ℝ +
      (1 / (2 * η)) * ‖w - vn‖ ^ 2
    (IsMinOn (objective η h1 vn) X Δ1 ↔
      ∀ u ∈ X, 0 ≤ ⟪g + ((1 : ℝ) / 2) • H (Δ1 - Δn) + (1 / η) • (Δ1 - vn), u - Δ1⟫_ℝ) ∧
    (IsMinOn explObj X Δ1 → IsMinOn (objective η h1 vn) X Δ1) ∧
    ((∀ v : EuclideanSpace ℝ (Fin d), -(2 / η) * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ) →
      (IsMinOn (objective η h1 vn) X Δ1 ↔ IsMinOn explObj X Δ1)) := by
  intro h1 explObj
  have hiff : IsMinOn (objective η h1 vn) X Δ1 ↔
      ∀ u ∈ X, 0 ≤ ⟪g + ((1 : ℝ) / 2) • H (Δ1 - Δn) + (1 / η) • (Δ1 - vn), u - Δ1⟫_ℝ := by
    rw [objective_first_order_iff hη hX hΔ1]
    constructor <;> intro hv u hu
    · have := mul_nonneg (by positivity : 0 ≤ 1 / η) (hv u hu)
      have heq : (1 / η) * ⟪η • h1 + (Δ1 - vn), u - Δ1⟫_ℝ =
          ⟪g + ((1 : ℝ) / 2) • H (Δ1 - Δn) + (1 / η) • (Δ1 - vn), u - Δ1⟫_ℝ := by
        dsimp [h1]; simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]; field_simp [hη.ne']
      linarith
    · have := mul_nonneg hη.le (hv u hu)
      have heq : η * ⟪g + ((1 : ℝ) / 2) • H (Δ1 - Δn) + (1 / η) • (Δ1 - vn), u - Δ1⟫_ℝ =
          ⟪η • h1 + (Δ1 - vn), u - Δ1⟫_ℝ := by
        dsimp [h1]; simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]; field_simp [hη.ne']
      linarith
  have hfwd : IsMinOn explObj X Δ1 → IsMinOn (objective η h1 vn) X Δ1 := fun hmin => by
    rw [hiff]; intro u hu
    exact first_order_opt_of_isMinOn hX hΔ1 hu hmin (hasFDerivAt_explObj hsym g Δn vn Δ1)
  refine ⟨hiff, hfwd, fun hcurv => ⟨fun hmin u hu => ?_, hfwd⟩⟩
  have hvi := hiff.mp hmin u hu
  have hexp : explObj u - explObj Δ1 =
      ⟪g + ((1 : ℝ) / 2) • H (Δ1 - Δn) + (1 / η) • (Δ1 - vn), u - Δ1⟫_ℝ +
      ((1 : ℝ) / 4) * (⟪H (u - Δ1), u - Δ1⟫_ℝ + (2 / η) * ‖u - Δ1‖ ^ 2) := by
    dsimp only [explObj]
    have hq1 : ⟪H (u - Δn), u - Δn⟫_ℝ =
        ⟪H (Δ1 - Δn), Δ1 - Δn⟫_ℝ + 2 * ⟪H (Δ1 - Δn), u - Δ1⟫_ℝ + ⟪H (u - Δ1), u - Δ1⟫_ℝ := by
      have : u - Δn = (Δ1 - Δn) + (u - Δ1) := by abel
      rw [this, map_add, inner_add_left, inner_add_right, inner_add_right,
        hsym (u - Δ1) (Δ1 - Δn), real_inner_comm (u - Δ1) (H (Δ1 - Δn))]; ring
    have hq2 : ‖u - vn‖ ^ 2 = ‖Δ1 - vn‖ ^ 2 + 2 * ⟪Δ1 - vn, u - Δ1⟫_ℝ + ‖u - Δ1‖ ^ 2 := by
      have : u - vn = (Δ1 - vn) + (u - Δ1) := by abel
      rw [this, norm_add_sq_real]
    have hl : ⟪g, u⟫_ℝ = ⟪g, Δ1⟫_ℝ + ⟪g, u - Δ1⟫_ℝ := by
      conv_lhs => rw [show u = Δ1 + (u - Δ1) by abel]
      rw [inner_add_right]
    rw [hq1, hq2, hl, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real]; field_simp [hη.ne']; ring
  have hcurv' : 0 ≤ ⟪H (u - Δ1), u - Δ1⟫_ℝ + (2 / η) * ‖u - Δ1‖ ^ 2 := by
    linarith [hcurv (u - Δ1)]
  show explObj Δ1 ≤ explObj u
  linarith [hexp, hvi, hcurv']

lemma part2_reg {d m K T : ℕ} {L D fstar : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x0 : EuclideanSpace ℝ (Fin d)}
    (x y z Δ v : ℕ → EuclideanSpace ℝ (Fin d))
    (hm : 1 ≤ m) (hD : 0 < D) (hL : HessianLip f L) (_hlow : ∀ w, fstar ≤ f w)
    (hrun : IsNALENRun f m (1 / (2 * ((m : ℝ) + 1) * L * D)) D x0 x y z Δ v)
    (u : ℕ → EuclideanSpace ℝ (Fin d))
    (hu : ∀ k < K, u k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) D) :
    shiftingRegret f K T y Δ u ≤ 5 * ((m : ℝ) + 1) * L * K * D ^ 3 := by
  set η : ℝ := 1 / (2 * ((m : ℝ) + 1) * L * D)
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hη : 0 < η := by dsimp [η]; have := hL.1; positivity
  obtain ⟨_, hΔ0, hv0, hstep⟩ := hrun
  have hΔ_bd : ∀ n, ‖Δ n‖ ≤ D := fun n => by
    cases n with
    | zero => simpa [Metric.mem_closedBall, dist_zero_right] using hΔ0
    | succ n => simpa [Metric.mem_closedBall, dist_zero_right] using (hstep n).2.1
  have hv_bd : ∀ n, ‖v n‖ ≤ D := fun n => by
    cases n with
    | zero => simpa [Metric.mem_closedBall, dist_zero_right] using hv0
    | succ n => simpa [Metric.mem_closedBall, dist_zero_right] using (hstep n).2.2.2.2.2.1
  have hz_diff : ∀ n : ℕ, ‖z n - z (snapIdx m n)‖ ≤ (m : ℝ) * D := fun n => by
    have hpi_le : snapIdx m n ≤ n := Nat.mul_div_le n m
    have hdiff_lt : n - snapIdx m n + 1 ≤ m := by
      dsimp [snapIdx]
      have h1 : n < m * (n / m + 1) := Nat.lt_mul_div_succ n (by omega : 0 < m)
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega
    have hx_sub_le : ∀ a b : ℕ, a ≤ b → ‖x b - x a‖ ≤ ((b - a : ℕ) : ℝ) * D := by
      intro a b hab
      induction hab with
      | refl => simp
      | @step c hac ih =>
        have hc := (hstep c).2.2.2.1
        calc ‖x (c + 1) - x a‖ = ‖Δ (c + 1) + (x c - x a)‖ := by rw [hc]; congr 1; abel
          _ ≤ ‖Δ (c + 1)‖ + ‖x c - x a‖ := norm_add_le _ _
          _ ≤ D + ((c - a : ℕ) : ℝ) * D := add_le_add (hΔ_bd (c + 1)) ih
          _ = (((c + 1) - a : ℕ) : ℝ) * D := by rw [Nat.succ_sub hac]; push_cast; ring
    have hz_eq : z n - z (snapIdx m n) = (x n - x (snapIdx m n)) + ((1 : ℝ) / 2) • Δ n - ((1 : ℝ) / 2) • Δ (snapIdx m n) := by
      rw [(hstep n).1, (hstep (snapIdx m n)).1]; module
    have htri : ‖z n - z (snapIdx m n)‖ ≤
        ‖x n - x (snapIdx m n)‖ + (1 / 2) * ‖Δ n‖ + (1 / 2) * ‖Δ (snapIdx m n)‖ := by
      rw [hz_eq]
      calc ‖(x n - x (snapIdx m n)) + ((1 : ℝ) / 2) • Δ n - ((1 : ℝ) / 2) • Δ (snapIdx m n)‖
          ≤ ‖(x n - x (snapIdx m n)) + ((1 : ℝ) / 2) • Δ n‖ + ‖((1 : ℝ) / 2) • Δ (snapIdx m n)‖ := norm_sub_le _ _
        _ ≤ ‖x n - x (snapIdx m n)‖ + ‖((1 : ℝ) / 2) • Δ n‖ + ‖((1 : ℝ) / 2) • Δ (snapIdx m n)‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ = _ := by simp [norm_smul]
    calc ‖z n - z (snapIdx m n)‖
        ≤ ((n - snapIdx m n : ℕ) : ℝ) * D + (1 / 2) * D + (1 / 2) * D := by
            linarith [htri, hx_sub_le _ _ hpi_le, hΔ_bd n, hΔ_bd (snapIdx m n)]
      _ = ((n - snapIdx m n + 1 : ℕ) : ℝ) * D := by push_cast; ring
      _ ≤ (m : ℝ) * D := mul_le_mul_of_nonneg_right (by exact_mod_cast hdiff_lt) hD.le
  set C := ((m : ℝ) + 1) * L * D
  have hC : 0 < C := by dsimp [C]; have := hL.1; positivity
  have hper_step : ∀ n : ℕ, ∀ uk ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) D,
      ⟪gradE f (y (n + 1)), Δ (n + 1) - uk⟫_ℝ ≤
        (1 / (2 * η)) * (‖uk - v n‖ ^ 2 - ‖uk - v (n + 1)‖ ^ 2) +
        (η * C ^ 2 / 2) * (‖Δ n - v n‖ ^ 2 - ‖Δ (n + 1) - v (n + 1)‖ ^ 2) := by
    intro n uk huk
    obtain ⟨hzn, hΔ1, hminΔ, hxn1, hyn1, hv1, hminv⟩ := hstep n
    set h1 := gradE f (z n) + ((1 : ℝ) / 2) • hessE f (z (snapIdx m n)) (Δ (n + 1) - Δ n)
    have hmin_imp : IsMinOn (objective η h1 (v n)) (Metric.closedBall 0 D) (Δ (n + 1)) :=
      (part2_impli_expli (gradE f (z n)) (Δ n) (v n) (Δ (n + 1)) hη (convex_closedBall _ _) hΔ1
        (hessE_symm hL _)).2.1 hminΔ
    have heg := part1_eg_update hη (gradE f (y (n + 1))) h1 (v n) (Δ (n + 1)) (v (n + 1)) uk
      hΔ1 hv1 huk hmin_imp hminv
    have hdy : y (n + 1) - z n = ((1 : ℝ) / 2) • (Δ (n + 1) - Δ n) := by rw [hyn1, hzn]; module
    have herr : ‖h1 - gradE f (y (n + 1))‖ ≤ (C / 2) * ‖Δ (n + 1) - Δ n‖ := by
      have hsplit : h1 - gradE f (y (n + 1)) =
          (hessE f (z (snapIdx m n)) - hessE f (z n)) (y (n + 1) - z n) -
          (gradE f (y (n + 1)) - gradE f (z n) - hessE f (z n) (y (n + 1) - z n)) := by
        dsimp [h1]; rw [hdy, map_smul, ContinuousLinearMap.sub_apply, map_smul, smul_sub]; abel
      have hny : ‖y (n + 1) - z n‖ = (1 / 2) * ‖Δ (n + 1) - Δ n‖ := by
        rw [hdy, norm_smul]; simp
      have hny_le : ‖y (n + 1) - z n‖ ≤ D := by
        rw [hny]; linarith [norm_sub_le (Δ (n + 1)) (Δ n), hΔ_bd (n + 1), hΔ_bd n]
      rw [hsplit]
      calc ‖(hessE f (z (snapIdx m n)) - hessE f (z n)) (y (n + 1) - z n) -
            (gradE f (y (n + 1)) - gradE f (z n) - hessE f (z n) (y (n + 1) - z n))‖
          ≤ ‖gradE f (y (n + 1)) - gradE f (z n) - hessE f (z n) (y (n + 1) - z n)‖ +
            ‖(hessE f (z (snapIdx m n)) - hessE f (z n)) (y (n + 1) - z n)‖ := by
            exact (norm_sub_le ((hessE f (z (snapIdx m n)) - hessE f (z n)) (y (n + 1) - z n)) (gradE f (y (n + 1)) - gradE f (z n) - hessE f (z n) (y (n + 1) - z n))).trans_eq (add_comm _ _)
        _ ≤ (L / 2) * ‖y (n + 1) - z n‖ ^ 2 +
            ‖hessE f (z (snapIdx m n)) - hessE f (z n)‖ * ‖y (n + 1) - z n‖ :=
            add_le_add (hessLip_grad_taylor hL _ _) (ContinuousLinearMap.le_opNorm _ _)
        _ ≤ (L / 2) * (D * ‖y (n + 1) - z n‖) +
            (L * ‖z (snapIdx m n) - z n‖) * ‖y (n + 1) - z n‖ := by
            refine add_le_add (mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg (y (n + 1) - z n)]) (by linarith [hL.1]))
              (mul_le_mul_of_nonneg_right (hL.2.2 _ _) (norm_nonneg _))
        _ ≤ (L / 2) * (D * ‖y (n + 1) - z n‖) + (L * ((m : ℝ) * D)) * ‖y (n + 1) - z n‖ := by
            rw [norm_sub_rev (z (snapIdx m n)) (z n)]
            refine add_le_add le_rfl (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hz_diff n) hL.1.le) (norm_nonneg _))
        _ ≤ (L * ((m : ℝ) + 1) * D) * ‖y (n + 1) - z n‖ := by
            nlinarith [hL.1, hD.le, norm_nonneg (y (n + 1) - z n)]
        _ = (C / 2) * ‖Δ (n + 1) - Δ n‖ := by rw [hny]; dsimp [C]; ring
    have herr_sq : η * ‖h1 - gradE f (y (n + 1))‖ ^ 2 ≤
        (η * C ^ 2 / 2) * (‖Δ (n + 1) - v n‖ ^ 2 + ‖Δ n - v n‖ ^ 2) := by
      have hsq1 : ‖h1 - gradE f (y (n + 1))‖ ^ 2 ≤ (C ^ 2 / 4) * ‖Δ (n + 1) - Δ n‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) herr 2
        nlinarith
      have hsq2 : ‖Δ (n + 1) - Δ n‖ ^ 2 ≤ 2 * (‖Δ (n + 1) - v n‖ ^ 2 + ‖Δ n - v n‖ ^ 2) := by
        have : Δ (n + 1) - Δ n = (Δ (n + 1) - v n) - (Δ n - v n) := by abel
        rw [this]
        have ht := norm_sub_le (Δ (n + 1) - v n) (Δ n - v n)
        nlinarith [norm_nonneg (Δ (n + 1) - v n), norm_nonneg (Δ n - v n),
          norm_nonneg ((Δ (n + 1) - v n) - (Δ n - v n)),
          sq_nonneg (‖Δ (n + 1) - v n‖ - ‖Δ n - v n‖)]
      have hsq_comb : ‖h1 - gradE f (y (n + 1))‖ ^ 2 ≤ (C ^ 2 / 2) * (‖Δ (n + 1) - v n‖ ^ 2 + ‖Δ n - v n‖ ^ 2) := by
        nlinarith [hsq1, hsq2, sq_nonneg C]
      nlinarith [hη, hsq_comb]
    have hcoeff1 : η * C ^ 2 / 2 ≤ 1 / (2 * η) := by
      dsimp [η, C]; have := hL.1; field_simp [hm_pos.ne', hL.1.ne', hD.ne']; nlinarith
    have hcoeff2 : η * C ^ 2 / 2 ≤ 1 / (4 * η) := by
      dsimp [η, C]; have := hL.1; field_simp [hm_pos.ne', hL.1.ne', hD.ne']; norm_num
    have hb1 : (η * C ^ 2 / 2) * ‖Δ (n + 1) - v n‖ ^ 2 ≤ (1 / (2 * η)) * ‖Δ (n + 1) - v n‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hcoeff1 (sq_nonneg _)
    have hb2 : (η * C ^ 2 / 2) * ‖Δ (n + 1) - v (n + 1)‖ ^ 2 ≤ (1 / (4 * η)) * ‖Δ (n + 1) - v (n + 1)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hcoeff2 (sq_nonneg _)
    linarith [heg, herr_sq, hb1, hb2]
  dsimp only [shiftingRegret]
  calc ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range T,
        ⟪gradE f (y (k * T + j + 1)), Δ (k * T + j + 1) - u k⟫_ℝ
      ≤ ∑ k ∈ Finset.range K, (5 * ((m : ℝ) + 1) * L * D ^ 3) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hsum_k : ∑ j ∈ Finset.range T,
            ⟪gradE f (y (k * T + j + 1)), Δ (k * T + j + 1) - u k⟫_ℝ ≤
            ∑ j ∈ Finset.range T,
              ((1 / (2 * η)) * (‖u k - v (k * T + j)‖ ^ 2 - ‖u k - v (k * T + (j + 1))‖ ^ 2) +
               (η * C ^ 2 / 2) * (‖Δ (k * T + j) - v (k * T + j)‖ ^ 2 -
                 ‖Δ (k * T + (j + 1)) - v (k * T + (j + 1))‖ ^ 2)) :=
          Finset.sum_le_sum fun j _ => by
            simpa [add_assoc] using hper_step (k * T + j) (u k) (hu k (Finset.mem_range.mp hk))
        have htel1 : ∑ j ∈ Finset.range T, (‖u k - v (k * T + j)‖ ^ 2 - ‖u k - v (k * T + (j + 1))‖ ^ 2) =
            ‖u k - v (k * T)‖ ^ 2 - ‖u k - v (k * T + T)‖ ^ 2 := by
          simpa using sum_range_sub_rev (fun j => ‖u k - v (k * T + j)‖ ^ 2) T
        have htel2 : ∑ j ∈ Finset.range T,
            (‖Δ (k * T + j) - v (k * T + j)‖ ^ 2 - ‖Δ (k * T + (j + 1)) - v (k * T + (j + 1))‖ ^ 2) =
            ‖Δ (k * T) - v (k * T)‖ ^ 2 - ‖Δ (k * T + T) - v (k * T + T)‖ ^ 2 := by
          simpa using sum_range_sub_rev (fun j => ‖Δ (k * T + j) - v (k * T + j)‖ ^ 2) T
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, htel1, htel2] at hsum_k
        have hu_bd : ‖u k‖ ≤ D := by simpa [Metric.mem_closedBall, dist_zero_right] using hu k (Finset.mem_range.mp hk)
        have hsq_u : ‖u k - v (k * T)‖ ^ 2 ≤ 4 * D ^ 2 := by
          have ht : ‖u k - v (k * T)‖ ≤ 2 * D := by linarith [norm_sub_le (u k) (v (k * T)), hu_bd, hv_bd (k * T)]
          exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans_eq (by ring)
        have hsq_d : ‖Δ (k * T) - v (k * T)‖ ^ 2 ≤ 4 * D ^ 2 := by
          have ht : ‖Δ (k * T) - v (k * T)‖ ≤ 2 * D := by linarith [norm_sub_le (Δ (k * T)) (v (k * T)), hΔ_bd (k * T), hv_bd (k * T)]
          exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans_eq (by ring)
        have h1 : 1 / (2 * η) = C := by dsimp [η, C]; field_simp [hm_pos.ne', hL.1.ne', hD.ne']
        have h2 : η * C ^ 2 / 2 = C / 4 := by dsimp [η, C]; field_simp [hm_pos.ne', hL.1.ne', hD.ne']; ring
        rw [h1, h2] at hsum_k
        have hb1 : C * (‖u k - v (k * T)‖ ^ 2 - ‖u k - v (k * T + T)‖ ^ 2) ≤ C * (4 * D ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith [hsq_u, sq_nonneg ‖u k - v (k * T + T)‖]) hC.le
        have hb2 : (C / 4) * (‖Δ (k * T) - v (k * T)‖ ^ 2 - ‖Δ (k * T + T) - v (k * T + T)‖ ^ 2) ≤ (C / 4) * (4 * D ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith [hsq_d, sq_nonneg ‖Δ (k * T + T) - v (k * T + T)‖]) (by positivity)
        calc _ ≤ C * (4 * D ^ 2) + (C / 4) * (4 * D ^ 2) := by linarith [hsum_k, hb1, hb2]
          _ = 5 * ((m : ℝ) + 1) * L * D ^ 3 := by dsimp [C]; ring
    _ = 5 * ((m : ℝ) + 1) * L * K * D ^ 3 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

lemma part2_alen_nc {d m N : ℕ} {L fstar ε : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (x0 : EuclideanSpace ℝ (Fin d))
    (hm : 1 ≤ m) (hε : 0 < ε) (hL : HessianLip f L) (hlow : ∀ w, fstar ≤ f w) :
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
          ‖gradE f ybar‖ ≤ ε) := by
  intro F0 T
  refine ⟨fun hF0 => ?_, fun hF0 hNT hN x y z Δ v hrun => ?_⟩
  · have hmin : IsMinOn f Set.univ x0 := fun w _ => by
      have : f x0 = fstar := by linarith
      exact this ▸ hlow w
    have hvi : ∀ u : EuclideanSpace ℝ (Fin d), 0 ≤ ⟪gradE f x0, u - x0⟫_ℝ := fun u =>
      first_order_opt_of_isMinOn convex_univ (Set.mem_univ _) (Set.mem_univ _) hmin
        (hasFDerivAt_of_gradE (hL.2.1.differentiable (by decide) x0))
    have h0 := hvi (x0 - gradE f x0)
    rw [sub_sub_cancel_left, inner_neg_right, real_inner_self_eq_norm_sq] at h0
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (gradE f x0)])
  · have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hm13_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 3) := Real.one_le_rpow hm1 (by norm_num)
    have hT_ge : (m : ℝ) ^ ((1 : ℝ) / 3) ≤ (T : ℝ) := Nat.le_ceil _
    have hT_pos : 0 < T := Nat.ceil_pos.mpr (by positivity)
    have hTr_pos : (0 : ℝ) < T := by exact_mod_cast hT_pos
    have hT_le : (T : ℝ) ≤ 2 * (m : ℝ) ^ ((1 : ℝ) / 3) := by
      have := Nat.ceil_lt_add_one (by positivity : 0 ≤ (m : ℝ) ^ ((1 : ℝ) / 3))
      linarith
    set K := N / T
    have hK_pos : 0 < K := Nat.div_pos (by omega) hT_pos
    have hKr_pos : (0 : ℝ) < K := by exact_mod_cast hK_pos
    have hKT_le : K * T ≤ N := Nat.div_mul_le_self N T
    have hKT_ge : (N : ℝ) / 2 ≤ (K : ℝ) * (T : ℝ) := by
      have h1 : N < T * (K + 1) := Nat.lt_mul_div_succ N hT_pos
      have h1' : N ≤ K * T + T := by rw [Nat.mul_add, Nat.mul_one, mul_comm T K] at h1; omega
      have h1r : (N : ℝ) ≤ (K : ℝ) * (T : ℝ) + (T : ℝ) := by exact_mod_cast h1'
      have h2r : 2 * (T : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNT
      linarith
    have hNr_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    set D := (F0 / ((N : ℝ) * L * (m : ℝ) ^ ((2 : ℝ) / 3))) ^ ((1 : ℝ) / 3)
    have hD_pos : 0 < D := by dsimp [D]; have := hL.1; positivity
    set u : ℕ → EuclideanSpace ℝ (Fin d) := fun k =>
      let s := ∑ j ∈ Finset.range T, gradE f (y (k * T + j + 1))
      if s = 0 then 0 else (-(D / ‖s‖)) • s
    have hu_mem : ∀ k < K, u k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) D := fun k _ => by
      dsimp only [u]; split_ifs with hs
      · simpa [Metric.mem_closedBall, dist_zero_right] using hD_pos.le
      · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_pos (div_pos hD_pos (norm_pos_iff.mpr hs)), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hs)]
    have hreg := part2_reg (T := T) x y z Δ v hm hD_pos hL hlow hrun u hu_mem
    have ho2nc := part2_o2nc_clean x y Δ hK_pos hT_pos hD_pos hL hlow (fun n _ =>
      ⟨(hrun.2.2.2 n).2.1, (hrun.2.2.2 n).2.2.2.2.1, (hrun.2.2.2 n).2.2.2.1⟩)
    -- Bound RHS ≤ 16 * ((m^{1/3} * √L * F0) / N)^{2/3} ≤ ε
    set ybar : ℕ → EuclideanSpace ℝ (Fin d) := fun k =>
      ((1 : ℝ) / T) • ∑ j ∈ Finset.range T, y (k * T + j + 1)
    have hreg' : shiftingRegret f K T y Δ u / (D * K * T) ≤ 10 * (m : ℝ) ^ ((2 : ℝ) / 3) * L * D ^ 2 := by
      have hm_le : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by linarith
      have hm_pow : (m : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 3) = (m : ℝ) ^ ((2 : ℝ) / 3) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (m : ℝ)]
        rw [← Real.rpow_sub hm_pos]; norm_num
      have h1 : shiftingRegret f K T y Δ u / (D * K * T) ≤ 5 * ((m : ℝ) + 1) * L * D ^ 2 / T := by
        rw [div_le_div_iff₀ (by positivity) hTr_pos]
        exact (mul_le_mul_of_nonneg_right hreg hTr_pos.le).trans_eq (by ring)
      calc shiftingRegret f K T y Δ u / (D * K * T)
          ≤ 10 * (m : ℝ) * L * D ^ 2 / (m : ℝ) ^ ((1 : ℝ) / 3) := by
            calc _ ≤ 5 * ((m : ℝ) + 1) * L * D ^ 2 / T := h1
              _ ≤ 10 * (m : ℝ) * L * D ^ 2 / T := by
                  refine div_le_div_of_nonneg_right ?_ hTr_pos.le
                  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hL.1.le) (sq_nonneg D)
              _ ≤ 10 * (m : ℝ) * L * D ^ 2 / (m : ℝ) ^ ((1 : ℝ) / 3) :=
                  div_le_div_of_nonneg_left (by have := hL.1; positivity) (by positivity) hT_ge
        _ = 10 * (m : ℝ) ^ ((2 : ℝ) / 3) * L * D ^ 2 := by
            rw [show 10 * (m : ℝ) * L * D ^ 2 / (m : ℝ) ^ ((1 : ℝ) / 3) =
              10 * ((m : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 3)) * L * D ^ 2 by ring, hm_pow]
    have ht1 : (f (x 0) - fstar) / (D * K * T) ≤ 2 * F0 / (D * N) := by
      have hden : D * N / 2 ≤ D * K * T := by
        have := mul_le_mul_of_nonneg_left hKT_ge hD_pos.le; linarith
      rw [hrun.1, show 2 * F0 / (D * N) = F0 / (D * N / 2) by ring]
      exact div_le_div_of_nonneg_left hF0.le (by positivity) hden
    have ht3 : L * (T : ℝ) ^ 2 * D ^ 2 ≤ 4 * (m : ℝ) ^ ((2 : ℝ) / 3) * L * D ^ 2 := by
      have hsq : (T : ℝ) ^ 2 ≤ 4 * (m : ℝ) ^ ((2 : ℝ) / 3) := by
        have h1 := pow_le_pow_left₀ hTr_pos.le hT_le 2
        have h2 : ((m : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 = (m : ℝ) ^ ((2 : ℝ) / 3) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
        linarith
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hL.1.le) (sq_nonneg D)).trans_eq' (by ring) |>.trans_eq (by ring)
    set B := ((m : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt L * F0 / (N : ℝ)) ^ ((2 : ℝ) / 3)
    have hD3 : D ^ 3 = F0 / ((N : ℝ) * L * (m : ℝ) ^ ((2 : ℝ) / 3)) := by
      dsimp [D]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by have := hL.1; positivity)]; norm_num
    have hB_eq1 : (m : ℝ) ^ ((2 : ℝ) / 3) * L * D ^ 2 = B := by
      have hsq_pos : 0 < (m : ℝ) ^ ((2 : ℝ) / 3) * L * D ^ 2 := by have := hL.1; positivity
      have hB_pos : 0 < B := by dsimp [B]; have := hL.1; positivity
      have hc1 : ((m : ℝ) ^ ((2 : ℝ) / 3) * L * D ^ 2) ^ 3 = B ^ 3 := by
        have hm23 : ((m : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = (m : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
        have hm13 : ((m : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 = (m : ℝ) ^ ((2 : ℝ) / 3) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
        have hB3 : B ^ 3 = ((m : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt L * F0 / (N : ℝ)) ^ 2 := by
          dsimp [B]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by have := hL.1; positivity)]; norm_num
        have hLHS_pow : ((m : ℝ) ^ ((2 : ℝ) / 3) * L * D ^ 2) ^ 3 =
            (m : ℝ) ^ 2 * L * F0 ^ 2 / ((N : ℝ) ^ 2 * ((m : ℝ) ^ ((2 : ℝ) / 3)) ^ 2) := by
          rw [mul_pow, mul_pow, show (D ^ 2) ^ 3 = (D ^ 3) ^ 2 by ring, hD3, hm23, div_pow, mul_pow, mul_pow]
          have hm_ne : (m : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := by positivity
          field_simp [hNr_pos.ne', hL.1.ne', hm_ne]
        have hRHS_pow : ((m : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt L * F0 / (N : ℝ)) ^ 2 =
            (m : ℝ) ^ ((2 : ℝ) / 3) * L * F0 ^ 2 / (N : ℝ) ^ 2 := by
          rw [div_pow, mul_pow, mul_pow, hm13, Real.sq_sqrt hL.1.le]
        rw [hLHS_pow, hB3, hRHS_pow]
        have hm_ne : (m : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := by positivity
        have hm_div : (m : ℝ) ^ 2 / ((m : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 = (m : ℝ) ^ ((2 : ℝ) / 3) := by
          rw [← Real.rpow_natCast ((m : ℝ) ^ ((2 : ℝ) / 3)) 2, ← Real.rpow_mul hm_pos.le,
            show (m : ℝ) ^ 2 = (m : ℝ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub hm_pos]; norm_num
        rw [show (m : ℝ) ^ 2 * L * F0 ^ 2 / ((N : ℝ) ^ 2 * ((m : ℝ) ^ ((2 : ℝ) / 3)) ^ 2) =
            ((m : ℝ) ^ 2 / ((m : ℝ) ^ ((2 : ℝ) / 3)) ^ 2) * (L * F0 ^ 2 / (N : ℝ) ^ 2) by field_simp [hNr_pos.ne', hm_ne],
          hm_div]; ring
      exact (pow_left_inj₀ hsq_pos.le hB_pos.le (by norm_num : 3 ≠ 0)).mp hc1
    have hB_eq2 : F0 / (D * N) = B := by
      have : F0 / (D * N) = (m : ℝ) ^ ((2 : ℝ) / 3) * L * D ^ 2 := by
        field_simp [hD_pos.ne', hNr_pos.ne']
        have := congrArg (· * ((N : ℝ) * L * (m : ℝ) ^ ((2 : ℝ) / 3))) hD3
        have hden : (N : ℝ) * L * (m : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := by have := hL.1; positivity
        rw [div_mul_cancel₀ _ hden] at this; linarith
      rw [this, hB_eq1]
    have havg_le : ((1 : ℝ) / K) * ∑ k ∈ Finset.range K, ‖gradE f (ybar k)‖ ≤ 16 * B := by
      have ho2nc' : ((1 : ℝ) / K) * ∑ k ∈ Finset.range K, ‖gradE f (ybar k)‖ ≤
          (f (x 0) - fstar) / (D * K * T) + shiftingRegret f K T y Δ u / (D * K * T) +
            L * (T : ℝ) ^ 2 * D ^ 2 := ho2nc
      rw [show 10 * (m : ℝ) ^ ((2 : ℝ) / 3) * L * D ^ 2 = 10 * ((m : ℝ) ^ ((2 : ℝ) / 3) * L * D ^ 2) by ring, hB_eq1] at hreg'
      rw [show 4 * (m : ℝ) ^ ((2 : ℝ) / 3) * L * D ^ 2 = 4 * ((m : ℝ) ^ ((2 : ℝ) / 3) * L * D ^ 2) by ring, hB_eq1] at ht3
      rw [show 2 * F0 / (D * N) = 2 * (F0 / (D * N)) by ring, hB_eq2] at ht1
      linarith [ho2nc', hreg', ht1, ht3]
    have h16B_le : 16 * B ≤ ε := by
      have hrate : (m : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt L * F0 / (N : ℝ) ≤ (ε ^ ((3 : ℝ) / 2)) / 64 := by
        rw [div_le_div_iff₀ hNr_pos (by norm_num : (0 : ℝ) < 64)]
        have hmul := mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg hε.le ((3 : ℝ) / 2))
        have hcancel : ε ^ (-(3 : ℝ) / 2) * ε ^ ((3 : ℝ) / 2) = 1 := by
          rw [← Real.rpow_add hε]; norm_num
        rw [mul_assoc, hcancel, mul_one] at hmul
        linarith
      have hpow := Real.rpow_le_rpow (by have := hL.1; positivity) hrate (by norm_num : (0 : ℝ) ≤ 2 / 3)
      rw [Real.div_rpow (Real.rpow_nonneg hε.le _) (by norm_num : (0 : ℝ) ≤ 64),
        ← Real.rpow_mul hε.le, show (3 : ℝ) / 2 * (2 / 3) = 1 by norm_num, Real.rpow_one,
        show (64 : ℝ) ^ ((2 : ℝ) / 3) = 16 by
          rw [show (64 : ℝ) = (4 : ℝ) ^ 3 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num] at hpow
      calc 16 * B ≤ 16 * (ε / 16) := mul_le_mul_of_nonneg_left hpow (by norm_num)
        _ = ε := by ring
    have havg_ε : ((1 : ℝ) / K) * ∑ k ∈ Finset.range K, ‖gradE f (ybar k)‖ ≤ ε := le_trans havg_le h16B_le
    by_contra hnone; push Not at hnone
    have hgt : ∑ _k ∈ Finset.range K, ε < ∑ k ∈ Finset.range K, ‖gradE f (ybar k)‖ :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hK_pos.ne') fun k hk =>
        lt_of_not_ge (hnone k (Finset.mem_range.mp hk))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hgt
    have hlt := mul_lt_mul_of_pos_left hgt (by positivity : 0 < (1 : ℝ) / K)
    rw [← mul_assoc, one_div_mul_cancel hKr_pos.ne', one_mul] at hlt
    linarith [havg_ε, hlt]

/-! ### Part 3: Cubic regularizer `d(y) = ‖y‖³ / 3`, Lemma 5.2, and Lemma 5.3 -/

lemma hasFDerivAt_cubic_norm {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) => ‖z‖ ^ 3 / 3)
      (InnerProductSpace.toDual ℝ _ (‖y‖ • y)) y := by
  by_cases hy : y = 0
  · subst hy
    rw [norm_zero, zero_smul, map_zero, hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d)) (show 0 < Real.sqrt (3 * c) by positivity)] with h hh
    simp only [zero_add, norm_zero, zero_pow (by decide : 3 ≠ 0), zero_div, sub_zero,
      ContinuousLinearMap.zero_apply, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖h‖ ^ 3 / 3)]
    have hlt : ‖h‖ < Real.sqrt (3 * c) := by simpa [Metric.mem_ball, dist_zero_right] using hh
    have hsq : ‖h‖ ^ 2 ≤ 3 * c := by
      have := pow_le_pow_left₀ (norm_nonneg h) hlt.le 2
      rwa [Real.sq_sqrt (by positivity)] at this
    nlinarith [norm_nonneg h]
  · have hn_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hpow_der : HasDerivAt (fun t : ℝ => t ^ ((3 : ℝ) / 2) / 3)
        ((1 / 2) * (‖y‖ ^ 2) ^ ((1 : ℝ) / 2)) (‖y‖ ^ 2) :=
      ((Real.hasDerivAt_rpow_const (p := (3 : ℝ) / 2) (Or.inl (sq_pos_of_pos hn_pos).ne')).div_const 3).congr_deriv
        (by norm_num; ring)
    have hcomp := hpow_der.comp_hasFDerivAt y (hasFDerivAt_norm_sq y)
    refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by
      dsimp only [Function.comp_apply]; congr 1
      rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z)]; norm_num)).congr_fderiv ?_
    ext w
    rw [show (‖y‖ ^ 2) ^ ((1 : ℝ) / 2) = ‖y‖ by
      rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul (norm_nonneg y)]; norm_num]
    simp [InnerProductSpace.toDual_apply_apply, inner_smul_left]; ring

noncomputable def cubicHess {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  if y = 0 then 0
  else ‖y‖ • ContinuousLinearMap.id ℝ _ +
    (1 / ‖y‖) • (InnerProductSpace.toDual ℝ _ y).smulRight y

lemma cubicHess_symm {d : ℕ} (y a b : EuclideanSpace ℝ (Fin d)) :
    ⟪cubicHess y a, b⟫_ℝ = ⟪a, cubicHess y b⟫_ℝ := by
  dsimp only [cubicHess]; split_ifs with hy
  · simp
  · simp [hy, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      InnerProductSpace.toDual_apply_apply, real_inner_comm]; ring

lemma hasFDerivAt_cubic_grad {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) => ‖z‖ • z) (cubicHess y) y := by
  by_cases hy : y = 0
  · subst hy
    simp only [cubicHess, ↓reduceIte, hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d)) hc] with h hh
    simp only [zero_add, norm_zero, zero_smul, sub_zero, ContinuousLinearMap.zero_apply, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (norm_nonneg h)]
    have hlt : ‖h‖ < c := by simpa [Metric.mem_ball, dist_zero_right] using hh
    nlinarith [norm_nonneg h]
  · have hn_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hprod := (hasFDerivAt_norm_of_ne_zero hy).smul (hasFDerivAt_id y)
    refine hprod.congr_fderiv ?_
    simp only [cubicHess, hy, ↓reduceIte]
    ext w; simp [ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply]; ring

lemma opNorm_le_of_symm_quad {d : ℕ}
    {T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} {C : ℝ}
    (hC : 0 ≤ C) (hsym : ∀ a b, ⟪T a, b⟫_ℝ = ⟪a, T b⟫_ℝ)
    (hquad : ∀ h : EuclideanSpace ℝ (Fin d), |⟪T h, h⟫_ℝ| ≤ C * ‖h‖ ^ 2) :
    ‖T‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound T hC fun u => ?_
  by_cases hTu : T u = 0
  · simp [hTu]; positivity
  · by_cases hu : u = 0
    · simp [hu]
    · set v := (‖u‖ / ‖T u‖) • T u
      have hv_norm : ‖v‖ = ‖u‖ := by
        dsimp [v]; rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hTu)]
      have hpol : 4 * ⟪T u, v⟫_ℝ = ⟪T (u + v), u + v⟫_ℝ - ⟪T (u - v), u - v⟫_ℝ := by
        simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
        rw [hsym v u, real_inner_comm v (T u)]; ring
      have hpar : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
        rw [norm_add_sq_real, norm_sub_sq_real]; ring
      have h1 := (abs_le.mp (hquad (u + v))).2
      have h2 := (abs_le.mp (hquad (u - v))).1
      have huv : ⟪T u, v⟫_ℝ = ‖u‖ * ‖T u‖ := by
        dsimp [v]; rw [inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [norm_ne_zero_iff.mpr hTu]
      have hbd : ‖u‖ * ‖T u‖ ≤ C * ‖u‖ ^ 2 := by rw [hv_norm] at hpar; nlinarith [hpol, hpar, h1, h2, huv, hC]
      nlinarith [norm_pos_iff.mpr hu]

lemma cubicHess_lip {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ‖cubicHess x - cubicHess y‖ ≤ 2 * ‖x - y‖ := by
  refine opNorm_le_of_symm_quad (by positivity)
    (fun a b => by simp [ContinuousLinearMap.sub_apply, inner_sub_left, inner_sub_right, cubicHess_symm])
    (fun h => ?_)
  by_cases hh : h = 0
  · simp [hh]
  · -- Reduce to ‖h‖ = 1 by homogeneity
    set u := (‖h‖⁻¹) • h
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hh)]
    suffices hunit : |⟪(cubicHess x - cubicHess y) u, u⟫_ℝ| ≤ 2 * ‖x - y‖ by
      have hrew : h = ‖h‖ • u := by dsimp [u]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hh), one_smul]
      conv_lhs => rw [hrew]
      simp only [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      rw [show ‖h‖ * (‖h‖ * ⟪(cubicHess x - cubicHess y) u, u⟫_ℝ) =
        ‖h‖ ^ 2 * ⟪(cubicHess x - cubicHess y) u, u⟫_ℝ by ring,
        abs_mul, abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg ‖h‖]
    let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun z => if z = 0 then 0 else ‖z‖ + ⟪z, u⟫_ℝ ^ 2 / ‖z‖
    have hφ_eq : ∀ z, ⟪cubicHess z u, u⟫_ℝ = φ z := fun z => by
      dsimp only [cubicHess, φ]; split_ifs with hz
      · simp
      · simp [ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply,
          inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hu_norm]
        ring
    have hφ_bd0 : ∀ z, |φ z| ≤ 2 * ‖z‖ := fun z => by
      dsimp only [φ]; split_ifs with hz
      · simp [hz]
      · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
        have hcs : |⟪z, u⟫_ℝ| ≤ ‖z‖ := by simpa [hu_norm] using abs_real_inner_le_norm z u
        have hsq : ⟪z, u⟫_ℝ ^ 2 / ‖z‖ ≤ ‖z‖ := by
          rw [div_le_iff₀ hpos]; rw [← sq_abs ⟪z, u⟫_ℝ]; nlinarith [abs_nonneg ⟪z, u⟫_ℝ]
        rw [abs_of_nonneg (by positivity)]; linarith
    have hφ_der : ∀ z : EuclideanSpace ℝ (Fin d), z ≠ 0 →
        ∃ g : EuclideanSpace ℝ (Fin d),
          HasFDerivAt φ (InnerProductSpace.toDual ℝ _ g) z ∧ ‖g‖ ≤ 2 := fun z hz => by
      have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hnorm_der := hasFDerivAt_norm_of_ne_zero hz
      have hlin_der := hasFDerivAt_inner_right_const u z
      have hnum_der : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) => ⟪w, u⟫_ℝ ^ 2)
          ((2 * ⟪z, u⟫_ℝ) • InnerProductSpace.toDual ℝ _ u) z :=
        ((hlin_der.mul hlin_der).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun w => sq ⟪w, u⟫_ℝ)).congr_fderiv
          (by ext w; simp [InnerProductSpace.toDual_apply_apply]; ring)
      have hinv_der : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) => ‖w‖⁻¹)
          ((-(‖z‖ ^ 2)⁻¹) • ((1 / ‖z‖) • InnerProductSpace.toDual ℝ _ z)) z :=
        (hasDerivAt_inv hpos.ne').comp_hasFDerivAt z hnorm_der
      have hquot_der : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) => ⟪w, u⟫_ℝ ^ 2 / ‖w‖)
          (InnerProductSpace.toDual ℝ _ ((2 * ⟪z, u⟫_ℝ / ‖z‖) • u - (⟪z, u⟫_ℝ ^ 2 / ‖z‖ ^ 3) • z)) z := by
        refine ((hnum_der.mul hinv_der).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun w => (div_eq_mul_inv _ _).symm)).congr_fderiv ?_
        ext w; simp [InnerProductSpace.toDual_apply_apply, inner_sub_left, inner_smul_left]
        field_simp [hpos.ne']; ring
      have hsum_der := hnorm_der.add hquot_der
      have hloc : (fun w => ‖w‖ + ⟪w, u⟫_ℝ ^ 2 / ‖w‖) =ᶠ[nhds z] φ := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
        simp [φ, Set.mem_compl_singleton_iff.mp hw]
      set g := (1 / ‖z‖) • z + ((2 * ⟪z, u⟫_ℝ / ‖z‖) • u - (⟪z, u⟫_ℝ ^ 2 / ‖z‖ ^ 3) • z)
      refine ⟨g, ?_, ?_⟩
      · refine (hsum_der.congr_of_eventuallyEq hloc.symm).congr_fderiv ?_
        ext w; simp [g, InnerProductSpace.toDual_apply_apply, inner_add_left, inner_smul_left]
      · set t := ⟪z, u⟫_ℝ / ‖z‖
        have ht : t ^ 2 ≤ 1 := by
          have := abs_real_inner_le_norm z u; rw [hu_norm, mul_one] at this
          dsimp [t]; rw [div_pow, div_le_one (sq_pos_of_pos hpos), ← sq_abs ⟪z, u⟫_ℝ]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2
        have hgsq : ‖g‖ ^ 2 = 1 + 6 * t ^ 2 - 3 * t ^ 4 := by
          have hg_eq : g = ((1 - t ^ 2) / ‖z‖) • z + (2 * t) • u := by
            dsimp [g, t]
            rw [show (1 - (⟪z, u⟫_ℝ / ‖z‖) ^ 2) / ‖z‖ = 1 / ‖z‖ - ⟪z, u⟫_ℝ ^ 2 / ‖z‖ ^ 3 by
              field_simp [hpos.ne']]
            module
          rw [hg_eq, norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right]
          simp only [Real.norm_eq_abs, RCLike.conj_to_real, hu_norm, mul_one]
          rw [mul_pow, sq_abs, sq_abs]
          dsimp [t]; field_simp [hpos.ne']; ring
        nlinarith [norm_nonneg g, sq_nonneg (1 - t ^ 2)]
    rw [ContinuousLinearMap.sub_apply, inner_sub_left, hφ_eq x, hφ_eq y]
    by_cases hzero : ∃ s ∈ Set.Icc (0 : ℝ) 1, x + s • (y - x) = 0
    · obtain ⟨s, hs, hxs⟩ := hzero
      have htri : ‖x‖ + ‖y‖ = ‖x - y‖ := by
        have hx : x = s • (x - y) := by
          have h1 : x = -(s • (y - x)) := eq_neg_of_add_eq_zero_left hxs
          calc x = -(s • (y - x)) := h1
            _ = -(s • (-(x - y))) := by rw [show y - x = -(x - y) by abel]
            _ = s • (x - y) := by rw [smul_neg, neg_neg]
        have hy : y = (s - 1) • (x - y) := by
          calc y = x - (x - y) := by abel
            _ = s • (x - y) - (x - y) := by conv_lhs => arg 1; rw [hx]
            _ = s • (x - y) - (1 : ℝ) • (x - y) := by rw [one_smul]
            _ = (s - 1) • (x - y) := (sub_smul s 1 (x - y)).symm
        have hnx : ‖x‖ = s * ‖x - y‖ := by
          calc ‖x‖ = ‖s • (x - y)‖ := congrArg norm hx
            _ = s * ‖x - y‖ := by rw [norm_smul, Real.norm_of_nonneg hs.1]
        have hny : ‖y‖ = (1 - s) * ‖x - y‖ := by
          calc ‖y‖ = ‖(s - 1) • (x - y)‖ := congrArg norm hy
            _ = |s - 1| * ‖x - y‖ := by rw [norm_smul, Real.norm_eq_abs]
            _ = (1 - s) * ‖x - y‖ := by rw [abs_of_nonpos (by linarith [hs.2])]; ring
        linarith
      calc |φ x - φ y| ≤ |φ x| + |φ y| := abs_sub _ _
        _ ≤ 2 * ‖x‖ + 2 * ‖y‖ := add_le_add (hφ_bd0 x) (hφ_bd0 y)
        _ = 2 * ‖x - y‖ := by linarith
    · push Not at hzero
      have hbd_seg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ g : EuclideanSpace ℝ (Fin d),
          HasFDerivAt φ (InnerProductSpace.toDual ℝ _ g) (x + s • (y - x)) ∧ ‖g‖ ≤ 2 :=
        fun s hs => hφ_der _ (hzero s hs)
      have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s : ℝ => φ (x + s • (y - x)))
        (f' := fun s : ℝ => fderiv ℝ φ (x + s • (y - x)) (y - x))
        (C := 2 * ‖y - x‖)
        (fun s hs => by
          obtain ⟨g, hg, _⟩ := hbd_seg s hs
          have hl : HasDerivAt (fun t : ℝ => x + t • (y - x)) (y - x) s := by
            simpa using (hasDerivAt_id s).smul_const (y - x) |>.const_add x
          have hc := hg.comp_hasDerivAt s hl
          rw [hg.fderiv]; exact hc.hasDerivWithinAt)
        (fun s hs => by
          obtain ⟨g, hg, hgn⟩ := hbd_seg s hs
          rw [hg.fderiv]; simp only [InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs]
          exact le_trans (abs_real_inner_le_norm g (y - x)) (mul_le_mul_of_nonneg_right hgn (norm_nonneg _)))
        (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
      rw [show |φ x - φ y| = |φ y - φ x| by rw [abs_sub_comm], norm_sub_rev x y]
      simpa [Real.norm_eq_abs] using hmv

lemma cubic_strong_mono {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    (1 / 2 : ℝ) * ‖x - y‖ ^ 3 ≤ ⟪‖x‖ • x - ‖y‖ • y, x - y⟫_ℝ := by
  have h1 : ⟪‖x‖ • x - ‖y‖ • y, x - y⟫_ℝ =
      ‖x‖ ^ 3 + ‖y‖ ^ 3 - (‖x‖ + ‖y‖) * ⟪x, y⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left,
      inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm y x]
    simp; ring
  have h2 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := norm_sub_sq_real x y
  have h3 : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
  have h4 : 0 ≤ (‖x‖ + ‖y‖) * (‖x‖ - ‖y‖) ^ 2 := by positivity
  rw [h1]
  nlinarith [norm_nonneg x, norm_nonneg y, norm_nonneg (x - y)]

lemma convex_grad_mono {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (hconv : ConvexOn ℝ Set.univ f)
    (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪gradE f x - gradE f y, x - y⟫_ℝ := by
  have hsup : ∀ a b : EuclideanSpace ℝ (Fin d), f a + ⟪gradE f a, b - a⟫_ℝ ≤ f b := fun a b => by
    have hline : HasDerivAt (fun t : ℝ => f (a + t • (b - a))) ⟪gradE f a, b - a⟫_ℝ 0 := by
      simpa using hasDerivAt_comp_line hf a (b - a) 0
    have hle : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (f (a + t • (b - a)) - f a) / t ≤ f b - f a := by
      filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
      have hcv := hconv.2 (Set.mem_univ a) (Set.mem_univ b) (by linarith [ht.2] : 0 ≤ 1 - t) ht.1.le (by ring)
      have heq : (1 - t) • a + t • b = a + t • (b - a) := by module
      rw [heq] at hcv
      rw [div_le_iff₀ ht.1]; simp only [smul_eq_mul] at hcv; linarith
    have htend : Filter.Tendsto (fun t : ℝ => (f (a + t • (b - a)) - f a) / t)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds ⟪gradE f a, b - a⟫_ℝ) := by
      refine hline.tendsto_slope_zero_right.congr fun t => ?_
      simp [smul_eq_mul, inv_mul_eq_div]
    linarith [le_of_tendsto htend hle]
  have h1 := hsup x y
  have h2 := hsup y x
  have h1' : f y + ⟪gradE f y, x - y⟫_ℝ ≤ f x := h2
  have h2' : f x + ⟪gradE f x, y - x⟫_ℝ ≤ f y := h1
  have hflip : ⟪gradE f x, x - y⟫_ℝ = -⟪gradE f x, y - x⟫_ℝ := by rw [← inner_neg_right, neg_sub]
  rw [inner_sub_left]; linarith

lemma part3_cubic_grad_dom {d : ℕ} {L γ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (x ystar : EuclideanSpace ℝ (Fin d))
    (hγ : 0 < γ) (hL : HessianLip f L) (hconv : ConvexOn ℝ Set.univ f)
    (hmin : IsMinOn (proxCubic f x γ) Set.univ ystar) :
    HessianLip (proxCubic f x γ) (L + 2 * γ) ∧
    ∀ y : EuclideanSpace ℝ (Fin d),
      (3 / 2) * Real.sqrt (γ / 2) * (proxCubic f x γ y - proxCubic f x γ ystar) ≤
        ‖gradE (proxCubic f x γ) y‖ ^ ((3 : ℝ) / 2) ∧
      (γ / 2) * ‖y - ystar‖ ^ 2 ≤ ‖gradE (proxCubic f x γ) y‖ := by
  have hdiff_f : Differentiable ℝ f := hL.2.1.differentiable (by decide)
  have hgrad_prox : ∀ y, gradE (proxCubic f x γ) y = gradE f y + γ • (‖y - x‖ • (y - x)) := fun y => by
    have h1 := hasFDerivAt_of_gradE (hdiff_f y)
    have h2 : HasFDerivAt (fun z => (γ / 3) * ‖z - x‖ ^ 3)
        (InnerProductSpace.toDual ℝ _ (γ • (‖y - x‖ • (y - x)))) y := by
      have hc := (hasFDerivAt_cubic_norm (y - x)).comp y ((hasFDerivAt_id y).sub_const x)
      have hc' : HasFDerivAt (fun z => (γ / 3) * ‖z - x‖ ^ 3)
          (γ • ((InnerProductSpace.toDual ℝ _ (‖y - x‖ • (y - x))).comp (ContinuousLinearMap.id ℝ _))) y :=
        (hc.const_mul γ).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun z => by change (γ / 3) * ‖z - x‖ ^ 3 = γ * (‖z - x‖ ^ 3 / 3); ring)
      refine hc'.congr_fderiv ?_
      ext w; simp [InnerProductSpace.toDual_apply_apply, inner_smul_left]
    have hfd : fderiv ℝ (proxCubic f x γ) y =
        InnerProductSpace.toDual ℝ _ (gradE f y + γ • (‖y - x‖ • (y - x))) := by
      have hadd : HasFDerivAt (proxCubic f x γ)
          (InnerProductSpace.toDual ℝ _ (gradE f y) + InnerProductSpace.toDual ℝ _ (γ • (‖y - x‖ • (y - x)))) y :=
        h1.add h2
      rw [hadd.fderiv]; ext w; simp [InnerProductSpace.toDual_apply_apply, inner_add_left]
    change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (proxCubic f _ γ) _) = _
    rw [hfd, LinearIsometryEquiv.symm_apply_apply]
  have hhess_prox : ∀ y, hessE (proxCubic f x γ) y = hessE f y + γ • cubicHess (y - x) := fun y => by
    have h1 : HasFDerivAt (gradE f) (hessE f y) y := by
      have := (contDiff_succ_iff_fderiv.mp (show ContDiff ℝ ((1 : ℕ∞) + 1) f from hL.2.1)).2.2.differentiable (by decide)
      exact ((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.differentiable.comp this y).hasFDerivAt
    have h2 : HasFDerivAt (fun z => γ • (‖z - x‖ • (z - x))) (γ • cubicHess (y - x)) y :=
      (((hasFDerivAt_cubic_grad (y - x)).comp y ((hasFDerivAt_id y).sub_const x)).const_smul γ).congr_fderiv
        (by ext w; simp)
    have hfun : gradE (proxCubic f x γ) = fun z => gradE f z + γ • (‖z - x‖ • (z - x)) := funext hgrad_prox
    dsimp [hessE]; rw [hfun]; exact (h1.add h2).fderiv
  have hl_prox : HessianLip (proxCubic f x γ) (L + 2 * γ) := by
    have hlip : ∀ a b, ‖hessE (proxCubic f x γ) a - hessE (proxCubic f x γ) b‖ ≤ (L + 2 * γ) * ‖a - b‖ := by
      intro a b; rw [hhess_prox a, hhess_prox b]
      have : (hessE f a + γ • cubicHess (a - x)) - (hessE f b + γ • cubicHess (b - x)) =
          (hessE f a - hessE f b) + γ • (cubicHess (a - x) - cubicHess (b - x)) := by
        rw [smul_sub]; abel
      rw [this]
      calc ‖(hessE f a - hessE f b) + γ • (cubicHess (a - x) - cubicHess (b - x))‖
          ≤ ‖hessE f a - hessE f b‖ + γ * ‖cubicHess (a - x) - cubicHess (b - x)‖ := by
            simpa [norm_smul, abs_of_pos hγ] using norm_add_le (hessE f a - hessE f b) (γ • (cubicHess (a - x) - cubicHess (b - x)))
        _ ≤ L * ‖a - b‖ + γ * (2 * ‖(a - x) - (b - x)‖) :=
            add_le_add (hL.2.2 a b) (mul_le_mul_of_nonneg_left (cubicHess_lip _ _) hγ.le)
        _ = (L + 2 * γ) * ‖a - b‖ := by rw [sub_sub_sub_cancel_right]; ring
    have hcd_cubic : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin d) => ‖z - x‖ ^ 3 / 3) := by
      rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 from rfl, contDiff_succ_iff_fderiv]
      refine ⟨fun z => ((hasFDerivAt_cubic_norm (z - x)).comp z ((hasFDerivAt_id z).sub_const x)).differentiableAt,
        by simp, ?_⟩
      have hfd_eq : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) => ‖z - x‖ ^ 3 / 3) =
          fun z => InnerProductSpace.toDual ℝ _ (‖z - x‖ • (z - x)) := by
        funext z
        have hc := (hasFDerivAt_cubic_norm (z - x)).comp z ((hasFDerivAt_id z).sub_const x)
        have hcf : fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) => ‖w - x‖ ^ 3 / 3) z =
            (InnerProductSpace.toDual ℝ _ (‖z - x‖ • (z - x))).comp (ContinuousLinearMap.id ℝ _) := hc.fderiv
        rw [hcf]; ext w; simp
      rw [hfd_eq]
      refine (InnerProductSpace.toDual ℝ _).toContinuousLinearMap.contDiff.comp ?_
      change ContDiff ℝ ((0 : ℕ∞) + 1) _
      rw [contDiff_succ_iff_fderiv]
      refine ⟨fun z => ((hasFDerivAt_cubic_grad (z - x)).comp z ((hasFDerivAt_id z).sub_const x)).differentiableAt,
        by simp, ?_⟩
      have hfd2 : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) => ‖z - x‖ • (z - x)) =
          fun z => cubicHess (z - x) := by
        funext z
        have hc := (hasFDerivAt_cubic_grad (z - x)).comp z ((hasFDerivAt_id z).sub_const x)
        have hcf : fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) => ‖w - x‖ • (w - x)) z =
            (cubicHess (z - x)).comp (ContinuousLinearMap.id ℝ _) := hc.fderiv
        rw [hcf]; ext w; simp
      rw [hfd2]; change ContDiff ℝ 0 _; rw [contDiff_zero]
      exact (LipschitzWith.of_dist_le_mul (K := ⟨2, by norm_num⟩) fun a b => by
        rw [dist_eq_norm, dist_eq_norm]
        have h := cubicHess_lip (a - x) (b - x)
        rw [sub_sub_sub_cancel_right] at h; exact h).continuous
    refine ⟨by linarith [hL.1], ?_, hlip⟩
    have : proxCubic f x γ = fun z => f z + γ * (‖z - x‖ ^ 3 / 3) := by funext z; dsimp [proxCubic]; ring
    rw [this]; exact hL.2.1.add (contDiff_const.mul hcd_cubic)
  have hmono : ∀ a b, (γ / 2) * ‖a - b‖ ^ 3 ≤
      ⟪gradE (proxCubic f x γ) a - gradE (proxCubic f x γ) b, a - b⟫_ℝ := fun a b => by
    rw [hgrad_prox a, hgrad_prox b]
    have hsplit : (gradE f a + γ • (‖a - x‖ • (a - x))) - (gradE f b + γ • (‖b - x‖ • (b - x))) =
        (gradE f a - gradE f b) + γ • (‖a - x‖ • (a - x) - ‖b - x‖ • (b - x)) := by
      set u := ‖a - x‖ • (a - x); set v := ‖b - x‖ • (b - x)
      rw [smul_sub]; abel
    rw [hsplit, inner_add_left, inner_smul_left]
    have h1 := convex_grad_mono hdiff_f hconv a b
    have h2 := cubic_strong_mono (a - x) (b - x)
    rw [sub_sub_sub_cancel_right] at h2
    simp only [RCLike.conj_to_real]
    linarith [h1, mul_le_mul_of_nonneg_left h2 hγ.le]
  have hgrad_ystar : gradE (proxCubic f x γ) ystar = 0 := by
    have hdiff_p := hl_prox.2.1.differentiable (by decide)
    have hvi : ∀ u, 0 ≤ ⟪gradE (proxCubic f x γ) ystar, u - ystar⟫_ℝ := fun u =>
      first_order_opt_of_isMinOn convex_univ (Set.mem_univ _) (Set.mem_univ _) hmin
        (hasFDerivAt_of_gradE (hdiff_p ystar))
    have h0 := hvi (ystar - gradE (proxCubic f x γ) ystar)
    rw [sub_sub_cancel_left, inner_neg_right, real_inner_self_eq_norm_sq] at h0
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (gradE (proxCubic f x γ) ystar)])
  refine ⟨hl_prox, fun y => ⟨?_, ?_⟩⟩
  · -- Cubic lower bound via FTC along y -> ystar
    have hdiff_p := hl_prox.2.1.differentiable (by decide)
    have hcont_g : Continuous (gradE (proxCubic f x γ)) :=
      ((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.continuous).comp
        ((contDiff_succ_iff_fderiv.mp (show ContDiff ℝ ((1 : ℕ∞) + 1) (proxCubic f x γ) from hl_prox.2.1)).2.2.continuous)
    let w := ystar - y
    have hder : ∀ t : ℝ, HasDerivAt (fun s => proxCubic f x γ (y + s • w))
        ⟪gradE (proxCubic f x γ) (y + t • w), w⟫_ℝ t := fun t => hasDerivAt_comp_line hdiff_p y w t
    have hint : IntervalIntegrable (fun t : ℝ => ⟪gradE (proxCubic f x γ) (y + t • w), w⟫_ℝ)
        MeasureTheory.volume 0 1 :=
      Continuous.intervalIntegrable
        ((hcont_g.comp (continuous_const.add (continuous_id.smul continuous_const))).inner continuous_const) 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t) hint
    have hval : proxCubic f x γ ystar - proxCubic f x γ y =
        ∫ t in (0 : ℝ)..1, ⟪gradE (proxCubic f x γ) (y + t • w), w⟫_ℝ := by
      simpa [w] using hftc.symm
    have hlow_t : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ⟪gradE (proxCubic f x γ) y, w⟫_ℝ + (γ / 2) * ‖w‖ ^ 3 * t ^ 2 ≤
          ⟪gradE (proxCubic f x γ) (y + t • w), w⟫_ℝ := fun t ht => by
      by_cases ht0 : t = 0
      · subst ht0; simp
      · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have hm := hmono (y + t • w) y
        rw [add_sub_cancel_left, inner_smul_right, norm_smul, Real.norm_of_nonneg htp.le] at hm
        rw [inner_sub_left] at hm
        have := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 1 / t)
        field_simp [htp.ne'] at this; linarith
    have hlb : ⟪gradE (proxCubic f x γ) y, w⟫_ℝ + (γ / 6) * ‖w‖ ^ 3 ≤
        proxCubic f x γ ystar - proxCubic f x γ y := by
      rw [hval]
      have h1 := intervalIntegral.integral_mono_on zero_le_one
        (Continuous.intervalIntegrable (by fun_prop) 0 1) hint hlow_t
      rw [intervalIntegral.integral_add intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) 0 1),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow] at h1
      simp only [sub_zero, one_smul] at h1; norm_num at h1; linarith
    have hcs : -‖gradE (proxCubic f x γ) y‖ * ‖w‖ ≤ ⟪gradE (proxCubic f x γ) y, w⟫_ℝ := by
      have := (abs_le.mp (abs_real_inner_le_norm (gradE (proxCubic f x γ) y) w)).1; linarith
    set g := ‖gradE (proxCubic f x γ) y‖
    set r := ‖w‖
    set r0 := Real.sqrt (2 * g / γ)
    have hmin_r : -(2 / 3) * Real.sqrt (2 / γ) * g ^ ((3 : ℝ) / 2) ≤ -g * r + (γ / 6) * r ^ 3 := by
      have hr0_sq : r0 ^ 2 = 2 * g / γ := Real.sq_sqrt (by positivity)
      have hr0_val : -g * r0 + (γ / 6) * r0 ^ 3 = -(2 / 3) * Real.sqrt (2 / γ) * g ^ ((3 : ℝ) / 2) := by
        have h1 : g * r0 = Real.sqrt (2 / γ) * g ^ ((3 : ℝ) / 2) := by
          dsimp [r0]
          rw [show 2 * g / γ = (2 / γ) * g by ring, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow g]
          have hg0 : 0 ≤ g := norm_nonneg _
          have hpow : g ^ (1 : ℝ) * g ^ ((1 : ℝ) / 2) = g ^ ((3 : ℝ) / 2) := by
            rw [← Real.rpow_add' hg0 (by norm_num : (1 : ℝ) + 1 / 2 ≠ 0)]; norm_num
          calc g * (Real.sqrt (2 / γ) * g ^ ((1 : ℝ) / 2))
              = Real.sqrt (2 / γ) * (g ^ (1 : ℝ) * g ^ ((1 : ℝ) / 2)) := by rw [Real.rpow_one]; ring
            _ = Real.sqrt (2 / γ) * g ^ ((3 : ℝ) / 2) := by rw [hpow]
        rw [show r0 ^ 3 = r0 ^ 2 * r0 by ring, hr0_sq]
        have : -g * r0 + γ / 6 * (2 * g / γ * r0) = -(2 / 3) * (g * r0) := by field_simp [hγ.ne']; ring
        rw [this, h1]; ring
      rw [← hr0_val]
      have hfac : -g * r + (γ / 6) * r ^ 3 - (-g * r0 + (γ / 6) * r0 ^ 3) =
          (γ / 6) * (r - r0) ^ 2 * (r + 2 * r0) := by
        have hg_eq : g = (γ / 2) * r0 ^ 2 := by rw [hr0_sq]; field_simp [hγ.ne']
        rw [hg_eq]; ring
      have hnn : 0 ≤ (γ / 6) * (r - r0) ^ 2 * (r + 2 * r0) := by positivity
      linarith
    have hgap_le : proxCubic f x γ y - proxCubic f x γ ystar ≤
        (2 / 3) * Real.sqrt (2 / γ) * g ^ ((3 : ℝ) / 2) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hgap_le (by positivity : 0 ≤ (3 / 2) * Real.sqrt (γ / 2))
    have hcancel : (3 / 2) * Real.sqrt (γ / 2) * ((2 / 3) * Real.sqrt (2 / γ)) = 1 := by
      have : Real.sqrt (γ / 2) * Real.sqrt (2 / γ) = 1 := by
        rw [← Real.sqrt_mul (by positivity)]; field_simp [hγ.ne']; norm_num
      linarith
    calc (3 / 2) * Real.sqrt (γ / 2) * (proxCubic f x γ y - proxCubic f x γ ystar)
        ≤ (3 / 2) * Real.sqrt (γ / 2) * ((2 / 3) * Real.sqrt (2 / γ) * g ^ ((3 : ℝ) / 2)) := hmul
      _ = ((3 / 2) * Real.sqrt (γ / 2) * ((2 / 3) * Real.sqrt (2 / γ))) * g ^ ((3 : ℝ) / 2) := by ring
      _ = g ^ ((3 : ℝ) / 2) := by rw [hcancel, one_mul]
  · have hm := hmono y ystar
    rw [hgrad_ystar, sub_zero] at hm
    have hcs := real_inner_le_norm (gradE (proxCubic f x γ) y) (y - ystar)
    by_cases h0 : ‖y - ystar‖ = 0
    · simp [h0]
    · have hp : 0 < ‖y - ystar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith

lemma part3_sub_solver {d m : ℕ} {L σ γ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (x ystar : EuclideanSpace ℝ (Fin d))
    (hm : 2 ≤ m) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hγ : 0 < γ)
    (hL : HessianLip f L) (hconv : ConvexOn ℝ Set.univ f)
    (hmin : IsMinOn (proxCubic f x γ) Set.univ ystar) :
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
      IsMSPoint f σ γ x (yseq (S + 1)) := by
  intro M N S T yseq hcrn hstep
  obtain ⟨hl_prox, hgd⟩ := part3_cubic_grad_dom x ystar hγ hL hconv hmin
  set fp := proxCubic f x γ
  have hM : 0 < M := hl_prox.1
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1 : 1 ≤ m := by omega
  have hMg_gt2 : 2 < M / γ := by dsimp [M]; rw [lt_div_iff₀ hγ]; linarith [hL.1]
  have hN_ge : 128 * (m : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt (M / γ) ≤ (N : ℝ) := Nat.le_ceil _
  have hN_pos : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have hNr_pos : (0 : ℝ) < N := by exact_mod_cast hN_pos
  have h2T_le_N : 2 * T ≤ N := by
    have hm13 : (1 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 3) := Real.one_le_rpow (by exact_mod_cast hm1) (by norm_num)
    have hT_le : (T : ℝ) ≤ 2 * (m : ℝ) ^ ((1 : ℝ) / 3) := by
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (m : ℝ) ^ ((1 : ℝ) / 3))]
    have hsq2 : (1 : ℝ) ≤ Real.sqrt (M / γ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    exact_mod_cast (by nlinarith [hN_ge, hT_le, hsq2] : (2 * T : ℝ) ≤ N)
  have hF0 : fp (yseq 0) - fp ystar ≤ (M / 3) * ‖ystar - x‖ ^ 3 := by
    have ht1 := (abs_le.mp (hessLip_cubic_taylor hl_prox x (yseq 0))).2
    have hmin0 : fp x + ⟪gradE fp x, yseq 0 - x⟫_ℝ +
        ((1 : ℝ) / 2) * ⟪hessE fp x (yseq 0 - x), yseq 0 - x⟫_ℝ + (M / 6) * ‖yseq 0 - x‖ ^ 3 ≤
        fp x + ⟪gradE fp x, ystar - x⟫_ℝ +
        ((1 : ℝ) / 2) * ⟪hessE fp x (ystar - x), ystar - x⟫_ℝ + (M / 6) * ‖ystar - x‖ ^ 3 :=
      hcrn (Set.mem_univ ystar)
    have ht2 := (abs_le.mp (hessLip_cubic_taylor hl_prox x ystar)).1
    linarith
  have hcall : ∀ s ≤ S,
      ‖gradE fp (yseq (s + 1))‖ ≤
        16 * ((m : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt M * (fp (yseq s) - fp ystar) / (N : ℝ)) ^ ((2 : ℝ) / 3) := by
    intro s hs
    set Fs := fp (yseq s) - fp ystar
    rcases hstep s hs with ⟨h0, heq⟩ | ⟨hFs_pos, x', y', z', Δ', v', hrun, k, hk, hy_eq, hy_min⟩
    · rw [heq]
      have hgrad0 := (part2_alen_nc (N := N) (yseq s) hm1 one_pos hl_prox (fun w => hmin (Set.mem_univ w))).1 h0
      rw [hgrad0, norm_zero]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg (div_nonneg
        (mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (sub_nonneg.mpr (hmin (Set.mem_univ _))))
        (Nat.cast_nonneg _)) _)
    · set εs := 16 * ((m : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt M * Fs / (N : ℝ)) ^ ((2 : ℝ) / 3)
      have hεs_pos : 0 < εs := by dsimp [εs]; positivity
      have hN_cond : 64 * (m : ℝ) ^ ((1 : ℝ) / 3) * Fs * Real.sqrt M * εs ^ (-(3 : ℝ) / 2) ≤ (N : ℝ) := by
        have hp : εs ^ (-(3 : ℝ) / 2) =
            (1 / 64) * ((m : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt M * Fs / (N : ℝ))⁻¹ := by
          dsimp [εs]
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 16) (by positivity),
            ← Real.rpow_mul (by positivity), show (2 : ℝ) / 3 * (-(3 : ℝ) / 2) = -1 by norm_num,
            Real.rpow_neg_one, show (16 : ℝ) ^ (-(3 : ℝ) / 2) = 1 / 64 by
              rw [show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num)]; norm_num]
        rw [hp]
        have hpos_m : 0 < (m : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt M * Fs := by positivity
        field_simp [hNr_pos.ne', hpos_m.ne']; rw [div_self hFs_pos.ne']
      obtain ⟨k', hk', hbd'⟩ := (part2_alen_nc (yseq s) hm1 hεs_pos hl_prox (fun w => hmin (Set.mem_univ w))).2
        hFs_pos h2T_le_N hN_cond x' y' z' Δ' v' hrun
      exact le_trans (hy_min k' hk') hbd'
  have hdecay : ∀ s ≤ S, fp (yseq s) - fp ystar ≤ (1 / 2 : ℝ) ^ s * (fp (yseq 0) - fp ystar) := by
    intro s hs
    induction s with
    | zero => simp
    | @succ t ih =>
      have hgrad := hcall t (by omega)
      have hdom := (hgd (yseq (t + 1))).1
      have hpow : ‖gradE fp (yseq (t + 1))‖ ^ ((3 : ℝ) / 2) ≤
          64 * (m : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt M * (fp (yseq t) - fp ystar) / (N : ℝ) := by
        have := Real.rpow_le_rpow (norm_nonneg _) hgrad (by norm_num : (0 : ℝ) ≤ 3 / 2)
        have hFt_nn : 0 ≤ fp (yseq t) - fp ystar := sub_nonneg.mpr (hmin (Set.mem_univ _))
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 16) (Real.rpow_nonneg (by positivity) _),
          ← Real.rpow_mul (by positivity),
          show (2 : ℝ) / 3 * (3 / 2) = 1 by norm_num, Real.rpow_one,
          show (16 : ℝ) ^ ((3 : ℝ) / 2) = 64 by
            rw [show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num)]; norm_num] at this
        exact this.trans_eq (by ring)
      have hFt : 0 ≤ fp (yseq t) - fp ystar := sub_nonneg.mpr (hmin (Set.mem_univ _))
      have hcoef : (64 * (m : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt M / (N : ℝ)) ≤
          (1 / 2) * ((3 / 2) * Real.sqrt (γ / 2)) := by
        rw [div_le_iff₀ hNr_pos]
        have hsqrt_rel : Real.sqrt M = Real.sqrt (M / γ) * Real.sqrt γ := by
          rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hγ.ne']
        have hsq2 : Real.sqrt (γ / 2) = Real.sqrt γ / Real.sqrt 2 := Real.sqrt_div hγ.le 2
        have h1 : (1 / 2) * ((3 / 2) * (Real.sqrt γ / Real.sqrt 2)) *
            (128 * (m : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt (M / γ)) =
            (96 / Real.sqrt 2) * (m : ℝ) ^ ((1 : ℝ) / 3) * (Real.sqrt (M / γ) * Real.sqrt γ) := by ring
        have h96 : 64 ≤ 96 / Real.sqrt 2 := by
          rw [le_div_iff₀ (by positivity)]
          have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2); nlinarith [Real.sqrt_nonneg 2]
        rw [hsqrt_rel, hsq2]
        calc 64 * (m : ℝ) ^ ((1 : ℝ) / 3) * (Real.sqrt (M / γ) * Real.sqrt γ)
            ≤ (96 / Real.sqrt 2) * (m : ℝ) ^ ((1 : ℝ) / 3) * (Real.sqrt (M / γ) * Real.sqrt γ) := by
              nlinarith [show 0 ≤ (m : ℝ) ^ ((1 : ℝ) / 3) * (Real.sqrt (M / γ) * Real.sqrt γ) by positivity]
          _ = (1 / 2) * ((3 / 2) * (Real.sqrt γ / Real.sqrt 2)) *
              (128 * (m : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt (M / γ)) := h1.symm
          _ ≤ (1 / 2) * ((3 / 2) * (Real.sqrt γ / Real.sqrt 2)) * (N : ℝ) :=
              mul_le_mul_of_nonneg_left hN_ge (by positivity)
      have hFt1 : fp (yseq (t + 1)) - fp ystar ≤ (1 / 2) * (fp (yseq t) - fp ystar) := by
        have h1 : (3 / 2) * Real.sqrt (γ / 2) * (fp (yseq (t + 1)) - fp ystar) ≤
            (1 / 2) * ((3 / 2) * Real.sqrt (γ / 2)) * (fp (yseq t) - fp ystar) := by
          calc _ ≤ 64 * (m : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt M / (N : ℝ) * (fp (yseq t) - fp ystar) := by
                have := le_trans hdom hpow; exact this.trans_eq (by ring)
            _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hFt
        nlinarith [show 0 < (3 / 2) * Real.sqrt (γ / 2) by positivity]
      rw [pow_succ]; linarith [ih (by omega)]
  have hFS := le_trans (hdecay S le_rfl) (mul_le_mul_of_nonneg_left hF0 (by positivity))
  have hlast := hcall S le_rfl
  have hratio_bd : (m : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt M / (N : ℝ) ≤ Real.sqrt γ / 128 := by
    rw [div_le_div_iff₀ hNr_pos (by norm_num : (0 : ℝ) < 128)]
    have hsqrt_rel : Real.sqrt M = Real.sqrt (M / γ) * Real.sqrt γ := by
      rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hγ.ne']
    rw [hsqrt_rel]; nlinarith [hN_ge, Real.sqrt_nonneg γ]
  have hgrad_ystar : ‖gradE fp (yseq (S + 1))‖ ≤ (σ * γ / 6) * ‖ystar - x‖ ^ 2 := by
    have h1 : (m : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt M * (fp (yseq S) - fp ystar) / (N : ℝ) ≤
        (Real.sqrt γ / 128) * ((1 / 2 : ℝ) ^ S * ((M / 3) * ‖ystar - x‖ ^ 3)) := by
      have hFS_nn : 0 ≤ fp (yseq S) - fp ystar := sub_nonneg.mpr (hmin (Set.mem_univ _))
      rw [show (m : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt M * (fp (yseq S) - fp ystar) / (N : ℝ) = ((m : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt M / (N : ℝ)) * (fp (yseq S) - fp ystar) by ring]
      calc ((m : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt M / (N : ℝ)) * (fp (yseq S) - fp ystar)
          ≤ (Real.sqrt γ / 128) * (fp (yseq S) - fp ystar) := mul_le_mul_of_nonneg_right hratio_bd hFS_nn
        _ ≤ _ := mul_le_mul_of_nonneg_left hFS (by positivity)
    have h2 := Real.rpow_le_rpow (by
      have : 0 ≤ fp (yseq S) - fp ystar := sub_nonneg.mpr (hmin (Set.mem_univ _)); positivity) h1
      (by norm_num : (0 : ℝ) ≤ 2 / 3)
    have hS_ge : (6 / σ) * (M / γ) ^ ((2 : ℝ) / 3) ≤ (2 : ℝ) ^ ((2 : ℝ) / 3 * (S : ℝ)) := by
      have hSl : (3 / 2) * Real.logb 2 ((6 / σ) * (M / γ) ^ ((2 : ℝ) / 3)) ≤ (S : ℝ) := Nat.le_ceil _
      have hlb : Real.logb 2 ((6 / σ) * (M / γ) ^ ((2 : ℝ) / 3)) ≤ (2 : ℝ) / 3 * (S : ℝ) := by linarith
      have hp_pos : 0 < (6 / σ) * (M / γ) ^ ((2 : ℝ) / 3) := by positivity
      calc (6 / σ) * (M / γ) ^ ((2 : ℝ) / 3)
          = (2 : ℝ) ^ Real.logb 2 ((6 / σ) * (M / γ) ^ ((2 : ℝ) / 3)) :=
            (Real.rpow_logb (by norm_num) (by norm_num) hp_pos).symm
        _ ≤ (2 : ℝ) ^ ((2 : ℝ) / 3 * (S : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlb
    have hinv_S : ((1 / 2 : ℝ) ^ S) ^ ((2 : ℝ) / 3) ≤ (σ / 6) * (M / γ) ^ (-(2 : ℝ) / 3) := by
      have heq : ((1 / 2 : ℝ) ^ S) ^ ((2 : ℝ) / 3) = ((2 : ℝ) ^ ((2 : ℝ) / 3 * (S : ℝ)))⁻¹ := by
        rw [one_div, inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num), mul_comm]
      rw [heq, show (σ / 6) * (M / γ) ^ (-(2 : ℝ) / 3) = ((6 / σ) * (M / γ) ^ ((2 : ℝ) / 3))⁻¹ by
        rw [mul_inv, inv_div, ← Real.rpow_neg (by positivity)]; ring]
      exact inv_anti₀ (by positivity) hS_ge
    have hprod_le : 16 * ((Real.sqrt γ / 128) * ((1 / 2 : ℝ) ^ S * ((M / 3) * ‖ystar - x‖ ^ 3))) ^ ((2 : ℝ) / 3) ≤
        (σ * γ / 6) * ‖ystar - x‖ ^ 2 := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        show (‖ystar - x‖ ^ 3) ^ ((2 : ℝ) / 3) = ‖ystar - x‖ ^ 2 by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num,
        Real.div_rpow (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 128),
        show (128 : ℝ) ^ ((2 : ℝ) / 3) = 16 * (2 : ℝ) ^ ((2 : ℝ) / 3) by
          rw [show (128 : ℝ) = 64 * 2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num),
            show (64 : ℝ) ^ ((2 : ℝ) / 3) = 16 by
              rw [show (64 : ℝ) = (4 : ℝ) ^ 3 by norm_num, ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num)]; norm_num]]
      have h16 : 16 / (16 * (2 : ℝ) ^ ((2 : ℝ) / 3)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (1 : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow (by norm_num) (by norm_num)
        linarith
      have hM3 : (M / 3) ^ ((2 : ℝ) / 3) ≤ M ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      have hgam : Real.sqrt γ ^ ((2 : ℝ) / 3) * M ^ ((2 : ℝ) / 3) * (M / γ) ^ (-(2 : ℝ) / 3) = γ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hγ.le, Real.div_rpow hM.le hγ.le,
          show (-(2 : ℝ) / 3) = -((2 : ℝ) / 3) by ring, Real.rpow_neg hM.le, Real.rpow_neg hγ.le]
        rw [Real.div_rpow hM.le hγ.le] at *
        have hm_ne : M ^ ((2 : ℝ) / 3) ≠ 0 := by positivity
        have hg_ne : γ ^ ((2 : ℝ) / 3) ≠ 0 := by positivity
        have hsum : γ ^ ((1 : ℝ) / 2 * (2 / 3)) * γ ^ ((2 : ℝ) / 3) = γ := by
          rw [← Real.rpow_add hγ]; norm_num
        field_simp [hm_ne, hg_ne]; linarith
      calc 16 * (Real.sqrt γ ^ ((2 : ℝ) / 3) / (16 * (2 : ℝ) ^ ((2 : ℝ) / 3)) *
            (((1 / 2 : ℝ) ^ S) ^ ((2 : ℝ) / 3) * ((M / 3) ^ ((2 : ℝ) / 3) * ‖ystar - x‖ ^ 2)))
          = (16 / (16 * (2 : ℝ) ^ ((2 : ℝ) / 3))) *
            (Real.sqrt γ ^ ((2 : ℝ) / 3) * ((1 / 2 : ℝ) ^ S) ^ ((2 : ℝ) / 3) *
              (M / 3) ^ ((2 : ℝ) / 3) * ‖ystar - x‖ ^ 2) := by ring
        _ ≤ 1 * (Real.sqrt γ ^ ((2 : ℝ) / 3) * ((σ / 6) * (M / γ) ^ (-(2 : ℝ) / 3)) *
              M ^ ((2 : ℝ) / 3) * ‖ystar - x‖ ^ 2) := by
            refine mul_le_mul h16 ?_ (by positivity) zero_le_one
            refine mul_le_mul_of_nonneg_right (mul_le_mul
              (mul_le_mul_of_nonneg_left hinv_S (by positivity)) hM3 (by positivity) (by positivity)) (sq_nonneg _)
        _ = (σ / 6) * (Real.sqrt γ ^ ((2 : ℝ) / 3) * M ^ ((2 : ℝ) / 3) * (M / γ) ^ (-(2 : ℝ) / 3)) *
              ‖ystar - x‖ ^ 2 := by ring
        _ = (σ * γ / 6) * ‖ystar - x‖ ^ 2 := by rw [hgam]; ring
    exact le_trans hlast (le_trans (mul_le_mul_of_nonneg_left h2 (by norm_num)) hprod_le)
  have hsq_tri : ‖ystar - x‖ ^ 2 ≤ 2 * ‖x - yseq (S + 1)‖ ^ 2 + 2 * ‖yseq (S + 1) - ystar‖ ^ 2 := by
    have : ystar - x = (ystar - yseq (S + 1)) + (yseq (S + 1) - x) := by abel
    rw [this]
    have ht := norm_add_le (ystar - yseq (S + 1)) (yseq (S + 1) - x)
    rw [norm_sub_rev ystar (yseq (S + 1)), norm_sub_rev (yseq (S + 1)) x] at ht
    have hsq := pow_le_pow_left₀ (norm_nonneg (ystar - yseq (S + 1) + (yseq (S + 1) - x))) ht 2
    nlinarith [hsq, sq_nonneg (‖yseq (S + 1) - ystar‖ - ‖x - yseq (S + 1)‖)]
  have hdom2 := (hgd (yseq (S + 1))).2
  dsimp only [IsMSPoint]
  have hkey : ‖gradE fp (yseq (S + 1))‖ ≤
      (σ * γ / 3) * ‖x - yseq (S + 1)‖ ^ 2 + (2 * σ / 3) * ‖gradE fp (yseq (S + 1))‖ := by
    have h1 := mul_le_mul_of_nonneg_left hsq_tri (by positivity : 0 ≤ σ * γ / 6)
    have h2 := mul_le_mul_of_nonneg_left hdom2 (by positivity : 0 ≤ 2 * σ / 3)
    linarith [hgrad_ystar, h1, h2]
  have hfin : (3 - 2 * σ) * ‖gradE fp (yseq (S + 1))‖ ≤ σ * γ * ‖x - yseq (S + 1)‖ ^ 2 := by linarith
  have h3 : (3 - 2 * σ) * ‖gradE fp (yseq (S + 1))‖ ≥ 1 * ‖gradE fp (yseq (S + 1))‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  linarith [hfin, h3]

/-! ### Part 4: OptANPE (Lemma 5.1) and CALEN (Theorem 5.1) -/

lemma log2_eight_le {X : ℝ} (hX : (1 : ℝ) / 8 ≤ X) :
    Real.logb 2 (8 * X) ≤ 14 * X ^ ((2 : ℝ) / 7) := by
  have hpos : 0 < 8 * X := by linarith
  have hXpos : 0 < X := by linarith
  set u := (8 * X) ^ ((2 : ℝ) / 7)
  have hu_pos : 0 < u := by positivity
  have hln_eq : Real.log (8 * X) = (7 / 2) * Real.log u := by
    dsimp [u]; rw [Real.log_rpow hpos]; ring
  have hln_le : Real.log (8 * X) ≤ (7 / 2) * u := by
    rw [hln_eq]; linarith [Real.log_le_sub_one_of_pos hu_pos]
  have h8 : (8 : ℝ) ^ ((2 : ℝ) / 7) ≤ 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    calc (2 : ℝ) ^ ((3 : ℝ) * (2 / 7)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hu_le : u ≤ 2 * X ^ ((2 : ℝ) / 7) := by
    dsimp [u]; rw [Real.mul_rpow (by norm_num) hXpos.le]
    exact mul_le_mul_of_nonneg_right h8 (by positivity)
  have hln2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  rw [Real.logb, div_le_iff₀ (by linarith)]
  nlinarith [hln_le, hu_le, hln2]

lemma weighted_amgm_holder_7 {α : Type*} (s : Finset α) {w : α → ℝ} (hw : ∀ i ∈ s, 0 < w i) :
    (s.card : ℝ) ^ ((7 : ℝ) / 6) ≤
      (∑ i ∈ s, w i) ^ ((1 : ℝ) / 6) * (∑ i ∈ s, w i ^ (-(1 : ℝ) / 6)) := by
  by_cases hs : s.card = 0
  · rw [hs]; simp; exact mul_nonneg (Real.rpow_nonneg (Finset.sum_nonneg fun i hi => (hw i hi).le) _) (Finset.sum_nonneg fun i hi => Real.rpow_nonneg (hw i hi).le _)
  · have hS1 : 0 < ∑ i ∈ s, w i := Finset.sum_pos hw (Finset.card_pos.mp (Nat.pos_of_ne_zero hs))
    have hS2 : 0 < ∑ i ∈ s, w i ^ (-(1 : ℝ) / 6) :=
      Finset.sum_pos (fun i hi => Real.rpow_pos_of_pos (hw i hi) _) (Finset.card_pos.mp (Nat.pos_of_ne_zero hs))
    set S1 := ∑ i ∈ s, w i
    set S2 := ∑ i ∈ s, w i ^ (-(1 : ℝ) / 6)
    have hpt : ∀ i ∈ s,
        (w i / S1) ^ ((1 : ℝ) / 7) * (w i ^ (-(1 : ℝ) / 6) / S2) ^ ((6 : ℝ) / 7) ≤
          (1 / 7) * (w i / S1) + (6 / 7) * (w i ^ (-(1 : ℝ) / 6) / S2) := fun i hi =>
      Real.geom_mean_le_arith_mean2_weighted (by norm_num) (by norm_num)
        (div_nonneg (hw i hi).le hS1.le)
        (div_nonneg (Real.rpow_nonneg (hw i hi).le _) hS2.le) (by norm_num)
    have hsum : (s.card : ℝ) * (S1 ^ (-(1 : ℝ) / 7) * S2 ^ (-(6 : ℝ) / 7)) ≤ 1 := by
      have hterm : ∀ i ∈ s,
          (w i / S1) ^ ((1 : ℝ) / 7) * (w i ^ (-(1 : ℝ) / 6) / S2) ^ ((6 : ℝ) / 7) =
            S1 ^ (-(1 : ℝ) / 7) * S2 ^ (-(6 : ℝ) / 7) := fun i hi => by
        rw [Real.div_rpow (hw i hi).le hS1.le, Real.div_rpow (Real.rpow_nonneg (hw i hi).le _) hS2.le,
          ← Real.rpow_mul (hw i hi).le,
          show (-(1 : ℝ) / 6) * (6 / 7) = -(1 : ℝ) / 7 by norm_num]
        have hwc : w i ^ ((1 : ℝ) / 7) * w i ^ (-(1 : ℝ) / 7) = 1 := by
          rw [← Real.rpow_add (hw i hi)]; norm_num
        rw [show -(1 : ℝ) / 7 = -((1 : ℝ) / 7) by ring, Real.rpow_neg hS1.le,
          show -(6 : ℝ) / 7 = -((6 : ℝ) / 7) by ring, Real.rpow_neg hS2.le]
        have h1 : w i ^ ((1 : ℝ) / 7) / S1 ^ ((1 : ℝ) / 7) *
            (w i ^ (-((1 : ℝ) / 7)) / S2 ^ ((6 : ℝ) / 7)) =
            (w i ^ ((1 : ℝ) / 7) * w i ^ (-(1 : ℝ) / 7)) *
              ((S1 ^ ((1 : ℝ) / 7))⁻¹ * (S2 ^ ((6 : ℝ) / 7))⁻¹) := by
          rw [show -(1 : ℝ) / 7 = -((1 : ℝ) / 7) by ring]; ring
        rw [h1, hwc, one_mul]
      calc (s.card : ℝ) * (S1 ^ (-(1 : ℝ) / 7) * S2 ^ (-(6 : ℝ) / 7))
          = ∑ i ∈ s, (w i / S1) ^ ((1 : ℝ) / 7) * (w i ^ (-(1 : ℝ) / 6) / S2) ^ ((6 : ℝ) / 7) := by
              rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ s, ((1 / 7) * (w i / S1) + (6 / 7) * (w i ^ (-(1 : ℝ) / 6) / S2)) :=
            Finset.sum_le_sum hpt
        _ = (1 / 7) * (S1 / S1) + (6 / 7) * (S2 / S2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_div]
        _ = 1 := by field_simp [hS1.ne', hS2.ne']; norm_num
    have hmul := mul_le_mul_of_nonneg_right hsum (by positivity : 0 ≤ S1 ^ ((1 : ℝ) / 7) * S2 ^ ((6 : ℝ) / 7))
    have hc : S1 ^ (-(1 : ℝ) / 7) * S2 ^ (-(6 : ℝ) / 7) * (S1 ^ ((1 : ℝ) / 7) * S2 ^ ((6 : ℝ) / 7)) = 1 := by
      have a : S1 ^ (-(1 : ℝ) / 7) * S1 ^ ((1 : ℝ) / 7) = 1 := by rw [← Real.rpow_add hS1]; norm_num
      have b : S2 ^ (-(6 : ℝ) / 7) * S2 ^ ((6 : ℝ) / 7) = 1 := by rw [← Real.rpow_add hS2]; norm_num
      calc _ = (S1 ^ (-(1 : ℝ) / 7) * S1 ^ ((1 : ℝ) / 7)) * (S2 ^ (-(6 : ℝ) / 7) * S2 ^ ((6 : ℝ) / 7)) := by ring
        _ = 1 := by rw [a, b, mul_one]
    have hcard : (s.card : ℝ) ≤ S1 ^ ((1 : ℝ) / 7) * S2 ^ ((6 : ℝ) / 7) := by rw [mul_assoc, hc, mul_one] at hmul; linarith
    have hp := Real.rpow_le_rpow (Nat.cast_nonneg _) hcard (by norm_num : (0 : ℝ) ≤ 7 / 6)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hS1.le, ← Real.rpow_mul hS2.le] at hp
    norm_num at hp; exact hp

lemma rpow_third_diff_ge {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (ha : 0 < a) :
    (2 / 3 : ℝ) * (Real.sqrt a - Real.sqrt b) / a ^ ((1 : ℝ) / 6) ≤
      a ^ ((1 : ℝ) / 3) - b ^ ((1 : ℝ) / 3) := by
  set x := (b / a) ^ ((1 : ℝ) / 6)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := Real.rpow_le_one (div_nonneg hb ha.le) ((div_le_one ha).mpr hba) (by norm_num)
  have hx2 : b ^ ((1 : ℝ) / 3) = x ^ 2 * a ^ ((1 : ℝ) / 3) := by
    dsimp [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hb ha.le),
      show (1 : ℝ) / 6 * (2 : ℕ) = 1 / 3 by norm_num, Real.div_rpow hb ha.le, div_mul_cancel₀ _ (by positivity)]
  have hx3 : Real.sqrt b = x ^ 3 * Real.sqrt a := by
    dsimp [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hb ha.le),
      show (1 : ℝ) / 6 * (3 : ℕ) = 1 / 2 by norm_num, Real.div_rpow hb ha.le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, div_mul_cancel₀ _ (by positivity)]
  have hrel : Real.sqrt a / a ^ ((1 : ℝ) / 6) = a ^ ((1 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub ha]; norm_num
  rw [hx2, hx3]
  have hrew : (2 / 3 : ℝ) * (Real.sqrt a - x ^ 3 * Real.sqrt a) / a ^ ((1 : ℝ) / 6) =
      (2 / 3 : ℝ) * (1 - x ^ 3) * (Real.sqrt a / a ^ ((1 : ℝ) / 6)) := by ring
  rw [hrew, hrel]
  have hpoly : (2 / 3 : ℝ) * (1 - x ^ 3) ≤ 1 - x ^ 2 := by
    nlinarith [sq_nonneg (1 - x), show 0 ≤ 1 + 2 * x by linarith]
  nlinarith [Real.rpow_pos_of_pos ha ((1 : ℝ) / 3)]

lemma cross_up_exists (ht : ℕ → ℤ) (up : ℕ → Prop) [DecidablePred up]
    (hstep : ∀ s, ht (s + 1) = if up s then ht s + 1 else ht s - 1)
    {a b : ℕ} {lev : ℤ} (hab : a ≤ b) (ha : ht a ≤ lev) (hb : lev < ht b) :
    ∃ j, a ≤ j ∧ j < b ∧ up j ∧ ht j = lev := by
  induction hab with
  | refl => omega
  | @step c hac ih =>
    by_cases hlt : lev < ht c
    · obtain ⟨j, h1, h2, h3, h4⟩ := ih hlt
      exact ⟨j, h1, Nat.lt_succ_of_lt h2, h3, h4⟩
    · have hst := hstep c
      rw [Nat.succ_eq_add_one] at hb
      by_cases hu : up c
      · rw [if_pos hu] at hst
        exact ⟨c, hac, Nat.lt_succ_self c, hu, by omega⟩
      · rw [if_neg hu] at hst; omega

lemma cross_down_first (ht : ℕ → ℤ) (up : ℕ → Prop) [DecidablePred up]
    (hstep : ∀ s, ht (s + 1) = if up s then ht s + 1 else ht s - 1)
    {a b : ℕ} {lev : ℤ} (hab : a ≤ b) (ha : lev ≤ ht a) (hb : ht b < lev) :
    ∃ t, a ≤ t ∧ t < b ∧ ¬up t ∧ ht t = lev := by
  induction hab with
  | refl => omega
  | @step c hac ih =>
    by_cases hlt : ht c < lev
    · obtain ⟨t, h1, h2, h3, h4⟩ := ih hlt
      exact ⟨t, h1, Nat.lt_succ_of_lt h2, h3, h4⟩
    · have hst := hstep c
      rw [Nat.succ_eq_add_one] at hb
      by_cases hu : up c
      · rw [if_pos hu] at hst; omega
      · rw [if_neg hu] at hst
        exact ⟨c, hac, Nat.lt_succ_self c, hu, by omega⟩

private lemma opt_anpe_final_gap {γ R0 ε AT X gap : ℝ} {T I2pc Uc : ℕ} {htT : ℤ}
    (hγ : 0 < γ) (hR0 : 0 < R0) (hε : 0 < ε) (hAT : 0 < AT)
    (hX_eq : X = γ * R0 * AT) (hX_ge : (1 : ℝ) / 8 ≤ X)
    (hT : 34 * (γ * R0 ^ 3 / ε) ^ ((2 : ℝ) / 7) ≤ (T : ℝ))
    (hcount : (T : ℝ) = 2 * (I2pc : ℝ) + 2 * (Uc : ℝ) + (htT : ℝ))
    (hI2p_bd : (I2pc : ℝ) ≤ 7 * X ^ ((2 : ℝ) / 7))
    (hlog_sum : 2 * (Uc : ℝ) + (htT : ℝ) ≤ 20 * X ^ ((2 : ℝ) / 7))
    (hAT_gap : AT * gap ≤ R0 ^ 2 / 2) :
    gap ≤ ε := by
  have hT_le_X : (T : ℝ) ≤ 34 * X ^ ((2 : ℝ) / 7) := by linarith [hcount, hI2p_bd, hlog_sum]
  have hchain : (γ * R0 ^ 3 / ε) ^ ((2 : ℝ) / 7) ≤ X ^ ((2 : ℝ) / 7) :=
    le_of_mul_le_mul_left (le_trans hT hT_le_X) (by norm_num : (0 : ℝ) < 34)
  have hX_nn : 0 ≤ X := le_trans (by norm_num) hX_ge
  have harg_nn : 0 ≤ γ * R0 ^ 3 / ε := div_nonneg (mul_nonneg hγ.le (pow_nonneg hR0.le 3)) hε.le
  have hbase : γ * R0 ^ 3 / ε ≤ X := by
    have hp := Real.rpow_le_rpow (Real.rpow_nonneg harg_nn _) hchain (by norm_num : (0 : ℝ) ≤ 7 / 2)
    rw [← Real.rpow_mul harg_nn, ← Real.rpow_mul hX_nn] at hp
    norm_num at hp; exact hp
  rw [hX_eq, div_le_iff₀ hε] at hbase
  have hAT_mul : R0 ^ 2 ≤ AT * ε := by
    have h1 : (γ * R0) * R0 ^ 2 ≤ (γ * R0) * (AT * ε) := by
      calc (γ * R0) * R0 ^ 2 = γ * R0 ^ 3 := by ring
        _ ≤ γ * R0 * AT * ε := hbase
        _ = (γ * R0) * (AT * ε) := by ring
    exact le_of_mul_le_mul_left h1 (mul_pos hγ hR0)
  have hgap_f : AT * gap ≤ AT * ε := le_trans hAT_gap (by linarith [sq_nonneg R0])
  exact le_of_mul_le_mul_left hgap_f hAT

private lemma opt_anpe_hlog_sum {σ γ R0 lam0 AT X : ℝ} {Uc : ℕ} {htT : ℤ}
    (hγ : 0 < γ) (hR0 : 0 < R0) (hl0 : 0 < lam0) (hAT : 0 < AT) (h1s : 0 < 1 - σ ^ 2)
    (hX_eq : X = γ * R0 * AT) (hX0 : Real.sqrt (1 - σ ^ 2) ≤ γ * R0 * lam0)
    (hs99 : (1 : ℝ) / 8 < Real.sqrt (1 - σ ^ 2)) (hX_ge : (1 : ℝ) / 8 ≤ X)
    (hlam0_le_AT : lam0 ≤ AT)
    (hU_bd_log : (Uc : ℝ) ≤ 1 + (2 / 3) * Real.logb 2 (γ * R0 * lam0 / Real.sqrt (1 - σ ^ 2)))
    (hht_bd : (htT : ℝ) ≤ 1 + Real.logb 2 (AT / lam0)) :
    2 * (Uc : ℝ) + (htT : ℝ) ≤ 20 * X ^ ((2 : ℝ) / 7) := by
  have hsq_pos : 0 < Real.sqrt (1 - σ ^ 2) := Real.sqrt_pos.mpr h1s
  have hX_pos : 0 < X := by linarith
  have hlog_comb : Real.logb 2 (γ * R0 * lam0 / Real.sqrt (1 - σ ^ 2)) +
      Real.logb 2 (AT / lam0) = Real.logb 2 (X / Real.sqrt (1 - σ ^ 2)) := by
    rw [← Real.logb_mul (by positivity) (by positivity)]
    congr 1; rw [hX_eq]; field_simp [hl0.ne', hsq_pos.ne']
  have hlog_le8 : Real.logb 2 (X / Real.sqrt (1 - σ ^ 2)) ≤ Real.logb 2 (8 * X) :=
    Real.logb_le_logb_of_le (by norm_num) (div_pos hX_pos hsq_pos)
      (by
        rw [div_le_iff₀ hsq_pos]
        calc X = 8 * X * (1 / 8) := by ring
          _ ≤ 8 * X * Real.sqrt (1 - σ ^ 2) := mul_le_mul_of_nonneg_left hs99.le (mul_nonneg (by norm_num) hX_pos.le))
  have hlog_nn : 0 ≤ Real.logb 2 (AT / lam0) :=
    Real.logb_nonneg (by norm_num) ((one_le_div hl0).mpr hlam0_le_AT)
  have hlog_nn2 : 0 ≤ Real.logb 2 (γ * R0 * lam0 / Real.sqrt (1 - σ ^ 2)) :=
    Real.logb_nonneg (by norm_num) ((one_le_div hsq_pos).mpr hX0)
  have hX27 : (1 : ℝ) / 2 ≤ X ^ ((2 : ℝ) / 7) := by
    have h1 : (1 / 8 : ℝ) ^ ((2 : ℝ) / 7) ≤ X ^ ((2 : ℝ) / 7) :=
      Real.rpow_le_rpow (by norm_num) hX_ge (by norm_num)
    have h2 : (1 : ℝ) / 2 ≤ (1 / 8 : ℝ) ^ ((2 : ℝ) / 7) := by
      rw [show (1 / 8 : ℝ) = (2 : ℝ) ^ (-(3 : ℝ)) by norm_num, ← Real.rpow_mul (by norm_num),
        show (1 : ℝ) / 2 = (2 : ℝ) ^ (-(1 : ℝ)) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    linarith
  have hlog8_tight : Real.logb 2 (8 * X) ≤ 6 * X ^ ((2 : ℝ) / 7) := by
    set u := X ^ ((2 : ℝ) / 7)
    have hu_pos : 0 < u := Real.rpow_pos_of_pos hX_pos _
    have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hl2_gt : (7 : ℝ) / 12 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hl2_lt : Real.log 2 < (7 : ℝ) / 6 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hX_pow : X = u ^ ((7 : ℝ) / 2) := by
      dsimp [u]; rw [← Real.rpow_mul hX_pos.le]; norm_num
    have heq : Real.logb 2 (8 * X) = 3 + (7 / 2) * (Real.log u / Real.log 2) := by
      rw [Real.logb_mul (by norm_num) hX_pos.ne',
        show Real.logb 2 8 = 3 by rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)],
        hX_pow, Real.logb_rpow_eq_mul_logb_of_pos hu_pos, Real.logb]
    have hlu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
    have hq : (7 / 2) * (Real.log u / Real.log 2) ≤ (7 / 2) * ((u - 1) / Real.log 2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlu hl2_pos.le) (by norm_num)
    have hc_gt : 3 ≤ (7 / 2) / Real.log 2 := (le_div_iff₀ hl2_pos).mpr (by linarith)
    have hc_lt : (7 / 2) / Real.log 2 ≤ 6 := (div_le_iff₀ hl2_pos).mpr (by linarith)
    rw [heq]
    have hrew : (7 / 2) * ((u - 1) / Real.log 2) = ((7 / 2) / Real.log 2) * u - (7 / 2) / Real.log 2 := by ring
    nlinarith [hq, hrew, hc_gt, hc_lt, hu_pos]
  linarith [hU_bd_log, hht_bd, hlog_comb, hlog_le8, hlog8_tight, hlog_nn, hlog_nn2, hX27]

private lemma opt_anpe_hU_bd_log {d T : ℕ} {σ γ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (x0 : EuclideanSpace ℝ (Fin d))
    (x xbar y v : ℕ → EuclideanSpace ℝ (Fin d))
    (A A' a a' lam lam' w : ℕ → ℝ) (ht : ℕ → ℤ) (U : Finset ℕ)
    (R0 : ℝ) (hR0_pos : 0 < R0)
    (hγ : 0 < γ) (h1s : 0 < 1 - σ ^ 2)
    (hrun : IsOptANPERun f σ γ x0 x xbar y v A A' a a' lam lam')
    (hw_eq : ∀ t, w t = (1 - σ ^ 2) * (if lam t ≥ lam' t then 1 else lam t / lam' t) * A' (t + 1) / (2 * γ ^ 2 * lam t ^ 3))
    (hw_pos : ∀ t < T, 0 < w t)
    (hsum_w : ∑ t ∈ Finset.range T, w t ≤ R0 ^ 2 / 2)
    (hlam_pos : ∀ t < T, 0 < lam t)
    (hpos_gen : ∀ k : ℕ, 0 < lam' k ∧ 0 ≤ A k)
    (hlam'0_pos : 0 < lam' 0)
    (hlam'_eq : ∀ k : ℕ, lam' k = (2 : ℝ) ^ ht k * lam' 0)
    (hlam0_eq : lam 0 = lam' 0)
    (hA1_eq : A 1 = lam' 0)
    (hA_mono : ∀ i j : ℕ, i ≤ j → A i ≤ A j)
    (hX0 : Real.sqrt (1 - σ ^ 2) ≤ γ * R0 * lam' 0)
    (hU_sub : ∀ t ∈ U, t < T ∧ ¬lam t ≥ lam' t)
    (hU_neg : ∀ t ∈ U, ht t ≤ 0)
    (hU_inj : Set.InjOn ht (U : Set ℕ)) :
    (U.card : ℝ) ≤ 1 + (2 / 3) * Real.logb 2 (γ * R0 * lam' 0 / Real.sqrt (1 - σ ^ 2)) := by
  have hstep := hrun.2.2.2.2.2
  by_cases hU0 : U.card = 0
  · rw [hU0]; simp
    have h1 : 1 ≤ γ * R0 * lam' 0 / Real.sqrt (1 - σ ^ 2) := (one_le_div (Real.sqrt_pos.mpr h1s)).mpr hX0
    linarith [Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) h1]
  · have hUne : U.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hU0)
    let tmin := (U.image ht).min' (hUne.image ht)
    obtain ⟨t0, ht0U, ht0_eq⟩ := Finset.mem_image.mp (Finset.min'_mem (U.image ht) (hUne.image ht))
    have ht0_le0 : ht t0 ≤ 0 := hU_neg t0 ht0U
    have hcard_le : (U.card : ℤ) ≤ 1 - ht t0 := by
      have hsub : U.image ht ⊆ Finset.Icc (ht t0) 0 := fun z hz => by
        obtain ⟨t, htU, rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_Icc.mpr ⟨ht0_eq ▸ Finset.min'_le _ _ hz, hU_neg t htU⟩
      have hc1 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hU_inj, Int.card_Icc] at hc1
      omega
    have ht0_lt : t0 < T := (hU_sub t0 ht0U).1
    have hdown0 : ¬lam t0 ≥ lam' t0 := (hU_sub t0 ht0U).2
    have hwt0 : w t0 ≤ R0 ^ 2 / 2 := le_trans (Finset.single_le_sum (fun t ht => (hw_pos t (Finset.mem_range.mp ht)).le)
      (Finset.mem_range.mpr ht0_lt)) hsum_w
    have ht0_pos : 1 ≤ t0 := by
      rcases Nat.eq_zero_or_pos t0 with h0 | hp
      · rw [h0] at hdown0; exact absurd (le_of_eq hlam0_eq.symm) hdown0
      · exact hp
    have hA_ge : lam' 0 ≤ A' (t0 + 1) := by
      have h1 : A 1 ≤ A t0 := hA_mono 1 t0 ht0_pos
      have ha'p : 0 < a' (t0 + 1) := by
        have hpos_rad : 0 < lam' t0 ^ 2 + 4 * lam' t0 * A t0 :=
          add_pos_of_pos_of_nonneg (sq_pos_of_pos (hpos_gen t0).1)
            (mul_nonneg (mul_nonneg (by norm_num) (hpos_gen t0).1.le) (hpos_gen t0).2)
        rw [(hstep t0).1]
        exact div_pos (add_pos (hpos_gen t0).1 (Real.sqrt_pos.mpr hpos_rad)) (by norm_num)
      rw [hA1_eq] at h1; rw [(hstep t0).2.1]; linarith
    have hwt0_lb : (1 - σ ^ 2) * lam' 0 / (2 * γ ^ 2 * lam' t0 ^ 3) ≤ w t0 := by
      rw [hw_eq t0, if_neg hdown0]
      have hlt_l := hlam_pos t0 ht0_lt; have hlt_l' := (hpos_gen t0).1
      have heq1 : (1 - σ ^ 2) * (lam t0 / lam' t0) * A' (t0 + 1) / (2 * γ ^ 2 * lam t0 ^ 3) =
          (1 - σ ^ 2) * A' (t0 + 1) / (2 * γ ^ 2 * lam' t0 * lam t0 ^ 2) := by field_simp [hlt_l.ne', hlt_l'.ne', hγ.ne']
      rw [heq1]
      have hsq_le : lam t0 ^ 2 ≤ lam' t0 ^ 2 := pow_le_pow_left₀ hlt_l.le (lt_of_not_ge hdown0).le 2
      have hden_le : 2 * γ ^ 2 * lam' t0 * lam t0 ^ 2 ≤ 2 * γ ^ 2 * lam' t0 ^ 3 := by
        calc 2 * γ ^ 2 * lam' t0 * lam t0 ^ 2
            ≤ 2 * γ ^ 2 * lam' t0 * lam' t0 ^ 2 := mul_le_mul_of_nonneg_left hsq_le (by positivity)
          _ = 2 * γ ^ 2 * lam' t0 ^ 3 := by ring
      refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA_ge h1s.le) (by positivity)) ?_
      exact div_le_div_of_nonneg_left (mul_nonneg h1s.le (le_trans hlam'0_pos.le hA_ge)) (by positivity) hden_le
    have h2pow : (2 : ℝ) ^ (3 * (-ht t0)) ≤ (γ * R0 * lam' 0 / Real.sqrt (1 - σ ^ 2)) ^ 2 := by
      have h1 := le_trans hwt0_lb hwt0
      rw [hlam'_eq t0, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)] at h1
      have h2pos : 0 < (2 : ℝ) ^ (ht t0) := zpow_pos (by norm_num) _
      rw [div_pow, Real.sq_sqrt h1s.le, le_div_iff₀ h1s]
      have h1' : 2 * ((1 - σ ^ 2) * lam' 0) ≤ 2 * (R0 ^ 2 * γ ^ 2 * ((2 : ℝ) ^ (ht t0)) ^ 3 * lam' 0 ^ 3) := by
        calc 2 * ((1 - σ ^ 2) * lam' 0)
            = (1 - σ ^ 2) * lam' 0 * 2 := by ring
          _ ≤ R0 ^ 2 * (2 * γ ^ 2 * (2 ^ ht t0 * lam' 0) ^ 3) := h1
          _ = 2 * (R0 ^ 2 * γ ^ 2 * ((2 : ℝ) ^ (ht t0)) ^ 3 * lam' 0 ^ 3) := by ring
      have hm : (1 - σ ^ 2) * lam' 0 ≤ R0 ^ 2 * γ ^ 2 * ((2 : ℝ) ^ (ht t0)) ^ 3 * lam' 0 ^ 3 :=
        le_of_mul_le_mul_left h1' (by norm_num)
      have hm2 := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (((2 : ℝ) ^ (ht t0))⁻¹) ^ 3 / lam' 0)
      rw [show (2 : ℝ) ^ (3 * (-ht t0)) = (((2 : ℝ) ^ (ht t0))⁻¹) ^ 3 by
        rw [show (3 : ℤ) * (-ht t0) = -(ht t0 * 3) by omega, zpow_neg, zpow_mul, zpow_ofNat, inv_pow]]
      field_simp [h2pos.ne', hlam'0_pos.ne'] at hm2 ⊢; linarith
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (zpow_pos (by norm_num : (0 : ℝ) < 2) _) h2pow
    rw [show Real.logb 2 ((2 : ℝ) ^ (3 * (-ht t0))) = (3 * (-ht t0) : ℤ) by
        rw [← Real.rpow_intCast, Real.logb_rpow (by norm_num) (by norm_num)],
      show Real.logb 2 ((γ * R0 * lam' 0 / Real.sqrt (1 - σ ^ 2)) ^ 2) =
        2 * Real.logb 2 (γ * R0 * lam' 0 / Real.sqrt (1 - σ ^ 2)) by
        rw [← Real.rpow_natCast, Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]; norm_num] at hlog
    have hcr : (U.card : ℝ) ≤ 1 + (-ht t0 : ℝ) := by exact_mod_cast (by omega : (U.card : ℤ) ≤ 1 + (-ht t0))
    push_cast at hlog; linarith

private lemma opt_anpe_hI2p_bd {d T : ℕ} {σ γ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (x0 : EuclideanSpace ℝ (Fin d))
    (x xbar y v : ℕ → EuclideanSpace ℝ (Fin d))
    (A A' a a' lam lam' w : ℕ → ℝ) (ht : ℕ → ℤ) (I1 I2p : Finset ℕ) (jmap : ℕ → ℕ)
    (R0 : ℝ) (hR0 : 0 ≤ R0)
    (hσ0 : 0 < σ) (hσ99 : σ ≤ 99 / 100) (hγ : 0 < γ) (h1s : 0 < 1 - σ ^ 2)
    (hrun : IsOptANPERun f σ γ x0 x xbar y v A A' a a' lam lam')
    (hw_eq : ∀ t, w t = (1 - σ ^ 2) * (if lam t ≥ lam' t then 1 else lam t / lam' t) * A' (t + 1) / (2 * γ ^ 2 * lam t ^ 3))
    (hw_pos : ∀ t < T, 0 < w t)
    (hsum_w : ∑ t ∈ Finset.range T, w t ≤ R0 ^ 2 / 2)
    (hlam_pos : ∀ t < T, 0 < lam t)
    (hpos_gen : ∀ k : ℕ, 0 < lam' k ∧ 0 ≤ A k)
    (hlam'_eq : ∀ k : ℕ, lam' k = lam' 0 * (2 : ℝ) ^ ht k)
    (hA_mono : ∀ i j : ℕ, i ≤ j → A i ≤ A j)
    (ha'_sq : ∀ t : ℕ, a' (t + 1) ^ 2 = lam' t * A' (t + 1))
    (hAT_pos : 0 < A T)
    (hX_ge : (1 : ℝ) / 8 ≤ γ * R0 * A T)
    (hI1_up : ∀ j ∈ I1, j < T ∧ lam j ≥ lam' j)
    (hI2p_sub : ∀ t ∈ I2p, t < T ∧ ¬lam t ≥ lam' t)
    (hj_spec : ∀ t ∈ I2p, jmap t ∈ I1 ∧ jmap t < t ∧ ht (jmap t) = ht t - 1)
    (hjmap_inj : Set.InjOn jmap (I2p : Set ℕ)) :
    (I2p.card : ℝ) ≤ 7 * (γ * R0 * A T) ^ ((2 : ℝ) / 7) := by
  have hA0 : A 0 = 0 := hrun.2.2.1
  have hstep := hrun.2.2.2.2.2
  let X := γ * R0 * A T
  have hw_sub : ∑ t ∈ I2p, w t ≤ R0 ^ 2 / 2 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => Finset.mem_range.mpr (hI2p_sub t ht).1)
      (fun t ht _ => (hw_pos t (Finset.mem_range.mp ht)).le)) hsum_w
  have hw_lb : ∀ t ∈ I2p,
      (1 - σ ^ 2) * A (jmap t + 1) / (16 * γ ^ 2 * lam' (jmap t) ^ 3) ≤ w t := fun t htp => by
    set j := jmap t
    have hj_s : j ∈ I1 ∧ j < t ∧ ht j = ht t - 1 := hj_spec t htp
    have ht_lt : t < T := (hI2p_sub t htp).1
    have hdown : ¬lam t ≥ lam' t := (hI2p_sub t htp).2
    have hlt_lam : lam t < lam' t := lt_of_not_ge hdown
    have hlp := hlam_pos t ht_lt; have hlp' := (hpos_gen t).1
    have hlam'_rel : lam' t = 2 * lam' j := by
      rw [hlam'_eq t, hlam'_eq j, show ht t = ht j + 1 by omega, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
    have hA_le : A (j + 1) ≤ A' (t + 1) := by
      have h1 : A (j + 1) ≤ A t := hA_mono (j + 1) t (by omega)
      have ha'p : 0 < a' (t + 1) := by
        rw [(hstep t).1]; linarith [Real.sqrt_pos.mpr (show 0 < lam' t ^ 2 + 4 * lam' t * A t by nlinarith [(hpos_gen t).2])]
      have h2 : A t ≤ A' (t + 1) := by rw [(hstep t).2.1]; linarith
      exact le_trans h1 h2
    rw [hw_eq t, if_neg hdown]
    have hstep1 : (1 - σ ^ 2) * (lam t / lam' t) * A' (t + 1) / (2 * γ ^ 2 * lam t ^ 3) =
        (1 - σ ^ 2) * A' (t + 1) / (2 * γ ^ 2 * lam' t * lam t ^ 2) := by
      field_simp [hlp.ne', hlp'.ne', hγ.ne']
    rw [hstep1]
    have hstep2 : (1 - σ ^ 2) * A' (t + 1) / (2 * γ ^ 2 * lam' t ^ 3) ≤
        (1 - σ ^ 2) * A' (t + 1) / (2 * γ ^ 2 * lam' t * lam t ^ 2) := by
      refine div_le_div_of_nonneg_left (mul_nonneg h1s.le (le_trans (hpos_gen (j + 1)).2 hA_le)) (by positivity) ?_
      have : lam t ^ 2 ≤ lam' t ^ 2 := pow_le_pow_left₀ hlp.le hlt_lam.le 2
      nlinarith [mul_pos (sq_pos_of_pos hγ) hlp']
    refine le_trans ?_ hstep2
    rw [hlam'_rel]
    have : (1 - σ ^ 2) * A (j + 1) / (16 * γ ^ 2 * lam' j ^ 3) =
        (1 - σ ^ 2) * A (j + 1) / (2 * γ ^ 2 * (2 * lam' j) ^ 3) := by ring
    rw [this]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA_le h1s.le) (by have := (hpos_gen j).1; positivity)
  have hsum_inv : ∑ t ∈ I2p, w t ^ (-(1 : ℝ) / 6) ≤
      3 * (16 * γ ^ 2 / (1 - σ ^ 2)) ^ ((1 : ℝ) / 6) * A T ^ ((1 : ℝ) / 3) := by
    have hterm : ∀ t ∈ I2p, w t ^ (-(1 : ℝ) / 6) ≤
        (16 * γ ^ 2 / (1 - σ ^ 2)) ^ ((1 : ℝ) / 6) *
          (3 * (A (jmap t + 1) ^ ((1 : ℝ) / 3) - A (jmap t) ^ ((1 : ℝ) / 3))) := fun t htp => by
      set j := jmap t
      have hj_s : j ∈ I1 ∧ j < t ∧ ht j = ht t - 1 := hj_spec t htp
      have hjl := (hpos_gen j).1; have hAj := (hpos_gen j).2
      have hAj1 : A (j + 1) = A' (j + 1) := by
        have hbr := (hstep j).2.2.2.2.2.1; rw [if_pos (hI1_up j hj_s.1).2] at hbr; exact hbr.2.1
      have ha'j_pos : 0 < a' (j + 1) := by
        rw [(hstep j).1]; linarith [Real.sqrt_pos.mpr (show 0 < lam' j ^ 2 + 4 * lam' j * A j by nlinarith)]
      have hAj1_pos : 0 < A (j + 1) := by rw [hAj1, (hstep j).2.1]; linarith
      have hsq_diff : Real.sqrt (lam' j) / 2 ≤ Real.sqrt (A (j + 1)) - Real.sqrt (A j) := by
        have ha_ge : Real.sqrt (lam' j * A (j + 1)) ≤ a' (j + 1) := by
          rw [hAj1, ← ha'_sq j, Real.sqrt_sq ha'j_pos.le]
        have hsum_sq : Real.sqrt (A (j + 1)) + Real.sqrt (A j) ≤ 2 * Real.sqrt (A (j + 1)) := by
          linarith [Real.sqrt_le_sqrt (show A j ≤ A (j + 1) by rw [hAj1, (hstep j).2.1]; linarith)]
        have hmul_id : (Real.sqrt (A (j + 1)) - Real.sqrt (A j)) * (Real.sqrt (A (j + 1)) + Real.sqrt (A j)) = a' (j + 1) := by
          have : A (j + 1) - A j = a' (j + 1) := by rw [hAj1, (hstep j).2.1]; ring
          nlinarith [Real.sq_sqrt hAj1_pos.le, Real.sq_sqrt hAj]
        have hsqrt_m : Real.sqrt (lam' j * A (j + 1)) = Real.sqrt (lam' j) * Real.sqrt (A (j + 1)) :=
          Real.sqrt_mul hjl.le _
        rw [hsqrt_m] at ha_ge
        nlinarith [Real.sqrt_pos.mpr hAj1_pos, Real.sqrt_nonneg (lam' j), Real.sqrt_nonneg (A j)]
      have hthird := rpow_third_diff_ge hAj (by rw [hAj1, (hstep j).2.1]; linarith) hAj1_pos
      have hratio : Real.sqrt (lam' j) / A (j + 1) ^ ((1 : ℝ) / 6) ≤
          3 * (A (j + 1) ^ ((1 : ℝ) / 3) - A j ^ ((1 : ℝ) / 3)) := by
        have := mul_le_mul_of_nonneg_right hsq_diff (by positivity : 0 ≤ (2 / 3) / A (j + 1) ^ ((1 : ℝ) / 6))
        have hl : Real.sqrt (lam' j) / 2 * (2 / 3 / A (j + 1) ^ ((1 : ℝ) / 6)) =
            (1 / 3) * (Real.sqrt (lam' j) / A (j + 1) ^ ((1 : ℝ) / 6)) := by ring
        have hr : (Real.sqrt (A (j + 1)) - Real.sqrt (A j)) * (2 / 3 / A (j + 1) ^ ((1 : ℝ) / 6)) =
            (2 / 3) * (Real.sqrt (A (j + 1)) - Real.sqrt (A j)) / A (j + 1) ^ ((1 : ℝ) / 6) := by ring
        linarith [hthird, this, hl, hr]
      have hlb_t := hw_lb t htp
      have hpos_lb : 0 < (1 - σ ^ 2) * A (j + 1) / (16 * γ ^ 2 * lam' j ^ 3) := by positivity
      have hpow_le : w t ^ (-(1 : ℝ) / 6) ≤
          ((1 - σ ^ 2) * A (j + 1) / (16 * γ ^ 2 * lam' j ^ 3)) ^ (-(1 : ℝ) / 6) := by
        rw [show -(1 : ℝ) / 6 = -((1 : ℝ) / 6) by ring, Real.rpow_neg (le_trans hpos_lb.le hlb_t),
          Real.rpow_neg hpos_lb.le]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hpos_lb.le hlb_t (by norm_num))
      have hrew : ((1 - σ ^ 2) * A (j + 1) / (16 * γ ^ 2 * lam' j ^ 3)) ^ (-(1 : ℝ) / 6) =
          (16 * γ ^ 2 / (1 - σ ^ 2)) ^ ((1 : ℝ) / 6) * (Real.sqrt (lam' j) / A (j + 1) ^ ((1 : ℝ) / 6)) := by
        have hfrac : ((1 - σ ^ 2) * A (j + 1) / (16 * γ ^ 2 * lam' j ^ 3))⁻¹ =
            (16 * γ ^ 2 / (1 - σ ^ 2)) * (lam' j ^ 3 / A (j + 1)) := by
          rw [inv_div]; field_simp [h1s.ne', hAj1_pos.ne']
        have hlam_p : (lam' j ^ 3) ^ ((1 : ℝ) / 6) = Real.sqrt (lam' j) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hjl.le, Real.sqrt_eq_rpow]
          congr 1; norm_num
        calc ((1 - σ ^ 2) * A (j + 1) / (16 * γ ^ 2 * lam' j ^ 3)) ^ (-(1 : ℝ) / 6)
            = ((1 - σ ^ 2) * A (j + 1) / (16 * γ ^ 2 * lam' j ^ 3)) ^ (-((1 : ℝ) / 6)) := by ring_nf
          _ = (((1 - σ ^ 2) * A (j + 1) / (16 * γ ^ 2 * lam' j ^ 3)) ^ ((1 : ℝ) / 6))⁻¹ :=
              Real.rpow_neg (by positivity) _
          _ = (((1 - σ ^ 2) * A (j + 1) / (16 * γ ^ 2 * lam' j ^ 3))⁻¹) ^ ((1 : ℝ) / 6) :=
              (Real.inv_rpow (by positivity) _).symm
          _ = ((16 * γ ^ 2 / (1 - σ ^ 2)) * (lam' j ^ 3 / A (j + 1))) ^ ((1 : ℝ) / 6) := by rw [hfrac]
          _ = (16 * γ ^ 2 / (1 - σ ^ 2)) ^ ((1 : ℝ) / 6) * ((lam' j ^ 3 / A (j + 1)) ^ ((1 : ℝ) / 6)) :=
              Real.mul_rpow (by positivity) (by positivity)
          _ = (16 * γ ^ 2 / (1 - σ ^ 2)) ^ ((1 : ℝ) / 6) * (Real.sqrt (lam' j) / A (j + 1) ^ ((1 : ℝ) / 6)) := by
              rw [Real.div_rpow (by positivity) hAj1_pos.le, hlam_p]
      exact le_trans hpow_le (by rw [hrew]; exact mul_le_mul_of_nonneg_left hratio (by positivity))
    calc ∑ t ∈ I2p, w t ^ (-(1 : ℝ) / 6)
        ≤ (16 * γ ^ 2 / (1 - σ ^ 2)) ^ ((1 : ℝ) / 6) *
            (3 * ∑ t ∈ I2p, (A (jmap t + 1) ^ ((1 : ℝ) / 3) - A (jmap t) ^ ((1 : ℝ) / 3))) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_le_sum fun t ht => by simpa [mul_assoc] using hterm t ht
      _ = (16 * γ ^ 2 / (1 - σ ^ 2)) ^ ((1 : ℝ) / 6) *
            (3 * ∑ j ∈ I2p.image jmap, (A (j + 1) ^ ((1 : ℝ) / 3) - A j ^ ((1 : ℝ) / 3))) := by
            rw [Finset.sum_image (fun a ha b hb hab => hjmap_inj ha hb hab)]
      _ ≤ (16 * γ ^ 2 / (1 - σ ^ 2)) ^ ((1 : ℝ) / 6) *
            (3 * ∑ j ∈ Finset.range T, (A (j + 1) ^ ((1 : ℝ) / 3) - A j ^ ((1 : ℝ) / 3))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by positivity)
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ =>
              sub_nonneg.mpr (Real.rpow_le_rpow (hpos_gen j).2 (hA_mono j (j + 1) (Nat.le_succ j)) (by norm_num))
            intro j hj; obtain ⟨t, htp, rfl⟩ := Finset.mem_image.mp hj
            exact Finset.mem_range.mpr (hI1_up (jmap t) (hj_spec t htp).1).1
      _ = 3 * (16 * γ ^ 2 / (1 - σ ^ 2)) ^ ((1 : ℝ) / 6) * A T ^ ((1 : ℝ) / 3) := by
            rw [Finset.sum_range_sub (fun j => A j ^ ((1 : ℝ) / 3)) T, hA0,
              Real.zero_rpow (by norm_num : (1 : ℝ) / 3 ≠ 0), sub_zero]; ring
  have hhold := weighted_amgm_holder_7 I2p (fun t ht => hw_pos t (hI2p_sub t ht).1)
  have hprod : (I2p.card : ℝ) ^ ((7 : ℝ) / 6) ≤ 9 * X ^ ((1 : ℝ) / 3) := by
    have h1 := Real.rpow_le_rpow (Finset.sum_nonneg fun t ht => (hw_pos t (hI2p_sub t ht).1).le)
      hw_sub (by norm_num : (0 : ℝ) ≤ 1 / 6)
    have hcomb : (R0 ^ 2 / 2) ^ ((1 : ℝ) / 6) * (3 * (16 * γ ^ 2 / (1 - σ ^ 2)) ^ ((1 : ℝ) / 6) * A T ^ ((1 : ℝ) / 3)) =
        3 * (8 / (1 - σ ^ 2)) ^ ((1 : ℝ) / 6) * X ^ ((1 : ℝ) / 3) := by
      have hconst : (R0 ^ 2 / 2) ^ ((1 : ℝ) / 6) * (16 * γ ^ 2 / (1 - σ ^ 2)) ^ ((1 : ℝ) / 6) =
          (8 / (1 - σ ^ 2)) ^ ((1 : ℝ) / 6) * (γ * R0) ^ ((1 : ℝ) / 3) := by
        rw [← Real.mul_rpow (by positivity) (by positivity),
          show R0 ^ 2 / 2 * (16 * γ ^ 2 / (1 - σ ^ 2)) = (8 / (1 - σ ^ 2)) * (γ * R0) ^ 2 by ring,
          Real.mul_rpow (by positivity) (by positivity),
          show ((γ * R0) ^ 2) ^ ((1 : ℝ) / 6) = (γ * R0) ^ ((1 : ℝ) / 3) by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num]
      have hX3 : (γ * R0) ^ ((1 : ℝ) / 3) * A T ^ ((1 : ℝ) / 3) = X ^ ((1 : ℝ) / 3) :=
        (Real.mul_rpow (by positivity) hAT_pos.le).symm
      calc _ = 3 * ((R0 ^ 2 / 2) ^ ((1 : ℝ) / 6) * (16 * γ ^ 2 / (1 - σ ^ 2)) ^ ((1 : ℝ) / 6)) * A T ^ ((1 : ℝ) / 3) := by ring
        _ = 3 * (8 / (1 - σ ^ 2)) ^ ((1 : ℝ) / 6) * ((γ * R0) ^ ((1 : ℝ) / 3) * A T ^ ((1 : ℝ) / 3)) := by rw [hconst]; ring
        _ = 3 * (8 / (1 - σ ^ 2)) ^ ((1 : ℝ) / 6) * X ^ ((1 : ℝ) / 3) := by rw [hX3]
    have h8s : (8 / (1 - σ ^ 2)) ^ ((1 : ℝ) / 6) ≤ 3 := by
      have hle : 8 / (1 - σ ^ 2) ≤ (3 : ℝ) ^ 6 := by
        have hsq : σ ^ 2 ≤ (99 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hσ0.le hσ99 2
        rw [div_le_iff₀ h1s]; linarith
      have hp := Real.rpow_le_rpow (by positivity) hle (by norm_num : (0 : ℝ) ≤ 1 / 6)
      rwa [← Real.rpow_natCast (3 : ℝ) 6, ← Real.rpow_mul (by norm_num),
        show ((6 : ℕ) : ℝ) * (1 / 6) = 1 by norm_num, Real.rpow_one] at hp
    have hX_pos : 0 < X := by linarith
    have hsum_nn : 0 ≤ ∑ t ∈ I2p, w t ^ (-(1 : ℝ) / 6) :=
      Finset.sum_nonneg fun t ht => Real.rpow_nonneg (hw_pos t (hI2p_sub t ht).1).le _
    have hR0_nn : 0 ≤ (R0 ^ 2 / 2) ^ ((1 : ℝ) / 6) := Real.rpow_nonneg (by positivity) _
    calc (I2p.card : ℝ) ^ ((7 : ℝ) / 6)
        ≤ (R0 ^ 2 / 2) ^ ((1 : ℝ) / 6) * (3 * (16 * γ ^ 2 / (1 - σ ^ 2)) ^ ((1 : ℝ) / 6) * A T ^ ((1 : ℝ) / 3)) :=
          le_trans hhold (mul_le_mul h1 hsum_inv hsum_nn hR0_nn)
      _ = 3 * (8 / (1 - σ ^ 2)) ^ ((1 : ℝ) / 6) * X ^ ((1 : ℝ) / 3) := hcomb
      _ ≤ 9 * X ^ ((1 : ℝ) / 3) := by nlinarith [h8s, Real.rpow_pos_of_pos hX_pos ((1 : ℝ) / 3)]
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hprod (by norm_num : (0 : ℝ) ≤ 6 / 7)
  rw [← Real.rpow_mul (Nat.cast_nonneg _), show (7 : ℝ) / 6 * (6 / 7) = 1 by norm_num, Real.rpow_one,
    Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by linarith : 0 ≤ X),
    show (1 : ℝ) / 3 * (6 / 7) = 2 / 7 by norm_num] at hpow
  have h9 : (9 : ℝ) ^ ((6 : ℝ) / 7) ≤ 7 := by
    have h1 : (9 : ℝ) ^ 6 ≤ (7 : ℝ) ^ 7 := by norm_num
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 7)
    rw [← Real.rpow_natCast (9 : ℝ) 6, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (7 : ℝ) 7, ← Real.rpow_mul (by norm_num)] at h2
    norm_num at h2; exact h2
  exact le_trans hpow (mul_le_mul_of_nonneg_right h9 (by positivity))

private lemma opt_anpe_pot_step {d : ℕ} {σ γ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (x0 xstar : EuclideanSpace ℝ (Fin d))
    (x xbar y v : ℕ → EuclideanSpace ℝ (Fin d))
    (A A' a a' lam lam' : ℕ → ℝ) (t : ℕ)
    (hγ : 0 < γ) (hconv : ConvexOn ℝ Set.univ f)
    (hsup : ∀ p q : EuclideanSpace ℝ (Fin d), f p + ⟪gradE f p, q - p⟫_ℝ ≤ f q)
    (hgrad_prox : ∀ p q : EuclideanSpace ℝ (Fin d),
      gradE (proxCubic f p γ) q = gradE f q + γ • (‖q - p‖ • (q - p)))
    (hrun : IsOptANPERun f σ γ x0 x xbar y v A A' a a' lam lam')
    (hlt : 0 < lam t) (hlt' : 0 < lam' t) (hAt : 0 ≤ A t)
    (hne : y t ≠ xbar t) (hms : IsMSPoint f σ γ (xbar t) (y t))
    (ha'_sq_t : a' (t + 1) ^ 2 = lam' t * A' (t + 1)) :
    (A (t + 1) * (f (x (t + 1)) - f xstar) + (1 / 2) * ‖v (t + 1) - xstar‖ ^ 2) -
    (A t * (f (x t) - f xstar) + (1 / 2) * ‖v t - xstar‖ ^ 2) ≤
    -((1 - σ ^ 2) * (if lam t ≥ lam' t then 1 else lam t / lam' t) * A' (t + 1) / (2 * γ ^ 2 * lam t ^ 3)) := by
  have hstep := hrun.2.2.2.2.2
  have ha'p : 0 < a' (t + 1) := by
    rw [(hstep t).1]; linarith [Real.sqrt_pos.mpr (show 0 < lam' t ^ 2 + 4 * lam' t * A t by nlinarith)]
  have hA'p : 0 < A' (t + 1) := by rw [(hstep t).2.1]; linarith
  dsimp only [IsMSPoint] at hms; rw [hgrad_prox (xbar t) (y t)] at hms
  set dt := y t - xbar t; set gt := gradE f (y t)
  have hdt_norm : ‖dt‖ = 1 / (γ * lam t) := by
    have hne : ‖dt‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne))
    rw [(hstep t).2.2.2.2.1]; field_simp [hγ.ne', hne]; exact rfl
  have hms_sq : ⟪gt, dt⟫_ℝ + (lam t / 2) * ‖gt‖ ^ 2 ≤ -((1 - σ ^ 2) / (2 * γ ^ 2 * lam t ^ 3)) := by
    have hgl : γ * ‖dt‖ = 1 / lam t := by rw [hdt_norm]; field_simp [hγ.ne', hlt.ne']
    have hnorm_eq : ‖gt + γ • (‖dt‖ • dt)‖ = (1 / lam t) * ‖lam t • gt + dt‖ := by
      have : gt + γ • (‖dt‖ • dt) = (1 / lam t) • (lam t • gt + dt) := by
        rw [smul_add, smul_smul, smul_smul, one_div_mul_cancel hlt.ne', one_smul, ← hgl]
      rw [this, norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [hnorm_eq, norm_sub_rev (xbar t) (y t)] at hms
    have h1 : ‖lam t • gt + dt‖ ≤ σ * ‖dt‖ := by
      have hm := mul_le_mul_of_nonneg_left hms hlt.le
      rw [← mul_assoc, mul_one_div_cancel hlt.ne', one_mul] at hm
      have hgl1 : lam t * (γ * ‖dt‖) = 1 := by rw [hgl]; field_simp [hlt.ne']
      have hR : lam t * (σ * γ * ‖dt‖ ^ 2) = σ * ‖dt‖ := by
        calc lam t * (σ * γ * ‖dt‖ ^ 2) = σ * (lam t * (γ * ‖dt‖)) * ‖dt‖ := by ring
          _ = σ * ‖dt‖ := by rw [hgl1, mul_one]
      exact hm.trans_eq hR
    have hsq : ‖lam t • gt + dt‖ ^ 2 ≤ σ ^ 2 * ‖dt‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) h1 2; rwa [mul_pow] at this
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hlt.le, inner_smul_left] at hsq
    simp only [RCLike.conj_to_real, mul_pow] at hsq
    have hdiv := mul_le_mul_of_nonneg_left (show 2 * lam t * ⟪gt, dt⟫_ℝ + lam t ^ 2 * ‖gt‖ ^ 2 ≤
      -(1 - σ ^ 2) * ‖dt‖ ^ 2 by linarith) (by positivity : 0 ≤ 1 / (2 * lam t))
    rw [show ‖dt‖ ^ 2 = 1 / (γ ^ 2 * lam t ^ 2) by rw [hdt_norm]; field_simp [hγ.ne', hlt.ne']] at hdiv
    field_simp [hlt.ne', hγ.ne'] at hdiv ⊢; linarith
  have hcv_comb : A' (t + 1) * f (y t) - A t * f (x t) - a' (t + 1) * f xstar ≤
      A' (t + 1) * ⟪gt, dt⟫_ℝ + a' (t + 1) * ⟪gt, v t - xstar⟫_ℝ := by
    have hmul := add_le_add (mul_le_mul_of_nonneg_left (hsup (y t) (x t)) hAt)
      (mul_le_mul_of_nonneg_left (hsup (y t) xstar) ha'p.le)
    have hlin : A t * ⟪gt, x t - y t⟫_ℝ + a' (t + 1) * ⟪gt, xstar - y t⟫_ℝ =
        -(A' (t + 1) * ⟪gt, dt⟫_ℝ + a' (t + 1) * ⟪gt, v t - xstar⟫_ℝ) := by
      have hvec : A t • (x t - y t) + a' (t + 1) • (xstar - y t) =
          -(A' (t + 1) • dt + a' (t + 1) • (v t - xstar)) := by
        dsimp [dt]; rw [(hstep t).2.2.1, (hstep t).2.1]
        have hA'ne : A t + a' (t + 1) ≠ 0 := by linarith
        simp only [smul_sub, smul_add, smul_smul, mul_div_cancel₀ _ hA'ne, add_smul]; abel
      have := congrArg (fun z => ⟪gt, z⟫_ℝ) hvec
      simpa [inner_add_right, inner_smul_right, inner_neg_right] using this
    have hA'eq : A' (t + 1) = A t + a' (t + 1) := (hstep t).2.1
    have hL : A t * (f (y t) + ⟪gt, x t - y t⟫_ℝ) + a' (t + 1) * (f (y t) + ⟪gt, xstar - y t⟫_ℝ) =
        A' (t + 1) * f (y t) + (A t * ⟪gt, x t - y t⟫_ℝ + a' (t + 1) * ⟪gt, xstar - y t⟫_ℝ) := by rw [hA'eq]; ring
    linarith [hmul, hlin, hL]
  have hv_diff : (1 / 2 : ℝ) * ‖v (t + 1) - xstar‖ ^ 2 - (1 / 2 : ℝ) * ‖v t - xstar‖ ^ 2 =
      -a (t + 1) * ⟪gt, v t - xstar⟫_ℝ + (a (t + 1) ^ 2 / 2) * ‖gt‖ ^ 2 := by
    rw [(hstep t).2.2.2.2.2.2, show v t - a (t + 1) • gt - xstar = (v t - xstar) - a (t + 1) • gt by abel,
      norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right, real_inner_comm]
    ring
  have hbr := (hstep t).2.2.2.2.2.1
  split_ifs at hbr ⊢ with hge
  · obtain ⟨ha_eq, hA_eq, hx_eq, _⟩ := hbr
    rw [hA_eq, hx_eq]
    have hterm : ⟪gt, dt⟫_ℝ + (lam' t / 2) * ‖gt‖ ^ 2 ≤ -((1 - σ ^ 2) / (2 * γ ^ 2 * lam t ^ 3)) := by
      nlinarith [hms_sq, sq_nonneg ‖gt‖, hge]
    rw [show a (t + 1) = a' (t + 1) from ha_eq] at hv_diff
    rw [show a' (t + 1) ^ 2 / 2 * ‖gt‖ ^ 2 = A' (t + 1) * ((lam' t / 2) * ‖gt‖ ^ 2) by
      rw [ha'_sq_t]; ring] at hv_diff
    have h1s := mul_le_mul_of_nonneg_left hterm hA'p.le
    have hrew : A' (t + 1) * (-((1 - σ ^ 2) / (2 * γ ^ 2 * lam t ^ 3))) =
        -((1 - σ ^ 2) * 1 * A' (t + 1) / (2 * γ ^ 2 * lam t ^ 3)) := by ring
    rw [hrew] at h1s
    have hA'eq : A' (t + 1) = A t + a' (t + 1) := (hstep t).2.1
    have hfx : A' (t + 1) * (f (y t) - f xstar) - A t * (f (x t) - f xstar) =
        A' (t + 1) * f (y t) - A t * f (x t) - a' (t + 1) * f xstar := by rw [hA'eq]; ring
    linarith [hcv_comb, hv_diff, h1s, hfx]
  · set β := lam t / lam' t
    have hβ0 : 0 < β := div_pos hlt hlt'
    have hβ1 : β < 1 := (div_lt_one hlt').mpr (lt_of_not_ge hge)
    obtain ⟨ha_eq, hA_eq, hx_eq, _⟩ := hbr
    have hA_pos : 0 < A (t + 1) := by rw [hA_eq, ha_eq]; exact add_pos_of_nonneg_of_pos hAt (mul_pos hβ0 ha'p)
    have hcv_x : A (t + 1) * f (x (t + 1)) ≤ (1 - β) * A t * f (x t) + β * A' (t + 1) * f (y t) := by
      have hsum1 : ((1 - β) * A t) / A (t + 1) + (β * A' (t + 1)) / A (t + 1) = 1 := by
        rw [hA_eq, ha_eq, (hstep t).2.1]
        field_simp [(add_pos_of_nonneg_of_pos hAt (mul_pos hβ0 ha'p)).ne']; ring
      have h := hconv.2 (Set.mem_univ (x t)) (Set.mem_univ (y t))
        (div_nonneg (mul_nonneg (sub_nonneg.mpr hβ1.le) hAt) hA_pos.le)
        (div_nonneg (mul_nonneg hβ0.le hA'p.le) hA_pos.le) hsum1
      rw [← hx_eq] at h; simp only [smul_eq_mul] at h
      have hmul := mul_le_mul_of_nonneg_left h hA_pos.le
      field_simp [hA_pos.ne'] at hmul; exact hmul
    have hβl : β * lam' t = lam t := div_mul_cancel₀ _ hlt'.ne'
    have hv_sq : (a (t + 1) ^ 2 / 2) * ‖gt‖ ^ 2 = β * A' (t + 1) * ((lam t / 2) * ‖gt‖ ^ 2) := by
      have h1 : a (t + 1) ^ 2 = β * A' (t + 1) * lam t := by
        rw [ha_eq, mul_pow, ha'_sq_t]
        calc β ^ 2 * (lam' t * A' (t + 1)) = β * A' (t + 1) * (β * lam' t) := by ring
          _ = β * A' (t + 1) * lam t := by rw [hβl]
      rw [h1]; ring
    rw [hv_sq, ha_eq] at hv_diff
    rw [hA_eq, ha_eq] at hcv_x ⊢
    have heq_w : β * A' (t + 1) * (-((1 - σ ^ 2) / (2 * γ ^ 2 * lam t ^ 3))) =
        -((1 - σ ^ 2) * β * A' (t + 1) / (2 * γ ^ 2 * lam t ^ 3)) := by ring
    have h1c := mul_le_mul_of_nonneg_left hcv_comb hβ0.le
    have h1s := mul_le_mul_of_nonneg_left hms_sq (mul_nonneg hβ0.le hA'p.le)
    have hA'eq : A' (t + 1) = A t + a' (t + 1) := (hstep t).2.1
    have hfx : (A t + β * a' (t + 1)) * (f (x (t + 1)) - f xstar) - A t * (f (x t) - f xstar) ≤
        β * (A' (t + 1) * f (y t) - A t * f (x t) - a' (t + 1) * f xstar) := by
      have hs1 := sub_le_sub_right hcv_x ((A t + β * a' (t + 1)) * f xstar)
      have hs2 := sub_le_sub_right hs1 (A t * (f (x t) - f xstar))
      calc (A t + β * a' (t + 1)) * (f (x (t + 1)) - f xstar) - A t * (f (x t) - f xstar)
          = (A t + β * a' (t + 1)) * f (x (t + 1)) - (A t + β * a' (t + 1)) * f xstar - A t * (f (x t) - f xstar) := by ring
        _ ≤ ((1 - β) * A t * f (x t) + β * A' (t + 1) * f (y t)) - (A t + β * a' (t + 1)) * f xstar - A t * (f (x t) - f xstar) := hs2
        _ = β * (A' (t + 1) * f (y t) - A t * f (x t) - a' (t + 1) * f xstar) := by ring
    rw [heq_w] at h1s
    have hcomb : β * (A' (t + 1) * f (y t) - A t * f (x t) - a' (t + 1) * f xstar) +
        (1 / 2 * ‖v (t + 1) - xstar‖ ^ 2 - 1 / 2 * ‖v t - xstar‖ ^ 2) ≤
        -((1 - σ ^ 2) * β * A' (t + 1) / (2 * γ ^ 2 * lam t ^ 3)) := by
      calc β * (A' (t + 1) * f (y t) - A t * f (x t) - a' (t + 1) * f xstar) +
            (1 / 2 * ‖v (t + 1) - xstar‖ ^ 2 - 1 / 2 * ‖v t - xstar‖ ^ 2)
          = β * (A' (t + 1) * f (y t) - A t * f (x t) - a' (t + 1) * f xstar) +
            (-(β * a' (t + 1)) * ⟪gt, v t - xstar⟫_ℝ + β * A' (t + 1) * ((lam t / 2) * ‖gt‖ ^ 2)) := by
            rw [hv_diff]
        _ ≤ β * (A' (t + 1) * ⟪gt, dt⟫_ℝ + a' (t + 1) * ⟪gt, v t - xstar⟫_ℝ) +
            (-(β * a' (t + 1)) * ⟪gt, v t - xstar⟫_ℝ + β * A' (t + 1) * ((lam t / 2) * ‖gt‖ ^ 2)) :=
            add_le_add h1c le_rfl
        _ = β * A' (t + 1) * (⟪gt, dt⟫_ℝ + lam t / 2 * ‖gt‖ ^ 2) := by ring
        _ ≤ -((1 - σ ^ 2) * β * A' (t + 1) / (2 * γ ^ 2 * lam t ^ 3)) := h1s
    calc (A t + β * a' (t + 1)) * (f (x (t + 1)) - f xstar) + 1 / 2 * ‖v (t + 1) - xstar‖ ^ 2 -
          (A t * (f (x t) - f xstar) + 1 / 2 * ‖v t - xstar‖ ^ 2)
        = ((A t + β * a' (t + 1)) * (f (x (t + 1)) - f xstar) - A t * (f (x t) - f xstar)) +
          (1 / 2 * ‖v (t + 1) - xstar‖ ^ 2 - 1 / 2 * ‖v t - xstar‖ ^ 2) := by ring
      _ ≤ β * (A' (t + 1) * f (y t) - A t * f (x t) - a' (t + 1) * f xstar) +
          (1 / 2 * ‖v (t + 1) - xstar‖ ^ 2 - 1 / 2 * ‖v t - xstar‖ ^ 2) := add_le_add hfx le_rfl
      _ ≤ -((1 - σ ^ 2) * β * A' (t + 1) / (2 * γ ^ 2 * lam t ^ 3)) := hcomb

lemma part4_opt_anpe_clean {d T : ℕ} {σ γ ε : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (x0 xstar : EuclideanSpace ℝ (Fin d))
    (x xbar y v : ℕ → EuclideanSpace ℝ (Fin d))
    (A A' a a' lam lam' : ℕ → ℝ)
    (hσ0 : 0 < σ) (hσ99 : σ ≤ 99 / 100) (hγ : 0 < γ) (hε : 0 < ε)
    (hf : Differentiable ℝ f) (hconv : ConvexOn ℝ Set.univ f) (hmin : IsMinOn f Set.univ xstar)
    (hrun : IsOptANPERun f σ γ x0 x xbar y v A A' a a' lam lam')
    (hT : 34 * (γ * ‖x0 - xstar‖ ^ 3 / ε) ^ ((2 : ℝ) / 7) ≤ (T : ℝ)) :
    (y 0 = x0 ∧ f (y 0) - f xstar = 0) ∨
    (∃ t < T, y t = xbar t ∧ f (y t) - f xstar = 0) ∨ f (x T) - f xstar ≤ ε := by
  have hsup : ∀ p q : EuclideanSpace ℝ (Fin d), f p + ⟪gradE f p, q - p⟫_ℝ ≤ f q := fun p q => by
    have hline : HasDerivAt (fun t : ℝ => f (p + t • (q - p))) ⟪gradE f p, q - p⟫_ℝ 0 := by
      simpa using hasDerivAt_comp_line hf p (q - p) 0
    have hle : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (f (p + t • (q - p)) - f p) / t ≤ f q - f p := by
      filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
      have hcv := hconv.2 (Set.mem_univ p) (Set.mem_univ q) (by linarith [ht.2] : 0 ≤ 1 - t) ht.1.le (by ring)
      have heq : (1 - t) • p + t • q = p + t • (q - p) := by module
      rw [heq] at hcv; rw [div_le_iff₀ ht.1]; simp only [smul_eq_mul] at hcv; linarith
    have htend : Filter.Tendsto (fun t : ℝ => (f (p + t • (q - p)) - f p) / t)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds ⟪gradE f p, q - p⟫_ℝ) := by
      refine hline.tendsto_slope_zero_right.congr fun t => ?_
      simp [smul_eq_mul, inv_mul_eq_div]
    linarith [le_of_tendsto htend hle]
  have hgrad_prox : ∀ p q : EuclideanSpace ℝ (Fin d),
      gradE (proxCubic f p γ) q = gradE f q + γ • (‖q - p‖ • (q - p)) := fun p q => by
    have h1 := hasFDerivAt_of_gradE (hf q)
    have h2 : HasFDerivAt (fun z => (γ / 3) * ‖z - p‖ ^ 3)
        (InnerProductSpace.toDual ℝ _ (γ • (‖q - p‖ • (q - p)))) q := by
      have hc := (hasFDerivAt_cubic_norm (q - p)).comp q ((hasFDerivAt_id q).sub_const p)
      have hc' : HasFDerivAt (fun z => (γ / 3) * ‖z - p‖ ^ 3)
          (γ • ((InnerProductSpace.toDual ℝ _ (‖q - p‖ • (q - p))).comp (ContinuousLinearMap.id ℝ _))) q :=
        (hc.const_mul γ).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun z => by change (γ / 3) * ‖z - p‖ ^ 3 = γ * (‖z - p‖ ^ 3 / 3); ring)
      refine hc'.congr_fderiv ?_
      ext w; simp [InnerProductSpace.toDual_apply_apply, inner_smul_left]
    have hfd : fderiv ℝ (proxCubic f p γ) q =
        InnerProductSpace.toDual ℝ _ (gradE f q + γ • (‖q - p‖ • (q - p))) := by
      have hadd : HasFDerivAt (proxCubic f p γ)
          (InnerProductSpace.toDual ℝ _ (gradE f q) + InnerProductSpace.toDual ℝ _ (γ • (‖q - p‖ • (q - p)))) q :=
        h1.add h2
      rw [hadd.fderiv]; ext w; simp [InnerProductSpace.toDual_apply_apply, inner_add_left]
    change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (proxCubic f _ γ) _) = _
    rw [hfd, LinearIsometryEquiv.symm_apply_apply]
  have hms_opt : ∀ p q : EuclideanSpace ℝ (Fin d), IsMSPoint f σ γ p q → q = p →
      f q - f xstar = 0 := fun p q hms hqp => by
    dsimp only [IsMSPoint] at hms; rw [hgrad_prox p q, hqp, sub_self, norm_zero, zero_smul, smul_zero, add_zero] at hms
    have h0 : gradE f p = 0 := norm_eq_zero.mp (le_antisymm (by simpa using hms) (norm_nonneg _))
    have := hsup p xstar; rw [h0, inner_zero_left, add_zero] at this
    rw [hqp]; linarith [show f xstar ≤ f p from hmin (Set.mem_univ p)]
  obtain ⟨hx0, hv0, hA0, hms0, hlam'0, hstep⟩ := hrun
  by_cases hy0 : y 0 = x0
  · exact Or.inl ⟨hy0, hms_opt x0 (y 0) hms0 hy0⟩
  by_cases hhit : ∃ t < T, y t = xbar t
  · obtain ⟨t, ht, hyt⟩ := hhit
    by_cases ht0 : t = 0
    · subst ht0
      have hlam0_pos : 0 < lam' 0 := by rw [hlam'0]; exact div_pos one_pos (mul_pos hγ (norm_pos_iff.mpr (sub_ne_zero.mpr hy0)))
      have ha'1 : a' 1 = lam' 0 := by
        have := (hstep 0).1; rw [hA0, mul_zero, add_zero, Real.sqrt_sq hlam0_pos.le] at this; linarith
      have hA'1 : A' 1 = lam' 0 := by rw [(hstep 0).2.1, hA0, zero_add, ha'1]
      have hxb0 : xbar 0 = x0 := by
        rw [(hstep 0).2.2.1, hA0, zero_div, zero_smul, zero_add, ha'1, hA'1, div_self hlam0_pos.ne', one_smul, hv0]
      exact absurd (hyt.trans hxb0) hy0
    · exact Or.inr (Or.inl ⟨t, ht, hyt, hms_opt (xbar t) (y t) (((hstep t).2.2.2.1).resolve_left ht0) hyt⟩)
  push Not at hhit; right; right
  set R0 := ‖x0 - xstar‖
  have hR0_pos : 0 < R0 := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h => ?_
    have hx0s : x0 = xstar := sub_eq_zero.mp (norm_eq_zero.mp h.symm)
    have h1 : 0 ≤ ⟪gradE f (y 0), y 0 - x0⟫_ℝ := by
      have hs := hsup (y 0) xstar; rw [← hx0s] at hs
      have hflip : ⟪gradE f (y 0), x0 - y 0⟫_ℝ = -⟪gradE f (y 0), y 0 - x0⟫_ℝ := by rw [← inner_neg_right, neg_sub]
      have hm : f x0 ≤ f (y 0) := hx0s ▸ hmin (Set.mem_univ (y 0))
      linarith [hs, hflip, hm]
    dsimp only [IsMSPoint] at hms0; rw [hgrad_prox x0 (y 0)] at hms0
    have h2 : γ * ‖y 0 - x0‖ ^ 3 ≤ ⟪gradE f (y 0) + γ • (‖y 0 - x0‖ • (y 0 - x0)), y 0 - x0⟫_ℝ := by
      rw [inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [RCLike.conj_to_real]; linarith [h1, show γ * (‖y 0 - x0‖ * ‖y 0 - x0‖ ^ 2) = γ * ‖y 0 - x0‖ ^ 3 by ring]
    have h3 := real_inner_le_norm (gradE f (y 0) + γ • (‖y 0 - x0‖ • (y 0 - x0))) (y 0 - x0)
    rw [norm_sub_rev x0 (y 0)] at hms0
    have hp : 0 < ‖y 0 - x0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy0)
    have h4 : ‖gradE f (y 0) + γ • (‖y 0 - x0‖ • (y 0 - x0))‖ * ‖y 0 - x0‖ ≤ σ * γ * ‖y 0 - x0‖ ^ 3 :=
      (mul_le_mul_of_nonneg_right hms0 hp.le).trans_eq (by ring)
    nlinarith [h2, h3, h4, mul_pos hγ (pow_pos hp 3), hσ99]
  have hlam'0_pos : 0 < lam' 0 := by
    rw [hlam'0]; exact div_pos one_pos (mul_pos hγ (norm_pos_iff.mpr (sub_ne_zero.mpr hy0)))
  have hpos_gen : ∀ k : ℕ, 0 < lam' k ∧ 0 ≤ A k := fun k => by
    induction k with
    | zero => exact ⟨hlam'0_pos, by rw [hA0]⟩
    | @succ s ih =>
      obtain ⟨hl1, hAs⟩ := ih
      have ha'p : 0 < a' (s + 1) := by
        rw [(hstep s).1]; linarith [Real.sqrt_pos.mpr (show 0 < lam' s ^ 2 + 4 * lam' s * A s by nlinarith)]
      have hbr := (hstep s).2.2.2.2.2.1
      split_ifs at hbr with hge
      · exact ⟨by rw [hbr.2.2.2]; linarith, by rw [hbr.2.1, (hstep s).2.1]; linarith⟩
      · have hl_nn : 0 ≤ lam s := by rw [(hstep s).2.2.2.2.1]; positivity
        exact ⟨by rw [hbr.2.2.2]; linarith, by rw [hbr.2.1, hbr.1]; exact add_nonneg hAs (mul_nonneg (div_nonneg hl_nn hl1.le) ha'p.le)⟩
  have hlam_pos : ∀ t < T, 0 < lam t := fun t ht => by
    rw [(hstep t).2.2.2.2.1]; exact div_pos one_pos (mul_pos hγ (norm_pos_iff.mpr (sub_ne_zero.mpr (hhit t ht))))
  have ha'_sq : ∀ t, a' (t + 1) ^ 2 = lam' t * A' (t + 1) := fun t => by
    have hl := (hpos_gen t).1; have hAt' := (hpos_gen t).2
    have hs := Real.sq_sqrt (show 0 ≤ lam' t ^ 2 + 4 * lam' t * A t by nlinarith)
    rw [(hstep t).2.1, (hstep t).1]; nlinarith [hs]
  have hxb0 : xbar 0 = x0 := by
    have ha'1 : a' 1 = lam' 0 := by
      have := (hstep 0).1; rw [hA0, mul_zero, add_zero, Real.sqrt_sq hlam'0_pos.le] at this; linarith
    have hA'1 : A' 1 = lam' 0 := by rw [(hstep 0).2.1, hA0, zero_add, ha'1]
    rw [(hstep 0).2.2.1, hA0, zero_div, zero_smul, zero_add, ha'1, hA'1, div_self hlam'0_pos.ne', one_smul, hv0]
  have hms_all : ∀ t < T, IsMSPoint f σ γ (xbar t) (y t) := fun t ht => by
    by_cases ht0 : t = 0
    · subst ht0; rwa [hxb0]
    · exact ((hstep t).2.2.2.1).resolve_left ht0
  set Φ : ℕ → ℝ := fun t => A t * (f (x t) - f xstar) + (1 / 2) * ‖v t - xstar‖ ^ 2
  set αs : ℕ → ℝ := fun t => if lam t ≥ lam' t then 1 else lam t / lam' t
  set w : ℕ → ℝ := fun t => (1 - σ ^ 2) * αs t * A' (t + 1) / (2 * γ ^ 2 * lam t ^ 3)
  have h1s : 0 < 1 - σ ^ 2 := by nlinarith
  have hpot_step : ∀ t < T, Φ (t + 1) - Φ t ≤ -w t := fun t ht =>
    opt_anpe_pot_step x0 xstar x xbar y v A A' a a' lam lam' t hγ hconv hsup hgrad_prox
      ⟨hx0, hv0, hA0, hms0, hlam'0, hstep⟩ (hlam_pos t ht) (hpos_gen t).1 (hpos_gen t).2
      (hhit t ht) (hms_all t ht) (ha'_sq t)
  have hw_pos : ∀ t < T, 0 < w t := fun t ht => by
    dsimp [w, αs]; have := hlam_pos t ht; have := (hpos_gen t).1; have := (hpos_gen t).2
    have ha'p : 0 < a' (t + 1) := by
      rw [(hstep t).1]; linarith [Real.sqrt_pos.mpr (show 0 < lam' t ^ 2 + 4 * lam' t * A t by nlinarith)]
    have : 0 < A' (t + 1) := by rw [(hstep t).2.1]; linarith
    split_ifs <;> positivity
  have hsum_w : ∑ t ∈ Finset.range T, w t ≤ R0 ^ 2 / 2 := by
    have htel : ∑ t ∈ Finset.range T, (Φ t - Φ (t + 1)) = Φ 0 - Φ T :=
      sum_range_sub_rev Φ T
    have hΦ0 : Φ 0 = R0 ^ 2 / 2 := by dsimp [Φ]; rw [hA0, hv0]; ring
    have hΦT : 0 ≤ Φ T := add_nonneg (mul_nonneg (hpos_gen T).2 (sub_nonneg.mpr (hmin (Set.mem_univ _)))) (by positivity)
    calc ∑ t ∈ Finset.range T, w t ≤ ∑ t ∈ Finset.range T, (Φ t - Φ (t + 1)) :=
          Finset.sum_le_sum fun t ht => by linarith [hpot_step t (Finset.mem_range.mp ht)]
      _ = Φ 0 - Φ T := htel
      _ ≤ R0 ^ 2 / 2 := by linarith
  have hAT_gap : A T * (f (x T) - f xstar) ≤ R0 ^ 2 / 2 := by
    have hΦT : Φ T ≤ Φ 0 := by
      have : ∑ t ∈ Finset.range T, (Φ (t + 1) - Φ t) ≤ 0 :=
        Finset.sum_nonpos fun t ht => by linarith [hpot_step t (Finset.mem_range.mp ht), hw_pos t (Finset.mem_range.mp ht)]
      rw [Finset.sum_range_sub] at this; linarith
    have hΦ0 : Φ 0 = R0 ^ 2 / 2 := by dsimp [Φ]; rw [hA0, hv0]; ring
    have h0 : 0 ≤ (1 / 2 : ℝ) * ‖v T - xstar‖ ^ 2 := by positivity
    rw [hΦ0] at hΦT; dsimp only [Φ] at hΦT; linarith [hΦT, h0]
  by_cases hT0 : T = 0
  · subst hT0; simp only [Nat.cast_zero] at hT; exact absurd hT (not_le.mpr (mul_pos (by norm_num) (Real.rpow_pos_of_pos (div_pos (mul_pos hγ (pow_pos hR0_pos 3)) hε) _)))
  have hT_pos : 0 < T := Nat.pos_of_ne_zero hT0
  have hA_mono : ∀ s t, s ≤ t → A s ≤ A t := fun s t hst => by
    induction hst with
    | refl => exact le_rfl
    | @step m _ ih =>
      have hl' := (hpos_gen m).1; have hAm := (hpos_gen m).2
      have ha'p : 0 < a' (m + 1) := by
        rw [(hstep m).1]; linarith [Real.sqrt_pos.mpr (show 0 < lam' m ^ 2 + 4 * lam' m * A m by nlinarith)]
      have hbr := (hstep m).2.2.2.2.2.1
      split_ifs at hbr with hge
      · exact le_trans ih (by rw [hbr.2.1, (hstep m).2.1]; linarith)
      · have hl_nn : 0 ≤ lam m := by rw [(hstep m).2.2.2.2.1]; positivity
        exact le_trans ih (by rw [hbr.2.1, hbr.1]; linarith [mul_nonneg (div_nonneg hl_nn hl'.le) ha'p.le])
  let up : ℕ → Prop := fun s => lam s ≥ lam' s
  classical
  let ht : ℕ → ℤ := fun t => ∑ s ∈ Finset.range t, if up s then (1 : ℤ) else -1
  have hht_step : ∀ s, ht (s + 1) = if up s then ht s + 1 else ht s - 1 := fun s => by
    simp only [ht, Finset.sum_range_succ]; split_ifs <;> omega
  have hlam'_eq : ∀ t, lam' t = (2 : ℝ) ^ (ht t) * lam' 0 := fun t => by
    induction t with
    | zero => simp [ht]
    | @succ s ih =>
      have hbr := (hstep s).2.2.2.2.2.1; have hst := hht_step s
      by_cases hu : up s
      · rw [if_pos hu] at hst
        rw [if_pos (show lam s ≥ lam' s from hu)] at hbr
        rw [hbr.2.2.2, ih, hst, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
      · rw [if_neg hu] at hst
        rw [if_neg (show ¬lam s ≥ lam' s from hu)] at hbr
        rw [hbr.2.2.2, ih, hst, zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
  have hlam0_eq : lam 0 = lam' 0 := by rw [(hstep 0).2.2.2.2.1, hlam'0, hxb0]
  have hA1_eq : A 1 = lam' 0 := by
    have ha'1 : a' 1 = lam' 0 := by
      have := (hstep 0).1; rw [hA0, mul_zero, add_zero, Real.sqrt_sq hlam'0_pos.le] at this; linarith
    have hbr := (hstep 0).2.2.2.2.2.1
    rw [if_pos (le_of_eq hlam0_eq.symm)] at hbr; rw [hbr.2.1, (hstep 0).2.1, hA0, zero_add, ha'1]
  have hAT_pos : 0 < A T := lt_of_lt_of_le (by rwa [hA1_eq]) (hA_mono 1 T hT_pos)
  have hX0 : Real.sqrt (1 - σ ^ 2) ≤ γ * R0 * lam' 0 := by
    have hw0_le : w 0 ≤ R0 ^ 2 / 2 := le_trans (Finset.single_le_sum (fun t ht => (hw_pos t (Finset.mem_range.mp ht)).le)
      (Finset.mem_range.mpr hT_pos)) hsum_w
    have ha'1 : a' 1 = lam' 0 := by
      have h0 := (hstep 0).1; rw [hA0, mul_zero, add_zero, Real.sqrt_sq hlam'0_pos.le] at h0; linarith
    have hA'1 : A' 1 = lam' 0 := by rw [(hstep 0).2.1, hA0, zero_add, ha'1]
    have hα0 : αs 0 = 1 := if_pos (le_of_eq hlam0_eq.symm)
    have hw0_eq : w 0 = (1 - σ ^ 2) / (2 * γ ^ 2 * lam' 0 ^ 2) := by
      change (1 - σ ^ 2) * αs 0 * A' 1 / (2 * γ ^ 2 * lam 0 ^ 3) = _
      rw [hα0, hA'1, hlam0_eq]; field_simp [hγ.ne', hlam'0_pos.ne']
    rw [hw0_eq, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)] at hw0_le
    have hsq : Real.sqrt (1 - σ ^ 2) ^ 2 ≤ (γ * R0 * lam' 0) ^ 2 := by rw [Real.sq_sqrt h1s.le]; linarith
    exact le_of_sq_le_sq hsq (by positivity)
  have hs99 : (1 : ℝ) / 8 < Real.sqrt (1 - σ ^ 2) := by
    have := Real.sqrt_lt_sqrt (by norm_num) (show (1 / 64 : ℝ) < 1 - σ ^ 2 by nlinarith [hσ0, hσ99])
    rwa [show Real.sqrt (1 / 64 : ℝ) = 1 / 8 by rw [Real.sqrt_div (by norm_num), Real.sqrt_one]; norm_num] at this
  set X := γ * R0 * A T
  have hX_ge : (1 : ℝ) / 8 ≤ X := by
    linarith [hX0, hs99, mul_le_mul_of_nonneg_left (hA1_eq ▸ hA_mono 1 T hT_pos) (by positivity : 0 ≤ γ * R0)]
  -- Partition range T into I1 (UP), I2p (paired DOWN), and U (first-time DOWN below 0)
  let I1 := (Finset.range T).filter (fun t => up t)
  let I2 := (Finset.range T).filter (fun t => ¬up t)
  let I2p := I2.filter (fun t => ∃ j < t, up j ∧ ht j = ht t - 1)
  let U := I2.filter (fun t => ¬∃ j < t, up j ∧ ht j = ht t - 1)
  -- Helper: injectivity of max-predecessor jmap on I2p
  have hex_j : ∀ t ∈ I2p, ∃ j ∈ I1, j < t ∧ ht j = ht t - 1 ∧
      ∀ j' ∈ I1, j < j' → j' < t → ht j' ≠ ht t - 1 := fun t htp => by
    let S := (Finset.range t).filter (fun j => up j ∧ ht j = ht t - 1)
    have hne : S.Nonempty := by
      obtain ⟨j, hjlt, hjup, hjh⟩ := (Finset.mem_filter.mp htp).2
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjlt, hjup, hjh⟩⟩
    have hm := Finset.mem_filter.mp (Finset.max'_mem S hne)
    have ht_lt : t < T := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp htp).1).1
    refine ⟨S.max' hne, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hm.1) ht_lt), hm.2.1⟩,
      Finset.mem_range.mp hm.1, hm.2.2, fun j' hj' hgt hlt heq =>
        not_lt_of_ge (Finset.le_max' S j' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, (Finset.mem_filter.mp hj').2, heq⟩)) hgt⟩
  let jmap : ℕ → ℕ := fun t => if h : t ∈ I2p then (hex_j t h).choose else 0
  have hjmap_inj : Set.InjOn jmap (I2p : Set ℕ) := by
    intro t1 ht1 t2 ht2 heq
    have ht1' : t1 ∈ I2p := Finset.mem_coe.mp ht1
    have ht2' : t2 ∈ I2p := Finset.mem_coe.mp ht2
    dsimp only [jmap] at heq; rw [dif_pos ht1', dif_pos ht2'] at heq
    have h1 := (hex_j t1 ht1').choose_spec
    have h2 := (hex_j t2 ht2').choose_spec
    set j := (hex_j t1 ht1').choose; rw [← heq] at h2
    have hht_eq : ht t1 = ht t2 := by omega
    by_contra hne
    have hlt_ord : ∀ (a b : ℕ) (ha : a ∈ I2p) (hb : b ∈ I2p), a < b → ht a = ht b →
        (hex_j a ha).choose ≠ (hex_j b hb).choose := fun a b ha hb hab hab_h hjeq => by
      have ha_s := (hex_j a ha).choose_spec; have hb_s := (hex_j b hb).choose_spec
      have hadown : ¬up a := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
      have h1a : ht (a + 1) = ht a - 1 := by rw [hht_step a, if_neg hadown]
      obtain ⟨j', h1', h2', h3', h4'⟩ := cross_up_exists ht up hht_step (a := a + 1) (b := b) (lev := ht b - 1) (by omega) (by rw [h1a, hab_h]) (by omega)
      have hj'_I1 : j' ∈ I1 := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (lt_trans h2' (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1)), h3'⟩
      exact hb_s.2.2.2 j' hj'_I1 (by omega) h2' (by omega)
    rcases lt_or_gt_of_ne hne with h | h
    · exact hlt_ord t1 t2 ht1' ht2' h hht_eq (by dsimp only [j] at *; exact heq)
    · exact hlt_ord t2 t1 ht2' ht1' h hht_eq.symm (by dsimp only [j] at *; exact heq.symm)
  -- Bound |I2p| ≤ 7 * X^(2/7) using weighted AM-GM + A^(1/3) telescoping
  have hI2p_bd : (I2p.card : ℝ) ≤ 7 * X ^ ((2 : ℝ) / 7) :=
    opt_anpe_hI2p_bd x0 x xbar y v A A' a a' lam lam' w ht I1 I2p jmap R0 (norm_nonneg _)
      hσ0 hσ99 hγ h1s ⟨hx0, hv0, hA0, hms0, hlam'0, hstep⟩ (fun _ => rfl) hw_pos hsum_w hlam_pos
      hpos_gen (fun k => by rw [hlam'_eq k]; ring) hA_mono ha'_sq hAT_pos hX_ge
      (fun j hj => ⟨Finset.mem_range.mp (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2⟩)
      (fun t htp => ⟨Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp htp).1).1,
        (Finset.mem_filter.mp (Finset.mem_filter.mp htp).1).2⟩)
      (fun t htp => by
        have hs := (hex_j t htp).choose_spec
        have hjeq : jmap t = (hex_j t htp).choose := by dsimp [jmap]; rw [dif_pos htp]
        rw [hjeq]; exact ⟨hs.1, hs.2.1, hs.2.2.1⟩)
      hjmap_inj
  -- Bound |U| ≤ kmax where U are first DOWN visits below 0, and hT = |I1| - |I2|
  have hU_neg : ∀ t ∈ U, ht t ≤ 0 := fun t htU => by
    by_contra hpos; push Not at hpos
    have hht0 : ht 0 = 0 := by simp [ht]
    obtain ⟨j, _, hjlt, hjup, hjh⟩ := cross_up_exists ht up hht_step (a := 0) (b := t) (lev := ht t - 1)
      (Nat.zero_le t) (by rw [hht0]; omega) (by omega)
    exact (Finset.mem_filter.mp htU).2 ⟨j, hjlt, hjup, hjh⟩
  have hU_inj : Set.InjOn ht (U : Set ℕ) := by
    intro t1 ht1 t2 ht2 heq
    by_contra hne
    have hord : ∀ a b : ℕ, a ∈ U → b ∈ U → a < b → ht a = ht b → False := fun a b ha hb hab hab_h => by
      have hadown : ¬up a := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
      have h1a : ht (a + 1) = ht a - 1 := by rw [hht_step a, if_neg hadown]
      obtain ⟨j, _, hjlt, hjup, hjh⟩ := cross_up_exists ht up hht_step (a := a + 1) (b := b) (lev := ht b - 1) (by omega) (by rw [h1a, hab_h]) (by omega)
      exact (Finset.mem_filter.mp hb).2 ⟨j, hjlt, hjup, by omega⟩
    have ht1' : t1 ∈ U := Finset.mem_coe.mp ht1
    have ht2' : t2 ∈ U := Finset.mem_coe.mp ht2
    rcases lt_or_gt_of_ne hne with h | h
    · exact hord t1 t2 ht1' ht2' h heq
    · exact hord t2 t1 ht2' ht1' h heq.symm
  have hU_bd_log : (U.card : ℝ) ≤ 1 + (2 / 3) * Real.logb 2 (γ * R0 * lam' 0 / Real.sqrt (1 - σ ^ 2)) :=
    opt_anpe_hU_bd_log x0 x xbar y v A A' a a' lam lam' w ht U R0 hR0_pos hγ h1s
      ⟨hx0, hv0, hA0, hms0, hlam'0, hstep⟩ (fun _ => rfl) hw_pos hsum_w hlam_pos hpos_gen
      hlam'0_pos hlam'_eq hlam0_eq hA1_eq hA_mono hX0
      (fun t htU => ⟨Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp htU).1).1,
        (Finset.mem_filter.mp (Finset.mem_filter.mp htU).1).2⟩)
      hU_neg hU_inj
  have hht_bd : (ht T : ℝ) ≤ 1 + Real.logb 2 (A T / lam' 0) := by
    by_cases hpos : ht T ≤ 0
    · have h1 : 1 ≤ A T / lam' 0 := (one_le_div hlam'0_pos).mpr (hA1_eq ▸ hA_mono 1 T hT_pos)
      linarith [show (ht T : ℝ) ≤ 0 by exact_mod_cast hpos, Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) h1]
    · push Not at hpos
      have hht0 : ht 0 = 0 := by simp [ht]
      obtain ⟨j, _, hjlt, hjup, hjh⟩ := cross_up_exists ht up hht_step (a := 0) (b := T) (lev := ht T - 1)
        (Nat.zero_le T) (by rw [hht0]; omega) (by omega)
      have hAj1 : A (j + 1) = A' (j + 1) := by
        have hbr := (hstep j).2.2.2.2.2.1; rw [if_pos hjup] at hbr; exact hbr.2.1
      have hlam_le_A : lam' j ≤ A T := by
        have h1 : lam' j ≤ a' (j + 1) := by
          rw [(hstep j).1]
          have : lam' j ≤ Real.sqrt (lam' j ^ 2 + 4 * lam' j * A j) := by
            calc lam' j = Real.sqrt (lam' j ^ 2) := (Real.sqrt_sq (hpos_gen j).1.le).symm
              _ ≤ Real.sqrt (lam' j ^ 2 + 4 * lam' j * A j) :=
                  Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (hpos_gen j).1.le) (hpos_gen j).2))
          linarith
        have h2 : a' (j + 1) ≤ A (j + 1) := by rw [hAj1, (hstep j).2.1]; linarith [(hpos_gen j).2]
        exact le_trans (le_trans h1 h2) (hA_mono (j + 1) T hjlt)
      have h2pow : (2 : ℝ) ^ (ht T - 1) ≤ A T / lam' 0 := by
        rw [le_div_iff₀ hlam'0_pos]; rwa [hlam'_eq j, hjh] at hlam_le_A
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (zpow_pos (by norm_num : (0 : ℝ) < 2) _) h2pow
      rw [show Real.logb 2 ((2 : ℝ) ^ (ht T - 1)) = (ht T - 1 : ℤ) by
          rw [← Real.rpow_intCast, Real.logb_rpow (by norm_num) (by norm_num)]] at hlog
      push_cast at hlog; linarith
  have hlog_sum : 2 * (U.card : ℝ) + (ht T : ℝ) ≤ 20 * X ^ ((2 : ℝ) / 7) :=
    opt_anpe_hlog_sum hγ hR0_pos hlam'0_pos hAT_pos h1s rfl hX0 hs99 hX_ge
      (hA1_eq ▸ hA_mono 1 T hT_pos) hU_bd_log hht_bd
  -- Combine T = |I1| + |I2| = 2|I2| + ht T = 2|I2p| + 2|U| + ht T ≤ 34 * X^(2/7)
  have hcount : (T : ℝ) = 2 * (I2p.card : ℝ) + 2 * (U.card : ℝ) + (ht T : ℝ) := by
    have hpart1 : I1.card + I2.card = T := by
      have h := Finset.card_filter_add_card_filter_not (s := Finset.range T) (p := up)
      rwa [Finset.card_range] at h
    have hpart2 : I2p.card + U.card = I2.card :=
      Finset.card_filter_add_card_filter_not (s := I2) (p := fun t => ∃ j < t, up j ∧ ht j = ht t - 1)
    have hht_eq : ht T = (I1.card : ℤ) - (I2.card : ℤ) := by
      dsimp only [ht]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      change (I1.card : ℤ) * 1 + (I2.card : ℤ) * (-1) = _; omega
    have h1 : (I1.card : ℝ) + (I2.card : ℝ) = (T : ℝ) := by exact_mod_cast hpart1
    have h2 : (I2p.card : ℝ) + (U.card : ℝ) = (I2.card : ℝ) := by exact_mod_cast hpart2
    have h3 : (ht T : ℝ) = (I1.card : ℝ) - (I2.card : ℝ) := by exact_mod_cast hht_eq
    linarith
  exact opt_anpe_final_gap hγ hR0_pos hε hAT_pos rfl hX_ge hT hcount hI2p_bd hlog_sum hAT_gap

lemma part4_alen {d m : ℕ} {L σ ε : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (x0 xstar : EuclideanSpace ℝ (Fin d))
    (hm : 2 ≤ m) (hL_pos : 0 < L) (hσ0 : 0 < σ) (hσ99 : σ ≤ 99 / 100) (hε : 0 < ε)
    (hL : HessianLip f L) (hconv : ConvexOn ℝ Set.univ f) (hmin : IsMinOn f Set.univ xstar) :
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
      (∃ t < T, y t = xbar t ∧ f (y t) - f xstar = 0) ∨ f (x T) - f xstar ≤ ε := by
  intro γ M N S T
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hMg : M / γ ≤ 3 * (m : ℝ) ^ ((4 : ℝ) / 3) := by
    have heq : M / γ = (m : ℝ) ^ ((4 : ℝ) / 3) + 2 := by
      dsimp [M, γ]; field_simp [hL_pos.ne', (show (m : ℝ) ^ ((4 : ℝ) / 3) ≠ 0 by positivity)]
    have h1 : (1 : ℝ) ≤ (m : ℝ) ^ ((4 : ℝ) / 3) := Real.one_le_rpow (by linarith) (by norm_num)
    rw [heq]; linarith
  refine ⟨?_, ?_, ?_, fun x xbar y v A A' a a' lam lam' hrun =>
    part4_opt_anpe_clean x0 xstar x xbar y v A A' a a' lam lam' hσ0 hσ99 hγ hε
      (hL.2.1.differentiable (by decide)) hconv hmin hrun (Nat.le_ceil _)⟩
  · have h1 := Nat.ceil_lt_add_one (by have := hL.1; positivity : 0 ≤ 128 * (m : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt (M / γ))
    have hsq : Real.sqrt (M / γ) ≤ Real.sqrt 3 * (m : ℝ) ^ ((2 : ℝ) / 3) := by
      calc Real.sqrt (M / γ) ≤ Real.sqrt (3 * (m : ℝ) ^ ((4 : ℝ) / 3)) := Real.sqrt_le_sqrt hMg
        _ = Real.sqrt 3 * Real.sqrt ((m : ℝ) ^ ((4 : ℝ) / 3)) := Real.sqrt_mul (by norm_num) _
        _ = Real.sqrt 3 * (m : ℝ) ^ ((2 : ℝ) / 3) := by
            congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hm_pos.le]; norm_num
    have hmp : (m : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((2 : ℝ) / 3) = (m : ℝ) := by
      rw [← Real.rpow_add hm_pos]; norm_num
    have hmul : 128 * (m : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt (M / γ) ≤ 128 * Real.sqrt 3 * (m : ℝ) := by
      calc _ ≤ 128 * (m : ℝ) ^ ((1 : ℝ) / 3) * (Real.sqrt 3 * (m : ℝ) ^ ((2 : ℝ) / 3)) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 128 * Real.sqrt 3 * ((m : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((2 : ℝ) / 3)) := by ring
        _ = 128 * Real.sqrt 3 * (m : ℝ) := by rw [hmp]
    linarith
  · have h1 := Nat.ceil_lt_add_one (by
      have hgt1 : 1 ≤ (6 / σ) * (M / γ) ^ ((2 : ℝ) / 3) := by
        have ha : 1 ≤ 6 / σ := (one_le_div hσ0).mpr (by linarith)
        have hb : 1 ≤ (M / γ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow (by dsimp [M]; rw [le_div_iff₀ hγ]; linarith [hL.1]) (by norm_num)
        exact one_le_mul_of_one_le_of_one_le ha hb
      exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hgt1))
    have hp : (M / γ) ^ ((2 : ℝ) / 3) ≤ (3 : ℝ) ^ ((2 : ℝ) / 3) * (m : ℝ) ^ ((8 : ℝ) / 9) := by
      calc (M / γ) ^ ((2 : ℝ) / 3) ≤ (3 * (m : ℝ) ^ ((4 : ℝ) / 3)) ^ ((2 : ℝ) / 3) :=
            Real.rpow_le_rpow (by positivity) hMg (by norm_num)
        _ = (3 : ℝ) ^ ((2 : ℝ) / 3) * (m : ℝ) ^ ((8 : ℝ) / 9) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hm_pos.le]; norm_num
    have hlb : Real.logb 2 ((6 / σ) * (M / γ) ^ ((2 : ℝ) / 3)) ≤
        Real.logb 2 ((6 / σ) * (3 : ℝ) ^ ((2 : ℝ) / 3) * (m : ℝ) ^ ((8 : ℝ) / 9)) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by nlinarith [hp, show 0 < 6 / σ by positivity])
    linarith
  · have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ 34 * (γ * ‖x0 - xstar‖ ^ 3 / ε) ^ ((2 : ℝ) / 7))
    have heq : (γ * ‖x0 - xstar‖ ^ 3 / ε) ^ ((2 : ℝ) / 7) =
        (m : ℝ) ^ (-(8 : ℝ) / 21) * (L * ‖x0 - xstar‖ ^ 3 / ε) ^ ((2 : ℝ) / 7) := by
      dsimp [γ]
      rw [show L / (m : ℝ) ^ ((4 : ℝ) / 3) * ‖x0 - xstar‖ ^ 3 / ε =
          ((m : ℝ) ^ ((4 : ℝ) / 3))⁻¹ * (L * ‖x0 - xstar‖ ^ 3 / ε) by ring,
        Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
        ← Real.rpow_mul hm_pos.le]
      norm_num
    linarith

/-! ### Part 5: Trust-region and CRN Newton subproblems (Lemma 6.1) -/

lemma psd_of_sphere_min_clean {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    {hstar : EuclideanSpace ℝ (Fin d)} (hh0 : hstar ≠ 0)
    (hsph : ∀ u : EuclideanSpace ℝ (Fin d),
      ‖u‖ = ‖hstar‖ → 0 ≤ ⟪WithLp.toLp 2 (M *ᵥ (u - hstar).ofLp), u - hstar⟫_ℝ) :
    IsPSD M := by
  have hsym : ∀ a b : EuclideanSpace ℝ (Fin d),
      ⟪WithLp.toLp 2 (M *ᵥ a.ofLp), b⟫_ℝ = ⟪a, WithLp.toLp 2 (M *ᵥ b.ofLp)⟫_ℝ := fun a b => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← Matrix.conjTranspose_eq_transpose_of_trivial, hM.eq, dotProduct_comm]
  intro w
  by_cases hw : w = 0
  · simp [hw]
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hh_pos : 0 < ‖hstar‖ := norm_pos_iff.mpr hh0
  by_cases horth : ⟪w, hstar⟫_ℝ = 0
  · -- Take u(t) = (‖hstar‖ / √(‖hstar‖² + t² ‖w‖²)) • (hstar + t • w) on sphere as t → 0⁺!
    have hlim : ∀ t : ℝ, 0 < t →
        let r := Real.sqrt (‖hstar‖ ^ 2 + t ^ 2 * ‖w‖ ^ 2)
        let s := ‖hstar‖ / r - 1
        0 ≤ (s / t) ^ 2 * ⟪WithLp.toLp 2 (M *ᵥ hstar.ofLp), hstar⟫_ℝ +
            2 * (s / t) * (‖hstar‖ / r) * ⟪WithLp.toLp 2 (M *ᵥ hstar.ofLp), w⟫_ℝ +
            (‖hstar‖ / r) ^ 2 * ⟪WithLp.toLp 2 (M *ᵥ w.ofLp), w⟫_ℝ := fun t ht => by
      intro r s
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
      let u := (‖hstar‖ / r) • (hstar + t • w)
      have hu_norm : ‖u‖ = ‖hstar‖ := by
        dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have hsum_sq : ‖hstar + t • w‖ = r := by
          have : ‖hstar + t • w‖ ^ 2 = r ^ 2 := by
            rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_pow,
              inner_smul_right, real_inner_comm w hstar, horth, Real.sq_sqrt (by positivity)]; ring
          nlinarith [norm_nonneg (hstar + t • w)]
        rw [hsum_sq, div_mul_cancel₀ _ hr_pos.ne']
      have hu_sub : u - hstar = s • hstar + (t * (‖hstar‖ / r)) • w := by
        dsimp [u, s]; module
      have h0 := hsph u hu_norm
      rw [hu_sub] at h0
      have hlin : WithLp.toLp 2 (M *ᵥ (s • hstar + (t * (‖hstar‖ / r)) • w).ofLp) =
          s • WithLp.toLp 2 (M *ᵥ hstar.ofLp) + (t * (‖hstar‖ / r)) • WithLp.toLp 2 (M *ᵥ w.ofLp) := by
        ext i; simp [Matrix.mulVec_add, Matrix.mulVec_smul]
      simp only [hlin, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real] at h0
      have h1 : ⟪WithLp.toLp 2 (M *ᵥ w.ofLp), hstar⟫_ℝ = ⟪WithLp.toLp 2 (M *ᵥ hstar.ofLp), w⟫_ℝ := (hsym w hstar).trans (real_inner_comm _ _)
      rw [h1] at h0
      have hdiv := mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ 1 / t ^ 2)
      have hdiv' : 0 ≤ (s / t) ^ 2 * ⟪WithLp.toLp 2 (M *ᵥ hstar.ofLp), hstar⟫_ℝ +
          2 * (s / t) * (‖hstar‖ / r) * ⟪WithLp.toLp 2 (M *ᵥ hstar.ofLp), w⟫_ℝ +
          (‖hstar‖ / r) ^ 2 * ⟪WithLp.toLp 2 (M *ᵥ w.ofLp), w⟫_ℝ := by
        have hrew : 1 / t ^ 2 *
            (s * (s * ⟪WithLp.toLp 2 (M *ᵥ hstar.ofLp), hstar⟫_ℝ +
                  t * (‖hstar‖ / r) * ⟪WithLp.toLp 2 (M *ᵥ hstar.ofLp), w⟫_ℝ) +
             t * (‖hstar‖ / r) *
                 (s * ⟪WithLp.toLp 2 (M *ᵥ hstar.ofLp), w⟫_ℝ +
                  t * (‖hstar‖ / r) * ⟪WithLp.toLp 2 (M *ᵥ w.ofLp), w⟫_ℝ)) =
            (s / t) ^ 2 * ⟪WithLp.toLp 2 (M *ᵥ hstar.ofLp), hstar⟫_ℝ +
            2 * (s / t) * (‖hstar‖ / r) * ⟪WithLp.toLp 2 (M *ᵥ hstar.ofLp), w⟫_ℝ +
            (‖hstar‖ / r) ^ 2 * ⟪WithLp.toLp 2 (M *ᵥ w.ofLp), w⟫_ℝ := by field_simp [ht.ne']; ring
        rw [mul_zero] at hdiv; exact hdiv.trans_eq hrew
      exact hdiv'
    have hs_tend : Filter.Tendsto
        (fun t : ℝ => (‖hstar‖ / Real.sqrt (‖hstar‖ ^ 2 + t ^ 2 * ‖w‖ ^ 2) - 1) / t)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
      have hder : HasDerivAt (fun t : ℝ => ‖hstar‖ / Real.sqrt (‖hstar‖ ^ 2 + t ^ 2 * ‖w‖ ^ 2) - 1) 0 0 := by
        have h1 : HasDerivAt (fun t : ℝ => ‖hstar‖ ^ 2 + t ^ 2 * ‖w‖ ^ 2) 0 0 := by
          simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖w‖ ^ 2)).const_add (‖hstar‖ ^ 2)
        have h2 := (Real.hasDerivAt_sqrt (by simp; positivity : ‖hstar‖ ^ 2 + (0 : ℝ) ^ 2 * ‖w‖ ^ 2 ≠ 0)).comp 0 h1
        have h3 := (hasDerivAt_const (0 : ℝ) ‖hstar‖).div h2 (by simp; positivity)
        simpa using h3.sub_const 1
      refine hder.tendsto_slope_zero_right.congr fun t => ?_
      simp [slope_def_field, Real.sqrt_sq hh_pos.le, div_self hh_pos.ne', inv_mul_eq_div]
    have hr_tend : Filter.Tendsto
        (fun t : ℝ => ‖hstar‖ / Real.sqrt (‖hstar‖ ^ 2 + t ^ 2 * ‖w‖ ^ 2))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 1) := by
      have hc : Continuous (fun t : ℝ => ‖hstar‖ / Real.sqrt (‖hstar‖ ^ 2 + t ^ 2 * ‖w‖ ^ 2)) :=
        continuous_const.div (Continuous.sqrt (continuous_const.add ((continuous_pow 2).mul continuous_const)))
          (fun t => (Real.sqrt_pos.mpr (by positivity)).ne')
      have := (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa [Real.sqrt_sq hh_pos.le, div_self hh_pos.ne'] using this
    have hRHS_tend : Filter.Tendsto (fun t : ℝ =>
        let r := Real.sqrt (‖hstar‖ ^ 2 + t ^ 2 * ‖w‖ ^ 2)
        let s := ‖hstar‖ / r - 1
        (s / t) ^ 2 * ⟪WithLp.toLp 2 (M *ᵥ hstar.ofLp), hstar⟫_ℝ +
        2 * (s / t) * (‖hstar‖ / r) * ⟪WithLp.toLp 2 (M *ᵥ hstar.ofLp), w⟫_ℝ +
        (‖hstar‖ / r) ^ 2 * ⟪WithLp.toLp 2 (M *ᵥ w.ofLp), w⟫_ℝ)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds ⟪WithLp.toLp 2 (M *ᵥ w.ofLp), w⟫_ℝ) := by
      have h := (((hs_tend.pow 2).mul_const ⟪WithLp.toLp 2 (M *ᵥ hstar.ofLp), hstar⟫_ℝ).add
        (((hs_tend.const_mul 2).mul hr_tend).mul_const ⟪WithLp.toLp 2 (M *ᵥ hstar.ofLp), w⟫_ℝ)).add
        ((hr_tend.pow 2).mul_const ⟪WithLp.toLp 2 (M *ᵥ w.ofLp), w⟫_ℝ)
      simpa using h
    exact ge_of_tendsto hRHS_tend (by filter_upwards [self_mem_nhdsWithin] with t ht; exact hlim t ht)
  · set t := -2 * ⟪w, hstar⟫_ℝ / ‖w‖ ^ 2
    have ht_ne : t ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) horth) (sq_pos_of_pos hw_pos).ne'
    have hu_norm : ‖hstar + t • w‖ = ‖hstar‖ := by
      have hsq : ‖hstar + t • w‖ ^ 2 = ‖hstar‖ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          inner_smul_right, real_inner_comm]
        dsimp [t]; field_simp [hw_pos.ne']; ring
      nlinarith [norm_nonneg (hstar + t • w), norm_nonneg hstar]
    have h := hsph (hstar + t • w) hu_norm
    rw [add_sub_cancel_left] at h
    have heq : ⟪WithLp.toLp 2 (M *ᵥ (t • w).ofLp), t • w⟫_ℝ =
        t ^ 2 * ⟪WithLp.toLp 2 (M *ᵥ w.ofLp), w⟫_ℝ := by
      have : WithLp.toLp 2 (M *ᵥ (t • w).ofLp) = t • WithLp.toLp 2 (M *ᵥ w.ofLp) := by
        ext i; simp [Matrix.mulVec_smul]
      rw [this, inner_smul_left, inner_smul_right]; simp; ring
    rw [heq] at h; nlinarith [sq_pos_of_ne_zero ht_ne]

lemma part5_sub_problem {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian)
    (b : EuclideanSpace ℝ (Fin d)) {D M : ℝ} (hD : 0 < D) (hM : 0 < M) :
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
      IsMinOn (crnObj A M b) Set.univ hstar) := by
  intro lmin τ0 φTR φCRN
  let e := hA.eigenvectorBasis
  let ev := hA.eigenvalues
  have hev_pos : ∀ τ ∈ Set.Ioi τ0, ∀ i : Fin d, 0 < ev i + τ := fun τ hτ i => by
    have hd : 0 < d := Fin.pos i
    have hl : lmin ≤ ev i := by dsimp [lmin]; rw [dif_pos hd]; exact Finset.inf'_le _ (Finset.mem_univ i)
    have hτ' : -lmin < τ := lt_of_le_of_lt (le_max_left _ _) hτ
    linarith
  have hshift_herm : ∀ τ : ℝ, (A + τ • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian := fun τ => by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hA.eq]; simp
  have hAsym : ∀ u v : EuclideanSpace ℝ (Fin d),
      ⟪WithLp.toLp 2 (A *ᵥ u.ofLp), v⟫_ℝ = ⟪WithLp.toLp 2 (A *ᵥ v.ofLp), u⟫_ℝ := fun u v => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← Matrix.conjTranspose_eq_transpose_of_trivial, hA.eq, dotProduct_comm]
  have hquad_exp : ∀ (h u : EuclideanSpace ℝ (Fin d)),
      ⟪WithLp.toLp 2 (A *ᵥ u.ofLp), u⟫_ℝ - ⟪WithLp.toLp 2 (A *ᵥ h.ofLp), h⟫_ℝ =
        2 * ⟪WithLp.toLp 2 (A *ᵥ h.ofLp), u - h⟫_ℝ +
        ⟪WithLp.toLp 2 (A *ᵥ (u - h).ofLp), u - h⟫_ℝ := fun h u => by
    have hm : WithLp.toLp 2 (A *ᵥ u.ofLp) = WithLp.toLp 2 (A *ᵥ h.ofLp) + WithLp.toLp 2 (A *ᵥ (u - h).ofLp) := by
      ext i; simp [Matrix.mulVec_sub]
    have hu_eq : u = h + (u - h) := by abel
    have hsplit : ⟪WithLp.toLp 2 (A *ᵥ u.ofLp), u⟫_ℝ =
        ⟪WithLp.toLp 2 (A *ᵥ h.ofLp) + WithLp.toLp 2 (A *ᵥ (u - h).ofLp), h + (u - h)⟫_ℝ :=
      congrArg₂ (fun a b => ⟪a, b⟫_ℝ) hm hu_eq
    rw [hsplit, inner_add_left, inner_add_right, inner_add_right, hAsym (u - h) h]; ring
  have hshift_psd : ∀ τ ∈ Set.Ioi τ0, IsPSD (A + τ • (1 : Matrix (Fin d) (Fin d) ℝ)) := fun τ hτ v => by
    have hrep := (e.sum_repr' v).symm
    have hmul : WithLp.toLp 2 ((A + τ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ v.ofLp) =
        ∑ i : Fin d, ((ev i + τ) * ⟪e i, v⟫_ℝ) • e i := by
      have h1 : v.ofLp = ∑ i : Fin d, ⟪e i, v⟫_ℝ • (e i).ofLp := by
        simpa using congrArg WithLp.ofLp hrep
      have h2 : (A + τ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ v.ofLp =
          ∑ i : Fin d, ((ev i + τ) * ⟪e i, v⟫_ℝ) • (e i).ofLp := by
        rw [h1, Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mulVec_smul, Matrix.add_mulVec, hA.mulVec_eigenvectorBasis i,
          Matrix.smul_mulVec, Matrix.one_mulVec, ← add_smul, smul_smul, mul_comm]
      ext j; simpa using congrFun h2 j
    rw [hmul, show ⟪∑ i : Fin d, ((ev i + τ) * ⟪e i, v⟫_ℝ) • e i, v⟫_ℝ =
        ⟪∑ i : Fin d, ((ev i + τ) * ⟪e i, v⟫_ℝ) • e i, ∑ i : Fin d, ⟪e i, v⟫_ℝ • e i⟫_ℝ from
      congrArg (inner ℝ _) hrep, sum_inner]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i]
      simp only [RCLike.conj_to_real, one_pow, mul_one]
      have hp := hev_pos τ hτ i; have hsq : 0 ≤ ⟪e i, v⟫_ℝ * ⟪e i, v⟫_ℝ := mul_self_nonneg _; exact (mul_nonneg hp.le hsq).trans_eq (by ring)
    · intro j _ hji; rw [inner_smul_left, inner_smul_right, e.orthonormal.2 (Ne.symm hji)]; simp
    · simp
  have hshift_inv_mul : ∀ τ ∈ Set.Ioi τ0,
      (A + τ • (1 : Matrix (Fin d) (Fin d) ℝ)) *
        (Matrix.of fun r c => ∑ i : Fin d, (ev i + τ)⁻¹ * (e i).ofLp r * (e i).ofLp c) = 1 := fun τ hτ => by
    let B : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun r c => ∑ i : Fin d, (ev i + τ)⁻¹ * (e i).ofLp r * (e i).ofLp c
    have hBe : ∀ j : Fin d, B *ᵥ (e j).ofLp = (ev j + τ)⁻¹ • (e j).ofLp := fun j => by
      ext r
      simp only [B, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
      calc ∑ c : Fin d, (∑ i : Fin d, (ev i + τ)⁻¹ * (e i).ofLp r * (e i).ofLp c) * (e j).ofLp c
          = ∑ i : Fin d, (ev i + τ)⁻¹ * (e i).ofLp r * ⟪e i, e j⟫_ℝ := by
              simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [EuclideanSpace.inner_eq_star_dotProduct]; simp only [star_trivial, dotProduct, Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ => by ring
        _ = (ev j + τ)⁻¹ * (e j).ofLp r := by
              rw [Finset.sum_eq_single j]
              · rw [real_inner_self_eq_norm_sq, e.orthonormal.1 j]; ring
              · intro i _ hij; rw [e.orthonormal.2 hij]; ring
              · simp
    have hlin : ∀ w : EuclideanSpace ℝ (Fin d), ((A + τ • 1) * B) *ᵥ w.ofLp = w.ofLp := fun w => by
      have hw : w.ofLp = ∑ j : Fin d, ⟪e j, w⟫_ℝ • (e j).ofLp := by simpa using congrArg WithLp.ofLp (e.sum_repr' w).symm
      rw [hw, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, hBe j, Matrix.mulVec_smul,
        Matrix.add_mulVec, hA.mulVec_eigenvectorBasis j, Matrix.smul_mulVec, Matrix.one_mulVec,
        ← add_smul, smul_smul]
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ (hev_pos τ hτ j).ne', mul_one]
    ext r c
    have h := congrFun (hlin (WithLp.toLp 2 (Pi.single c 1))) r
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply] using h
  have hshift_mul_inv : ∀ τ ∈ Set.Ioi τ0,
      (A + τ • (1 : Matrix (Fin d) (Fin d) ℝ)) * (A + τ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = 1 := fun τ hτ => by
    let B : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun r c => ∑ i : Fin d, (ev i + τ)⁻¹ * (e i).ofLp r * (e i).ofLp c
    have hAB := hshift_inv_mul τ hτ
    have hdet : IsUnit (A + τ • (1 : Matrix (Fin d) (Fin d) ℝ)).det := by
      have : (A + τ • (1 : Matrix (Fin d) (Fin d) ℝ)).det * B.det = 1 := by
        rw [← Matrix.det_mul, hAB, Matrix.det_one]
      exact isUnit_iff_exists_inv.mpr ⟨B.det, this⟩
    exact Matrix.mul_nonsing_inv _ hdet
  have hsec_eq : ∀ τ ∈ Set.Ioi τ0,
      secularNorm A b τ = Real.sqrt (∑ i : Fin d, (⟪e i, b⟫_ℝ / (ev i + τ)) ^ 2) := fun τ hτ => by
    let B : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun r c => ∑ i : Fin d, (ev i + τ)⁻¹ * (e i).ofLp r * (e i).ofLp c
    have hAB := hshift_inv_mul τ hτ
    have hinv_eq : (A + τ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = B := by
      have hdet : IsUnit (A + τ • (1 : Matrix (Fin d) (Fin d) ℝ)).det :=
        isUnit_iff_exists_inv.mpr ⟨B.det, by rw [← Matrix.det_mul, hAB, Matrix.det_one]⟩
      calc (A + τ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹
          = (A + τ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ * ((A + τ • (1 : Matrix (Fin d) (Fin d) ℝ)) * B) := by rw [hAB, Matrix.mul_one]
        _ = ((A + τ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ * (A + τ • (1 : Matrix (Fin d) (Fin d) ℝ))) * B := (Matrix.mul_assoc _ _ _).symm
        _ = B := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
    have hvec : WithLp.toLp 2 (B *ᵥ b.ofLp) = ∑ i : Fin d, (⟪e i, b⟫_ℝ / (ev i + τ)) • e i := by
      ext r
      simp only [B, Matrix.mulVec, dotProduct, Matrix.of_apply, WithLp.ofLp_sum, Finset.sum_apply,
        PiLp.smul_apply, smul_eq_mul]
      calc ∑ c : Fin d, (∑ i : Fin d, (ev i + τ)⁻¹ * (e i).ofLp r * (e i).ofLp c) * b.ofLp c
          = ∑ i : Fin d, (ev i + τ)⁻¹ * (e i).ofLp r * ⟪e i, b⟫_ℝ := by
              simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [EuclideanSpace.inner_eq_star_dotProduct]; simp only [star_trivial, dotProduct, Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ => by ring
        _ = ∑ i : Fin d, ⟪e i, b⟫_ℝ / (ev i + τ) * (e i).ofLp r :=
              Finset.sum_congr rfl fun i _ => by ring
    dsimp only [secularNorm]; rw [hinv_eq, hvec]
    have hsq : ‖∑ i : Fin d, (⟪e i, b⟫_ℝ / (ev i + τ)) • e i‖ ^ 2 =
        ∑ i : Fin d, (⟪e i, b⟫_ℝ / (ev i + τ)) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i]; simp; ring
      · intro j _ hji; rw [inner_smul_left, inner_smul_right, e.orthonormal.2 (Ne.symm hji)]; simp
      · simp
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hsec_cont : ContinuousOn (secularNorm A b) (Set.Ioi τ0) := by
    refine ContinuousOn.congr (f := fun τ => Real.sqrt (∑ i : Fin d, (⟪e i, b⟫_ℝ / (ev i + τ)) ^ 2)) ?_ hsec_eq
    refine ContinuousOn.sqrt (continuousOn_finset_sum _ fun i _ => ?_)
    exact (continuousOn_const.div (continuousOn_const.add continuousOn_id) fun τ hτ => (hev_pos τ hτ i).ne').pow 2
  have hsec_anti : AntitoneOn (secularNorm A b) (Set.Ioi τ0) := fun t1 ht1 t2 ht2 hle => by
    rw [hsec_eq t1 ht1, hsec_eq t2 ht2]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    rw [div_pow, div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos (hev_pos t1 ht1 i))
      (pow_le_pow_left₀ (hev_pos t1 ht1 i).le (by linarith) 2)
  have hsec_conv : ConvexOn ℝ (Set.Ioi τ0) (secularNorm A b) := by
    refine ⟨convex_Ioi τ0, fun t1 ht1 t2 ht2 α β hα hβ hsum => ?_⟩
    have hm : α • t1 + β • t2 ∈ Set.Ioi τ0 := convex_Ioi τ0 ht1 ht2 hα hβ hsum
    rw [hsec_eq _ hm, hsec_eq t1 ht1, hsec_eq t2 ht2]
    let u1 : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i => |⟪e i, b⟫_ℝ| / (ev i + t1)
    let u2 : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i => |⟪e i, b⟫_ℝ| / (ev i + t2)
    let um : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i => |⟪e i, b⟫_ℝ| / (ev i + (α • t1 + β • t2))
    have hnorm_eq : ∀ (τ : ℝ), Real.sqrt (∑ i : Fin d, (⟪e i, b⟫_ℝ / (ev i + τ)) ^ 2) =
        ‖WithLp.toLp 2 fun i : Fin d => |⟪e i, b⟫_ℝ| / (ev i + τ)‖ := fun τ => by
      rw [EuclideanSpace.norm_eq]; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      simp [Real.norm_eq_abs, div_pow, sq_abs]
    rw [hnorm_eq, hnorm_eq, hnorm_eq]
    have hcomp : ∀ i : Fin d, 0 ≤ um i ∧ um i ≤ α * u1 i + β * u2 i := fun i => by
      have p1 := hev_pos t1 ht1 i; have p2 := hev_pos t2 ht2 i; have pm := hev_pos _ hm i
      refine ⟨div_nonneg (abs_nonneg _) pm.le, ?_⟩
      have hcv : (ev i + (α • t1 + β • t2))⁻¹ ≤ α * (ev i + t1)⁻¹ + β * (ev i + t2)⁻¹ := by
        simp only [smul_eq_mul]
        have heq : ev i + (α * t1 + β * t2) = α * (ev i + t1) + β * (ev i + t2) := by
          linear_combination -ev i * hsum
        rw [heq]; exact inv_convex_comb_le p1 p2 hα hβ hsum
      have hm := mul_le_mul_of_nonneg_left hcv (abs_nonneg ⟪e i, b⟫_ℝ)
      dsimp [um, u1, u2]; simp only [smul_eq_mul] at hm ⊢
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]; linarith
    have hmon : ‖um‖ ≤ ‖α • u1 + β • u2‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
      have ⟨h0, hle⟩ := hcomp i
      simp only [Real.norm_eq_abs, abs_of_nonneg h0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        abs_of_nonneg (le_trans h0 hle)]
      exact pow_le_pow_left₀ h0 hle 2
    calc ‖um‖ ≤ ‖α • u1 + β • u2‖ := hmon
      _ ≤ ‖α • u1‖ + ‖β • u2‖ := norm_add_le _ _
      _ = α * ‖u1‖ + β * ‖u2‖ := by simp [norm_smul, abs_of_nonneg hα, abs_of_nonneg hβ]
  have htr_der : ∀ h : EuclideanSpace ℝ (Fin d),
      HasFDerivAt (trObj A b) (InnerProductSpace.toDual ℝ _ (b + WithLp.toLp 2 (A *ᵥ h.ofLp))) h := fun h => by
    let AL : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      (Matrix.toEuclideanLin A).toContinuousLinearMap
    have hsym_A : ∀ u v : EuclideanSpace ℝ (Fin d), ⟪AL u, v⟫_ℝ = ⟪u, AL v⟫_ℝ := fun u v => by
      dsimp [AL]; rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← Matrix.conjTranspose_eq_transpose_of_trivial, hA.eq, dotProduct_comm]
    have h1 := hasFDerivAt_inner_const b h
    have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) => ⟪AL x, x⟫_ℝ)
        ((2 : ℝ) • InnerProductSpace.toDual ℝ _ (AL h)) h := by
      refine (AL.hasFDerivAt.inner ℝ (hasFDerivAt_id h)).congr_fderiv ?_
      ext w; simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
      rw [show id h = h from rfl, hsym_A w h, real_inner_comm w (AL h)]; ring
    refine ((h1.add (h2.const_mul (1 / 2))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by dsimp [trObj, AL]; rfl)).congr_fderiv ?_
    ext w; simp only [AL, InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin_apply, inner_add_left, smul_eq_mul]; ring
  have hcrn_der : ∀ h : EuclideanSpace ℝ (Fin d),
      HasFDerivAt (crnObj A M b)
        (InnerProductSpace.toDual ℝ _ (b + WithLp.toLp 2 (A *ᵥ h.ofLp) + (M / 2) • (‖h‖ • h))) h := fun h => by
    have h1 := htr_der h
    have h2 := (hasFDerivAt_cubic_norm h).const_mul (M / 2)
    refine ((h1.add h2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by dsimp [crnObj, trObj]; ring)).congr_fderiv ?_
    ext w; simp [InnerProductSpace.toDual_apply_apply, inner_add_left, inner_smul_left]
  refine ⟨hsec_cont.sub continuousOn_const,
    fun t1 ht1 t2 ht2 hle => sub_le_sub_right (hsec_anti ht1 ht2 hle) D,
    hsec_conv.sub (concaveOn_const D (convex_Ioi τ0)),
    hsec_cont.sub ((continuousOn_const.mul continuousOn_id).div_const M),
    fun t1 ht1 t2 ht2 hle => by
      have h1 := hsec_anti ht1 ht2 hle
      have h2 : 2 * t1 / M ≤ 2 * t2 / M := div_le_div_of_nonneg_right (by linarith) hM.le
      linarith,
    ⟨convex_Ioi τ0, fun t1 ht1 t2 ht2 α β hα hβ hsum => by
      have hc := hsec_conv.2 ht1 ht2 hα hβ hsum
      simp only [smul_eq_mul] at hc ⊢
      have hlin : 2 * (α * t1 + β * t2) / M = α * (2 * t1 / M) + β * (2 * t2 / M) := by ring
      linarith⟩,
    ?_, ?_, ?_, ?_⟩
  · -- TR necessary condition
    intro hstar hmem hmin
    by_cases hint : ‖hstar‖ < D
    · refine ⟨0, le_rfl, ?_, ?_⟩
      · have hzero : b + WithLp.toLp 2 (A *ᵥ hstar.ofLp) = 0 := by
          by_contra hne
          set g := b + WithLp.toLp 2 (A *ᵥ hstar.ofLp)
          have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hne
          have hε : 0 < (D - ‖hstar‖) / (2 * ‖g‖) := by positivity
          set u := hstar - ((D - ‖hstar‖) / (2 * ‖g‖)) • g
          have hu : u ∈ Metric.closedBall 0 D := by
            rw [Metric.mem_closedBall, dist_zero_right]
            calc ‖u‖ ≤ ‖hstar‖ + ((D - ‖hstar‖) / (2 * ‖g‖)) * ‖g‖ := by
                  simpa [norm_smul, Real.norm_of_nonneg hε.le] using norm_sub_le hstar (((D - ‖hstar‖) / (2 * ‖g‖)) • g)
              _ ≤ D := by field_simp [hg_pos.ne']; linarith
          have hvi := first_order_opt_of_isMinOn (convex_closedBall _ _) hmem hu hmin (htr_der hstar)
          dsimp [u] at hvi; rw [sub_sub_cancel_left, inner_neg_right, inner_smul_right,
            real_inner_self_eq_norm_sq] at hvi
          nlinarith [mul_pos hε (sq_pos_of_pos hg_pos)]
        have : WithLp.toLp 2 (A *ᵥ hstar.ofLp) = -b := eq_neg_of_add_eq_zero_right hzero
        simpa using this
      · intro w
        by_cases hw : w = 0
        · simp [hw]
        set g := b + WithLp.toLp 2 (A *ᵥ hstar.ofLp)
        have hzero : g = 0 := by
          by_contra hne
          have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hne
          have hε : 0 < (D - ‖hstar‖) / (2 * ‖g‖) := by positivity
          set u := hstar - ((D - ‖hstar‖) / (2 * ‖g‖)) • g
          have hu : u ∈ Metric.closedBall 0 D := by
            rw [Metric.mem_closedBall, dist_zero_right]
            calc ‖u‖ ≤ ‖hstar‖ + ((D - ‖hstar‖) / (2 * ‖g‖)) * ‖g‖ := by
                  simpa [norm_smul, Real.norm_of_nonneg hε.le] using norm_sub_le hstar (((D - ‖hstar‖) / (2 * ‖g‖)) • g)
              _ ≤ D := by field_simp [hg_pos.ne']; linarith
          have hvi := first_order_opt_of_isMinOn (convex_closedBall _ _) hmem hu hmin (htr_der hstar)
          dsimp [u] at hvi; rw [sub_sub_cancel_left, inner_neg_right, inner_smul_right,
            real_inner_self_eq_norm_sq] at hvi
          nlinarith [mul_pos hε (sq_pos_of_pos hg_pos)]
        set t := (D - ‖hstar‖) / (2 * ‖w‖)
        have ht : 0 < t := by have := norm_pos_iff.mpr hw; positivity
        have hu : hstar + t • w ∈ Metric.closedBall 0 D := by
          rw [Metric.mem_closedBall, dist_zero_right]
          calc ‖hstar + t • w‖ ≤ ‖hstar‖ + t * ‖w‖ := by
                simpa [norm_smul, abs_of_pos ht] using norm_add_le hstar (t • w)
            _ ≤ D := by dsimp [t]; field_simp [norm_ne_zero_iff.mpr hw]; linarith
        have hdiff : trObj A b (hstar + t • w) - trObj A b hstar =
            t * ⟪g, w⟫_ℝ + (t ^ 2 / 2) * ⟪WithLp.toLp 2 (A *ᵥ w.ofLp), w⟫_ℝ := by
          dsimp [trObj, g]
          have hq := hquad_exp hstar (hstar + t • w)
          rw [add_sub_cancel_left] at hq
          have hlin_w : WithLp.toLp 2 (A *ᵥ (t • w).ofLp) = t • WithLp.toLp 2 (A *ᵥ w.ofLp) := by
            ext i; simp [Matrix.mulVec_smul]
          rw [hlin_w, inner_smul_left, inner_smul_right, inner_smul_right] at hq
          simp only [RCLike.conj_to_real] at hq
          have hqa : ⟪WithLp.toLp 2 (A *ᵥ (hstar.ofLp + t • w.ofLp)), hstar + t • w⟫_ℝ =
              ⟪WithLp.toLp 2 (A *ᵥ (hstar + t • w).ofLp), hstar + t • w⟫_ℝ := rfl
          rw [hqa, inner_add_right, inner_smul_right, inner_add_left]; linear_combination (1 / 2 : ℝ) * hq
        have hmin' : trObj A b hstar ≤ trObj A b (hstar + t • w) := hmin hu
        rw [hzero, inner_zero_left, mul_zero, zero_add] at hdiff
        simp only [zero_smul, add_zero]
        nlinarith [sq_pos_of_pos ht, hmin', hdiff]
    · have hnormD : ‖hstar‖ = D := le_antisymm (by simpa [Metric.mem_closedBall, dist_zero_right] using hmem) (le_of_not_gt hint)
      have hh0 : hstar ≠ 0 := norm_ne_zero_iff.mp (by rw [hnormD]; exact hD.ne')
      set g := b + WithLp.toLp 2 (A *ᵥ hstar.ofLp)
      set τstar := ‖g‖ / D
      have hτ_nn : 0 ≤ τstar := by positivity
      have hkkt : g + τstar • hstar = 0 := by
        by_cases hg0 : g = 0
        · simp [τstar, hg0]
        have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg0
        set u := (-(D / ‖g‖)) • g
        have hu : u ∈ Metric.closedBall 0 D := by
          rw [Metric.mem_closedBall, dist_zero_right]; dsimp [u]
          rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hD hg_pos), div_mul_cancel₀ _ hg_pos.ne']
        have hvi := first_order_opt_of_isMinOn (convex_closedBall _ _) hmem hu hmin (htr_der hstar)
        have h1 : ⟪g, u⟫_ℝ = -D * ‖g‖ := by
          dsimp [u]; rw [inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hg_pos.ne']
        rw [inner_sub_right, h1] at hvi
        have heq_cs : ⟪g, hstar⟫_ℝ ≤ -D * ‖g‖ := by linarith
        have hnorm_sq : ‖g + τstar • hstar‖ ^ 2 = 0 := by
          rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hτ_nn, inner_smul_right, hnormD]
          dsimp [τstar]; field_simp [hD.ne']
          have hcs := (abs_le.mp (abs_real_inner_le_norm g hstar)).1
          rw [hnormD] at hcs; nlinarith [heq_cs, hcs]
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg (g + τstar • hstar)])
      have hlin : WithLp.toLp 2 ((A + τstar • 1) *ᵥ hstar.ofLp) = -b := by
        have : b + WithLp.toLp 2 ((A + τstar • 1) *ᵥ hstar.ofLp) = g + τstar • hstar := by
          dsimp [g]; ext i; simp [Matrix.add_mulVec, Matrix.smul_mulVec]; ring
        exact eq_neg_of_add_eq_zero_right (this.trans hkkt)
      refine ⟨τstar, hτ_nn, hlin, psd_of_sphere_min_clean (hshift_herm τstar) hh0 fun u hu => ?_⟩
      have humem : u ∈ Metric.closedBall 0 D := by rw [Metric.mem_closedBall, dist_zero_right, hu, hnormD]
      have hdiff : trObj A b u - trObj A b hstar =
          (1 / 2 : ℝ) * ⟪WithLp.toLp 2 ((A + τstar • 1) *ᵥ (u - hstar).ofLp), u - hstar⟫_ℝ := by
        dsimp [trObj]
        have hq := hquad_exp hstar u
        have hsh : ⟪WithLp.toLp 2 ((A + τstar • 1) *ᵥ (u - hstar).ofLp), u - hstar⟫_ℝ =
            ⟪WithLp.toLp 2 (A *ᵥ (u - hstar).ofLp), u - hstar⟫_ℝ + τstar * ‖u - hstar‖ ^ 2 := by
          have : WithLp.toLp 2 ((A + τstar • 1) *ᵥ (u - hstar).ofLp) =
              WithLp.toLp 2 (A *ᵥ (u - hstar).ofLp) + τstar • (u - hstar) := by
            ext i; simp [Matrix.add_mulVec, Matrix.smul_mulVec]
          rw [this, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]; simp
        have hb_eq : ⟪b, u⟫_ℝ - ⟪b, hstar⟫_ℝ = ⟪b, u - hstar⟫_ℝ := (inner_sub_right b u hstar).symm
        have hgh : ⟪b, u - hstar⟫_ℝ + ⟪WithLp.toLp 2 (A *ᵥ hstar.ofLp), u - hstar⟫_ℝ = -τstar * ⟪hstar, u - hstar⟫_ℝ := by
          have : b + WithLp.toLp 2 (A *ᵥ hstar.ofLp) = -(τstar • hstar) := eq_neg_of_add_eq_zero_left hkkt
          rw [← inner_add_left, this, inner_neg_left, inner_smul_left]; simp
        have hsph_eq : ‖u - hstar‖ ^ 2 = -2 * ⟪hstar, u - hstar⟫_ℝ := by
          have h1 := norm_sub_sq_real u hstar; rw [hu, real_inner_comm hstar u] at h1
          have h2 : ⟪hstar, u - hstar⟫_ℝ = ⟪hstar, u⟫_ℝ - ⟪hstar, hstar⟫_ℝ := inner_sub_right hstar u hstar
          rw [real_inner_self_eq_norm_sq] at h2; linarith
        have hsha : ⟪WithLp.toLp 2 ((A + τstar • 1) *ᵥ (u.ofLp - hstar.ofLp)), u - hstar⟫_ℝ =
            ⟪WithLp.toLp 2 ((A + τstar • 1) *ᵥ (u - hstar).ofLp), u - hstar⟫_ℝ := rfl
        rw [hsha]
        calc ⟪b, u⟫_ℝ + 1 / 2 * ⟪WithLp.toLp 2 (A *ᵥ u.ofLp), u⟫_ℝ -
              (⟪b, hstar⟫_ℝ + 1 / 2 * ⟪WithLp.toLp 2 (A *ᵥ hstar.ofLp), hstar⟫_ℝ)
            = (⟪b, u⟫_ℝ - ⟪b, hstar⟫_ℝ) + 1 / 2 * (⟪WithLp.toLp 2 (A *ᵥ u.ofLp), u⟫_ℝ - ⟪WithLp.toLp 2 (A *ᵥ hstar.ofLp), hstar⟫_ℝ) := by ring
          _ = (⟪b, u - hstar⟫_ℝ + ⟪WithLp.toLp 2 (A *ᵥ hstar.ofLp), u - hstar⟫_ℝ) +
              1 / 2 * ⟪WithLp.toLp 2 (A *ᵥ (u - hstar).ofLp), u - hstar⟫_ℝ := by rw [hb_eq, hq]; ring
          _ = -τstar * ⟪hstar, u - hstar⟫_ℝ + 1 / 2 * ⟪WithLp.toLp 2 (A *ᵥ (u - hstar).ofLp), u - hstar⟫_ℝ := by rw [hgh]
          _ = 1 / 2 * (⟪WithLp.toLp 2 (A *ᵥ (u - hstar).ofLp), u - hstar⟫_ℝ + τstar * (-2 * ⟪hstar, u - hstar⟫_ℝ)) := by ring
          _ = 1 / 2 * ⟪WithLp.toLp 2 ((A + τstar • 1) *ᵥ (u - hstar).ofLp), u - hstar⟫_ℝ := by rw [← hsph_eq, ← hsh]
      have hmin' : trObj A b hstar ≤ trObj A b u := hmin humem
      linarith [hmin', hdiff]
  · -- CRN necessary condition
    intro hstar hmin
    set τstar := (M / 2) * ‖hstar‖
    have hτ_nn : 0 ≤ τstar := by positivity
    have hkkt : b + WithLp.toLp 2 (A *ᵥ hstar.ofLp) + τstar • hstar = 0 := by
      have hvi : ∀ u, 0 ≤ ⟪b + WithLp.toLp 2 (A *ᵥ hstar.ofLp) + (M / 2) • (‖hstar‖ • hstar), u - hstar⟫_ℝ :=
        fun u => first_order_opt_of_isMinOn convex_univ (Set.mem_univ _) (Set.mem_univ _) hmin (hcrn_der hstar)
      set g := b + WithLp.toLp 2 (A *ᵥ hstar.ofLp) + (M / 2) • (‖hstar‖ • hstar)
      have h0 := hvi (hstar - g)
      rw [sub_sub_cancel_left, inner_neg_right, real_inner_self_eq_norm_sq] at h0
      have hg0 : g = 0 := norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg g, h0]) (norm_nonneg g))
      dsimp [g] at hg0; rwa [smul_smul] at hg0
    have hlin : WithLp.toLp 2 ((A + τstar • 1) *ᵥ hstar.ofLp) = -b := by
      have : b + WithLp.toLp 2 ((A + τstar • 1) *ᵥ hstar.ofLp) = b + WithLp.toLp 2 (A *ᵥ hstar.ofLp) + τstar • hstar := by
        ext i; simp [Matrix.add_mulVec, Matrix.smul_mulVec]; ring
      exact eq_neg_of_add_eq_zero_right (this.trans hkkt)
    refine ⟨τstar, hτ_nn, hlin, ?_⟩
    by_cases hh0 : hstar = 0
    · subst hh0
      have hτ0 : τstar = 0 := by simp [τstar]
      have hb0 : b = 0 := by simpa [τstar] using hkkt
      intro w
      by_cases hw : w = 0
      · simp [hw]
      have hlim : ∀ t : ℝ, 0 < t → 0 ≤ (1 / 2 : ℝ) * ⟪WithLp.toLp 2 (A *ᵥ w.ofLp), w⟫_ℝ + (M / 6) * t * ‖w‖ ^ 3 := by
        intro t ht
        have hm := hmin (Set.mem_univ (t • w))
        dsimp [crnObj] at hm; simp only [hb0, inner_zero_left, zero_add, Matrix.mulVec_zero, norm_zero,
          zero_pow (by decide : 3 ≠ 0), mul_zero, add_zero] at hm
        have hlin_w : WithLp.toLp 2 (A *ᵥ (t • w.ofLp)) = t • WithLp.toLp 2 (A *ᵥ w.ofLp) := by
          ext i; simp [Matrix.mulVec_smul]
        rw [hlin_w, inner_smul_left, inner_smul_right, norm_smul, Real.norm_of_nonneg ht.le] at hm
        simp only [RCLike.conj_to_real] at hm
        have hm' : 0 ≤ (1 / 2 : ℝ) * (t * (t * ⟪WithLp.toLp 2 (A *ᵥ w.ofLp), w⟫_ℝ)) + (M / 6) * (t * ‖w‖) ^ 3 := by
          simpa using hm
        have hdiv := mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ 1 / t ^ 2)
        field_simp [ht.ne'] at hdiv
        have hdiv0 : 0 ≤ t ^ 2 * (⟪WithLp.toLp 2 (A *ᵥ w.ofLp), w⟫_ℝ * 6 + t * 2 * M * ‖w‖ ^ 3) := by
          simpa using hdiv
        have hdiv' := nonneg_of_mul_nonneg_right hdiv0 (sq_pos_of_pos ht)
        linarith
      have htend : Filter.Tendsto (fun t : ℝ => (1 / 2 : ℝ) * ⟪WithLp.toLp 2 (A *ᵥ w.ofLp), w⟫_ℝ + (M / 6) * t * ‖w‖ ^ 3)
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds ((1 / 2 : ℝ) * ⟪WithLp.toLp 2 (A *ᵥ w.ofLp), w⟫_ℝ)) := by
        have hc : Continuous (fun t : ℝ => (1 / 2 : ℝ) * ⟪WithLp.toLp 2 (A *ᵥ w.ofLp), w⟫_ℝ + (M / 6) * t * ‖w‖ ^ 3) := by fun_prop
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      have hge := ge_of_tendsto htend (by filter_upwards [self_mem_nhdsWithin] with t ht; exact hlim t ht)
      simp only [hτ0, zero_smul, add_zero]; linarith
    · refine psd_of_sphere_min_clean (hshift_herm τstar) hh0 fun u hu => ?_
      have hdiff : crnObj A M b u - crnObj A M b hstar =
          (1 / 2 : ℝ) * ⟪WithLp.toLp 2 ((A + τstar • 1) *ᵥ (u - hstar).ofLp), u - hstar⟫_ℝ := by
        dsimp [crnObj]
        have hq := hquad_exp hstar u
        have hsh : ⟪WithLp.toLp 2 ((A + τstar • 1) *ᵥ (u - hstar).ofLp), u - hstar⟫_ℝ =
            ⟪WithLp.toLp 2 (A *ᵥ (u - hstar).ofLp), u - hstar⟫_ℝ + τstar * ‖u - hstar‖ ^ 2 := by
          have : WithLp.toLp 2 ((A + τstar • 1) *ᵥ (u - hstar).ofLp) =
              WithLp.toLp 2 (A *ᵥ (u - hstar).ofLp) + τstar • (u - hstar) := by
            ext i; simp [Matrix.add_mulVec, Matrix.smul_mulVec]
          rw [this, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]; simp
        have hgh : ⟪b, u - hstar⟫_ℝ + ⟪WithLp.toLp 2 (A *ᵥ hstar.ofLp), u - hstar⟫_ℝ = -τstar * ⟪hstar, u - hstar⟫_ℝ := by
          have : b + WithLp.toLp 2 (A *ᵥ hstar.ofLp) = -(τstar • hstar) := eq_neg_of_add_eq_zero_left hkkt
          rw [← inner_add_left, this, inner_neg_left, inner_smul_left]; simp
        have hsph_eq : ‖u - hstar‖ ^ 2 = -2 * ⟪hstar, u - hstar⟫_ℝ := by
          have h1 := norm_sub_sq_real u hstar; rw [hu, real_inner_comm hstar u] at h1
          have h2 : ⟪hstar, u - hstar⟫_ℝ = ⟪hstar, u⟫_ℝ - ⟪hstar, hstar⟫_ℝ := inner_sub_right hstar u hstar
          rw [real_inner_self_eq_norm_sq] at h2; linarith
        have hb_eq : ⟪b, u⟫_ℝ - ⟪b, hstar⟫_ℝ = ⟪b, u - hstar⟫_ℝ := (inner_sub_right b u hstar).symm
        have hsha : ⟪WithLp.toLp 2 ((A + τstar • 1) *ᵥ (u.ofLp - hstar.ofLp)), u - hstar⟫_ℝ =
            ⟪WithLp.toLp 2 ((A + τstar • 1) *ᵥ (u - hstar).ofLp), u - hstar⟫_ℝ := rfl
        rw [hu, hsha]
        calc ⟪b, u⟫_ℝ + 1 / 2 * ⟪WithLp.toLp 2 (A *ᵥ u.ofLp), u⟫_ℝ + M / 6 * ‖hstar‖ ^ 3 -
              (⟪b, hstar⟫_ℝ + 1 / 2 * ⟪WithLp.toLp 2 (A *ᵥ hstar.ofLp), hstar⟫_ℝ + M / 6 * ‖hstar‖ ^ 3)
            = (⟪b, u⟫_ℝ - ⟪b, hstar⟫_ℝ) + 1 / 2 * (⟪WithLp.toLp 2 (A *ᵥ u.ofLp), u⟫_ℝ - ⟪WithLp.toLp 2 (A *ᵥ hstar.ofLp), hstar⟫_ℝ) := by ring
          _ = (⟪b, u - hstar⟫_ℝ + ⟪WithLp.toLp 2 (A *ᵥ hstar.ofLp), u - hstar⟫_ℝ) +
              1 / 2 * ⟪WithLp.toLp 2 (A *ᵥ (u - hstar).ofLp), u - hstar⟫_ℝ := by rw [hb_eq, hq]; ring
          _ = -τstar * ⟪hstar, u - hstar⟫_ℝ + 1 / 2 * ⟪WithLp.toLp 2 (A *ᵥ (u - hstar).ofLp), u - hstar⟫_ℝ := by rw [hgh]
          _ = 1 / 2 * (⟪WithLp.toLp 2 (A *ᵥ (u - hstar).ofLp), u - hstar⟫_ℝ + τstar * (-2 * ⟪hstar, u - hstar⟫_ℝ)) := by ring
          _ = 1 / 2 * ⟪WithLp.toLp 2 ((A + τstar • 1) *ᵥ (u - hstar).ofLp), u - hstar⟫_ℝ := by rw [← hsph_eq, ← hsh]
      have hmin' : crnObj A M b hstar ≤ crnObj A M b u := hmin (Set.mem_univ u)
      linarith [hmin', hdiff]
  · -- TR sufficient condition from root of φTR
    intro τstar hτ hroot
    set hstar := -WithLp.toLp 2 ((A + τstar • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ *ᵥ b.ofLp)
    have hτ_pos : 0 < τstar := lt_of_le_of_lt (le_max_right _ _) hτ
    have hlin : WithLp.toLp 2 ((A + τstar • 1) *ᵥ hstar.ofLp) = -b := by
      have : (A + τstar • 1) *ᵥ hstar.ofLp = -b.ofLp := by
        change (A + τstar • 1) *ᵥ (-((A + τstar • 1)⁻¹ *ᵥ b.ofLp)) = -b.ofLp
        rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hshift_mul_inv τstar hτ, Matrix.one_mulVec]
      ext i; simpa using congrFun this i
    have hnormD : ‖hstar‖ = D := by
      have : secularNorm A b τstar = D := sub_eq_zero.mp hroot
      dsimp [hstar]; rwa [norm_neg]
    have hpsd := hshift_psd τstar hτ
    refine ⟨hτ_pos.le, hlin, hpsd, by rw [Metric.mem_closedBall, dist_zero_right, hnormD], fun u hu => ?_⟩
    have hun : ‖u‖ ≤ D := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have hdiff : trObj A b u - trObj A b hstar =
        (1 / 2 : ℝ) * ⟪WithLp.toLp 2 ((A + τstar • 1) *ᵥ (u - hstar).ofLp), u - hstar⟫_ℝ +
        (τstar / 2) * (D ^ 2 - ‖u‖ ^ 2) := by
      dsimp [trObj]
      have hq := hquad_exp hstar u
      have hsh : ⟪WithLp.toLp 2 ((A + τstar • 1) *ᵥ (u - hstar).ofLp), u - hstar⟫_ℝ =
          ⟪WithLp.toLp 2 (A *ᵥ (u - hstar).ofLp), u - hstar⟫_ℝ + τstar * ‖u - hstar‖ ^ 2 := by
        have : WithLp.toLp 2 ((A + τstar • 1) *ᵥ (u - hstar).ofLp) =
            WithLp.toLp 2 (A *ᵥ (u - hstar).ofLp) + τstar • (u - hstar) := by
          ext i; simp [Matrix.add_mulVec, Matrix.smul_mulVec]
        rw [this, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]; simp
      have hlin' : b + WithLp.toLp 2 (A *ᵥ hstar.ofLp) = -(τstar • hstar) := by
        have hadd : τstar • hstar + WithLp.toLp 2 (A *ᵥ hstar.ofLp) = -b := by
          simpa [Matrix.add_mulVec, Matrix.smul_mulVec, add_comm] using hlin
        exact eq_neg_of_add_eq_zero_right (by rw [show τstar • hstar + (b + WithLp.toLp 2 (A *ᵥ hstar.ofLp)) = b + (τstar • hstar + WithLp.toLp 2 (A *ᵥ hstar.ofLp)) by abel, hadd, add_neg_cancel])
      have hgh : ⟪b, u - hstar⟫_ℝ + ⟪WithLp.toLp 2 (A *ᵥ hstar.ofLp), u - hstar⟫_ℝ = -τstar * ⟪hstar, u - hstar⟫_ℝ := by
        rw [← inner_add_left, hlin', inner_neg_left, inner_smul_left]; simp
      have hsub_sq : ‖u - hstar‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪hstar, u - hstar⟫_ℝ - ‖hstar‖ ^ 2 := by
        have h1 := norm_sub_sq_real u hstar; rw [real_inner_comm hstar u] at h1
        have h2 : ⟪hstar, u - hstar⟫_ℝ = ⟪hstar, u⟫_ℝ - ⟪hstar, hstar⟫_ℝ := inner_sub_right hstar u hstar
        rw [real_inner_self_eq_norm_sq] at h2; linarith
      have hb_eq : ⟪b, u⟫_ℝ - ⟪b, hstar⟫_ℝ = ⟪b, u - hstar⟫_ℝ := (inner_sub_right b u hstar).symm
      rw [hnormD] at hsub_sq
      have hsha : ⟪WithLp.toLp 2 ((A + τstar • 1) *ᵥ (u.ofLp - hstar.ofLp)), u - hstar⟫_ℝ =
          ⟪WithLp.toLp 2 ((A + τstar • 1) *ᵥ (u - hstar).ofLp), u - hstar⟫_ℝ := rfl
      rw [hsha]
      calc ⟪b, u⟫_ℝ + 1 / 2 * ⟪WithLp.toLp 2 (A *ᵥ u.ofLp), u⟫_ℝ -
            (⟪b, hstar⟫_ℝ + 1 / 2 * ⟪WithLp.toLp 2 (A *ᵥ hstar.ofLp), hstar⟫_ℝ)
          = (⟪b, u⟫_ℝ - ⟪b, hstar⟫_ℝ) + 1 / 2 * (⟪WithLp.toLp 2 (A *ᵥ u.ofLp), u⟫_ℝ - ⟪WithLp.toLp 2 (A *ᵥ hstar.ofLp), hstar⟫_ℝ) := by ring
        _ = (⟪b, u - hstar⟫_ℝ + ⟪WithLp.toLp 2 (A *ᵥ hstar.ofLp), u - hstar⟫_ℝ) +
            1 / 2 * ⟪WithLp.toLp 2 (A *ᵥ (u - hstar).ofLp), u - hstar⟫_ℝ := by rw [hb_eq, hq]; ring
        _ = -τstar * ⟪hstar, u - hstar⟫_ℝ + 1 / 2 * ⟪WithLp.toLp 2 (A *ᵥ (u - hstar).ofLp), u - hstar⟫_ℝ := by rw [hgh]
        _ = 1 / 2 * (⟪WithLp.toLp 2 (A *ᵥ (u - hstar).ofLp), u - hstar⟫_ℝ + τstar * (‖u‖ ^ 2 - 2 * ⟪hstar, u - hstar⟫_ℝ - D ^ 2)) +
            τstar / 2 * (D ^ 2 - ‖u‖ ^ 2) := by ring
        _ = 1 / 2 * ⟪WithLp.toLp 2 ((A + τstar • 1) *ᵥ (u - hstar).ofLp), u - hstar⟫_ℝ +
            τstar / 2 * (D ^ 2 - ‖u‖ ^ 2) := by rw [← hsub_sq, ← hsh]
    have hD2 : ‖u‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hun 2
    have hterm := mul_nonneg (by positivity : 0 ≤ τstar / 2) (sub_nonneg.mpr hD2)
    have hps := hpsd (u - hstar)
    show trObj A b hstar ≤ trObj A b u; linarith [hdiff, hterm, hps]
  · -- CRN sufficient condition from root of φCRN
    intro τstar hτ hroot
    set hstar := -WithLp.toLp 2 ((A + τstar • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ *ᵥ b.ofLp)
    have hτ_pos : 0 < τstar := lt_of_le_of_lt (le_max_right _ _) hτ
    have hlin : WithLp.toLp 2 ((A + τstar • 1) *ᵥ hstar.ofLp) = -b := by
      have : (A + τstar • 1) *ᵥ hstar.ofLp = -b.ofLp := by
        change (A + τstar • 1) *ᵥ (-((A + τstar • 1)⁻¹ *ᵥ b.ofLp)) = -b.ofLp
        rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hshift_mul_inv τstar hτ, Matrix.one_mulVec]
      ext i; simpa using congrFun this i
    have hτ_eq : τstar = (M / 2) * ‖hstar‖ := by
      have : secularNorm A b τstar = 2 * τstar / M := sub_eq_zero.mp hroot
      have hn : ‖hstar‖ = 2 * τstar / M := by dsimp [hstar]; rwa [norm_neg]
      rw [hn]; field_simp [hM.ne']
    have hpsd := hshift_psd τstar hτ
    refine ⟨hτ_pos.le, hlin, hpsd, fun u _ => ?_⟩
    have hdiff : crnObj A M b u - crnObj A M b hstar =
        (1 / 2 : ℝ) * ⟪WithLp.toLp 2 ((A + τstar • 1) *ᵥ (u - hstar).ofLp), u - hstar⟫_ℝ +
        (M / 12) * (‖u‖ - ‖hstar‖) ^ 2 * (2 * ‖u‖ + ‖hstar‖) := by
      dsimp [crnObj]
      have hq := hquad_exp hstar u
      have hsh : ⟪WithLp.toLp 2 ((A + τstar • 1) *ᵥ (u - hstar).ofLp), u - hstar⟫_ℝ =
          ⟪WithLp.toLp 2 (A *ᵥ (u - hstar).ofLp), u - hstar⟫_ℝ + τstar * ‖u - hstar‖ ^ 2 := by
        have : WithLp.toLp 2 ((A + τstar • 1) *ᵥ (u - hstar).ofLp) =
            WithLp.toLp 2 (A *ᵥ (u - hstar).ofLp) + τstar • (u - hstar) := by
          ext i; simp [Matrix.add_mulVec, Matrix.smul_mulVec]
        rw [this, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]; simp
      have hlin' : b + WithLp.toLp 2 (A *ᵥ hstar.ofLp) = -(τstar • hstar) := by
        have hadd : τstar • hstar + WithLp.toLp 2 (A *ᵥ hstar.ofLp) = -b := by
          simpa [Matrix.add_mulVec, Matrix.smul_mulVec, add_comm] using hlin
        exact eq_neg_of_add_eq_zero_right (by rw [show τstar • hstar + (b + WithLp.toLp 2 (A *ᵥ hstar.ofLp)) = b + (τstar • hstar + WithLp.toLp 2 (A *ᵥ hstar.ofLp)) by abel, hadd, add_neg_cancel])
      have hgh : ⟪b, u - hstar⟫_ℝ + ⟪WithLp.toLp 2 (A *ᵥ hstar.ofLp), u - hstar⟫_ℝ = -τstar * ⟪hstar, u - hstar⟫_ℝ := by
        rw [← inner_add_left, hlin', inner_neg_left, inner_smul_left]; simp
      have hsub_sq : ‖u - hstar‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪hstar, u - hstar⟫_ℝ - ‖hstar‖ ^ 2 := by
        have h1 := norm_sub_sq_real u hstar; rw [real_inner_comm hstar u] at h1
        have h2 : ⟪hstar, u - hstar⟫_ℝ = ⟪hstar, u⟫_ℝ - ⟪hstar, hstar⟫_ℝ := inner_sub_right hstar u hstar
        rw [real_inner_self_eq_norm_sq] at h2; linarith
      have hb_eq : ⟪b, u⟫_ℝ - ⟪b, hstar⟫_ℝ = ⟪b, u - hstar⟫_ℝ := (inner_sub_right b u hstar).symm
      have hsha : ⟪WithLp.toLp 2 ((A + τstar • 1) *ᵥ (u.ofLp - hstar.ofLp)), u - hstar⟫_ℝ =
          ⟪WithLp.toLp 2 ((A + τstar • 1) *ᵥ (u - hstar).ofLp), u - hstar⟫_ℝ := rfl
      have hdiff0 : crnObj A M b u - crnObj A M b hstar =
          (1 / 2 : ℝ) * ⟪WithLp.toLp 2 ((A + τstar • 1) *ᵥ (u - hstar).ofLp), u - hstar⟫_ℝ +
          (M / 6) * (‖u‖ ^ 3 - ‖hstar‖ ^ 3) - (τstar / 2) * (‖u‖ ^ 2 - ‖hstar‖ ^ 2) := by
        dsimp [crnObj]
        calc ⟪b, u⟫_ℝ + 1 / 2 * ⟪WithLp.toLp 2 (A *ᵥ u.ofLp), u⟫_ℝ + M / 6 * ‖u‖ ^ 3 -
              (⟪b, hstar⟫_ℝ + 1 / 2 * ⟪WithLp.toLp 2 (A *ᵥ hstar.ofLp), hstar⟫_ℝ + M / 6 * ‖hstar‖ ^ 3)
            = (⟪b, u⟫_ℝ - ⟪b, hstar⟫_ℝ) + 1 / 2 * (⟪WithLp.toLp 2 (A *ᵥ u.ofLp), u⟫_ℝ - ⟪WithLp.toLp 2 (A *ᵥ hstar.ofLp), hstar⟫_ℝ) +
              M / 6 * (‖u‖ ^ 3 - ‖hstar‖ ^ 3) := by ring
          _ = (⟪b, u - hstar⟫_ℝ + ⟪WithLp.toLp 2 (A *ᵥ hstar.ofLp), u - hstar⟫_ℝ) +
              1 / 2 * ⟪WithLp.toLp 2 (A *ᵥ (u - hstar).ofLp), u - hstar⟫_ℝ + M / 6 * (‖u‖ ^ 3 - ‖hstar‖ ^ 3) := by rw [hb_eq, hq]; ring
          _ = -τstar * ⟪hstar, u - hstar⟫_ℝ + 1 / 2 * ⟪WithLp.toLp 2 (A *ᵥ (u - hstar).ofLp), u - hstar⟫_ℝ +
              M / 6 * (‖u‖ ^ 3 - ‖hstar‖ ^ 3) := by rw [hgh]
          _ = 1 / 2 * (⟪WithLp.toLp 2 (A *ᵥ (u - hstar).ofLp), u - hstar⟫_ℝ + τstar * (‖u‖ ^ 2 - 2 * ⟪hstar, u - hstar⟫_ℝ - ‖hstar‖ ^ 2)) +
              M / 6 * (‖u‖ ^ 3 - ‖hstar‖ ^ 3) - τstar / 2 * (‖u‖ ^ 2 - ‖hstar‖ ^ 2) := by ring
          _ = 1 / 2 * ⟪WithLp.toLp 2 ((A + τstar • 1) *ᵥ (u - hstar).ofLp), u - hstar⟫_ℝ +
              M / 6 * (‖u‖ ^ 3 - ‖hstar‖ ^ 3) - τstar / 2 * (‖u‖ ^ 2 - ‖hstar‖ ^ 2) := by rw [← hsub_sq, ← hsh]
      change crnObj A M b u - crnObj A M b hstar = _
      rw [hsha, hdiff0, hτ_eq]; ring
    have hcub : 0 ≤ (M / 12) * (‖u‖ - ‖hstar‖) ^ 2 * (2 * ‖u‖ + ‖hstar‖) := by
      have : 0 ≤ 2 * ‖u‖ + ‖hstar‖ := by positivity
      positivity
    have hps := hpsd (u - hstar)
    show crnObj A M b hstar ≤ crnObj A M b u; linarith [hdiff, hps, hcub]

end Arxiv250117488Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_17488_c2.main := by
  open Arxiv250117488Proof in
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro d D η hη g h v Δ w u X hΔ hw hu hminΔ hminw
    exact part1_eg_update hη g h v Δ w u hΔ hw hu hminΔ hminw
  · intro d K T L D fstar f x y Δ hK hT hD hL hlow hstep
    exact part2_o2nc_clean x y Δ hK hT hD hL hlow hstep
  · intro d η X H g Δn vn Δ1 hη hX hΔ1 hsym
    exact part2_impli_expli g Δn vn Δ1 hη hX hΔ1 hsym
  · intro d m K T L D fstar f x0 x y z Δ v hm hD hL hlow hrun u hu
    exact part2_reg x y z Δ v hm hD hL hlow hrun u hu
  · intro d m N L fstar ε f x0 hm hε hL hlow
    exact part2_alen_nc x0 hm hε hL hlow
  · intro d L γ f x ystar hγ hL hconv hmin
    exact part3_cubic_grad_dom x ystar hγ hL hconv hmin
  · intro d m L σ γ f x ystar hm hσ0 hσ1 hγ hL hconv hmin
    exact part3_sub_solver x ystar hm hσ0 hσ1 hγ hL hconv hmin
  · intro d T σ γ ε f x0 xstar x xbar y v A A' a a' lam lam' hσ0 hσ99 hγ hε hf hconv hmin hrun hT
    exact part4_opt_anpe_clean x0 xstar x xbar y v A A' a a' lam lam' hσ0 hσ99 hγ hε hf hconv hmin hrun hT
  · intro d m L σ ε f x0 xstar hm hL_pos hσ0 hσ99 hε hL hconv hmin
    exact part4_alen x0 xstar hm hL_pos hσ0 hσ99 hε hL hconv hmin
  · intro d A hA b D M hD hM
    exact part5_sub_problem A hA b hD hM
