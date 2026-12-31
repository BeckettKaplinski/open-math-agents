import OMAReductions.R_wp_cartan_hadamard_conjecture_R1_H2_R1

-- Step wp-cartan-hadamard-conjecture.R1.H2.R1.H1: hypothesis H1 of reduction wp-cartan-hadamard-conjecture.R1.H2.R1
-- Credit: @Qwert-ly

/-!
# Euclidean isoperimetry by triangular rearrangement

We use the triangular map argument of Cordero-Erausquin, Nazaret and Villani
directly in the variational definition of perimeter. On a box containing the
bounded set, transport a positive smooth density to the unit ball. Integrating
out one source coordinate increases the exponent of the remaining target
radius by one. This gives a recursive proof of the product formula for the
diagonal derivatives, with the normalization computed by slicing the ball.

A smooth cutoff leaves the field unchanged near the set. AM-GM bounds its
divergence from below on any compact subset where the density is at least
one, and the divergence is nonnegative everywhere on the set. Inner and
outer regularity give such densities with mass arbitrarily close to the
volume of the set. This avoids any boundary regularity assumption.
-/

noncomputable section
open Classical MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal
open OMA.S_wp_cartan_hadamard_conjecture

namespace CartanSlices

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev P (n : ℕ) := Fin n → ℝ

private def join {n : ℕ} (t : ℝ) (x : P n) : P (n + 1) := Fin.cons t x
private def rest {n : ℕ} (x : P (n + 1)) : P n := fun i => x i.succ

@[simp] private lemma join_zero {n : ℕ} (t : ℝ) (x : P n) : join t x 0 = t := by
  simp [join]

@[simp] private lemma join_succ {n : ℕ} (t : ℝ) (x : P n) (i : Fin n) :
    join t x i.succ = x i := by simp [join]

@[simp] private lemma join_rest {n : ℕ} (x : P (n + 1)) :
    join (x 0) (rest x) = x := by
  funext i
  cases i using Fin.cases <;> simp [rest]

private lemma join_eq (n : ℕ) :
    (fun z : ℝ × P n => join z.1 z.2) =
      ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm := by
  funext z
  change join z.1 z.2 = @Fin.insertNth n (fun _ => ℝ) 0 z.1 z.2
  exact (Fin.insertNth_zero' _ _).symm

private lemma join_pres (n : ℕ) :
    MeasurePreserving (fun z : ℝ × P n => join z.1 z.2) volume volume := by
  rw [join_eq]
  exact (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm

private lemma join_emb (n : ℕ) :
    MeasurableEmbedding (fun z : ℝ × P n => join z.1 z.2) := by
  rw [join_eq]
  exact MeasurableEquiv.measurableEmbedding _

private def width (s : ℝ) := Real.sqrt (1 - s ^ 2)
private def slice (m : ℕ) (s : ℝ) := width s ^ m
private def primitive (m : ℕ) (s : ℝ) := ∫ t in (-1 : ℝ)..s, slice m t
private def factor (m : ℕ) := primitive m 1
private def W (n : ℕ) := (volume (ball (0 : E n) 1)).toReal

private lemma inside {s : ℝ} (h : s ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - s ^ 2 := by
  nlinarith [mul_pos (sub_pos.mpr h.2) (sub_pos.mpr h.1)]

private lemma slice_pos (m : ℕ) {s : ℝ} (h : s ∈ Ioo (-1 : ℝ) 1) :
    0 < slice m s := pow_pos (Real.sqrt_pos.2 (inside h)) _

private lemma slice_cont (m : ℕ) : Continuous (slice m) := by
  unfold slice width
  fun_prop

private lemma factor_pos (m : ℕ) : 0 < factor m :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    ((slice_cont m).intervalIntegrable _ _) (fun _ h => slice_pos m h) (by norm_num)

private lemma W_zero : W 0 = 1 := by
  rw [W, volume_euclideanSpace_eq_dirac, Measure.dirac_apply_of_mem (mem_ball_self zero_lt_one),
    ENNReal.toReal_one]

private lemma slice_ball (n : ℕ) (t : ℝ) :
    (∫ x : P n, (ball (0 : E (n + 1)) 1).indicator (fun _ => (1 : ℝ))
      (WithLp.toLp 2 (join t x))) =
    (Ioo (-1 : ℝ) 1).indicator (fun s => slice n s * W n) t := by
  have mem (x : P n) :
      WithLp.toLp 2 (join t x) ∈ ball (0 : E (n + 1)) 1 ↔
        t ^ 2 + ‖WithLp.toLp 2 x‖ ^ 2 < 1 := by
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) (zero_le_one : (0 : ℝ) ≤ 1),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    change (join t x 0 ^ 2 + ∑ i : Fin n, join t x i.succ ^ 2 < (1 : ℝ) ^ 2) ↔
      t ^ 2 + (∑ i, x i ^ 2) < 1
    simp only [join_zero, join_succ, one_pow]
  by_cases ht : t ∈ Ioo (-1 : ℝ) 1
  · rw [indicator_of_mem ht]
    have hw : 0 < width t := Real.sqrt_pos.2 (inside ht)
    have eq (x : P n) :
        (ball (0 : E (n + 1)) 1).indicator (fun _ => (1 : ℝ))
          (WithLp.toLp 2 (join t x)) =
        (ball (0 : E n) (width t)).indicator (fun _ => (1 : ℝ)) (WithLp.toLp 2 x) := by
      have hi : WithLp.toLp 2 (join t x) ∈ ball (0 : E (n + 1)) 1 ↔
          WithLp.toLp 2 x ∈ ball (0 : E n) (width t) := by
        rw [mem, mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) hw.le,
          show width t ^ 2 = 1 - t ^ 2 from Real.sq_sqrt (inside ht).le]
        constructor <;> intro h <;> linarith
      simp only [indicator, hi]
    simp_rw [eq]
    rw [(PiLp.volume_preserving_toLp (Fin n)).integral_comp
      (MeasurableEquiv.toLp 2 (P n)).measurableEmbedding,
      integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, Measure.addHaar_ball_of_pos _ _ hw, finrank_euclideanSpace,
      Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hw.le _)]
    rfl
  · rw [indicator_of_notMem ht]
    have hz (x : P n) : WithLp.toLp 2 (join t x) ∉ ball (0 : E (n + 1)) 1 := by
      rw [mem]
      intro hx
      apply ht
      constructor <;> nlinarith [sq_nonneg ‖WithLp.toLp 2 x‖, sq_nonneg (t - 1), sq_nonneg (t + 1)]
    have he (x : P n) := indicator_of_notMem (hz x) (fun _ => (1 : ℝ))
    simp_rw [he]
    exact integral_zero _ _

private lemma W_succ (n : ℕ) : W (n + 1) = factor n * W n := by
  let B := ball (0 : E (n + 1)) 1
  let F := B.indicator (fun _ => (1 : ℝ))
  have hi : Integrable F :=
    (integrableOn_const (C := (1 : ℝ)) (μ := volume) (s := B) measure_ball_ne_top).integrable_indicator
      measurableSet_ball
  have hp := (PiLp.volume_preserving_toLp (Fin (n + 1))).comp (join_pres n)
  have emb := (MeasurableEquiv.toLp 2 (P (n + 1))).measurableEmbedding.comp (join_emb n)
  have he : W (n + 1) = ∫ x, F x := by
    unfold F B W
    rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul, mul_one, measureReal_def]
  have hi' : Integrable (fun z : ℝ × P n => F (WithLp.toLp 2 (join z.1 z.2)))
      (volume.prod volume) := hp.integrable_comp_of_integrable hi
  rw [he, ← hp.integral_comp emb F, Measure.volume_eq_prod]
  change (∫ z : ℝ × P n, F (WithLp.toLp 2 (join z.1 z.2)) ∂volume.prod volume) = _
  rw [integral_prod _ hi']
  change (∫ t : ℝ, ∫ x : P n, F (WithLp.toLp 2 (join t x))) = _
  unfold F B
  simp_rw [slice_ball]
  rw [integral_indicator measurableSet_Ioo, integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  rfl

private lemma W_pos (n : ℕ) : 0 < W n := by
  induction n with
  | zero => rw [W_zero]; exact one_pos
  | succ n ih => rw [W_succ]; exact mul_pos (factor_pos n) ih

private def quantile (m : ℕ) := Function.invFunOn (primitive m) (Ioo (-1 : ℝ) 1)

private lemma prim_deriv (m : ℕ) (s : ℝ) :
    HasDerivAt (primitive m) (slice m s) s :=
  ((slice_cont m).integral_hasStrictDerivAt _ _).hasDerivAt

private lemma prim_smooth (m : ℕ) :
    ContDiffOn ℝ ∞ (primitive m) (Ioo (-1 : ℝ) 1) := by
  rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun x _ => (prim_deriv m x).differentiableAt.differentiableWithinAt, ?_⟩
  rw [show deriv (primitive m) = slice m from funext fun s => (prim_deriv m s).deriv]
  intro s hs
  have hc : ContDiffAt ℝ ∞ (fun t : ℝ => 1 - t ^ 2) s := by fun_prop
  exact ((hc.sqrt (inside hs).ne').pow m).contDiffWithinAt

private lemma quantile_spec (m : ℕ) {u : ℝ} (hu : u ∈ Ioo 0 (factor m)) :
    quantile m u ∈ Ioo (-1 : ℝ) 1 ∧ primitive m (quantile m u) = u := by
  have hc : Continuous (primitive m) := continuous_iff_continuousAt.2 fun x =>
    (prim_deriv m x).continuousAt
  unfold quantile
  apply Function.invFunOn_pos
  apply intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ 1) hc.continuousOn
  exact ⟨by simpa [primitive] using hu.1, hu.2⟩

private lemma quantile_smooth (m : ℕ) {u : ℝ} (hu : u ∈ Ioo 0 (factor m)) :
    ContDiffAt ℝ ∞ (quantile m) u := by
  obtain ⟨hs, he⟩ := quantile_spec m hu
  have hmono : StrictMonoOn (primitive m) (Ioo (-1 : ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (prim_smooth m).continuousOn
    intro s h
    rw [(prim_deriv m s).deriv]
    exact slice_pos m (interior_subset h)
  have hc := (prim_smooth m).contDiffAt (isOpen_Ioo.mem_nhds hs)
  have hd := (prim_deriv m (quantile m u)).hasFDerivAt_equiv (slice_pos m hs).ne'
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let L := hc.localInverse hd hn
  have hL : ContDiffAt ℝ ∞ L u := by
    have hl : ContDiffAt ℝ ∞ L (primitive m (quantile m u)) := hc.to_localInverse hd hn
    rw [he] at hl
    exact hl
  have hLu : L u = quantile m u := by
    exact (congrArg L he.symm).trans (hc.localInverse_apply_image hd hn)
  have hr : ∀ᶠ v in 𝓝 u, primitive m (L v) = v := by
    have h := (hc.hasStrictFDerivAt' hd hn).eventually_right_inverse
    rw [he] at h
    exact h
  refine hL.congr_of_eventuallyEq ?_
  have hmem : ∀ᶠ v in 𝓝 u, L v ∈ Ioo (-1 : ℝ) 1 :=
    hL.continuousAt (isOpen_Ioo.mem_nhds (show L u ∈ Ioo (-1 : ℝ) 1 by rw [hLu]; exact hs))
  filter_upwards [isOpen_Ioo.mem_nhds hu, hmem, hr] with v hv hl hr'
  exact hmono.injOn (quantile_spec m hv).1 hl ((quantile_spec m hv).2.trans hr'.symm)

private lemma quantile_deriv (m : ℕ) {u : ℝ} (hu : u ∈ Ioo 0 (factor m)) :
    HasDerivAt (quantile m) (slice m (quantile m u))⁻¹ u := by
  apply HasDerivAt.of_local_left_inverse (quantile_smooth m hu).continuousAt
    (prim_deriv m _) (slice_pos m (quantile_spec m hu).1).ne'
  filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv using (quantile_spec m hv).2

/- Smooth dependence on parameters over a fixed compact interval. -/
section Param
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma param_deriv {f : H × ℝ → F} (hf : ContDiff ℝ ∞ f) (a b : ℝ) (x : H) :
    HasFDerivAt (fun y => ∫ t in Icc a b, f (y, t))
      (∫ t in Icc a b, (fderiv ℝ f (x, t)).comp (ContinuousLinearMap.inl ℝ H ℝ)) x := by
  let D := fun z : H × ℝ => (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ H ℝ)
  have hD : Continuous D :=
    ((contDiff_infty_iff_fderiv.mp hf).2.clm_comp
      (contDiff_const (c := ContinuousLinearMap.inl ℝ H ℝ))).continuous
  have hk := (isCompact_closedBall x 1).prod (isCompact_Icc : IsCompact (Icc a b))
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn hD.continuousOn
  have hc (y : H) : Continuous (fun t : ℝ => f (y, t)) :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume.restrict (Icc a b)) (𝕜 := ℝ)
    (F := fun y t => f (y, t)) (F' := fun y t => D (y, t)) (bound := fun _ => C)
    (closedBall_mem_nhds x zero_lt_one) (Eventually.of_forall fun y =>
      (hc y).aestronglyMeasurable) (hc x).integrableOn_Icc ?_ ?_
    (integrableOn_const isCompact_Icc.measure_lt_top.ne) ?_
  · exact (hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact fun y hy => hC (y, t) ⟨hy, ht⟩
  · exact Eventually.of_forall fun t y _ =>
      ((hf.differentiable (by simp)) (y, t)).hasFDerivAt.comp y
        (hasFDerivAt_prodMk_left y t)

private lemma param_nat (k : ℕ) {f : H × ℝ → F} (hf : ContDiff ℝ ∞ f) (a b : ℝ) :
    ContDiff ℝ k (fun y => ∫ t in Icc a b, f (y, t)) := by
  induction k generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.2 fun x => (param_deriv hf a b x).continuousAt
  | succ k ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (param_deriv hf a b x).differentiableAt, by simp, ?_⟩
    rw [funext fun x => (param_deriv hf a b x).fderiv]
    exact ih ((contDiff_infty_iff_fderiv.mp hf).2.clm_comp
      (contDiff_const (c := ContinuousLinearMap.inl ℝ H ℝ)))

private lemma param_smooth {f : H × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {a b : ℝ} (hab : a ≤ b) :
    ContDiff ℝ ∞ (fun y => ∫ t in a..b, f (y, t)) := by
  simp_rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  exact contDiff_infty.mpr fun k => param_nat k hf a b

private lemma moving_smooth {f : H × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (a : ℝ) {b : H → ℝ} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun y => ∫ t in a..b y, f (y, t)) := by
  let g := fun z : H × ℝ => f (z.1, (b z.1 - a) * z.2 + a)
  have hg : ContDiff ℝ ∞ g := by
    unfold g
    exact hf.comp (contDiff_fst.prodMk (((hb.comp contDiff_fst).sub contDiff_const).mul
      contDiff_snd |>.add contDiff_const))
  have he (y : H) : (b y - a) * (∫ t in (0 : ℝ)..1, g (y, t)) =
      ∫ t in a..b y, f (y, t) := by
    simpa [g, smul_eq_mul] using intervalIntegral.smul_integral_comp_mul_add
      (a := (0 : ℝ)) (b := 1) (fun t => f (y, t)) (b y - a) a
  simp_rw [← he]
  exact (hb.sub contDiff_const).mul (param_smooth hg zero_le_one)

end Param

private def box (n : ℕ) (R : ℝ) : Set (P n) := Icc (fun _ => -R) (fun _ => R)
private def InBox {n : ℕ} (R : ℝ) (x : P n) := ∀ i, x i ∈ Ioo (-R) R
private def mass {n : ℕ} (R : ℝ) (f : P n → ℝ) := ∫ x in box n R, f x
private def marginal {n : ℕ} (R : ℝ) (f : P (n + 1) → ℝ) (y : P n) :=
  ∫ t in -R..R, f (join t y)

private lemma join_smooth (n : ℕ) :
    ContDiff ℝ ∞ (fun z : P n × ℝ => join z.2 z.1) := by
  apply contDiff_pi.mpr
  intro i
  cases i using Fin.cases with
  | zero => simp only [join_zero]; exact contDiff_snd
  | succ i => simp only [join_succ]; exact (contDiff_apply ℝ ℝ i).comp contDiff_fst

private lemma rest_smooth (n : ℕ) : ContDiff ℝ ∞ (@rest n) :=
  contDiff_pi.mpr fun i => contDiff_apply ℝ ℝ i.succ

private lemma marg_smooth {n : ℕ} {R : ℝ} (hR : 0 < R) {f : P (n + 1) → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (marginal R f) :=
  param_smooth (hf.comp (join_smooth n)) (neg_le_self hR.le)

private lemma fiber_cont {n : ℕ} {f : P (n + 1) → ℝ} (hf : ContDiff ℝ ∞ f) (y : P n) :
    Continuous (fun t => f (join t y)) :=
  (hf.comp (join_smooth n)).continuous.comp (continuous_const.prodMk continuous_id)

private lemma marg_pos {n : ℕ} {R : ℝ} (hR : 0 < R) {f : P (n + 1) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : ∀ x, 0 < f x) (y : P n) : 0 < marginal R f y :=
  intervalIntegral.intervalIntegral_pos_of_pos ((fiber_cont hf y).intervalIntegrable _ _)
    (fun _ => hp _) (by linarith)

private lemma mass_marg {n : ℕ} {R : ℝ} (hR : 0 < R) {f : P (n + 1) → ℝ}
    (hf : ContDiff ℝ ∞ f) : mass R f = mass R (marginal R f) := by
  have he : (fun z : ℝ × P n => join z.1 z.2) ⁻¹' box (n + 1) R =
      Icc (-R) R ×ˢ box n R := by
    ext z
    change ((∀ i, -R ≤ join z.1 z.2 i) ∧ (∀ i, join z.1 z.2 i ≤ R)) ↔
      (-R ≤ z.1 ∧ z.1 ≤ R) ∧ (∀ i, -R ≤ z.2 i) ∧ (∀ i, z.2 i ≤ R)
    simp only [Fin.forall_fin_succ, join_zero, join_succ]
    tauto
  have hi : IntegrableOn (fun z : P n × ℝ => f (join z.2 z.1))
      (box n R ×ˢ Icc (-R) R) (volume.prod volume) :=
    (hf.comp (join_smooth n)).continuous.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  unfold mass marginal
  rw [← (join_pres n).setIntegral_preimage_emb (join_emb n) f, he, Measure.volume_eq_prod,
    ← setIntegral_prod_swap]
  change (∫ z in box n R ×ˢ Icc (-R) R, f (join z.2 z.1) ∂volume.prod volume) = _
  rw [setIntegral_prod _ hi]
  simp only [intervalIntegral.integral_of_le (neg_le_self hR.le), integral_Icc_eq_integral_Ioc]

private lemma mass_zero (R : ℝ) (f : P 0 → ℝ) (x : P 0) : mass R f = f x := by
  have hb : box 0 R = univ := by
    exact eq_univ_of_forall fun _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  rw [mass, hb, setIntegral_univ, Measure.volume_pi_eq_dirac x, integral_dirac]

private def cdf {n : ℕ} (m : ℕ) (R : ℝ) (f : P (n + 1) → ℝ) (x : P (n + 1)) :=
  (factor m / marginal R f (rest x)) * ∫ t in -R..x 0, f (join t (rest x))

private lemma cdf_mem {n : ℕ} (m : ℕ) {R : ℝ} (hR : 0 < R) {f : P (n + 1) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : ∀ x, 0 < f x) {x : P (n + 1)} (hx : InBox R x) :
    cdf m R f x ∈ Ioo 0 (factor m) := by
  let y := rest x
  have hc := fiber_cont hf y
  have h1 := intervalIntegral.intervalIntegral_pos_of_pos (hc.intervalIntegrable _ _)
    (fun t => hp (join t y)) (hx 0).1
  have h2 := intervalIntegral.intervalIntegral_pos_of_pos (hc.intervalIntegrable _ _)
    (fun t => hp (join t y)) (hx 0).2
  have hl : (∫ t in -R..x 0, f (join t y)) < marginal R f y := by
    unfold marginal
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-R) (x 0))
      (hc.intervalIntegrable (x 0) R)]
    exact lt_add_of_pos_right _ h2
  have hg := marg_pos hR hf hp y
  have hk := div_pos (factor_pos m) hg
  exact ⟨mul_pos hk h1, (mul_lt_mul_of_pos_left hl hk).trans_eq (div_mul_cancel₀ _ hg.ne')⟩

private lemma cdf_smooth {n : ℕ} (m : ℕ) {R : ℝ} (hR : 0 < R) {f : P (n + 1) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : ∀ x, 0 < f x) : ContDiff ℝ ∞ (cdf m R f) := by
  have hd : ContDiff ℝ ∞ (fun x => factor m / marginal R f (rest x)) :=
    contDiff_const.div ((marg_smooth hR hf).comp (rest_smooth n))
      (fun _ => (marg_pos hR hf hp _).ne')
  have hi : ContDiff ℝ ∞ (fun z : P (n + 1) × ℝ => f (join z.2 (rest z.1))) :=
    (hf.comp (join_smooth n)).comp (((rest_smooth n).comp contDiff_fst).prodMk contDiff_snd)
  exact hd.mul (moving_smooth hi (-R) (contDiff_apply ℝ ℝ 0))

private def diag {n : ℕ} (T : P n → P n) (x : P n) (i : Fin n) :=
  deriv (fun t : ℝ => T (x + t • Pi.single i 1) i) 0

private def liftField {n : ℕ} (T : P n → P n) (r : P n → ℝ)
    (s : P (n + 1) → ℝ) (x : P (n + 1)) :=
  join (r (rest x) * s x) (T (rest x))

private lemma diag_succ {n : ℕ} (T : P n → P n) (r : P n → ℝ)
    (s : P (n + 1) → ℝ) (x : P (n + 1)) (i : Fin n) :
    diag (liftField T r s) x i.succ = diag T (rest x) i := by
  have he (t : ℝ) : rest (x + t • Pi.single i.succ 1) = rest x + t • Pi.single i 1 := by
    funext j
    simp [rest, Pi.single_apply]
  simp only [diag, liftField, join_succ, he]

private lemma diag_zero {n : ℕ} (m : ℕ) {R : ℝ} (hR : 0 < R) {f : P (n + 1) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : ∀ x, 0 < f x) (T : P n → P n) (r : P n → ℝ)
    {x : P (n + 1)} (hx : InBox R x) :
    diag (liftField T r (quantile m ∘ cdf m R f)) x 0 =
      r (rest x) * ((slice m (quantile m (cdf m R f x)))⁻¹ *
        ((factor m / marginal R f (rest x)) * f x)) := by
  let y := rest x
  let a := factor m / marginal R f y
  let G := fun b => a * ∫ t in -R..b, f (join t y)
  have hd : HasDerivAt G (a * f x) (x 0) := by
    have h := ((fiber_cont hf (rest x)).integral_hasStrictDerivAt (-R) (x 0)).hasDerivAt.const_mul a
    rw [join_rest] at h
    exact h
  have hq : HasDerivAt (quantile m) (slice m (quantile m (cdf m R f x)))⁻¹ (G (x 0)) :=
    quantile_deriv m (cdf_mem m hR hf hp hx)
  have hj := (hq.comp (x 0) hd).const_mul (r y)
  have hj' : HasDerivAt (fun t => r y * quantile m (G (x 0 + t)))
      (r y * ((slice m (quantile m (cdf m R f x)))⁻¹ * (a * f x))) 0 := by
    apply HasDerivAt.comp_const_add (x 0) (0 : ℝ)
      (f := fun t => r y * quantile m (G t))
    rw [add_zero]
    exact hj
  have he (t : ℝ) : rest (x + t • Pi.single 0 1) = y := by
    funext i
    simp [rest, y]
  unfold diag
  simp only [liftField, join_zero, Function.comp_apply, cdf, he, Pi.add_apply, Pi.smul_apply,
    Pi.single_eq_same, smul_eq_mul, mul_one]
  exact hj'.deriv

/- The auxiliary radius records the dimensions still to be filled. -/
private structure Chart {n : ℕ} (m : ℕ) (R : ℝ) (f : P n → ℝ) where
  T : P n → P n
  r : P n → ℝ
  smooth : ∀ x, InBox R x → ContDiffAt ℝ ∞ T x
  radial : ∀ x, InBox R x → ContDiffAt ℝ ∞ r x
  positive : ∀ x, InBox R x → 0 < r x
  sphere : ∀ x, InBox R x → r x ^ 2 + ∑ i, T x i ^ 2 = 1
  increasing : ∀ x, InBox R x → ∀ i, 0 < diag T x i
  jac : ∀ x, InBox R x →
    W m * r x ^ m * (∏ i, diag T x i) * mass R f = W (n + m) * f x

private lemma jac_step (n m : ℕ) (r w a b d z : ℝ) (hw : 0 < w) (ha : 0 < a)
    (h : W (m + 1) * r ^ (m + 1) * d * z = W (n + (m + 1)) * a) :
    W m * (r * w) ^ m * (r * ((w ^ m)⁻¹ * (factor m / a * b)) * d) * z =
      W (n + 1 + m) * b := by
  rw [Nat.add_assoc n 1 m, Nat.add_comm 1 m]
  calc
    _ = W (m + 1) * r ^ (m + 1) * d * z * b / a := by
      rw [W_succ, mul_pow, pow_succ]
      rw [div_eq_mul_inv, div_eq_mul_inv]
      linear_combination
        (W m * r ^ m * r * factor m * a⁻¹ * b * d * z) *
          (mul_inv_cancel₀ (pow_pos hw m).ne')
    _ = _ := by
      rw [h, mul_right_comm, mul_div_cancel_right₀ _ ha.ne']

private lemma extend {n m : ℕ} {R : ℝ} (hR : 0 < R) {f : P (n + 1) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : ∀ x, 0 < f x) (C : Chart (m + 1) R (marginal R f)) :
    Nonempty (Chart m R f) := by
  let s := quantile m ∘ cdf m R f
  let r := fun x => C.r (rest x)
  have hs (x) (hx : InBox R x) : s x ∈ Ioo (-1 : ℝ) 1 :=
    (quantile_spec m (cdf_mem m hR hf hp hx)).1
  have hd (x) (hx : InBox R x) : ContDiffAt ℝ ∞ s x :=
    (quantile_smooth m (cdf_mem m hR hf hp hx)).comp x (cdf_smooth m hR hf hp).contDiffAt
  have hr (x : P (n + 1)) (hx : InBox R x) : InBox R (rest x) := fun i => hx i.succ
  have hrd (x) (hx : InBox R x) : ContDiffAt ℝ ∞ r x :=
    (C.radial _ (hr x hx)).comp x (rest_smooth n).contDiffAt
  refine ⟨⟨liftField C.T C.r s, fun x => r x * width (s x), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x hx
    exact (join_smooth n).contDiffAt.comp x
      (((C.smooth _ (hr x hx)).comp x (rest_smooth n).contDiffAt).prodMk
        ((hrd x hx).mul (hd x hx)))
  · intro x hx
    have hsq := (contDiffAt_const (c := (1 : ℝ))).sub ((hd x hx).pow 2)
    exact (hrd x hx).mul (hsq.sqrt (inside (hs x hx)).ne')
  · intro x hx
    exact mul_pos (C.positive _ (hr x hx)) (Real.sqrt_pos.2 (inside (hs x hx)))
  · intro x hx
    rw [Fin.sum_univ_succ, mul_pow, show width (s x) ^ 2 = 1 - s x ^ 2 from
      Real.sq_sqrt (inside (hs x hx)).le]
    simp only [liftField, join_zero, join_succ, r]
    linear_combination C.sphere (rest x) (hr x hx)
  · intro x hx i
    cases i using Fin.cases with
    | zero =>
      unfold s
      rw [diag_zero m hR hf hp _ _ hx]
      exact mul_pos (C.positive _ (hr x hx)) (mul_pos (inv_pos.mpr (slice_pos m (hs x hx)))
        (mul_pos (div_pos (factor_pos m) (marg_pos hR hf hp _)) (hp x)))
    | succ i =>
      rw [diag_succ]
      exact C.increasing _ (hr x hx) i
  · intro x hx
    unfold s
    rw [Fin.prod_univ_succ, diag_zero m hR hf hp _ _ hx, mass_marg hR hf]
    simp only [diag_succ]
    exact jac_step n m (r x) (width (s x)) (marginal R f (rest x)) (f x)
      (∏ i, diag C.T (rest x) i) (mass R (marginal R f))
      (Real.sqrt_pos.2 (inside (hs x hx))) (marg_pos hR hf hp _) (C.jac _ (hr x hx))

private lemma transport (n m : ℕ) {R : ℝ} (hR : 0 < R) (f : P n → ℝ)
    (hf : ContDiff ℝ ∞ f) (hp : ∀ x, 0 < f x) :
    0 < mass R f ∧ Nonempty (Chart m R f) := by
  induction n generalizing m with
  | zero =>
    refine ⟨(hp 0).trans_eq (mass_zero R f 0).symm, ⟨⟨fun _ => 0, fun _ => 1,
      fun _ _ => contDiffAt_const, fun _ _ => contDiffAt_const, fun _ _ => one_pos,
      fun _ _ => by simp, fun _ _ i => Fin.elim0 i, ?_⟩⟩⟩
    intro x _
    simp [mass_zero R f x]
  | succ n ih =>
    obtain ⟨hz, ⟨C⟩⟩ := ih (m + 1) (marginal R f) (marg_smooth hR hf) (marg_pos hR hf hp)
    exact ⟨hz.trans_eq (mass_marg hR hf).symm, extend hR hf hp C⟩

private lemma amgm {n : ℕ} (hn : 0 < n) (d : Fin n → ℝ) (hd : ∀ i, 0 < d i)
    (q : ℝ) (hq : 0 ≤ q) (hl : q ≤ ∏ i, d i) :
    (n : ℝ) * q ^ ((n : ℝ)⁻¹) ≤ ∑ i, d i := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ => 1) d
    (fun _ _ => zero_le_one) (by simpa using hnr) (fun i _ => (hd i).le)
  simp only [Real.rpow_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  rw [mul_comm, ← le_div_iff₀ hnr]
  exact (Real.rpow_le_rpow hq hl (inv_nonneg.mpr hnr.le)).trans h

private lemma chart_bound {n : ℕ} (hn : 0 < n) {R B : ℝ} {f : P n → ℝ}
    (C : Chart 0 R f) (hz : 0 < mass R f) (hb : mass R f ≤ B)
    {x : P n} (hx : InBox R x) (hf : 1 ≤ f x) :
    (n : ℝ) * (W n / B) ^ ((n : ℝ)⁻¹) ≤ ∑ i, diag C.T x i := by
  have h := C.jac x hx
  simp only [W_zero, pow_zero, one_mul, Nat.add_zero] at h
  apply amgm hn _ (C.increasing x hx) _ (div_nonneg (W_pos n).le (hz.le.trans hb))
  rw [div_le_iff₀ (hz.trans_le hb)]
  calc
    W n ≤ W n * f x := le_mul_of_one_le_right (W_pos n).le hf
    _ = _ := h.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (Finset.prod_nonneg fun i _ =>
      (C.increasing x hx i).le)

private def coords {n : ℕ} (x : E n) : P n := fun i => x i

private lemma coords_smooth (n : ℕ) : ContDiff ℝ ∞ (@coords n) :=
  contDiff_pi.mpr fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma in_box {n : ℕ} {R : ℝ} {x : E n} (hx : x ∈ ball 0 R) :
    InBox R (coords x) := by
  intro i
  have h := (PiLp.norm_apply_le x i).trans_lt (mem_ball_zero_iff.mp hx)
  rw [Real.norm_eq_abs, abs_lt] at h
  exact h

private def euclid {n : ℕ} (T : P n → P n) (x : E n) : E n :=
  WithLp.toLp 2 (T (coords x))

private def divergence {n : ℕ} (X : E n → E n) (x : E n) :=
  ∑ i, coordinateDerivative i (fun y => X y i) x

private lemma div_cont {n : ℕ} {X : E n → E n} (hX : ContDiff ℝ ∞ X) :
    Continuous (divergence X) := by
  unfold divergence
  apply continuous_finsetSum
  intro i _
  have h : ContDiff ℝ ∞ (fun y => X y i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hX
  exact (contDiff_infty_iff_fderiv.mp h).2.continuous.clm_apply continuous_const

private lemma div_diag {n : ℕ} {T : P n → P n} {X : E n → E n} {x : E n}
    (ht : ContDiffAt ℝ ∞ T (coords x)) (he : X =ᶠ[𝓝 x] euclid T) :
    divergence X x = ∑ i, diag T (coords x) i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (fun y => X y i) =ᶠ[𝓝 x] (fun y => T (coords y) i) := by
    filter_upwards [he] with y hy
    rw [hy]
    rfl
  have hd : DifferentiableAt ℝ (fun y => T (coords y) i) x :=
    ((contDiffAt_apply ℝ ℝ i _).comp x (ht.comp x (coords_smooth n).contDiffAt)).differentiableAt
      (by simp)
  rw [coordinateDerivative, h.fderiv_eq, ← hd.lineDeriv_eq_fderiv]
  rfl

private lemma field {n : ℕ} {R a : ℝ} (ha : 0 < a) (haR : a < R)
    {f : P n → ℝ} (C : Chart 0 R f) :
    ∃ X : E n → E n, ContDiff ℝ ∞ X ∧ HasCompactSupport X ∧
      (∀ x, ‖X x‖ ≤ 1) ∧ ∀ x ∈ ball (0 : E n) a,
        divergence X x = ∑ i, diag C.T (coords x) i := by
  obtain ⟨b, hab, hb⟩ := exists_between haR
  let χ : ContDiffBump (0 : E n) := ⟨a, b, ha, hab⟩
  let X : E n → E n := fun x => χ x • euclid C.T x
  have hz (x : E n) (hx : b ≤ dist x 0) : X x = 0 := by
    simp only [X, χ.zero_of_le_dist hx, zero_smul]
  refine ⟨X, contDiff_iff_contDiffAt.mpr ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ ball (0 : E n) R
    · have ht := (C.smooth _ (in_box hx)).comp x (coords_smooth n).contDiffAt
      have hu : ContDiffAt ℝ ∞ (euclid C.T) x :=
        (contDiffAt_piLp 2).mpr ((contDiffAt_pi.mp ht))
      exact (χ.contDiffAt (n := ⊤)).smul hu
    · have h : b < dist x 0 := hb.trans_le (not_lt.mp hx)
      apply (contDiffAt_const (c := (0 : E n))).congr_of_eventuallyEq
      have hd : Tendsto (fun y : E n => dist y 0) (𝓝 x) (𝓝 (dist x 0)) :=
        continuousAt_id.dist continuousAt_const
      filter_upwards [hd.eventually (eventually_gt_nhds h)] with y hy using hz y hy.le
  · exact χ.hasCompactSupport.smul_right (f' := euclid C.T)
  · intro x
    by_cases hx : x ∈ ball (0 : E n) R
    · have hn : ‖euclid C.T x‖ ≤ 1 := by
        rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, one_pow]
        change (∑ i, C.T (coords x) i ^ 2) ≤ 1
        linarith only [C.sphere _ (in_box hx), sq_nonneg (C.r (coords x))]
      change ‖χ x • euclid C.T x‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
      exact mul_le_one₀ χ.le_one (norm_nonneg _) hn
    · rw [hz x (hb.le.trans (not_lt.mp hx)), norm_zero]
      exact zero_le_one
  · intro x hx
    refine div_diag (C.smooth _ (in_box (ball_subset_ball haR.le hx))) ?_
    filter_upwards [χ.eventuallyEq_one_of_mem_ball hx] with y hy
    change χ y = 1 at hy
    simp [X, hy]

private lemma density_one {n : ℕ} {g : MetricTensor n} (hg : ∀ x, g.tensor x = 1)
    (x : E n) : volumeDensity g x = 1 := by
  simp [volumeDensity, hg]

private lemma perimeter_test {n : ℕ} {g : MetricTensor n} (hg : ∀ x, g.tensor x = 1)
    {A : Set (E n)} (hp : perimeter g A < ⊤)
    {X : E n → E n} (hX : ContDiff ℝ ∞ X) (hc : HasCompactSupport X)
    (hn : ∀ x, ‖X x‖ ≤ 1) :
    (∫ x in A, divergence X x) ≤ (perimeter g A).toReal := by
  apply (ENNReal.ofReal_le_iff_le_toReal hp.ne).mp
  apply le_sSup
  refine ⟨X, hX, hc, ?_, ?_⟩
  · intro x
    have he : metricPair g x (X x) (X x) = ‖X x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [metricPair, hg, Matrix.one_apply, sq]
    rw [he]
    simpa using pow_le_pow_left₀ (norm_nonneg _) (hn x) 2
  · simp only [density_one hg, one_mul, divergence]

private lemma estimate {n : ℕ} (hn : 0 < n) {g : MetricTensor n}
    (hg : ∀ x, g.tensor x = 1) {A : Set (E n)} (ha : MeasurableSet A)
    (hp : perimeter g A < ⊤) {a R B : ℝ} (ha' : 0 < a) (haR : a < R)
    (hs : A ⊆ ball 0 a) {K : Set (E n)} (hk : IsCompact K) (hka : K ⊆ A)
    {f : P n → ℝ} (hf : ContDiff ℝ ∞ f) (hf' : ∀ x, 0 < f x)
    (hkf : ∀ x ∈ K, 1 ≤ f (coords x)) (hb : mass R f ≤ B) :
    (volume K).toReal * ((n : ℝ) * (W n / B) ^ ((n : ℝ)⁻¹)) ≤ (perimeter g A).toReal := by
  obtain ⟨hz, ⟨C⟩⟩ := transport n 0 (ha'.trans haR) f hf hf'
  obtain ⟨X, hX, hc, hx, he⟩ := field ha' haR C
  have hi : IntegrableOn (divergence X) A :=
    ((div_cont hX).continuousOn.integrableOn_compact (isCompact_closedBall (0 : E n) a)).mono_set
      (hs.trans ball_subset_closedBall)
  have hm (x : E n) (h : x ∈ A) := in_box (ball_subset_ball haR.le (hs h))
  have hnn : 0 ≤ᵐ[volume.restrict A] divergence X := by
    filter_upwards [ae_restrict_mem ha] with x h
    change 0 ≤ divergence X x
    rw [he x (hs h)]
    exact Finset.sum_nonneg fun i _ => (C.increasing _ (hm x h) i).le
  let L := (n : ℝ) * (W n / B) ^ ((n : ℝ)⁻¹)
  calc
    _ = ∫ _x in K, L := by simp only [setIntegral_const, smul_eq_mul, measureReal_def, L]
    _ ≤ ∫ x in K, divergence X x := by
      refine setIntegral_mono_on (integrableOn_const hk.measure_lt_top.ne)
        (hi.mono_set hka) hk.measurableSet ?_
      intro x h
      rw [he x (hs (hka h))]
      exact chart_bound hn C hz hb (hm x (hka h)) (hkf x h)
    _ ≤ ∫ x in A, divergence X x := setIntegral_mono_set hi hnn
      (Eventually.of_forall fun _ h => hka h)
    _ ≤ _ := perimeter_test hg hp hX hc hx

/- Smooth majorants on compact subsets, with a positive constant background. -/
private lemma separate {n : ℕ} {K U : Set (E n)} (hk : IsCompact K)
    (hu : IsOpen U) (hku : K ⊆ U) :
    ∃ p : E n → ℝ, ContDiff ℝ ∞ p ∧ (∀ x, 0 ≤ p x) ∧ (∀ x ∈ K, p x = 1) ∧
      ∀ x, p x ≤ U.indicator (fun _ => (1 : ℝ)) x := by
  obtain ⟨u, hu', du, bu⟩ := hu.exists_contDiff_support_eq (n := ⊤)
  obtain ⟨v, hv', dv, bv⟩ := hk.isClosed.isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  have h1 (x) : 0 ≤ u x := (bu (mem_range_self x)).1
  have h2 (x) : 0 ≤ v x := (bv (mem_range_self x)).1
  have h3 (x) (hx : x ∈ U) : u x ≠ 0 := by
    change x ∈ Function.support u
    rwa [hu']
  have h4 (x) : 0 < u x + v x := by
    by_cases hx : x ∈ K
    · exact add_pos_of_pos_of_nonneg ((h1 x).lt_of_ne (h3 x (hku hx)).symm) (h2 x)
    · have hm : x ∈ Kᶜ := hx
      have hv : v x ≠ 0 := by
        change x ∈ Function.support v
        rwa [hv']
      exact add_pos_of_nonneg_of_pos (h1 x) ((h2 x).lt_of_ne hv.symm)
  refine ⟨fun x => u x / (u x + v x), du.div (du.add dv) (fun x => (h4 x).ne'),
    fun x => div_nonneg (h1 x) (h4 x).le, ?_, ?_⟩
  · intro x hx
    have hv : v x = 0 := by
      by_contra h
      have hm : x ∈ Function.support v := h
      rw [hv'] at hm
      exact hm hx
    dsimp only
    rw [hv, add_zero, div_self (h3 x (hku hx))]
  · intro x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx, div_le_one (h4 x)]
      exact le_add_of_nonneg_right (h2 x)
    · have hz : u x = 0 := by
        by_contra h
        apply hx
        rw [← hu']
        exact h
      simp [indicator_of_notMem hx, hz]

private lemma source {n : ℕ} {K U : Set (E n)} (hk : IsCompact K)
    (hu : IsOpen U) (hku : K ⊆ U) (huf : volume U ≠ ⊤) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : P n → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, 0 < f x) ∧
      (∀ x ∈ K, 1 ≤ f (coords x)) ∧
      mass R f ≤ (volume U).toReal + volume.real (box n R) * δ := by
  obtain ⟨p, dp, bp, pk, pu⟩ := separate hk hu hku
  let q := fun y : P n => p (WithLp.toLp 2 y)
  have dt : ContDiff ℝ ∞ (fun y : P n => (WithLp.toLp 2 y : E n)) :=
    (contDiff_piLp 2).mpr fun i => contDiff_apply ℝ ℝ i
  have dq : ContDiff ℝ ∞ q := dp.comp dt
  refine ⟨fun y => q y + δ, dq.add contDiff_const,
    fun _ => add_pos_of_nonneg_of_pos (bp _) hδ, ?_, ?_⟩
  · intro x hx
    change 1 ≤ p x + δ
    rw [pk x hx]
    exact le_add_of_nonneg_right hδ.le
  · let F := U.indicator (fun _ => (1 : ℝ))
    have hi : Integrable F :=
      (integrableOn_const (C := (1 : ℝ)) huf).integrable_indicator hu.measurableSet
    have hp := PiLp.volume_preserving_toLp (Fin n)
    have hg := hp.integrable_comp_of_integrable hi
    have hq : IntegrableOn q (box n R) := dq.continuous.integrableOn_Icc
    have hc : IntegrableOn (fun _ => δ) (box n R) :=
      integrableOn_const isCompact_Icc.measure_lt_top.ne
    rw [mass, integral_add hq hc, setIntegral_const, smul_eq_mul]
    refine add_le_add ?_ le_rfl
    calc
      _ ≤ ∫ y in box n R, F (WithLp.toLp 2 y) :=
        integral_mono hq hg.integrableOn (fun y => pu _)
      _ ≤ ∫ y : P n, F (WithLp.toLp 2 y) :=
        setIntegral_le_integral hg (Eventually.of_forall fun y => (bp _).trans (pu _))
      _ = ∫ y, F y := hp.integral_comp (MeasurableEquiv.toLp 2 (P n)).measurableEmbedding _
      _ = _ := by
        unfold F
        rw [integral_indicator_const _ hu.measurableSet, smul_eq_mul, mul_one, measureReal_def]

private lemma real_limit {V S M : ℝ} {n : ℕ} (hv : 0 < V)
    (h : ∀ δ : ℝ, 0 < δ → δ < V →
      (V - δ) * ((n : ℝ) * (W n / (V + δ + M * δ)) ^ ((n : ℝ)⁻¹)) ≤ S) :
    V * ((n : ℝ) * (W n / V) ^ ((n : ℝ)⁻¹)) ≤ S := by
  have ht : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun δ : ℝ => V - δ) (𝓝[>] 0) (𝓝 V) := by
    simpa using (tendsto_const_nhds (x := V)).sub ht
  have h2 : Tendsto (fun δ : ℝ => V + δ + M * δ) (𝓝[>] 0) (𝓝 V) := by
    simpa using ((tendsto_const_nhds (x := V)).add ht).add (ht.const_mul M)
  have h3 := (tendsto_const_nhds (x := W n)).div h2 hv.ne'
  apply le_of_tendsto (h1.mul ((h3.rpow_const (p := (n : ℝ)⁻¹)
    (Or.inl (div_pos (W_pos n) hv).ne')).const_mul (n : ℝ)))
  filter_upwards [self_mem_nhdsWithin, ht (Iio_mem_nhds hv)] with δ hd hd' using h δ hd hd'

private lemma sharp_real {n : ℕ} (hn : 0 < n) {g : MetricTensor n}
    (hg : ∀ x, g.tensor x = 1) {A : Set (E n)} (ha : MeasurableSet A)
    (hb : Bornology.IsBounded A) (hv : 0 < volume A) (hp : perimeter g A < ⊤) :
    (volume A).toReal * ((n : ℝ) * (W n / (volume A).toReal) ^ ((n : ℝ)⁻¹)) ≤
      (perimeter g A).toReal := by
  obtain ⟨a, ha', hs⟩ := hb.subset_ball_lt 0 0
  let R := a + 1
  let V := (volume A).toReal
  have hfin : volume A ≠ ⊤ := hb.measure_lt_top.ne
  have hV : 0 < V := ENNReal.toReal_pos hv.ne' hfin
  apply real_limit (M := volume.real (box n R)) hV
  intro δ hd hd'
  have hlow := (ENNReal.ofReal_lt_iff_lt_toReal (sub_nonneg.mpr hd'.le) hfin).mpr
    (show V - δ < V from sub_lt_self V hd)
  obtain ⟨K, hka, hk, hk'⟩ := ha.exists_lt_isCompact_of_ne_top hfin hlow
  have hkv := (ENNReal.ofReal_lt_iff_lt_toReal (sub_nonneg.mpr hd'.le)
    hk.measure_lt_top.ne).mp hk'
  have hupp := (ENNReal.lt_ofReal_iff_toReal_lt hfin).mpr
    (show V < V + δ from lt_add_of_pos_right V hd)
  obtain ⟨U, hau, hu, hu'⟩ := A.exists_isOpen_lt_of_lt _ hupp
  have huf : volume U ≠ ⊤ := (hu'.trans ENNReal.ofReal_lt_top).ne
  obtain ⟨f, hf, hf', hkf, hm⟩ := source hk hu (hka.trans hau) huf R hd
  have hbound : mass R f ≤ V + δ + volume.real (box n R) * δ :=
    hm.trans (add_le_add (ENNReal.toReal_lt_of_lt_ofReal hu').le le_rfl)
  refine le_trans (mul_le_mul_of_nonneg_right hkv.le ?_)
    (estimate hn hg ha hp ha' (show a < R from lt_add_one a) hs hk hka hf hf' hkf hbound)
  have hw := W_pos n
  have hB := (transport n 0 (ha'.trans (show a < R from lt_add_one a)) f hf hf').1.trans_le hbound
  exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (div_nonneg hw.le hB.le) _)

private lemma raise_power {n : ℕ} (hn : 0 < n) {V S : ℝ} (hv : 0 < V)
    (h : V * ((n : ℝ) * (W n / V) ^ ((n : ℝ)⁻¹)) ≤ S) :
    (n : ℝ) ^ n * W n * V ^ (n - 1) ≤ S ^ n := by
  have hw := div_pos (W_pos n) hv
  have hpow := pow_le_pow_left₀ (mul_nonneg hv.le (mul_nonneg (Nat.cast_nonneg n)
    (Real.rpow_nonneg hw.le _))) h n
  rw [mul_pow, mul_pow, Real.rpow_inv_natCast_pow hw.le hn.ne'] at hpow
  have he : V ^ n = V ^ (n - 1) * V := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [he] at hpow
  calc
    _ = V ^ (n - 1) * V * ((n : ℝ) ^ n * (W n / V)) := by
      rw [div_eq_mul_inv]
      linear_combination -((n : ℝ) ^ n * W n * V ^ (n - 1)) * (mul_inv_cancel₀ hv.ne')
    _ ≤ _ := hpow

private lemma isoperimetric {n : ℕ} (hn : 0 < n) {g : MetricTensor n}
    (hg : ∀ x, g.tensor x = 1) {A : Set (E n)} (ha : MeasurableSet A)
    (hb : Bornology.IsBounded A) (hv : 0 < volume A) (hp : perimeter g A < ⊤) :
    (n : ℝ≥0∞) ^ n * volume (ball (0 : E n) 1) * metricVolume g A ^ (n - 1) ≤
      perimeter g A ^ n := by
  have he : metricVolume g A = volume A := by
    simp only [metricVolume, density_one hg, setLIntegral_const, ENNReal.ofReal_one, one_mul]
  rw [he]
  have ha' : volume A ≠ ⊤ := hb.measure_lt_top.ne
  apply (ENNReal.toReal_le_toReal
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top n))
      measure_ball_ne_top) (ENNReal.pow_ne_top ha')) (ENNReal.pow_ne_top hp.ne)).mp
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast]
  exact raise_power hn (ENNReal.toReal_pos hv.ne' ha') (sharp_real hn hg ha hb hv hp)

end CartanSlices
end

theorem OMA.solution : OMA.R_wp_cartan_hadamard_conjecture_R1_H2_R1.H1 := by
  intro n g hn hg A ha hb hv _ hp
  exact CartanSlices.isoperimetric (lt_of_lt_of_le (by decide : 0 < 5) hn) hg ha hb hv hp
