import OMAReductions.R_lennard_jones_space_ground_state_hcp_R4_H2_R1_H1_R1

-- Credit: @0thomas
noncomputable section
namespace LJPack
open Finset
open Filter Topology
open MeasureTheory Metric
open scoped RealInnerProductSpace
open OMA.S_lennard_jones_space_ground_state_hcp
open OMA.R_lennard_jones_space_ground_state_hcp_R4_H2_R1

/- The lens integral and inversion lemmas below are due to @drdedge.
The last lemma is localized to separation on the specified finite set.
See also the sources credited in the original reduction.
-/
section
open Submodule

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a185564eb0d53f85bde1725f787fd23ba8e02d5c/reductions/lennard-jones-cluster-minimal-pair-distance.R3.lean#L1453 (via LTS Wiki)
/-- Align the axis of the two balls with the first coordinate by a
linear isometry. The remaining two coordinates carry plane volume. -/
theorem axis (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ f : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3),
      MeasurePreserving f ∧ ∀ t w,
        dist (f (t,w)) x ^ 2 = (t-‖x‖)^2 + ‖w‖^2 ∧
        dist (f (t,w)) 0 ^ 2 = t^2 + ‖w‖^2 := by
  let U := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))
  have hr : Module.finrank ℝ U = 3 := by
    unfold U
    rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, Module.finrank_prod,
      finrank_euclideanSpace_fin, Module.finrank_self]
  let e := ((stdOrthonormalBasis ℝ U).reindex (finCongr hr)).repr
  let p : U := WithLp.toLp 2 (‖x‖, (0 : EuclideanSpace ℝ (Fin 2)))
  have he : ‖e p‖ = ‖x‖ := by
    rw [e.norm_map]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [p]
  let g := e.trans (reflection (ℝ ∙ (e p - x))ᗮ)
  have hg : g p = x := reflection_sub he
  refine ⟨fun z => g (WithLp.toLp 2 z), g.measurePreserving.comp
    (WithLp.volume_preserving_toLp ℝ (EuclideanSpace ℝ (Fin 2))), ?_⟩
  intro t w
  constructor
  · conv_lhs => rw [← hg]
    rw [g.isometry.dist_eq, WithLp.prod_dist_eq_of_L2, Real.sq_sqrt (by positivity)]
    simp [p, Real.dist_eq, sq_abs]
  · rw [dist_zero_right, g.norm_map, WithLp.prod_norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs]

end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a185564eb0d53f85bde1725f787fd23ba8e02d5c/reductions/lennard-jones-cluster-minimal-pair-distance.R3.lean#L1484 (via LTS Wiki)
theorem fubini (s : Set (ℝ × EuclideanSpace ℝ (Fin 2))) (hs : MeasurableSet s)
    (hf : volume s ≠ ⊤) :
    let A := fun t : ℝ => volume.real ((fun w => (t,w)) ⁻¹' s)
    Integrable A ∧ volume.real s = ∫ t, A t := by
  intro A
  let g : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := s.indicator 1
  have hi : Integrable g := integrable_indicator_iff hs |>.mpr (integrableOn_const hf)
  have ha : A = fun t => ∫ w, g (t,w) := by
    funext t
    have hm : MeasurableSet ((fun w => (t,w)) ⁻¹' s) := hs.preimage (by fun_prop)
    unfold A
    rw [← integral_indicator_one hm]
    rfl
  rw [ha]
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [← integral_indicator_one hs]
  exact integral_prod g hi

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a185564eb0d53f85bde1725f787fd23ba8e02d5c/reductions/lennard-jones-cluster-minimal-pair-distance.R3.lean#L1502 (via LTS Wiki)
theorem disk_integral (a d l r : ℝ) :
    ∫ t in l..r, Real.pi * (a^2-(t-d)^2) =
      Real.pi * ((r-l)*a^2 - ((r-d)^3-(l-d)^3)/3) := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t : ℝ => (t-d)^2).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_comp_sub_right (fun t => t^2) d,
    integral_pow]
  norm_num

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a185564eb0d53f85bde1725f787fd23ba8e02d5c/reductions/lennard-jones-cluster-minimal-pair-distance.R3.lean#L1514 (via LTS Wiki)
/-- Split at the common plane of the two spheres. Integrate the
smaller circular section on each of the two resulting intervals. -/
theorem lens_integral {R a d : ℝ} (hR : a < R)
    (h1 : R-a < d) (h2 : d < R+a) (g : ℝ → ℝ) (hi : Integrable g)
    (hn : ∀ t, 0 ≤ g t) (h : ∀ t c, c ≤ a^2-(t-d)^2 → c ≤ R^2-t^2 → Real.pi*c ≤ g t) :
    (R+a-d)^2 * (d^2+2*d*(R+a)-3*(R-a)^2) / (2*d) ≤
      6 / Real.pi * ∫ t, g t := by
  let m := (d^2+R^2-a^2)/(2*d)
  have hd : 0 < d := (sub_pos.mpr hR).trans h1
  have hm : 2*d*m = d^2+R^2-a^2 := mul_div_cancel₀ _ (by positivity)
  have hl : d-a ≤ m := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*d)
    rw [hm]
    linarith only [sq_le_sq' (by linarith : -R ≤ d-a) (by linarith : d-a ≤ R)]
  have hr : m ≤ R := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*d)
    rw [hm]
    linarith only [sq_le_sq' (by linarith : -a ≤ d-R) (by linarith : d-R ≤ a)]
  have ha' : ∫ t in (d-a)..m, Real.pi*(a^2-(t-d)^2) ≤ ∫ t in (d-a)..m, g t := by
    apply intervalIntegral.integral_mono_on hl (Continuous.intervalIntegrable (by fun_prop) _ _)
      hi.intervalIntegrable
    intro t ht
    apply h t _ le_rfl
    linarith only [hm, mul_le_mul_of_nonneg_left ht.2 hd.le]
  have hR' : ∫ t in m..R, Real.pi*(R^2-(t-0)^2) ≤ ∫ t in m..R, g t := by
    apply intervalIntegral.integral_mono_on hr (Continuous.intervalIntegrable (by fun_prop) _ _)
      hi.intervalIntegrable
    intro t ht
    rw [sub_zero]
    apply h t _ _ le_rfl
    linarith only [hm, mul_le_mul_of_nonneg_left ht.1 hd.le]
  have hs := add_le_add ha' hR'
  rw [intervalIntegral.integral_add_adjacent_intervals hi.intervalIntegrable hi.intervalIntegrable,
    intervalIntegral.integral_of_le (hl.trans hr), disk_integral, disk_integral] at hs
  have hp := Real.pi_pos
  apply le_trans _ (mul_le_mul_of_nonneg_left (hs.trans
    (setIntegral_le_integral hi (Filter.Eventually.of_forall hn))) (by positivity : 0 ≤ 6 / Real.pi))
  apply le_of_eq
  unfold m
  field_simp
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a185564eb0d53f85bde1725f787fd23ba8e02d5c/reductions/lennard-jones-cluster-minimal-pair-distance.R3.lean#L1554 (via LTS Wiki)
theorem disk_lower (T : Set (EuclideanSpace ℝ (Fin 2))) (hf : volume T ≠ ⊤)
    (c : ℝ) (h : ∀ w, ‖w‖^2 < c → w ∈ T) : Real.pi*c ≤ volume.real T := by
  rcases le_or_gt c 0 with hc | hc
  · exact (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hc).trans measureReal_nonneg
  have hs : ball 0 (Real.sqrt c) ⊆ T := by
    intro w hw
    rw [mem_ball, dist_zero_right, Real.lt_sqrt (norm_nonneg _)] at hw
    exact h w hw
  apply le_trans _ (measureReal_mono hs hf)
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt hc.le,
    ENNReal.toReal_ofReal Real.pi_pos.le, mul_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a185564eb0d53f85bde1725f787fd23ba8e02d5c/reductions/lennard-jones-cluster-minimal-pair-distance.R3.lean#L1569 (via LTS Wiki)
/-- The lower bound side of the usual volume formula for the
intersection of two overlapping balls in three dimensions. -/
theorem lens :
  ∀ (x : EuclideanSpace ℝ (Fin 3)) (R a : ℝ), 0 < a → a < R →
    R - a < ‖x‖ → ‖x‖ < R + a →
    (R + a - ‖x‖)^2 * (‖x‖^2 + 2*‖x‖*(R+a) - 3*(R-a)^2) / (2*‖x‖) ≤
      6 / Real.pi * volume.real (ball x a ∩ ball 0 R) := by
  intro x R a ha hR h1 h2
  obtain ⟨f,hf,hd⟩ := axis x
  let S := ball x a ∩ ball 0 R
  let s := f ⁻¹' S
  let T := fun t : ℝ => (fun w => (t,w)) ⁻¹' s
  have hm : MeasurableSet S := measurableSet_ball.inter measurableSet_ball
  have hs : volume s ≠ ⊤ :=
    (hf.measure_preimage hm.nullMeasurableSet).trans_ne
      (measure_ne_top_of_subset Set.inter_subset_left measure_ball_ne_top)
  have hv := fubini s (hm.preimage hf.measurable) hs
  have hp := ha.trans hR
  rw [← hf.measureReal_preimage hm.nullMeasurableSet, hv.2]
  apply lens_integral hR h1 h2 _ hv.1 (fun _ => measureReal_nonneg)
  intro t c hc hc'
  have ht : volume (T t) ≠ ⊤ := by
    apply measure_ne_top_of_subset _ (measure_ball_ne_top (x := 0) (r := R))
    intro w hw
    have h : dist (f (t,w)) 0 < R := hw.2
    rw [mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) hp.le]
    have hsq := (sq_lt_sq₀ dist_nonneg hp.le).mpr h
    rw [(hd t w).2] at hsq
    exact (le_add_of_nonneg_left (sq_nonneg t)).trans_lt hsq
  apply disk_lower _ ht
  intro w hw
  change f (t,w) ∈ S
  constructor
  · rw [mem_ball, ← sq_lt_sq₀ dist_nonneg ha.le, (hd t w).1]
    linarith only [hc, hw]
  · rw [mem_ball, ← sq_lt_sq₀ dist_nonneg hp.le, (hd t w).2]
    linarith only [hc', hw]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a185564eb0d53f85bde1725f787fd23ba8e02d5c/reductions/lennard-jones-cluster-minimal-pair-distance.R3.lean#L1666 (via LTS Wiki)
/-- With volume measured in half-unit balls, the volume of a ball
of radius r is 8r³. -/
theorem ball_vol (x : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) :
    6 / Real.pi * volume.real (ball x r) = 8*r^3 := by
  have hp := Real.pi_pos
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal (by positivity)]
  field_simp
  norm_num

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a185564eb0d53f85bde1725f787fd23ba8e02d5c/reductions/lennard-jones-cluster-minimal-pair-distance.R3.lean#L1675 (via LTS Wiki)
/-- Inversion takes disjoint half-unit balls to disjoint balls. -/
theorem inverted_disjoint (x y : EuclideanSpace ℝ (Fin 3)) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hx : u*(‖x‖^2-1/4) = 1) (hy : v*(‖y‖^2-1/4) = 1)
    (h : 1 ≤ dist x y) : Disjoint (ball (u • x) (u/2)) (ball (v • y) (v/2)) := by
  apply ball_disjoint_ball
  apply (sq_le_sq₀ (by positivity) dist_nonneg).mp
  have h2 : 1 ≤ dist x y ^ 2 := one_le_pow₀ h
  rw [dist_eq_norm, norm_sub_sq_real] at h2
  rw [dist_eq_norm, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hu, abs_of_pos hv]
  linear_combination u*v*h2 - (u-v)*hx + (u-v)*hy

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a185564eb0d53f85bde1725f787fd23ba8e02d5c/reductions/lennard-jones-cluster-minimal-pair-distance.R3.lean#L1686 (via LTS Wiki)
theorem inverted_extent {r : ℝ} (hr : 1 ≤ r) :
    let u := (r^2-1/4)⁻¹
    u/2 + u*r = (r-1/2)⁻¹ := by
  intro u
  have hp : 0 < r^2-1/4 := by linarith only [one_le_pow₀ hr (n := 2)]
  have ha : 0 < r-1/2 := by linarith
  unfold u
  generalize ht : r^2-1/4 = t at hp ⊢
  generalize hs : r-1/2 = s at ha ⊢
  field_simp
  subst t s
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a185564eb0d53f85bde1725f787fd23ba8e02d5c/reductions/lennard-jones-cluster-minimal-pair-distance.R3.lean#L1701 (via LTS Wiki)
/-- When a whole inverted ball lies inside the cutoff, its normalized
volume dominates the inverse sixth power directly. -/
theorem whole_ball (x : EuclideanSpace ℝ (Fin 3)) (hr : 1 ≤ ‖x‖)
    {R : ℝ} (hR : (‖x‖-1/2)⁻¹ ≤ R) :
    let u := (‖x‖^2-1/4)⁻¹
    (‖x‖^6)⁻¹ ≤ 6 / Real.pi * volume.real (ball (u • x) (u/2) ∩ ball 0 R) := by
  intro u
  have hp : 0 < ‖x‖^2-1/4 := by linarith only [one_le_pow₀ hr (n := 2)]
  have hu : 0 < u := inv_pos.mpr hp
  have hsub : ball (u • x) (u/2) ⊆ ball 0 R := by
    apply ball_subset_ball'
    rwa [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hu, inverted_extent hr]
  rw [Set.inter_eq_self_of_subset_left hsub, ball_vol _ (by positivity)]
  have ht : (‖x‖^2)⁻¹ ≤ u := inv_anti₀ hp (by linarith)
  have h3 := pow_le_pow_left₀ (by positivity) ht 3
  rw [inv_pow, ← pow_mul] at h3
  exact h3.trans_eq (by ring)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a185564eb0d53f85bde1725f787fd23ba8e02d5c/reductions/lennard-jones-cluster-minimal-pair-distance.R3.lean#L1756 (via LTS Wiki)
theorem inverted_budget {N : ℕ}
    (s : Finset (Fin N)) (y : Fin N → EuclideanSpace ℝ (Fin 3))
    (hr : ∀ i ∈ s, 1 ≤ ‖y i‖)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ dist (y i) (y j)) {R : ℝ} (hR : 0 < R) :
    let u := fun i => (‖y i‖^2-1/4)⁻¹
    let B := fun i => ball (u i • y i) (u i/2) ∩ ball 0 R
    (∑ i ∈ s, 6 / Real.pi * volume.real (B i)) ≤ 8*R^3 := by
  intro u B
  have ht (i) (hi : i ∈ s) : 0 < ‖y i‖^2-1/4 := by
    linarith only [one_le_pow₀ (hr i hi) (n := 2)]
  have hd : (↑s : Set (Fin N)).PairwiseDisjoint B := by
    intro i hi j hj hij
    apply Set.disjoint_of_subset Set.inter_subset_left Set.inter_subset_left
    exact inverted_disjoint (y i) (y j) (inv_pos.mpr (ht i hi)) (inv_pos.mpr (ht j hj))
      (inv_mul_cancel₀ (ht i hi).ne') (inv_mul_cancel₀ (ht j hj).ne') (hsep i hi j hj hij)
  have hs : (⋃ i ∈ s, B i) ⊆ ball 0 R :=
    Set.iUnion_subset fun _ => Set.iUnion_subset fun _ => Set.inter_subset_right
  have hv : (∑ i ∈ s, volume.real (B i)) ≤ volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) R) := by
    rw [← measureReal_biUnion_finset hd (fun _ _ => measurableSet_ball.inter measurableSet_ball)
      (fun _ _ => measure_ne_top_of_subset Set.inter_subset_right measure_ball_ne_top)]
    exact measureReal_mono hs measure_ball_ne_top
  rw [← Finset.mul_sum, ← ball_vol (0 : EuclideanSpace ℝ (Fin 3)) hR]
  exact mul_le_mul_of_nonneg_left hv (by positivity)

/-- The numerators of the clipped lens and the cleared comparison. -/
def factor (R r : ℝ) :=
  (2*R*r+R-2)^2 * (3*R^2+6*R^2*r-12*R^2*r^2-24*R^2*r^3 +
    12*R+32*R*r+16*R*r^2+12+8*r)

def cp (q R r : ℝ) := 8*(2*r+1)^3*(1-q*r^6) + q*r^11*factor R r

def Valid (q R : ℝ) := ∀ r : ℝ, 1 ≤ r → r < 1/2 + 1/R → 0 ≤ cp q R r

/-- Two Bernstein intervals, with the variable moved to the nonnegative ray.
    Both identities reduce to polynomial normalization over the rationals. -/
lemma intervals {q R : ℝ} (m : ℝ)
    (base : 0 ≤ cp q R 1)
    (left : ∀ z : ℝ, 0 ≤ z → 0 ≤ cp q R ((m+z)/(1+z)))
    (right : ∀ z : ℝ, 0 ≤ z → 0 ≤ cp q R ((m+(1/2+1/R)*z)/(1+z))) :
    Valid q R := by
  intro r hr hr'
  rcases hr.eq_or_lt with he|h
  · rwa [← he]
  rcases le_total r m with hmr | hmr
  · let z := (m-r)/(r-1)
    have hz : 0 ≤ z := div_nonneg (by linarith) (by linarith)
    have he : r = (m+z)/(1+z) := by
      rw [eq_div_iff (by positivity)]
      have ht : z*(r-1) = m-r := div_mul_cancel₀ _ (by linarith)
      linear_combination ht
    rw [he]
    exact left _ hz
  · let b := 1/2 + 1/R
    let z := (r-m)/(b-r)
    have hz : 0 ≤ z := div_nonneg (by linarith) (sub_nonneg.mpr hr'.le)
    have he : r = (m+b*z)/(1+z) := by
      rw [eq_div_iff (by positivity)]
      have ht : z*(b-r) = r-m := div_mul_cancel₀ _ (sub_pos.mpr hr').ne'
      linear_combination -ht
    rw [he]
    exact right _ hz

def clipped (R : ℝ) (x : E3) : ℝ :=
  let u := (‖x‖^2-1/4)⁻¹
  6 / Real.pi * volume.real (ball (u • x) (u/2) ∩ ball 0 R)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a185564eb0d53f85bde1725f787fd23ba8e02d5c/reductions/lennard-jones-cluster-minimal-pair-distance.R3.lean#L1718-L1754 (via LTS Wiki)
/-- The general lens formula in the overlapping regime. -/
lemma clip_lower {R : ℝ} (hR : 2/3 < R) (x : E3) (hr : 1 ≤ ‖x‖)
    (hs : ‖x‖ < 1/2 + 1/R) :
    factor R ‖x‖ / (8*‖x‖*(2*‖x‖+1)^3) ≤ clipped R x := by
  let u := (‖x‖^2-1/4)⁻¹
  have hr2 : 1 ≤ ‖x‖^2 := one_le_pow₀ hr
  have hp : 0 < ‖x‖^2-1/4 := by linarith only [hr2]
  have hu : 0 < u := inv_pos.mpr hp
  have hRp : 0 < R := by linarith only [hR]
  have ht : 0 < ‖x‖ := by linarith only [hr]
  have he : ‖u • x‖ = u*‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hu]
  have ha : u/2 < R := by
    have hu' : u ≤ (3/4:ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith only [hr2])
    norm_num at hu'
    linarith only [hu',hR]
  have h1 : R - u/2 < ‖u • x‖ := by
    rw [he, sub_lt_iff_lt_add', inverted_extent hr]
    exact (lt_inv_comm₀ hRp (by linarith only [hr])).mpr (by rw [one_div R] at hs; linarith)
  have h2 : ‖u • x‖ < R + u/2 := by
    have hdiff : u*‖x‖ - u/2 = (‖x‖+1/2)⁻¹ := by
      unfold u
      generalize hl : ‖x‖^2-1/4 = l at hp ⊢
      field_simp
      subst l
      ring
    rw [he, ← sub_lt_iff_lt_add, hdiff]
    have hlt : (‖x‖+1/2)⁻¹ ≤ ((3:ℝ)/2)⁻¹ :=
      inv_anti₀ (by norm_num) (by linarith only [hr])
    norm_num at hlt
    exact hlt.trans_lt hR
  have h := lens (u • x) R (u/2) (by positivity) ha h1 h2
  rw [he] at h
  apply le_trans _ h
  apply le_of_eq
  unfold factor u
  generalize hl : ‖x‖^2-1/4 = l at hp ⊢
  field_simp
  subst l
  ring

def score (q : ℝ) (x : E3) := q * (‖x‖^6)⁻¹ - (‖x‖^12)⁻¹

lemma clip_comparison {q R : ℝ} (hq : 0 ≤ q) (hR : 2/3 < R) (hc : Valid q R)
    (x : E3) (hr : 1 ≤ ‖x‖) : score q x ≤ q * clipped R x := by
  have hr' : 0 < ‖x‖ := by linarith
  rcases le_or_gt (1/2+1/R) ‖x‖ with hf | hs
  · apply (sub_le_self _ (by positivity : 0 ≤ (‖x‖^12)⁻¹)).trans
    apply mul_le_mul_of_nonneg_left _ hq
    apply whole_ball x hr
    exact (inv_le_comm₀ (by linarith) (by linarith)).mpr (by rw [one_div R] at hf; linarith)
  apply le_trans _ (mul_le_mul_of_nonneg_left (clip_lower hR x hr hs) hq)
  have h := hc _ hr hs
  unfold cp at h
  unfold score
  field_simp
  linear_combination h

def used (R : ℝ) := (3*R-2)^2*(20+60*R-27*R^2)/216

lemma used_lower {R : ℝ} (hR : 2/3 < R) (hR' : R ≤ 1) (x : E3) (hr : ‖x‖ = 1) :
    used R ≤ clipped R x := by
  have hs : 1 ≤ R⁻¹ := one_le_inv₀ (by linarith) |>.mpr hR'
  apply le_trans _ (clip_lower hR x hr.ge (by rw [one_div R]; linarith))
  rw [hr]
  exact le_of_eq (by unfold factor used; ring)

/-- A row of rescaled radial vectors, with the centre omitted. -/
def Spaced {N : ℕ} (T : Finset (Fin N)) (y : Fin N → E3) : Prop :=
  (∀ i ∈ T, 1 ≤ ‖y i‖) ∧ (∀ i ∈ T, ∀ j ∈ T, i ≠ j → 1 ≤ dist (y i) (y j))

lemma budget_bound {N : ℕ} {T : Finset (Fin N)} {y : Fin N → E3} (hy : Spaced T y)
    {q R : ℝ} (hq : 0 ≤ q) (hR : 2/3 < R) (hc : Valid q R) :
    (∑ i ∈ T, score q (y i)) ≤ q*(8*R^3) := by
  apply le_trans (sum_le_sum (fun i hi => clip_comparison hq hR hc _ (hy.1 i hi)))
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (inverted_budget T y hy.1 hy.2 (by linarith)) hq

/-- At one contact the inverted ball already occupies part of the budget.
    Its binding contribution is known exactly. -/
lemma knot {N : ℕ} {T : Finset (Fin N)} {y : Fin N → E3} (hy : Spaced T y)
    {j : Fin N} (hj : j ∈ T) (he : ‖y j‖ = 1)
    {q R : ℝ} (hq : 0 ≤ q) (hR : 2/3 < R) (hR' : R ≤ 1) (hc : Valid q R) :
    (∑ i ∈ T, score q (y i)) ≤ q*(8*R^3+1-used R)-1 := by
  have hb : (∑ i ∈ T, clipped R (y i)) ≤ 8*R^3 :=
    inverted_budget T y hy.1 hy.2 (by linarith)
  have hc' : (∑ i ∈ T.erase j, score q (y i)) ≤ q * ∑ i ∈ T.erase j, clipped R (y i) := by
    rw [mul_sum]
    exact sum_le_sum (fun i hi => clip_comparison hq hR hc _ (hy.1 i (mem_erase.mp hi).2))
  rw [← sum_erase_add _ _ hj] at hb ⊢
  have hs : score q (y j) = q-1 := by simp [score,he]
  linarith only [hs,hc',mul_le_mul_of_nonneg_left hb hq,
    mul_le_mul_of_nonneg_left (used_lower hR hR' _ he) hq]

def gain (x y : E3) : ℝ := 2*(dist x y^6)⁻¹ - (dist x y^12)⁻¹
lemma gain_self (x : E3) : gain x x = 0 := by simp [gain]
lemma gain_comm (x y : E3) : gain x y = gain y x := by unfold gain; rw [dist_comm]

def Sep {N : ℕ} (T : Finset (Fin N)) (x : Fin N → E3) (d : ℝ) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, i ≠ j → d ≤ dist (x i) (x j)

def row {N : ℕ} (T : Finset (Fin N)) (x : Fin N → E3) (i : Fin N) :=
  ∑ j ∈ T, gain (x i) (x j)

def scaled {N : ℕ} (x : Fin N → E3) (i : Fin N) (d : ℝ) (j : Fin N) :=
  d⁻¹ • (x j-x i)

lemma norm_scaled {N : ℕ} (x : Fin N → E3) (i j : Fin N) {d : ℝ} (hd : 0 < d) :
    ‖scaled x i d j‖ = dist (x i) (x j) / d := by
  rw [scaled,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < d⁻¹),
    dist_comm,dist_eq_norm,div_eq_inv_mul]

lemma scaled_spaced {N : ℕ} {T : Finset (Fin N)} {x : Fin N → E3}
    {d : ℝ} (hd : 0 < d) (hs : Sep T x d) {i : Fin N} (hi : i ∈ T) :
    Spaced (T.erase i) (scaled x i d) := by
  constructor
  · intro j hj
    obtain ⟨hne,hj'⟩ := mem_erase.mp hj
    rw [norm_scaled _ _ _ hd,le_div_iff₀ hd,one_mul]
    exact hs i hi j hj' hne.symm
  · intro j hj k hk hne
    rw [scaled,scaled,dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,
      norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < d⁻¹),
      ← dist_eq_norm,← div_eq_inv_mul,le_div_iff₀ hd,one_mul]
    exact hs j (mem_erase.mp hj).2 k (mem_erase.mp hk).2 hne

lemma row_scaled {N : ℕ} {T : Finset (Fin N)} (x : Fin N → E3)
    {i : Fin N} (hi : i ∈ T) {d : ℝ} (hd : 0 < d) :
    row T x i * d^12 = ∑ j ∈ T.erase i, score (2*d^6) (scaled x i d j) := by
  unfold row
  rw [← sum_erase_add _ _ hi,gain_self,add_zero,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [score,norm_scaled _ _ _ hd,gain,div_pow,div_pow,inv_div,inv_div]
  simp only [div_eq_mul_inv]
  ring

lemma least_pair {ι : Type} [DecidableEq ι] (f : ι → ι → ℝ)
    {T : Finset ι} {a b : ι} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) :
    ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧ ∀ u ∈ T, ∀ v ∈ T, u ≠ v → f i j ≤ f u v := by
  let D := (T ×ˢ T).filter (fun p => p.1 ≠ p.2)
  have memD {i j : ι} (hi : i ∈ T) (hj : j ∈ T) (hn : i ≠ j) : (i,j) ∈ D :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,hn⟩
  obtain ⟨⟨i,j⟩,hij,hm⟩ := D.exists_min_image (fun p => f p.1 p.2) ⟨(a,b),memD ha hb hab⟩
  obtain ⟨hp,hn⟩ := mem_filter.mp hij
  have hh : i ∈ T ∧ j ∈ T := mem_product.mp hp
  exact ⟨i,hh.1,j,hh.2,hn,fun u hu v hv hne => hm (u,v) (memD hu hv hne)⟩

lemma close_pair {N : ℕ} {T : Finset (Fin N)} {x : Fin N → E3}
    {d : ℝ} (hall : ¬ Sep T x d) :
    ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧ dist (x i) (x j) < d ∧ Sep T x (dist (x i) (x j)) := by
  unfold Sep at hall
  push Not at hall
  obtain ⟨a,ha,b,hb,hab,hl⟩ := hall
  obtain ⟨i,hi,j,hj,hn,hm⟩ := least_pair (fun u v => dist (x u) (x v)) ha hb hab
  exact ⟨i,hi,j,hj,hn,(hm a ha b hb hab).trans_lt hl,hm⟩

set_option maxHeartbeats 1500000 in
lemma check5 : Valid 0.2456 0.767 := by
  apply intervals 1.4113
  · norm_num [cp,factor]
  all_goals
    intro z hz
    unfold cp factor
    norm_num
    field_simp
    ring_nf
    positivity

lemma close_score {N : ℕ} {T : Finset (Fin N)} {y : Fin N → E3} (hy : Spaced T y)
    {j : Fin N} (hj : j ∈ T) (he : ‖y j‖ = 1) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 0.2456) :
    (∑ i ∈ T, score q (y i)) ≤ 8.5/4*q^2 := by
  have hh : (∑ i ∈ T, score 0.2456 (y i)) ≤ 0.127 :=
    (knot hy hj he (by norm_num) (by norm_num) (by norm_num) check5).trans (by norm_num [used])
  have hy' : 1 ≤ ∑ i ∈ T, (‖y i‖^12)⁻¹ := by
    apply le_trans _ (single_le_sum (f := fun i => (‖y i‖^12)⁻¹) (fun _ _ => by positivity) hj)
    simp [he]
  simp only [score,sum_sub_distrib,← mul_sum] at hh ⊢
  have hl := mul_le_mul_of_nonneg_left hh hq
  have hm := mul_le_mul_of_nonneg_left hy' (sub_nonneg.mpr hq')
  linarith only [hl,hm,hq',sq_nonneg (q-0.2456)]

lemma short_row {N : ℕ} {T : Finset (Fin N)} {x : Fin N → E3}
    {i j : Fin N} (hi : i ∈ T) (hj : j ∈ T) (hp : 0 < dist (x i) (x j))
    (hl : dist (x i) (x j) ≤ 0.705) (hs : Sep T x (dist (x i) (x j))) :
    row T x i ≤ 8.5 := by
  have h := scaled_spaced hp hs hi
  have hj' : j ∈ T.erase i := mem_erase.mpr ⟨by rintro rfl; simp at hp,hj⟩
  have he : ‖scaled x i (dist (x i) (x j)) j‖ = 1 := by rw [norm_scaled _ _ _ hp,div_self hp.ne']
  have hu : 2*dist (x i) (x j)^6 ≤ 0.2456 := by
    linarith only [pow_le_pow_left₀ hp.le hl 6]
  apply le_of_mul_le_mul_right _ (pow_pos hp 12)
  rw [row_scaled x hi hp]
  exact (close_score h hj' he (by positivity) hu).trans_eq (by ring)

end LJPack
end

open Finset LJPack
open OMA.S_lennard_jones_space_ground_state_hcp

theorem OMA.solution : OMA.R_lennard_jones_space_ground_state_hcp_R4_H2_R1_H1_R1.H2 := by
  intro Y s F hc
  let f (i : Fin Y.card) := (Y.equivFin.symm i).val
  let x (i : Fin Y.card) : E3 := WithLp.toLp 2 (fun j => (f i j : ℝ))
  have hi : Function.Injective x := by
    intro i j h
    apply Y.equivFin.symm.injective
    apply Subtype.ext
    funext k
    have hh : (f i k : ℝ) = f j k := congrArg (fun z : E3 => z k) h
    exact_mod_cast hh
  have he (i j) : (s (f j - f i) : ℝ) = dist (x i) (x j)^2 := by
    rw [dist_comm, EuclideanSpace.dist_sq_eq]
    simp [s,x,Pi.sub_apply,Real.dist_eq,sq_abs]
  have hns : ¬ Sep univ x 0.705 := by
    intro hs
    obtain ⟨a,ha,b,hb,hab,hl⟩ := hc
    let i := Y.equivFin ⟨a,ha⟩
    let j := Y.equivFin ⟨b,hb⟩
    have hai : f i = a := by simp [i,f]
    have hbj : f j = b := by simp [j,f]
    have hn : i ≠ j := fun h => hab (hai.symm.trans ((congrArg f h).trans hbj))
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.705)
      (hs i (mem_univ _) j (mem_univ _) hn) 2
    rw [← he,hai,hbj] at hh
    have ht : (s (b-a) : ℝ) < (141/200 : ℝ)^2 := by
      have hh' := (Rat.cast_lt (K := ℝ)).mpr hl
      push_cast at hh'
      exact hh'
    linarith only [ht,hh]
  obtain ⟨i,hi',j,hj,hij,hlt,hs⟩ := close_pair hns
  have hr := short_row hi' hj (dist_pos.mpr (hi.ne hij)) hlt.le hs
  have hf (k) : 2 * (F (f k-f i) : ℝ) = gain (x i) (x k) := by
    unfold F gain
    rw [Rat.cast_sub,Rat.cast_div,Rat.cast_inv,Rat.cast_inv,Rat.cast_pow,
      Rat.cast_pow,he,← pow_mul,← pow_mul]
    norm_num
    ring
  refine ⟨f i,(Y.equivFin.symm i).property,?_⟩
  have hp : ∑ j : Fin Y.card, F (f j-f i) = ∑ y ∈ Y, F (y-f i) :=
    (Y.equivFin.symm.sum_comp (fun j : Y => F (j.val-f i))).trans
      (sum_coe_sort Y (fun z => F (z-f i)))
  rw [← hp]
  have h : ((2 * ∑ j, F (f j-f i) : ℚ) : ℝ) ≤ 17/2 := by
    rw [Rat.cast_mul,Rat.cast_ofNat,Rat.cast_sum,mul_sum]
    simp only [hf]
    exact hr.trans (by norm_num)
  apply (Rat.cast_le (K := ℝ)).mp
  rw [Rat.cast_div,Rat.cast_ofNat,Rat.cast_ofNat]
  exact h
