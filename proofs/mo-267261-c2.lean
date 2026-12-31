import OMAStatements.S_mo_267261_c2

open MeasureTheory Set Filter Topology Real Complex Asymptotics
open scoped BigOperators FourierTransform

section Helpers

private lemma norm_csin_le (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp ‖z‖ := by
  rw [Complex.sin]
  have h1 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp ‖z‖ := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (le_trans (Complex.re_le_norm _) (by simp))
  have h2 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp ‖z‖ := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (le_trans (Complex.re_le_norm _) (by simp))
  calc ‖(Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * Complex.I / 2‖
      = ‖Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)‖ / 2 := by simp
    _ ≤ (‖Complex.exp (-z * Complex.I)‖ + ‖Complex.exp (z * Complex.I)‖) / 2 := by
        gcongr; exact norm_sub_le _ _
    _ ≤ (Real.exp ‖z‖ + Real.exp ‖z‖) / 2 := by gcongr
    _ = Real.exp ‖z‖ := by ring

private lemma norm_ccos_le (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp ‖z‖ := by
  rw [Complex.cos]
  have h1 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp ‖z‖ := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (le_trans (Complex.re_le_norm _) (by simp))
  have h2 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp ‖z‖ := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (le_trans (Complex.re_le_norm _) (by simp))
  calc ‖(Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)) / 2‖
      = ‖Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)‖ / 2 := by simp
    _ ≤ (‖Complex.exp (z * Complex.I)‖ + ‖Complex.exp (-z * Complex.I)‖) / 2 := by
        gcongr; exact norm_add_le _ _
    _ ≤ (Real.exp ‖z‖ + Real.exp ‖z‖) / 2 := by gcongr
    _ = Real.exp ‖z‖ := by ring

private lemma exp_sub_one_ge_sq (r : ℝ) :
    4 * Real.pi * r ^ 2 ≤ Real.exp (4 * Real.pi * r ^ 2) - 1 := by
  linarith [Real.add_one_le_exp (4 * Real.pi * r ^ 2)]

private lemma exp_4pi_sub_one_ge_half {r : ℝ} (hr : 1 ≤ r) :
    Real.exp (4 * Real.pi * r ^ 2) / 2 ≤ Real.exp (4 * Real.pi * r ^ 2) - 1 := by
  have hge : 2 ≤ Real.exp (4 * Real.pi * r ^ 2) := by
    have h1 : 1 ≤ 4 * Real.pi * r ^ 2 := by nlinarith [Real.pi_gt_three]
    linarith [Real.add_one_le_exp (4 * Real.pi * r ^ 2)]
  linarith

private lemma dom_bound (R r : ℝ) (hR : 0 ≤ R) (hr : 0 < r) :
    r ^ 2 * Real.exp (2 * R * r) / (Real.exp (4 * Real.pi * r ^ 2) - 1) ≤
      (Real.exp (2 * R + 1) / (4 * Real.pi) + 4 * Real.exp ((2 * R + 2) ^ 2 / 8)) *
        Real.exp (-r) := by
  have hden_pos : 0 < Real.exp (4 * Real.pi * r ^ 2) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  by_cases h1 : r ≤ 1
  · have hq : r ^ 2 / (Real.exp (4 * Real.pi * r ^ 2) - 1) ≤ 1 / (4 * Real.pi) := by
      rw [div_le_div_iff₀ hden_pos (by positivity)]
      linarith [exp_sub_one_ge_sq r]
    have he1 : Real.exp (2 * R * r) ≤ Real.exp (2 * R) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have he2 : 1 ≤ Real.exp 1 * Real.exp (-r) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    calc r ^ 2 * Real.exp (2 * R * r) / (Real.exp (4 * Real.pi * r ^ 2) - 1)
        = (r ^ 2 / (Real.exp (4 * Real.pi * r ^ 2) - 1)) * Real.exp (2 * R * r) := by ring
      _ ≤ (1 / (4 * Real.pi)) * Real.exp (2 * R) := by gcongr
      _ ≤ (1 / (4 * Real.pi)) * Real.exp (2 * R) * (Real.exp 1 * Real.exp (-r)) :=
          le_mul_of_one_le_right (by positivity) he2
      _ = (Real.exp (2 * R + 1) / (4 * Real.pi)) * Real.exp (-r) := by
          rw [Real.exp_add]; ring
      _ ≤ (Real.exp (2 * R + 1) / (4 * Real.pi) + 4 * Real.exp ((2 * R + 2) ^ 2 / 8)) *
            Real.exp (-r) := by gcongr; linarith [Real.exp_pos ((2 * R + 2) ^ 2 / 8)]
  · push Not at h1
    have hden : Real.exp (4 * Real.pi * r ^ 2) / 2 ≤ Real.exp (4 * Real.pi * r ^ 2) - 1 :=
      exp_4pi_sub_one_ge_half h1.le
    have hr2 : r ^ 2 ≤ 2 * Real.exp r := by
      have h := Real.sum_le_exp_of_nonneg hr.le 3
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hsq : 2 * R * r + 2 * r - 4 * Real.pi * r ^ 2 ≤ (2 * R + 2) ^ 2 / 8 := by
      have hpi : 4 * r ^ 2 ≤ 4 * Real.pi * r ^ 2 := by nlinarith [Real.pi_gt_three]
      nlinarith [sq_nonneg (2 * r - (R + 1))]
    calc r ^ 2 * Real.exp (2 * R * r) / (Real.exp (4 * Real.pi * r ^ 2) - 1)
        ≤ r ^ 2 * Real.exp (2 * R * r) / (Real.exp (4 * Real.pi * r ^ 2) / 2) := by gcongr
      _ = 2 * r ^ 2 * Real.exp (2 * R * r - 4 * Real.pi * r ^ 2) := by
          rw [Real.exp_sub]; ring
      _ ≤ 2 * (2 * Real.exp r) * Real.exp (2 * R * r - 4 * Real.pi * r ^ 2) := by gcongr
      _ = 4 * (Real.exp r * Real.exp (2 * R * r - 4 * Real.pi * r ^ 2)) := by ring
      _ = 4 * Real.exp (2 * R * r + 2 * r - 4 * Real.pi * r ^ 2) * Real.exp (-r) := by
          rw [← Real.exp_add]
          rw [show 4 * Real.exp (2 * R * r + 2 * r - 4 * Real.pi * r ^ 2) * Real.exp (-r) =
              4 * Real.exp (2 * R * r + 2 * r - 4 * Real.pi * r ^ 2 + -r) by
              rw [mul_assoc, ← Real.exp_add]]
          congr 2; ring
      _ ≤ 4 * Real.exp ((2 * R + 2) ^ 2 / 8) * Real.exp (-r) := by gcongr
      _ ≤ (Real.exp (2 * R + 1) / (4 * Real.pi) + 4 * Real.exp ((2 * R + 2) ^ 2 / 8)) *
            Real.exp (-r) := by
          rw [add_mul]; exact le_add_of_nonneg_left (by positivity)

private lemma integrable_dom (C : ℝ) :
    IntegrableOn (fun r : ℝ => C * Real.exp (-r)) (Set.Ioi (0 : ℝ)) := by
  refine Integrable.const_mul ?_ C
  have h := integrableOn_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) (0 : ℝ)
  exact h.congr_fun (fun r _ => by simp) measurableSet_Ioi

private lemma GEntire_differentiable : Differentiable ℂ OMA.S_mo_267261_c2.GEntire := by
  intro t0
  set R : ℝ := ‖t0‖ + 1
  have hR_pos : 0 ≤ R := by positivity
  let F : ℂ → ℝ → ℂ := fun t r =>
    (r : ℂ) * Complex.exp (-t * (r : ℂ)) * Complex.sin (t * (r : ℂ)) /
      ((Real.exp (4 * Real.pi * r ^ 2) - 1 : ℝ) : ℂ)
  let F' : ℂ → ℝ → ℂ := fun t r =>
    (r : ℂ) ^ 2 * Complex.exp (-t * (r : ℂ)) *
      (Complex.cos (t * (r : ℂ)) - Complex.sin (t * (r : ℂ))) /
      ((Real.exp (4 * Real.pi * r ^ 2) - 1 : ℝ) : ℂ)
  let D : ℝ := Real.exp (2 * R + 1) / (4 * Real.pi) + 4 * Real.exp ((2 * R + 2) ^ 2 / 8)
  let B : ℝ := (R + 2) * D
  have hD_pos : 0 ≤ D := by positivity
  have hF_meas : ∀ᶠ t in 𝓝 t0, AEStronglyMeasurable (F t) (volume.restrict (Ioi (0 : ℝ))) := by
    refine Filter.Eventually.of_forall fun t => ?_
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro r hr
    have hrp : 0 < r := hr
    have hden : (Real.exp (4 * Real.pi * r ^ 2) - 1 : ℝ) ≠ 0 :=
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity : 0 < 4 * Real.pi * r ^ 2))).ne'
    exact (ContinuousAt.div (by fun_prop) (by fun_prop) (by exact_mod_cast hden)).continuousWithinAt
  have hF_int : Integrable (F t0) (volume.restrict (Ioi (0 : ℝ))) := by
    refine (integrable_dom B).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro r hr
      have hrp : 0 < r := hr
      have hden : (Real.exp (4 * Real.pi * r ^ 2) - 1 : ℝ) ≠ 0 :=
        (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity : 0 < 4 * Real.pi * r ^ 2))).ne'
      exact (ContinuousAt.div (by fun_prop) (by fun_prop) (by exact_mod_cast hden)).continuousWithinAt
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun r hr => ?_
      have hrp : 0 < r := hr
      have hden_pos : 0 < Real.exp (4 * Real.pi * r ^ 2) - 1 :=
        sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
      have hsin_le : ‖Complex.sin (t0 * (r : ℂ))‖ ≤ R * r * Real.exp (R * r) := by
        have hsin_mvt : ∀ w : ℂ, ‖Complex.sin w‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
          intro w
          have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Complex.sin)
            (f' := Complex.cos) (s := Metric.closedBall 0 ‖w‖) (x := 0) (y := w)
            (C := Real.exp ‖w‖)
            (fun z _ => (Complex.hasDerivAt_sin z).hasDerivWithinAt)
            (fun z hz => le_trans (norm_ccos_le z) (Real.exp_le_exp.mpr (by simpa using hz)))
            (convex_closedBall 0 ‖w‖)
            (Metric.mem_closedBall_self (norm_nonneg w))
            (by simp)
          simpa [mul_comm] using h
        have hnw : ‖t0 * (r : ℂ)‖ ≤ R * r := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrp.le]
          gcongr; dsimp [R]; linarith
        exact le_trans (hsin_mvt _)
          (mul_le_mul hnw (Real.exp_le_exp.mpr hnw) (by positivity) (by positivity))
      have hexp_le : ‖Complex.exp (-t0 * (r : ℂ))‖ ≤ Real.exp (R * r) := by
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr (le_trans (Complex.re_le_norm _) ?_)
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hrp.le]
        gcongr; dsimp [R]; linarith
      have hnum : ‖(r : ℂ) * Complex.exp (-t0 * (r : ℂ)) * Complex.sin (t0 * (r : ℂ))‖ ≤
          R * (r ^ 2 * Real.exp (2 * R * r)) := by
        calc ‖(r : ℂ) * Complex.exp (-t0 * (r : ℂ)) * Complex.sin (t0 * (r : ℂ))‖
            = r * ‖Complex.exp (-t0 * (r : ℂ))‖ * ‖Complex.sin (t0 * (r : ℂ))‖ := by
                simp [Real.norm_of_nonneg hrp.le]
          _ ≤ r * Real.exp (R * r) * (R * r * Real.exp (R * r)) := by gcongr
          _ = R * (r ^ 2 * Real.exp (2 * R * r)) := by
                rw [show 2 * R * r = R * r + R * r by ring, Real.exp_add]; ring
      have hden_norm : ‖((Real.exp (4 * Real.pi * r ^ 2) - 1 : ℝ) : ℂ)‖ =
          Real.exp (4 * Real.pi * r ^ 2) - 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
      dsimp only [F]
      rw [norm_div, hden_norm]
      calc ‖(r : ℂ) * Complex.exp (-t0 * (r : ℂ)) * Complex.sin (t0 * (r : ℂ))‖ /
              (Real.exp (4 * Real.pi * r ^ 2) - 1)
          ≤ R * (r ^ 2 * Real.exp (2 * R * r) / (Real.exp (4 * Real.pi * r ^ 2) - 1)) := by
              have := div_le_div_of_nonneg_right hnum hden_pos.le
              simpa [mul_div_assoc] using this
        _ ≤ R * (D * Real.exp (-r)) := by gcongr; exact dom_bound R r hR_pos hrp
        _ = (R * D) * Real.exp (-r) := by ring
        _ ≤ B * Real.exp (-r) := by dsimp [B]; gcongr; linarith
  have hF'_meas : AEStronglyMeasurable (F' t0) (volume.restrict (Ioi (0 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro r hr
    have hrp : 0 < r := hr
    have hden : (Real.exp (4 * Real.pi * r ^ 2) - 1 : ℝ) ≠ 0 :=
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity : 0 < 4 * Real.pi * r ^ 2))).ne'
    exact (ContinuousAt.div (by fun_prop) (by fun_prop) (by exact_mod_cast hden)).continuousWithinAt
  have hbound : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ t ∈ Metric.ball t0 1, ‖F' t r‖ ≤ B * Real.exp (-r) := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun r hr t ht => ?_
    have hrp : 0 < r := hr
    have htR : ‖t‖ ≤ R := by
      have : ‖t - t0‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using ht
      have htri : ‖t‖ ≤ ‖t - t0‖ + ‖t0‖ := by simpa using norm_add_le (t - t0) t0
      dsimp [R]; linarith
    have hden_pos : 0 < Real.exp (4 * Real.pi * r ^ 2) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
    have hden_norm : ‖((Real.exp (4 * Real.pi * r ^ 2) - 1 : ℝ) : ℂ)‖ =
        Real.exp (4 * Real.pi * r ^ 2) - 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
    have hcs : ‖Complex.cos (t * (r : ℂ)) - Complex.sin (t * (r : ℂ))‖ ≤ 2 * Real.exp (R * r) := by
      have hnw : ‖t * (r : ℂ)‖ ≤ R * r := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrp.le]; gcongr
      calc ‖Complex.cos (t * (r : ℂ)) - Complex.sin (t * (r : ℂ))‖
          ≤ ‖Complex.cos (t * (r : ℂ))‖ + ‖Complex.sin (t * (r : ℂ))‖ := norm_sub_le _ _
        _ ≤ Real.exp ‖t * (r : ℂ)‖ + Real.exp ‖t * (r : ℂ)‖ :=
            add_le_add (norm_ccos_le _) (norm_csin_le _)
        _ ≤ Real.exp (R * r) + Real.exp (R * r) := by gcongr
        _ = 2 * Real.exp (R * r) := by ring
    have hexp : ‖Complex.exp (-t * (r : ℂ))‖ ≤ Real.exp (R * r) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr (le_trans (Complex.re_le_norm _) ?_)
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hrp.le]; gcongr
    dsimp only [F']
    rw [norm_div, hden_norm]
    calc ‖(r : ℂ) ^ 2 * Complex.exp (-t * (r : ℂ)) *
            (Complex.cos (t * (r : ℂ)) - Complex.sin (t * (r : ℂ)))‖ /
            (Real.exp (4 * Real.pi * r ^ 2) - 1)
        ≤ 2 * (r ^ 2 * Real.exp (2 * R * r) / (Real.exp (4 * Real.pi * r ^ 2) - 1)) := by
            have hnum : ‖(r : ℂ) ^ 2 * Complex.exp (-t * (r : ℂ)) *
                  (Complex.cos (t * (r : ℂ)) - Complex.sin (t * (r : ℂ)))‖ ≤
                2 * (r ^ 2 * Real.exp (2 * R * r)) := by
              calc ‖(r : ℂ) ^ 2 * Complex.exp (-t * (r : ℂ)) *
                      (Complex.cos (t * (r : ℂ)) - Complex.sin (t * (r : ℂ)))‖
                  = r ^ 2 * ‖Complex.exp (-t * (r : ℂ))‖ *
                      ‖Complex.cos (t * (r : ℂ)) - Complex.sin (t * (r : ℂ))‖ := by
                      simp [norm_pow, Real.norm_of_nonneg hrp.le]
                _ ≤ r ^ 2 * Real.exp (R * r) * (2 * Real.exp (R * r)) := by gcongr
                _ = 2 * (r ^ 2 * Real.exp (2 * R * r)) := by
                      rw [show 2 * R * r = R * r + R * r by ring, Real.exp_add]; ring
            have := div_le_div_of_nonneg_right hnum hden_pos.le
            simpa [mul_div_assoc] using this
      _ ≤ 2 * (D * Real.exp (-r)) := by gcongr; exact dom_bound R r hR_pos hrp
      _ = (2 * D) * Real.exp (-r) := by ring
      _ ≤ B * Real.exp (-r) := by dsimp [B]; gcongr; linarith
  have hderiv : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ t ∈ Metric.ball t0 1, HasDerivAt (fun z => F z r) (F' t r) t := by
    refine Filter.Eventually.of_forall fun r t _ => ?_
    have h1 : HasDerivAt (fun z : ℂ => -z * (r : ℂ)) (-(r : ℂ)) t := by
      simpa using ((hasDerivAt_id t).neg.mul_const (r : ℂ))
    have h2 : HasDerivAt (fun z : ℂ => Complex.exp (-z * (r : ℂ)))
        (Complex.exp (-t * (r : ℂ)) * (-(r : ℂ))) t := h1.cexp
    have h3 : HasDerivAt (fun z : ℂ => z * (r : ℂ)) (r : ℂ) t := by
      simpa using ((hasDerivAt_id t).mul_const (r : ℂ))
    have h4 : HasDerivAt (fun z : ℂ => Complex.sin (z * (r : ℂ)))
        (Complex.cos (t * (r : ℂ)) * (r : ℂ)) t := h3.csin
    have h5 := (h2.mul h4).const_mul (r : ℂ)
    have h6 := h5.div_const ((Real.exp (4 * Real.pi * r ^ 2) - 1 : ℝ) : ℂ)
    have hfeq : (fun z => F z r) = fun x =>
        (r : ℂ) * (Complex.exp (-x * (r : ℂ)) * Complex.sin (x * (r : ℂ))) /
          ((Real.exp (4 * Real.pi * r ^ 2) - 1 : ℝ) : ℂ) := by
      funext z; dsimp [F]; ring
    have hdeq : F' t r =
        (r : ℂ) * (Complex.exp (-t * (r : ℂ)) * -(r : ℂ) * Complex.sin (t * (r : ℂ)) +
          Complex.exp (-t * (r : ℂ)) * (Complex.cos (t * (r : ℂ)) * (r : ℂ))) /
          ((Real.exp (4 * Real.pi * r ^ 2) - 1 : ℝ) : ℂ) := by
      dsimp [F']; ring
    rw [hfeq, hdeq]
    exact h6
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t0 one_pos)
    hF_meas hF_int hF'_meas hbound (integrable_dom B) hderiv).2
  exact ((hd.const_mul 8).const_add (1 / 2 : ℂ)).differentiableAt

private lemma GEntire_zero : OMA.S_mo_267261_c2.GEntire 0 = 1 / 2 := by
  simp [OMA.S_mo_267261_c2.GEntire]

private lemma integrable_u_exp_neg (t : ℝ) (ht : 0 < t) :
    IntegrableOn (fun u : ℝ => u * Real.exp (-(t * u))) (Ioi (0 : ℝ)) := by
  have hexp : IntegrableOn (fun u : ℝ => (2 / t) * Real.exp ((-(t / 2)) * u)) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (by linarith : -(t / 2) < 0) (0 : ℝ)).const_mul (2 / t)
  refine hexp.mono' (by fun_prop) ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_
  have hup : 0 < u := hu
  rw [Real.norm_of_nonneg (by positivity)]
  have hle : t * u / 2 ≤ Real.exp (t * u / 2) := by linarith [Real.add_one_le_exp (t * u / 2)]
  calc u * Real.exp (-(t * u))
      = (2 / t) * ((t * u / 2) * Real.exp (-(t * u / 2))) * Real.exp (-(t / 2) * u) := by
          rw [show -(t * u) = -(t * u / 2) + -(t / 2) * u by ring, Real.exp_add]
          field_simp
    _ ≤ (2 / t) * (Real.exp (t * u / 2) * Real.exp (-(t * u / 2))) * Real.exp (-(t / 2) * u) := by
          gcongr
    _ = (2 / t) * Real.exp (-(t / 2) * u) := by
          rw [← Real.exp_add]; simp

private lemma integral_u_exp_neg (t : ℝ) (ht : 0 < t) :
    ∫ u in Ioi (0 : ℝ), u * Real.exp (-(t * u)) = 1 / t ^ 2 := by
  let H : ℝ → ℝ := fun u => -(u / t + 1 / t ^ 2) * Real.exp (-(t * u))
  have hd : ∀ u ∈ Ici (0 : ℝ), HasDerivAt H (u * Real.exp (-(t * u))) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => -(x / t + 1 / t ^ 2)) (-(1 / t)) u := by
      have ha := (((hasDerivAt_id u).div_const t).add_const (1 / t ^ 2)).neg
      exact ha.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [one_div])
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-(t * x))) (Real.exp (-(t * u)) * (-t)) u := by
      have hlin : HasDerivAt (fun x : ℝ => -(t * x)) (-t) u := by
        have hm : HasDerivAt (fun x : ℝ => (-t) * x) ((-t) * 1) u := (hasDerivAt_id u).const_mul (-t)
        rw [mul_one] at hm
        exact hm.congr_of_eventuallyEq (Eventually.of_forall fun x => by ring)
      exact hlin.exp
    have hm := h1.mul h2
    have hdeq : u * Real.exp (-(t * u)) =
        -(1 / t) * Real.exp (-(t * u)) + -(u / t + 1 / t ^ 2) * (Real.exp (-(t * u)) * -t) := by
      field_simp; ring
    rw [hdeq]
    exact hm
  have htend : Tendsto H atTop (𝓝 0) := by
    have hlin : Tendsto (fun u : ℝ => u * Real.exp (-(t * u))) atTop (𝓝 0) := by
      have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have hc := h.comp (tendsto_id.const_mul_atTop ht)
      have heq : (fun u : ℝ => u * Real.exp (-(t * u))) =
          fun u : ℝ => (1 / t) * ((t * u) ^ 1 * Real.exp (-(t * u))) := by
        funext u; field_simp
      rw [heq]
      simpa using hc.const_mul (1 / t)
    have hcon : Tendsto (fun u : ℝ => Real.exp (-(t * u))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop ht))
    have hsum : Tendsto (fun u : ℝ => -(1 / t) * (u * Real.exp (-(t * u))) -
        (1 / t ^ 2) * Real.exp (-(t * u))) atTop (𝓝 0) := by
      have := (hlin.const_mul (-(1 / t))).sub (hcon.const_mul (1 / t ^ 2))
      rwa [mul_zero, mul_zero, sub_zero] at this
    refine hsum.congr fun u => ?_
    dsimp [H]; ring
  have hres := integral_Ioi_of_hasDerivAt_of_tendsto' hd (integrable_u_exp_neg t ht) htend
  simpa [H] using hres

private lemma integrable_u2_exp_neg_4pi :
    IntegrableOn (fun u : ℝ => u ^ 2 * Real.exp (-(4 * Real.pi * u ^ 2))) (Ioi (0 : ℝ)) := by
  refine (integrable_dom (Real.exp 1)).mono' (by fun_prop) ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_
  have hup : 0 < u := hu
  rw [Real.norm_of_nonneg (by positivity)]
  have hu2 : u ^ 2 ≤ Real.exp (u ^ 2) := by linarith [Real.add_one_le_exp (u ^ 2)]
  have hpow : u ^ 2 - 4 * Real.pi * u ^ 2 ≤ 1 - u := by
    nlinarith [Real.pi_gt_three, sq_nonneg (u - 1)]
  calc u ^ 2 * Real.exp (-(4 * Real.pi * u ^ 2))
      ≤ Real.exp (u ^ 2) * Real.exp (-(4 * Real.pi * u ^ 2)) := by gcongr
    _ = Real.exp (u ^ 2 - 4 * Real.pi * u ^ 2) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (1 - u) := Real.exp_le_exp.mpr hpow
    _ = Real.exp 1 * Real.exp (-u) := by rw [sub_eq_add_neg, Real.exp_add]

private lemma integrable_exp_neg_sqrt_abs (t : ℝ) (ht : 0 < t) :
    Integrable (fun x : ℝ => Real.exp (-(t * Real.sqrt |x|))) := by
  have hIoi : IntegrableOn (fun x : ℝ => Real.exp (-(t * Real.sqrt x))) (Ioi (0 : ℝ)) := by
    have hbase : IntegrableOn (fun u : ℝ => 2 * (u * Real.exp (-(t * u)))) (Ioi (0 : ℝ)) :=
      (integrable_u_exp_neg t ht).const_mul 2
    have hcomp : IntegrableOn
        (fun u : ℝ => |2 * u| • Real.exp (-(t * Real.sqrt (u ^ 2)))) (Ioi (0 : ℝ)) :=
      hbase.congr_fun (fun u hu => by
        have hup : 0 < u := hu
        simp [abs_of_pos hup, Real.sqrt_sq hup.le, mul_assoc]) measurableSet_Ioi
    have himg : (fun u : ℝ => u ^ 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
      ext y; simp only [mem_image, mem_Ioi]
      constructor
      · rintro ⟨u, hu, rfl⟩; positivity
      · intro hy; exact ⟨Real.sqrt y, Real.sqrt_pos.mpr hy, Real.sq_sqrt hy.le⟩
    rw [← himg]
    have hiff := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (f := fun u : ℝ => u ^ 2) (f' := fun u : ℝ => 2 * u)
      (fun u _ => by simpa using (hasDerivAt_pow 2 u).hasDerivWithinAt)
      (fun a ha b hb hab => by
        have hap : 0 < a := ha
        have hbp : 0 < b := hb
        nlinarith)
      (fun x : ℝ => Real.exp (-(t * Real.sqrt x)))
    exact hiff.mpr hcomp
  have hIoi' : IntegrableOn (fun x : ℝ => Real.exp (-(t * Real.sqrt |x|))) (Ioi (0 : ℝ)) :=
    hIoi.congr_fun (fun x hx => by
      have hxp : 0 < x := hx
      simp [abs_of_pos hxp]) measurableSet_Ioi
  have hIic : IntegrableOn (fun x : ℝ => Real.exp (-(t * Real.sqrt |x|))) (Iic (0 : ℝ)) := by
    have hIio : IntegrableOn (fun x : ℝ => Real.exp (-(t * Real.sqrt |x|))) (Iio (0 : ℝ)) := by
      have hpre : IntegrableOn (fun x : ℝ => Real.exp (-(t * Real.sqrt (-x)))) (Iio (0 : ℝ)) := by
        have := hIoi.comp_neg
        simpa [neg_Ioi] using this
      exact hpre.congr_fun (fun x hx => by simp [abs_of_neg (show x < 0 from hx)]) measurableSet_Iio
    exact hIio.congr_set_ae Iio_ae_eq_Iic.symm
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi'

private lemma integral_neg_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) : ∫ x : ℝ, g (-x) = ∫ x : ℝ, g x := by
  have hm : Measure.map (Homeomorph.neg ℝ).toMeasurableEquiv (volume : Measure ℝ) = volume :=
    Measure.map_neg_eq_self (volume : Measure ℝ)
  have h := integral_map_equiv (Homeomorph.neg ℝ).toMeasurableEquiv g (μ := volume)
  rw [hm] at h
  exact h.symm

private lemma setIntegral_ofReal_complex (f : ℝ → ℝ) :
    ∫ x in Ioi (0 : ℝ), (f x : ℂ) = ((∫ x in Ioi (0 : ℝ), f x : ℝ) : ℂ) :=
  integral_ofReal (μ := volume.restrict (Ioi (0 : ℝ))) (𝕜 := ℂ) (f := f)

private lemma fourier_h_zero (t : ℝ) (ht : 0 < t) :
    𝓕 (fun x : ℝ => (Real.exp (-(t * Real.sqrt |x|)) : ℂ)) 0 = ((4 / t ^ 2 : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
  have hcast : ∫ v : ℝ, (Real.exp (-(t * Real.sqrt |v|)) : ℂ) =
      ((∫ v : ℝ, Real.exp (-(t * Real.sqrt |v|)) : ℝ) : ℂ) :=
    integral_ofReal (𝕜 := ℂ) (f := fun v : ℝ => Real.exp (-(t * Real.sqrt |v|)))
  rw [hcast]
  congr 1
  rw [integral_comp_abs (f := fun x : ℝ => Real.exp (-(t * Real.sqrt x)))]
  have hsub : ∫ u in Ioi (0 : ℝ), (2 * u) * Real.exp (-(t * Real.sqrt (u ^ 2))) =
      ∫ x in Ioi (0 : ℝ), Real.exp (-(t * Real.sqrt x)) := by
    have h := integral_comp_rpow_Ioi (fun x : ℝ => Real.exp (-(t * Real.sqrt x)))
      (show (2 : ℝ) ≠ 0 by norm_num)
    have heq : (fun u : ℝ => (|(2 : ℝ)| * u ^ ((2 : ℝ) - 1)) •
          Real.exp (-(t * Real.sqrt (u ^ (2 : ℝ))))) =
        fun u : ℝ => (2 * u) * Real.exp (-(t * Real.sqrt (u ^ 2))) := by
      funext u
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, smul_eq_mul,
        abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    rw [heq] at h
    exact h
  have hsimp : ∫ u in Ioi (0 : ℝ), (2 * u) * Real.exp (-(t * Real.sqrt (u ^ 2))) =
      2 * ∫ u in Ioi (0 : ℝ), u * Real.exp (-(t * u)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hup : 0 < u := hu
    rw [Real.sqrt_sq hup.le]; ring
  rw [← hsub, hsimp, integral_u_exp_neg t ht]
  ring

private lemma ray_rotate (t : ℝ) (ht : 0 < t) (k : ℕ) (hk : 1 ≤ k) :
    ∫ u in Ioi (0 : ℝ),
        (u : ℂ) * Complex.exp (-(t : ℂ) * (u : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (u : ℂ) ^ 2) =
      ∫ r in Ioi (0 : ℝ),
        ((r : ℂ) * (1 + Complex.I)) *
          Complex.exp (-(t : ℂ) * ((r : ℂ) * (1 + Complex.I)) +
            2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((r : ℂ) * (1 + Complex.I)) ^ 2) *
          (1 + Complex.I) := by
  let φ : ℂ → ℂ := fun z =>
    z * Complex.exp (-(t : ℂ) * z + 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * z ^ 2)
  let φ' : ℂ → ℂ := fun z =>
    (1 + z * (-(t : ℂ) + 4 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * z)) *
      Complex.exp (-(t : ℂ) * z + 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * z ^ 2)
  have hφ_deriv : ∀ z : ℂ, HasDerivAt φ (φ' z) z := by
    intro z
    have harg : HasDerivAt
        (fun w : ℂ => -(t : ℂ) * w + 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * w ^ 2)
        (-(t : ℂ) + 4 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * z) z := by
      have h1 : HasDerivAt (fun w : ℂ => -(t : ℂ) * w) (-(t : ℂ)) z := by
        simpa using (hasDerivAt_id z).const_mul (-(t : ℂ))
      have h2 : HasDerivAt (fun w : ℂ => 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * w ^ 2)
          (4 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * z) z := by
        have hp := (hasDerivAt_pow 2 z).const_mul (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ))
        have hd : 4 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * z =
            2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (((2 : ℕ) : ℂ) * z ^ (2 - 1)) := by
          push_cast; ring
        rw [hd]; exact hp
      exact h1.add h2
    have hmul := (hasDerivAt_id z).mul harg.cexp
    have hd : φ' z =
        1 * Complex.exp (-(t : ℂ) * z + 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * z ^ 2) +
          z * (Complex.exp (-(t : ℂ) * z + 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * z ^ 2) *
            (-(t : ℂ) + 4 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * z)) := by
      dsimp [φ']; ring
    rw [hd]; exact hmul
  have hsq_ru : ∀ r u : ℝ, ((r : ℂ) * (1 + Complex.I * (u : ℂ))) ^ 2 =
      ((r ^ 2 * (1 - u ^ 2) : ℝ) : ℂ) + ((2 * r ^ 2 * u : ℝ) : ℂ) * Complex.I := by
    intro r u
    push_cast
    rw [mul_pow, add_sq, mul_pow, Complex.I_sq]
    ring
  have hexp_re : ∀ r u : ℝ,
      (-(t : ℂ) * ((r : ℂ) * (1 + Complex.I * (u : ℂ))) +
        2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
          ((r : ℂ) * (1 + Complex.I * (u : ℂ))) ^ 2).re =
        -(t * r) - 4 * Real.pi * (k : ℝ) * r ^ 2 * u := by
    intro r u
    rw [hsq_ru]
    have hrewrite : -(t : ℂ) * ((r : ℂ) * (1 + Complex.I * (u : ℂ))) +
        2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
          (((r ^ 2 * (1 - u ^ 2) : ℝ) : ℂ) + ((2 * r ^ 2 * u : ℝ) : ℂ) * Complex.I) =
      ((-(t * r) - 4 * Real.pi * (k : ℝ) * r ^ 2 * u : ℝ) : ℂ) +
        ((-(t * r * u) + 2 * Real.pi * (k : ℝ) * r ^ 2 * (1 - u ^ 2) : ℝ) : ℂ) * Complex.I := by
      push_cast
      linear_combination (2 * (Real.pi : ℂ) * (k : ℂ) * (2 * (r : ℂ) ^ 2 * (u : ℂ))) * Complex.I_sq
    rw [hrewrite]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  have hnorm_exp_le : ∀ r u : ℝ, 0 ≤ r → 0 ≤ u →
      ‖Complex.exp (-(t : ℂ) * ((r : ℂ) * (1 + Complex.I * (u : ℂ))) +
        2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
          ((r : ℂ) * (1 + Complex.I * (u : ℂ))) ^ 2)‖ ≤ Real.exp (-(t * r)) := by
    intro r u hr hu
    rw [Complex.norm_exp, hexp_re]
    refine Real.exp_le_exp.mpr ?_
    have hpos : 0 ≤ 4 * Real.pi * (k : ℝ) * r ^ 2 * u := by positivity
    linarith
  have hnorm_1Iu : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → ‖(1 : ℂ) + Complex.I * (u : ℂ)‖ ≤ 2 := by
    intro u hu0 hu1
    calc ‖(1 : ℂ) + Complex.I * (u : ℂ)‖
        ≤ ‖(1 : ℂ)‖ + ‖Complex.I * (u : ℂ)‖ := norm_add_le _ _
      _ = 1 + u := by simp [Real.norm_of_nonneg hu0]
      _ ≤ 2 := by linarith
  let G : ℝ → ℝ → ℂ := fun r u => φ ((r : ℂ) * (1 + Complex.I * (u : ℂ))) * (Complex.I * (r : ℂ))
  let G' : ℝ → ℝ → ℂ := fun r u =>
    φ' ((r : ℂ) * (1 + Complex.I * (u : ℂ))) * (1 + Complex.I * (u : ℂ)) * (Complex.I * (r : ℂ)) +
      φ ((r : ℂ) * (1 + Complex.I * (u : ℂ))) * Complex.I
  let F : ℝ → ℂ := fun r => ∫ u in Ioc (0 : ℝ) 1, G r u
  have hF_deriv : ∀ r : ℝ, 0 < r →
      HasDerivAt F (φ ((r : ℂ) * (1 + Complex.I)) * (1 + Complex.I) - φ (r : ℂ)) r := by
    intro r hr
    set B : ℝ := 3 * r / 2
    let M : ℝ := (1 + 2 * B * (t + 8 * Real.pi * (k : ℝ) * B)) * (2 * B) + 2 * B
    have hG_meas : ∀ᶠ s in 𝓝 r, AEStronglyMeasurable (G s) (volume.restrict (Ioc (0 : ℝ) 1)) :=
      Eventually.of_forall fun s =>
        Continuous.aestronglyMeasurable (by dsimp [G, φ]; fun_prop)
    have hG_int : Integrable (G r) (volume.restrict (Ioc (0 : ℝ) 1)) :=
      ((by dsimp [G, φ]; fun_prop : Continuous (G r)).intervalIntegrable 0 1).1
    have hG'_meas : AEStronglyMeasurable (G' r) (volume.restrict (Ioc (0 : ℝ) 1)) :=
      Continuous.aestronglyMeasurable (by dsimp [G', φ, φ']; fun_prop)
    have hbound : ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) 1)),
        ∀ s ∈ Metric.ball r (r / 2), ‖G' s u‖ ≤ M := by
      refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu s hs => ?_
      have hu0 : 0 ≤ u := hu.1.le
      have hu1 : u ≤ 1 := hu.2
      have hsr : |s - r| < r / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
      have hs0 : 0 ≤ s := by linarith [(abs_lt.mp hsr).1]
      have hsB : s ≤ B := by dsimp [B]; linarith [(abs_lt.mp hsr).2]
      have h1u : ‖(1 : ℂ) + Complex.I * (u : ℂ)‖ ≤ 2 := hnorm_1Iu u hu0 hu1
      set z : ℂ := (s : ℂ) * (1 + Complex.I * (u : ℂ))
      have hz : ‖z‖ ≤ 2 * B := by
        dsimp [z]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0]; nlinarith
      have he : ‖Complex.exp (-(t : ℂ) * z +
          2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * z ^ 2)‖ ≤ 1 :=
        le_trans (hnorm_exp_le s u hs0 hu0) (Real.exp_le_one_iff.mpr (by nlinarith))
      have hφ_le : ‖φ z‖ ≤ 2 * B := by
        dsimp [φ]; rw [norm_mul]
        nlinarith [norm_nonneg z, norm_nonneg (Complex.exp (-(t : ℂ) * z +
          2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * z ^ 2))]
      have hlin_le : ‖-(t : ℂ) + 4 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * z‖ ≤
          t + 8 * Real.pi * (k : ℝ) * B := by
        calc ‖-(t : ℂ) + 4 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * z‖
            ≤ ‖-(t : ℂ)‖ + ‖4 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * z‖ := norm_add_le _ _
          _ = t + 4 * Real.pi * (k : ℝ) * ‖z‖ := by
                simp [Real.norm_of_nonneg ht.le, Real.norm_of_nonneg Real.pi_pos.le]
          _ ≤ t + 4 * Real.pi * (k : ℝ) * (2 * B) := by gcongr
          _ = t + 8 * Real.pi * (k : ℝ) * B := by ring
      have hφ'_le : ‖φ' z‖ ≤ 1 + 2 * B * (t + 8 * Real.pi * (k : ℝ) * B) := by
        dsimp [φ']
        rw [norm_mul]
        have hf1 : ‖(1 : ℂ) + z * (-(t : ℂ) + 4 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * z)‖ ≤
            1 + 2 * B * (t + 8 * Real.pi * (k : ℝ) * B) := by
          calc ‖(1 : ℂ) + z * (-(t : ℂ) + 4 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * z)‖
              ≤ 1 + ‖z‖ * ‖-(t : ℂ) + 4 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * z‖ := by
                  simpa [norm_mul] using norm_add_le (1 : ℂ)
                    (z * (-(t : ℂ) + 4 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * z))
            _ ≤ 1 + (2 * B) * (t + 8 * Real.pi * (k : ℝ) * B) := by gcongr
        have hf1_nn : 0 ≤ 1 + 2 * B * (t + 8 * Real.pi * (k : ℝ) * B) := by positivity
        exact le_trans (mul_le_mul hf1 he (norm_nonneg _) hf1_nn) (by ring_nf; rfl)
      calc ‖G' s u‖
          ≤ ‖φ' z * (1 + Complex.I * (u : ℂ)) * (Complex.I * (s : ℂ))‖ + ‖φ z * Complex.I‖ :=
              norm_add_le _ _
        _ = ‖φ' z‖ * ‖(1 : ℂ) + Complex.I * (u : ℂ)‖ * s + ‖φ z‖ := by
              simp [Real.norm_of_nonneg hs0]
        _ ≤ (1 + 2 * B * (t + 8 * Real.pi * (k : ℝ) * B)) * 2 * B + 2 * B := by
              have h1 : ‖φ' z‖ * ‖(1 : ℂ) + Complex.I * (u : ℂ)‖ * s ≤
                  (1 + 2 * B * (t + 8 * Real.pi * (k : ℝ) * B)) * 2 * B := by gcongr
              linarith
        _ = M := by dsimp [M]; ring
    have hM_int : Integrable (fun _ : ℝ => M) (volume.restrict (Ioc (0 : ℝ) 1)) :=
      integrable_const M
    have hgd : ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) 1)),
        ∀ s ∈ Metric.ball r (r / 2), HasDerivAt (fun x => G x u) (G' s u) s := by
      refine Eventually.of_forall fun u s _ => ?_
      have hz : HasDerivAt (fun x : ℝ => (x : ℂ) * (1 + Complex.I * (u : ℂ)))
          (1 + Complex.I * (u : ℂ)) s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (1 + Complex.I * (u : ℂ))
      have hφc : HasDerivAt (fun x : ℝ => φ ((x : ℂ) * (1 + Complex.I * (u : ℂ))))
          (φ' ((s : ℂ) * (1 + Complex.I * (u : ℂ))) * (1 + Complex.I * (u : ℂ))) s :=
        (hφ_deriv _).comp s hz
      have hIr : HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ)) Complex.I s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I
      exact hφc.mul hIr
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds r (by positivity : 0 < r / 2))
      hG_meas hG_int hG'_meas hbound hM_int hgd).2
    have hval : ∫ u in Ioc (0 : ℝ) 1, G' r u =
        φ ((r : ℂ) * (1 + Complex.I)) * (1 + Complex.I) - φ (r : ℂ) := by
      rw [← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
      have hdu : ∀ u ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun v : ℝ => φ ((r : ℂ) * (1 + Complex.I * (v : ℂ))) *
            (1 + Complex.I * (v : ℂ))) (G' r u) u := by
        intro u _
        have hv : HasDerivAt (fun v : ℝ => (1 : ℂ) + Complex.I * (v : ℂ)) Complex.I u := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul Complex.I).const_add 1
        have hz : HasDerivAt (fun v : ℝ => (r : ℂ) * (1 + Complex.I * (v : ℂ)))
            (Complex.I * (r : ℂ)) u := by
          have h := hv.const_mul (r : ℂ)
          rwa [mul_comm (r : ℂ) Complex.I] at h
        have hφc : HasDerivAt (fun v : ℝ => φ ((r : ℂ) * (1 + Complex.I * (v : ℂ))))
            (φ' ((r : ℂ) * (1 + Complex.I * (u : ℂ))) * (Complex.I * (r : ℂ))) u :=
          (hφ_deriv _).comp u hz
        have hprod := hφc.mul hv
        have hd : G' r u =
            φ' ((r : ℂ) * (1 + Complex.I * (u : ℂ))) * (Complex.I * (r : ℂ)) *
              (1 + Complex.I * (u : ℂ)) +
            φ ((r : ℂ) * (1 + Complex.I * (u : ℂ))) * Complex.I := by
          dsimp [G']; ring
        rw [hd]; exact hprod
      have hint : IntervalIntegrable (G' r) volume 0 1 :=
        Continuous.intervalIntegrable (by dsimp [G', φ, φ']; fun_prop) 0 1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdu hint
      simpa using hftc
    rwa [hval] at hd
  have hF_cont : ∀ R : ℝ, 0 ≤ R → ContinuousOn F (Icc 0 R) := by
    intro R hR
    refine continuousOn_of_dominated (bound := fun _ : ℝ => 2 * R ^ 2) ?_ ?_ (integrable_const _) ?_
    · intro r _
      exact Continuous.aestronglyMeasurable (by dsimp [G, φ]; fun_prop)
    · intro r hr
      refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu => ?_
      have hr0 : 0 ≤ r := hr.1
      have hrR : r ≤ R := hr.2
      have h1u : ‖(1 : ℂ) + Complex.I * (u : ℂ)‖ ≤ 2 := hnorm_1Iu u hu.1.le hu.2
      have he : ‖Complex.exp (-(t : ℂ) * ((r : ℂ) * (1 + Complex.I * (u : ℂ))) +
          2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
            ((r : ℂ) * (1 + Complex.I * (u : ℂ))) ^ 2)‖ ≤ 1 :=
        le_trans (hnorm_exp_le r u hr0 hu.1.le) (Real.exp_le_one_iff.mpr (by nlinarith))
      dsimp [G, φ]
      calc ‖(r : ℂ) * (1 + Complex.I * (u : ℂ)) *
              Complex.exp (-(t : ℂ) * ((r : ℂ) * (1 + Complex.I * (u : ℂ))) +
                2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
                  ((r : ℂ) * (1 + Complex.I * (u : ℂ))) ^ 2) * (Complex.I * (r : ℂ))‖
          = r * ‖(1 : ℂ) + Complex.I * (u : ℂ)‖ *
              ‖Complex.exp (-(t : ℂ) * ((r : ℂ) * (1 + Complex.I * (u : ℂ))) +
                2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
                  ((r : ℂ) * (1 + Complex.I * (u : ℂ))) ^ 2)‖ * r := by
              simp [Real.norm_of_nonneg hr0]
        _ ≤ R * 2 * 1 * R := by gcongr
        _ = 2 * R ^ 2 := by ring
    · refine Eventually.of_forall fun u => ?_
      exact Continuous.continuousOn (by dsimp [G, φ]; fun_prop : Continuous (fun r => G r u))
  have hF_zero : F 0 = 0 := by simp [F, G]
  have hftc_R : ∀ R : ℝ, 0 ≤ R →
      ∫ r in (0 : ℝ)..R, φ (r : ℂ) =
        (∫ r in (0 : ℝ)..R, φ ((r : ℂ) * (1 + Complex.I)) * (1 + Complex.I)) - F R := by
    intro R hR
    have hdiff := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR (hF_cont R hR)
      (fun r hr => hF_deriv r hr.1)
      (Continuous.intervalIntegrable (by dsimp [φ]; fun_prop) 0 R)
    rw [hF_zero, sub_zero] at hdiff
    have hi1 : IntervalIntegrable (fun r : ℝ => φ ((r : ℂ) * (1 + Complex.I)) * (1 + Complex.I))
        volume 0 R := Continuous.intervalIntegrable (by dsimp [φ]; fun_prop) 0 R
    have hi2 : IntervalIntegrable (fun r : ℝ => φ (r : ℂ)) volume 0 R :=
      Continuous.intervalIntegrable (by dsimp [φ]; fun_prop) 0 R
    rw [intervalIntegral.integral_sub hi1 hi2] at hdiff
    exact eq_sub_of_add_eq (by rw [← hdiff]; abel)
  have hF_tendsto : Tendsto F atTop (𝓝 0) := by
    have hdom : Tendsto (fun R : ℝ => 2 * R ^ 2 * Real.exp (-(t * R))) atTop (𝓝 0) := by
      have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
      have hc := h.comp (tendsto_id.const_mul_atTop ht)
      have heq : (fun R : ℝ => 2 * R ^ 2 * Real.exp (-(t * R))) =
          fun R : ℝ => (2 / t ^ 2) * ((t * R) ^ 2 * Real.exp (-(t * R))) := by
        funext R; field_simp
      rw [heq]
      simpa using hc.const_mul (2 / t ^ 2)
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    calc ‖F R‖
        ≤ ∫ u in Ioc (0 : ℝ) 1, ‖G R u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u in Ioc (0 : ℝ) 1, (2 * R ^ 2 * Real.exp (-(t * R))) := by
            refine setIntegral_mono_on ?_ (integrable_const _) measurableSet_Ioc fun u hu => ?_
            · exact ((by dsimp [G, φ]; fun_prop : Continuous (fun u => ‖G R u‖)).intervalIntegrable 0 1).1
            · have h1u := hnorm_1Iu u hu.1.le hu.2
              have he := hnorm_exp_le R u hR hu.1.le
              dsimp [G, φ]
              calc ‖(R : ℂ) * (1 + Complex.I * (u : ℂ)) *
                      Complex.exp (-(t : ℂ) * ((R : ℂ) * (1 + Complex.I * (u : ℂ))) +
                        2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
                          ((R : ℂ) * (1 + Complex.I * (u : ℂ))) ^ 2) * (Complex.I * (R : ℂ))‖
                  = R * ‖(1 : ℂ) + Complex.I * (u : ℂ)‖ *
                      ‖Complex.exp (-(t : ℂ) * ((R : ℂ) * (1 + Complex.I * (u : ℂ))) +
                        2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
                          ((R : ℂ) * (1 + Complex.I * (u : ℂ))) ^ 2)‖ * R := by
                      simp [Real.norm_of_nonneg hR]
                _ ≤ R * 2 * Real.exp (-(t * R)) * R := by gcongr
                _ = 2 * R ^ 2 * Real.exp (-(t * R)) := by ring
      _ = 2 * R ^ 2 * Real.exp (-(t * R)) := by
            simp [Measure.real, Real.volume_Ioc]
  have hL_int : IntegrableOn (fun u : ℝ => φ (u : ℂ)) (Ioi (0 : ℝ)) := by
    refine (integrable_u_exp_neg t ht).mono'
      (Continuous.aestronglyMeasurable (by dsimp [φ]; fun_prop)) ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_
    have hup : 0 < u := hu
    dsimp [φ]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hup.le, Complex.norm_exp]
    have hre : (-(t : ℂ) * (u : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (u : ℂ) ^ 2).re =
        -(t * u) := by
      have htmp : -(t : ℂ) * (u : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (u : ℂ) ^ 2 =
          ((-(t * u) : ℝ) : ℂ) + ((2 * Real.pi * (k : ℝ) * u ^ 2 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [htmp]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    rw [hre]
  have hR_int : IntegrableOn (fun r : ℝ => φ ((r : ℂ) * (1 + Complex.I)) * (1 + Complex.I))
      (Ioi (0 : ℝ)) := by
    refine ((integrable_u_exp_neg t ht).const_mul 2).mono'
      (Continuous.aestronglyMeasurable (by dsimp [φ]; fun_prop)) ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun r hr => ?_
    have hrp : 0 < r := hr
    have he := hnorm_exp_le r 1 hrp.le zero_le_one
    dsimp [φ]
    have hcalc : ‖(r : ℂ) * (1 + Complex.I) *
        Complex.exp (-(t : ℂ) * ((r : ℂ) * (1 + Complex.I)) +
          2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((r : ℂ) * (1 + Complex.I)) ^ 2) *
        (1 + Complex.I)‖ =
      r * ‖(1 : ℂ) + Complex.I‖ ^ 2 *
        ‖Complex.exp (-(t : ℂ) * ((r : ℂ) * (1 + Complex.I)) +
          2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((r : ℂ) * (1 + Complex.I)) ^ 2)‖ := by
      simp [Real.norm_of_nonneg hrp.le]; ring
    rw [hcalc]
    have h1Isq : ‖(1 : ℂ) + Complex.I‖ ^ 2 = 2 := by
      have : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
        rw [Complex.norm_def, Complex.normSq_apply]; norm_num
      rw [this, Real.sq_sqrt (by norm_num)]
    rw [h1Isq]
    calc r * 2 * ‖Complex.exp (-(t : ℂ) * ((r : ℂ) * (1 + Complex.I)) +
            2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((r : ℂ) * (1 + Complex.I)) ^ 2)‖
        ≤ r * 2 * Real.exp (-(t * r)) := by gcongr; simpa using he
      _ = 2 * (r * Real.exp (-(t * r))) := by ring
  have htL := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hL_int tendsto_id
  have htR := (intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hR_int tendsto_id).sub hF_tendsto
  rw [sub_zero] at htR
  have htL' : Tendsto (fun R : ℝ => (∫ r in (0 : ℝ)..R, φ ((r : ℂ) * (1 + Complex.I)) *
      (1 + Complex.I)) - F R) atTop (𝓝 (∫ u in Ioi (0 : ℝ), φ (u : ℂ))) :=
    htL.congr' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR; exact hftc_R R hR)
  exact tendsto_nhds_unique htL' htR

private lemma fourier_h_pos (t : ℝ) (ht : 0 < t) (k : ℕ) (hk : 1 ≤ k) :
    𝓕 (fun x : ℝ => (Real.exp (-(t * Real.sqrt |x|)) : ℂ)) (k : ℝ) =
      ((8 * ∫ r in Ioi (0 : ℝ), r * Real.exp (-(t * r)) * Real.sin (t * r) *
        Real.exp (-(4 * Real.pi * (k : ℝ) * r ^ 2)) : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hconv : ∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * (k : ℝ)) * Complex.I) •
      (Real.exp (-(t * Real.sqrt |v|)) : ℂ) =
    ∫ v : ℝ, Complex.exp (↑(2 * Real.pi * v * (k : ℝ)) * Complex.I) *
      (Real.exp (-(t * Real.sqrt |v|)) : ℂ) := by
    simp only [smul_eq_mul]
    rw [← integral_neg_real
      (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * (k : ℝ)) * Complex.I) *
        (Real.exp (-(t * Real.sqrt |v|)) : ℂ))]
    congr 1; funext v; simp [mul_neg, neg_mul]
  rw [hconv]
  have hint_c : Integrable (fun v : ℝ => Complex.exp (↑(2 * Real.pi * v * (k : ℝ)) * Complex.I) *
      (Real.exp (-(t * Real.sqrt |v|)) : ℂ)) := by
    refine (integrable_exp_neg_sqrt_abs t ht).mono' (by fun_prop) (Eventually.of_forall fun v => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp]
    simp
  have hsplit : ∫ v : ℝ, Complex.exp (↑(2 * Real.pi * v * (k : ℝ)) * Complex.I) *
        (Real.exp (-(t * Real.sqrt |v|)) : ℂ) =
      ((2 * ∫ x in Ioi (0 : ℝ), Real.cos (2 * Real.pi * x * (k : ℝ)) *
        Real.exp (-(t * Real.sqrt x)) : ℝ) : ℂ) := by
    have h1 := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hint_c
    rw [← h1]
    have hIic : ∫ v in (Ioi (0 : ℝ))ᶜ, Complex.exp (↑(2 * Real.pi * v * (k : ℝ)) * Complex.I) *
          (Real.exp (-(t * Real.sqrt |v|)) : ℂ) =
        ∫ x in Ioi (0 : ℝ), Complex.exp (↑(-2 * Real.pi * x * (k : ℝ)) * Complex.I) *
          (Real.exp (-(t * Real.sqrt x)) : ℂ) := by
      rw [compl_Ioi]
      have h := integral_comp_neg_Ioi (0 : ℝ)
        (fun v : ℝ => Complex.exp (↑(2 * Real.pi * v * (k : ℝ)) * Complex.I) *
          (Real.exp (-(t * Real.sqrt |v|)) : ℂ))
      rw [neg_zero] at h
      rw [← h]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hxp : 0 < x := hx
      simp [abs_of_pos hxp, mul_neg, neg_mul]
    have hIoi : ∫ x in Ioi (0 : ℝ), Complex.exp (↑(2 * Real.pi * x * (k : ℝ)) * Complex.I) *
          (Real.exp (-(t * Real.sqrt |x|)) : ℂ) =
        ∫ x in Ioi (0 : ℝ), Complex.exp (↑(2 * Real.pi * x * (k : ℝ)) * Complex.I) *
          (Real.exp (-(t * Real.sqrt x)) : ℂ) :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx => by
        have hxp : 0 < x := hx
        simp [abs_of_pos hxp]
    rw [hIoi, hIic]
    have hi1 : IntegrableOn (fun x : ℝ => Complex.exp (↑(2 * Real.pi * x * (k : ℝ)) * Complex.I) *
        (Real.exp (-(t * Real.sqrt x)) : ℂ)) (Ioi (0 : ℝ)) :=
      hint_c.integrableOn.congr_fun (fun x hx => by
        have hxp : 0 < x := hx
        simp [abs_of_pos hxp]) measurableSet_Ioi
    have hi2 : IntegrableOn (fun x : ℝ => Complex.exp (↑(-2 * Real.pi * x * (k : ℝ)) * Complex.I) *
        (Real.exp (-(t * Real.sqrt x)) : ℂ)) (Ioi (0 : ℝ)) := by
      refine hi1.norm.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
      simp [Complex.norm_exp]
    rw [← integral_add hi1 hi2]
    have hpt : (fun x : ℝ =>
        Complex.exp (↑(2 * Real.pi * x * (k : ℝ)) * Complex.I) * (Real.exp (-(t * Real.sqrt x)) : ℂ) +
        Complex.exp (↑(-2 * Real.pi * x * (k : ℝ)) * Complex.I) * (Real.exp (-(t * Real.sqrt x)) : ℂ)) =
      fun x : ℝ => ((2 * (Real.cos (2 * Real.pi * x * (k : ℝ)) * Real.exp (-(t * Real.sqrt x))) : ℝ) : ℂ) := by
      funext x
      rw [Complex.exp_mul_I, Complex.exp_mul_I,
          show ((-2 * Real.pi * x * (k : ℝ) : ℝ) : ℂ) = -((2 * Real.pi * x * (k : ℝ) : ℝ) : ℂ) by push_cast; ring,
          Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast; ring
    rw [hpt, setIntegral_ofReal_complex (fun x : ℝ =>
      2 * (Real.cos (2 * Real.pi * x * (k : ℝ)) * Real.exp (-(t * Real.sqrt x)))),
      integral_const_mul]
  rw [hsplit]
  congr 1
  let g : ℝ → ℂ := fun x =>
    Complex.exp (-(t * Real.sqrt x : ℝ) + ↑(2 * Real.pi * x * (k : ℝ)) * Complex.I)
  have hg_int : IntegrableOn g (Ioi (0 : ℝ)) := by
    refine hint_c.integrableOn.congr_fun ?_ measurableSet_Ioi
    intro x hx
    have hxp : 0 < x := hx
    dsimp [g]
    rw [abs_of_pos hxp, Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp, mul_comm]
  have hre : ∫ x in Ioi (0 : ℝ), Real.cos (2 * Real.pi * x * (k : ℝ)) * Real.exp (-(t * Real.sqrt x)) =
      (∫ x in Ioi (0 : ℝ), g x).re := by
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hg_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    dsimp [g]
    rw [Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, sub_zero, add_zero, mul_one, mul_comm]
  have hsub : ∫ x in Ioi (0 : ℝ), g x =
      2 * ∫ u in Ioi (0 : ℝ), (u : ℂ) * Complex.exp (-(t : ℂ) * (u : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (u : ℂ) ^ 2) := by
    have h := integral_comp_rpow_Ioi g (show (2 : ℝ) ≠ 0 by norm_num)
    rw [← h, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hup : 0 < u := hu
    dsimp [g]
    rw [abs_of_pos (show (0 : ℝ) < 2 by norm_num), show (2 : ℝ) - 1 = 1 by norm_num,
      Real.rpow_one, Real.rpow_two, Real.sqrt_sq hup.le]
    push_cast; ring
  rw [hre, hsub, ray_rotate t ht k hk]
  have hmul : (2 : ℂ) * ∫ r in Ioi (0 : ℝ),
        ((r : ℂ) * (1 + Complex.I)) *
          Complex.exp (-(t : ℂ) * ((r : ℂ) * (1 + Complex.I)) +
            2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((r : ℂ) * (1 + Complex.I)) ^ 2) *
          (1 + Complex.I) =
      ∫ r in Ioi (0 : ℝ),
        (2 : ℂ) * (((r : ℂ) * (1 + Complex.I)) *
          Complex.exp (-(t : ℂ) * ((r : ℂ) * (1 + Complex.I)) +
            2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((r : ℂ) * (1 + Complex.I)) ^ 2) *
          (1 + Complex.I)) := (integral_const_mul _ _).symm
  rw [hmul]
  have harg_eq : ∀ r : ℝ,
      -(t : ℂ) * ((r : ℂ) * (1 + Complex.I)) +
        2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((r : ℂ) * (1 + Complex.I)) ^ 2 =
      ((-(t * r) - 4 * Real.pi * (k : ℝ) * r ^ 2 : ℝ) : ℂ) +
        ((-(t * r) : ℝ) : ℂ) * Complex.I := by
    intro r
    have hsq : ((r : ℂ) * (1 + Complex.I)) ^ 2 = ((2 * r ^ 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; rw [mul_pow, add_sq, Complex.I_sq]; ring
    rw [hsq]
    push_cast
    linear_combination (2 * (Real.pi : ℂ) * (k : ℂ) * (2 * (r : ℂ) ^ 2)) * Complex.I_sq
  have hray_int : IntegrableOn (fun r : ℝ =>
        (2 : ℂ) * (((r : ℂ) * (1 + Complex.I)) *
          Complex.exp (-(t : ℂ) * ((r : ℂ) * (1 + Complex.I)) +
            2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((r : ℂ) * (1 + Complex.I)) ^ 2) *
          (1 + Complex.I))) (Ioi (0 : ℝ)) := by
    refine ((integrable_u_exp_neg t ht).const_mul 4).mono' (by fun_prop) ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun r hr => ?_
    have hrp : 0 < r := hr
    have hre_arg : (-(t : ℂ) * ((r : ℂ) * (1 + Complex.I)) +
        2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((r : ℂ) * (1 + Complex.I)) ^ 2).re =
      -(t * r) - 4 * Real.pi * (k : ℝ) * r ^ 2 := by
      rw [harg_eq]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    have h1Isq : ‖(1 : ℂ) + Complex.I‖ ^ 2 = 2 := by
      have : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
        rw [Complex.norm_def, Complex.normSq_apply]; norm_num
      rw [this, Real.sq_sqrt (by norm_num)]
    calc ‖(2 : ℂ) * (((r : ℂ) * (1 + Complex.I)) *
            Complex.exp (-(t : ℂ) * ((r : ℂ) * (1 + Complex.I)) +
              2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((r : ℂ) * (1 + Complex.I)) ^ 2) *
            (1 + Complex.I))‖
        = 2 * r * ‖(1 : ℂ) + Complex.I‖ ^ 2 *
            Real.exp (-(t * r) - 4 * Real.pi * (k : ℝ) * r ^ 2) := by
            simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hrp.le,
              Complex.norm_exp, hre_arg]
            ring
      _ = 4 * r * Real.exp (-(t * r) - 4 * Real.pi * (k : ℝ) * r ^ 2) := by rw [h1Isq]; ring
      _ ≤ 4 * r * Real.exp (-(t * r)) := by
            gcongr; linarith [show 0 ≤ 4 * Real.pi * (k : ℝ) * r ^ 2 by positivity]
      _ = 4 * (r * Real.exp (-(t * r))) := by ring
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hray_int]
  have hpt_re : ∫ r in Ioi (0 : ℝ), Complex.reCLM
        ((2 : ℂ) * (((r : ℂ) * (1 + Complex.I)) *
          Complex.exp (-(t : ℂ) * ((r : ℂ) * (1 + Complex.I)) +
            2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((r : ℂ) * (1 + Complex.I)) ^ 2) *
          (1 + Complex.I))) =
      ∫ r in Ioi (0 : ℝ), 4 * (r * Real.exp (-(t * r)) * Real.sin (t * r) *
        Real.exp (-(4 * Real.pi * (k : ℝ) * r ^ 2))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    rw [Complex.reCLM_apply]
    have hpre : (2 : ℂ) * (((r : ℂ) * (1 + Complex.I)) *
        Complex.exp (-(t : ℂ) * ((r : ℂ) * (1 + Complex.I)) +
          2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((r : ℂ) * (1 + Complex.I)) ^ 2) *
        (1 + Complex.I)) =
      ((4 * r * Real.exp (-(t * r) - 4 * Real.pi * (k : ℝ) * r ^ 2) : ℝ) : ℂ) *
        (((Real.sin (t * r) : ℝ) : ℂ) + ((Real.cos (t * r) : ℝ) : ℂ) * Complex.I) := by
      rw [harg_eq, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp,
          show ((-(t * r) : ℝ) : ℂ) = -((t * r : ℝ) : ℂ) by push_cast; ring,
          Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      set E : ℂ := ((Real.exp (-(t * r) - 4 * Real.pi * (k : ℝ) * r ^ 2) : ℝ) : ℂ)
      set C0 : ℂ := ((Real.cos (t * r) : ℝ) : ℂ)
      set S0 : ℂ := ((Real.sin (t * r) : ℝ) : ℂ)
      have hII : (1 + Complex.I) * (1 + Complex.I) = 2 * Complex.I := by
        calc (1 + Complex.I) * (1 + Complex.I) = 1 + 2 * Complex.I + Complex.I ^ 2 := by ring
          _ = 2 * Complex.I := by rw [Complex.I_sq]; ring
      have hrot : Complex.I * (C0 + -S0 * Complex.I) = S0 + C0 * Complex.I := by
        calc Complex.I * (C0 + -S0 * Complex.I) = C0 * Complex.I - S0 * Complex.I ^ 2 := by ring
          _ = S0 + C0 * Complex.I := by rw [Complex.I_sq]; ring
      calc (2 : ℂ) * ((r : ℂ) * (1 + Complex.I) * (E * (C0 + -S0 * Complex.I)) * (1 + Complex.I))
          = (2 : ℂ) * (r : ℂ) * E * ((1 + Complex.I) * (1 + Complex.I)) * (C0 + -S0 * Complex.I) := by ring
        _ = (4 * r : ℝ) * E * (Complex.I * (C0 + -S0 * Complex.I)) := by rw [hII]; push_cast; ring
        _ = ((4 * r * Real.exp (-(t * r) - 4 * Real.pi * (k : ℝ) * r ^ 2) : ℝ) : ℂ) * (S0 + C0 * Complex.I) := by
              rw [hrot]; dsimp [E]; push_cast; ring
    rw [hpre]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    rw [show -(t * r) - 4 * Real.pi * (k : ℝ) * r ^ 2 =
        -(t * r) + -(4 * Real.pi * (k : ℝ) * r ^ 2) by ring, Real.exp_add]
    ring
  rw [hpt_re, integral_const_mul]
  ring

private lemma fourier_h_neg (t : ℝ) (w : ℝ) :
    𝓕 (fun x : ℝ => (Real.exp (-(t * Real.sqrt |x|)) : ℂ)) (-w) =
      𝓕 (fun x : ℝ => (Real.exp (-(t * Real.sqrt |x|)) : ℂ)) w := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  rw [← integral_neg_real (fun v : ℝ =>
    Complex.exp (↑(-2 * Real.pi * v * w) * Complex.I) •
      (Real.exp (-(t * Real.sqrt |v|)) : ℂ))]
  congr 1; funext v; simp [mul_neg, neg_mul]

private lemma integrable_gauss_scaled (t m : ℝ) (hm : 0 < m) :
    IntegrableOn (fun r : ℝ => t * (r ^ 2 * Real.exp (-(4 * Real.pi * m * r ^ 2))))
      (Ioi (0 : ℝ)) := by
  set s : ℝ := Real.sqrt m
  have hs : 0 < s := Real.sqrt_pos.mpr hm
  have hs2 : s ^ 2 = m := Real.sq_sqrt hm.le
  have hcomp : IntegrableOn
      (fun r : ℝ => (s * r) ^ 2 * Real.exp (-(4 * Real.pi * (s * r) ^ 2))) (Ioi (0 : ℝ)) :=
    (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ => u ^ 2 * Real.exp (-(4 * Real.pi * u ^ 2))) 0 hs).mpr
      (by simpa [mul_zero] using integrable_u2_exp_neg_4pi)
  have hscaled : IntegrableOn
      (fun r : ℝ => (t / m) * ((s * r) ^ 2 * Real.exp (-(4 * Real.pi * (s * r) ^ 2)))) (Ioi (0 : ℝ)) :=
    hcomp.const_mul (t / m)
  exact hscaled.congr_fun (fun r _ => by simp only [mul_pow, hs2]; field_simp) measurableSet_Ioi

private lemma term_integral_norm_le (t : ℝ) (ht : 0 < t) (k : ℕ) :
    ∫ r in Ioi (0 : ℝ),
        ‖r * Real.exp (-(t * r)) * Real.sin (t * r) *
          Real.exp (-(4 * Real.pi * ((k + 1 : ℕ) : ℝ) * r ^ 2))‖ ≤
      (t * ∫ u in Ioi (0 : ℝ), u ^ 2 * Real.exp (-(4 * Real.pi * u ^ 2))) *
        (((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by
  set m : ℝ := ((k + 1 : ℕ) : ℝ)
  have hm : 0 < m := by positivity
  set s : ℝ := Real.sqrt m
  have hs : 0 < s := Real.sqrt_pos.mpr hm
  have hs2 : s ^ 2 = m := Real.sq_sqrt hm.le
  have hdom_int := integrable_gauss_scaled t m hm
  have hterm_int : IntegrableOn (fun r : ℝ =>
      ‖r * Real.exp (-(t * r)) * Real.sin (t * r) *
        Real.exp (-(4 * Real.pi * m * r ^ 2))‖) (Ioi (0 : ℝ)) := by
    refine hdom_int.mono' (by fun_prop) ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun r hr => ?_
    have hrp : 0 < r := hr
    simp only [norm_norm]
    have h1 : Real.exp (-(t * r)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 : |Real.sin (t * r)| ≤ t * r := by
      have := Real.abs_sin_le_abs (x := t * r)
      rwa [abs_of_pos (by positivity : 0 < t * r)] at this
    calc ‖r * Real.exp (-(t * r)) * Real.sin (t * r) * Real.exp (-(4 * Real.pi * m * r ^ 2))‖
        = r * Real.exp (-(t * r)) * |Real.sin (t * r)| *
            Real.exp (-(4 * Real.pi * m * r ^ 2)) := by
            simp [Real.norm_of_nonneg hrp.le, Real.norm_of_nonneg (Real.exp_pos _).le]
      _ ≤ r * 1 * (t * r) * Real.exp (-(4 * Real.pi * m * r ^ 2)) := by gcongr
      _ = t * (r ^ 2 * Real.exp (-(4 * Real.pi * m * r ^ 2))) := by ring
  have hle : ∫ r in Ioi (0 : ℝ),
        ‖r * Real.exp (-(t * r)) * Real.sin (t * r) *
          Real.exp (-(4 * Real.pi * m * r ^ 2))‖ ≤
      ∫ r in Ioi (0 : ℝ), t * (r ^ 2 * Real.exp (-(4 * Real.pi * m * r ^ 2))) := by
    refine setIntegral_mono_on hterm_int hdom_int measurableSet_Ioi fun r hr => ?_
    have hrp : 0 < r := hr
    have h1 : Real.exp (-(t * r)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 : |Real.sin (t * r)| ≤ t * r := by
      have := Real.abs_sin_le_abs (x := t * r)
      rwa [abs_of_pos (by positivity : 0 < t * r)] at this
    calc ‖r * Real.exp (-(t * r)) * Real.sin (t * r) * Real.exp (-(4 * Real.pi * m * r ^ 2))‖
        = r * Real.exp (-(t * r)) * |Real.sin (t * r)| *
            Real.exp (-(4 * Real.pi * m * r ^ 2)) := by
            simp [Real.norm_of_nonneg hrp.le, Real.norm_of_nonneg (Real.exp_pos _).le]
      _ ≤ r * 1 * (t * r) * Real.exp (-(4 * Real.pi * m * r ^ 2)) := by gcongr
      _ = t * (r ^ 2 * Real.exp (-(4 * Real.pi * m * r ^ 2))) := by ring
  have heval : ∫ r in Ioi (0 : ℝ), t * (r ^ 2 * Real.exp (-(4 * Real.pi * m * r ^ 2))) =
      (t * ∫ u in Ioi (0 : ℝ), u ^ 2 * Real.exp (-(4 * Real.pi * u ^ 2))) *
        m ^ (-(3 / 2 : ℝ)) := by
    rw [integral_const_mul]
    have hsub : ∫ r in Ioi (0 : ℝ), (s * r) ^ 2 * Real.exp (-(4 * Real.pi * (s * r) ^ 2)) =
        s⁻¹ * ∫ u in Ioi (0 : ℝ), u ^ 2 * Real.exp (-(4 * Real.pi * u ^ 2)) := by
      have h := integral_comp_mul_left_Ioi
        (fun u : ℝ => u ^ 2 * Real.exp (-(4 * Real.pi * u ^ 2))) (0 : ℝ) hs
      simpa [mul_zero] using h
    have hfac : ∫ r in Ioi (0 : ℝ), r ^ 2 * Real.exp (-(4 * Real.pi * m * r ^ 2)) =
        m⁻¹ * ∫ r in Ioi (0 : ℝ), (s * r) ^ 2 * Real.exp (-(4 * Real.pi * (s * r) ^ 2)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
      simp only [mul_pow, hs2]; field_simp
    have hpow : m⁻¹ * s⁻¹ = m ^ (-(3 / 2 : ℝ)) := by
      have hm1 : m⁻¹ = m ^ (-1 : ℝ) := (Real.rpow_neg_one m).symm
      have hs1 : s⁻¹ = m ^ (-(1 / 2 : ℝ)) := by
        dsimp [s]; rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hm.le]
      rw [hm1, hs1, ← Real.rpow_add hm]; norm_num
    rw [hfac, hsub, ← mul_assoc, ← hpow]; ring
  linarith [hle, heval]

private lemma hasSum_int_split {α : Type*} [NormedAddCommGroup α] [CompleteSpace α]
    {f : ℤ → α}
    (hpos : Summable fun k : ℕ => f ((k + 1 : ℕ) : ℤ))
    (hneg : Summable fun k : ℕ => f (-((k + 1 : ℕ) : ℤ))) :
    HasSum f (f 0 + ∑' k : ℕ, f ((k + 1 : ℕ) : ℤ) + ∑' k : ℕ, f (-((k + 1 : ℕ) : ℤ))) := by
  have h1 : HasSum (fun x : ℤ => if x = 0 then f x else 0) (f 0) := by
    simpa using hasSum_single (0 : ℤ) (f := fun x : ℤ => if x = 0 then f x else 0)
      (fun b hb => if_neg hb)
  have h2 : HasSum (fun x : ℤ => if 0 < x then f x else 0) (∑' k : ℕ, f ((k + 1 : ℕ) : ℤ)) := by
    let e : ℕ → ℤ := fun k => ((k + 1 : ℕ) : ℤ)
    have hinj : Function.Injective e := fun a b h => by dsimp [e] at h; omega
    have hcomp : HasSum ((fun x : ℤ => if 0 < x then f x else 0) ∘ e)
        (∑' k : ℕ, f ((k + 1 : ℕ) : ℤ)) :=
      hpos.hasSum.congr_fun fun k => by simp [e]
    exact (hinj.hasSum_iff fun x hx => by
      have hle : ¬ (0 < x) := fun hpx => hx ⟨(x - 1).toNat, by dsimp [e]; omega⟩
      simp [hle]).mp hcomp
  have h3 : HasSum (fun x : ℤ => if x < 0 then f x else 0) (∑' k : ℕ, f (-((k + 1 : ℕ) : ℤ))) := by
    let e : ℕ → ℤ := fun k => -((k + 1 : ℕ) : ℤ)
    have hinj : Function.Injective e := fun a b h => by dsimp [e] at h; omega
    have hcomp : HasSum ((fun x : ℤ => if x < 0 then f x else 0) ∘ e)
        (∑' k : ℕ, f (-((k + 1 : ℕ) : ℤ))) :=
      hneg.hasSum.congr_fun fun k => by
        change (if -((k + 1 : ℕ) : ℤ) < 0 then f (-((k + 1 : ℕ) : ℤ)) else 0) = f (-((k + 1 : ℕ) : ℤ))
        rw [if_pos (by omega)]
    exact (hinj.hasSum_iff fun x hx => by
      have hle : ¬ (x < 0) := fun hnx => hx ⟨(-x - 1).toNat, by dsimp [e]; omega⟩
      simp [hle]).mp hcomp
  refine ((h1.add h2).add h3).congr_fun fun x => ?_
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · simp [hlt, hlt.ne, not_lt.mpr hlt.le]
  · simp
  · simp [hgt, hgt.ne', not_lt.mpr hgt.le]

private lemma summable_fourier_and_sum (t : ℝ) (ht : 0 < t) :
    let h : ℝ → ℂ := fun x => (Real.exp (-(t * Real.sqrt |x|)) : ℂ)
    (Summable fun k : ℤ => 𝓕 h k) ∧
    (∑' k : ℤ, 𝓕 h k) = (4 / t ^ 2 : ℂ) +
      16 * ∫ r in Ioi (0 : ℝ),
        (r : ℂ) * Complex.exp (-(t : ℂ) * (r : ℂ)) * Complex.sin ((t : ℂ) * (r : ℂ)) /
          ((Real.exp (4 * Real.pi * r ^ 2) - 1 : ℝ) : ℂ) := by
  intro h
  set C : ℝ := t * ∫ u in Ioi (0 : ℝ), u ^ 2 * Real.exp (-(4 * Real.pi * u ^ 2))
  have hsum_rpow : Summable fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have h1 : Summable fun n : ℕ => ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
      Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)
    have h2 := h1.comp_injective Nat.succ_injective
    refine h2.congr fun k => ?_
    exact (Real.rpow_neg (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)) (3 / 2 : ℝ)).symm
  let Fterm : ℕ → ℝ → ℝ := fun k r =>
    r * Real.exp (-(t * r)) * Real.sin (t * r) *
      Real.exp (-(4 * Real.pi * ((k + 1 : ℕ) : ℝ) * r ^ 2))
  have hF_int : ∀ k : ℕ, IntegrableOn (Fterm k) (Ioi (0 : ℝ)) := by
    intro k
    have hm : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
    refine (integrable_gauss_scaled t ((k + 1 : ℕ) : ℝ) hm).mono' (by dsimp [Fterm]; fun_prop) ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun r hr => ?_
    have hrp : 0 < r := hr
    have h1 : Real.exp (-(t * r)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 : |Real.sin (t * r)| ≤ t * r := by
      have := Real.abs_sin_le_abs (x := t * r)
      rwa [abs_of_pos (by positivity : 0 < t * r)] at this
    dsimp [Fterm]
    calc ‖r * Real.exp (-(t * r)) * Real.sin (t * r) *
            Real.exp (-(4 * Real.pi * ((k + 1 : ℕ) : ℝ) * r ^ 2))‖
        = r * Real.exp (-(t * r)) * |Real.sin (t * r)| *
            Real.exp (-(4 * Real.pi * ((k + 1 : ℕ) : ℝ) * r ^ 2)) := by
            simp [Real.norm_of_nonneg hrp.le, Real.norm_of_nonneg (Real.exp_pos _).le]
      _ ≤ r * 1 * (t * r) * Real.exp (-(4 * Real.pi * ((k + 1 : ℕ) : ℝ) * r ^ 2)) := by gcongr
      _ = t * (r ^ 2 * Real.exp (-(4 * Real.pi * ((k + 1 : ℕ) : ℝ) * r ^ 2))) := by ring
  have hF_sum_norm : Summable fun k : ℕ => ∫ r in Ioi (0 : ℝ), ‖Fterm k r‖ :=
    Summable.of_nonneg_of_le
      (fun k => setIntegral_nonneg measurableSet_Ioi fun r _ => norm_nonneg _)
      (fun k => term_integral_norm_le t ht k)
      (hsum_rpow.mul_left C)
  have hF_sum : Summable fun k : ℕ => 𝓕 h ((k + 1 : ℕ) : ℝ) := by
    refine Summable.of_norm_bounded (g := fun k => 8 * (C * ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))))
      ((hsum_rpow.mul_left C).mul_left 8) fun k => ?_
    rw [fourier_h_pos t ht (k + 1) (Nat.succ_pos k)]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    have h1 : |∫ r in Ioi (0 : ℝ), Fterm k r| ≤ ∫ r in Ioi (0 : ℝ), ‖Fterm k r‖ := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (Fterm k)
    have h2 := term_integral_norm_le t ht k
    linarith
  let gZ : ℤ → ℂ := fun k => 𝓕 h (k : ℝ)
  have h_pos_sum : Summable fun k : ℕ => gZ ((k + 1 : ℕ) : ℤ) :=
    hF_sum.congr fun k => by dsimp [gZ]; congr 1
  have h_neg_sum : Summable fun k : ℕ => gZ (-((k + 1 : ℕ) : ℤ)) :=
    hF_sum.congr fun k => by
      dsimp [gZ]; rw [Int.cast_neg]
      rw [show (((k : ℤ) + 1 : ℤ) : ℝ) = ((k + 1 : ℕ) : ℝ) by push_cast; rfl]
      exact (fourier_h_neg t ((k + 1 : ℕ) : ℝ)).symm
  have hZ_hs : HasSum gZ
      (gZ 0 + ∑' k : ℕ, gZ ((k + 1 : ℕ) : ℤ) + ∑' k : ℕ, gZ (-((k + 1 : ℕ) : ℤ))) :=
    hasSum_int_split (f := gZ) h_pos_sum h_neg_sum
  refine ⟨hZ_hs.summable, ?_⟩
  have hswap : ∑' k : ℕ, ∫ r in Ioi (0 : ℝ), Fterm k r =
      ∫ r in Ioi (0 : ℝ),
        r * Real.exp (-(t * r)) * Real.sin (t * r) / (Real.exp (4 * Real.pi * r ^ 2) - 1) := by
    rw [integral_tsum_of_summable_integral_norm hF_int hF_sum_norm]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hrp : 0 < r := hr
    set q : ℝ := Real.exp (-(4 * Real.pi * r ^ 2))
    have hq_pos : 0 < q := Real.exp_pos _
    have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, sq_pos_of_pos hrp])
    have hts : ∑' k : ℕ, Fterm k r =
        r * Real.exp (-(t * r)) * Real.sin (t * r) * (q * ∑' k : ℕ, q ^ k) := by
      rw [← tsum_mul_left, ← tsum_mul_left]
      congr 1; funext k
      dsimp [Fterm, q]
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 2; push_cast; ring
    rw [hts, tsum_geometric_of_lt_one hq_pos.le hq_lt]
    have hden_eq : q * (1 - q)⁻¹ = (Real.exp (4 * Real.pi * r ^ 2) - 1)⁻¹ := by
      dsimp [q]
      have hpos : 0 < Real.exp (4 * Real.pi * r ^ 2) := Real.exp_pos _
      rw [Real.exp_neg]
      field_simp
    rw [hden_eq, div_eq_mul_inv]
  have hneg_eq : ∑' k : ℕ, gZ (-((k + 1 : ℕ) : ℤ)) =
      ∑' k : ℕ, gZ ((k + 1 : ℕ) : ℤ) := by
    congr 1; funext k
    dsimp [gZ]; rw [Int.cast_neg]
    rw [show (((k : ℤ) + 1 : ℤ) : ℝ) = ((k + 1 : ℕ) : ℝ) by push_cast; rfl]
    exact fourier_h_neg t ((k + 1 : ℕ) : ℝ)
  have hpos_eq : ∑' k : ℕ, gZ ((k + 1 : ℕ) : ℤ) =
      8 * ∫ r in Ioi (0 : ℝ),
        ((r : ℂ) * Complex.exp (-(t : ℂ) * (r : ℂ)) * Complex.sin ((t : ℂ) * (r : ℂ)) /
          ((Real.exp (4 * Real.pi * r ^ 2) - 1 : ℝ) : ℂ)) := by
    have h1 : ∑' k : ℕ, gZ ((k + 1 : ℕ) : ℤ) =
        ((8 * ∑' k : ℕ, ∫ r in Ioi (0 : ℝ), Fterm k r : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_tsum]
      have hmul : ((8 : ℝ) : ℂ) * ∑' k : ℕ, ((∫ r in Ioi (0 : ℝ), Fterm k r : ℝ) : ℂ) =
          ∑' k : ℕ, ((8 * ∫ r in Ioi (0 : ℝ), Fterm k r : ℝ) : ℂ) := by
        rw [← tsum_mul_left]; congr 1; funext k; rw [Complex.ofReal_mul]
      rw [hmul]
      congr 1; funext k
      dsimp [gZ]
      rw [show (((k : ℤ) + 1 : ℤ) : ℝ) = ((k + 1 : ℕ) : ℝ) by push_cast; rfl]
      exact fourier_h_pos t ht (k + 1) (Nat.succ_pos k)
    rw [h1, hswap, Complex.ofReal_mul, show ((8 : ℝ) : ℂ) = 8 by norm_num]
    congr 1
    rw [← setIntegral_ofReal_complex (fun r : ℝ =>
      r * Real.exp (-(t * r)) * Real.sin (t * r) / (Real.exp (4 * Real.pi * r ^ 2) - 1))]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_exp,
        Complex.ofReal_sin, Complex.ofReal_neg, Complex.ofReal_mul, neg_mul]
  have hZ_eq : ∑' k : ℤ, gZ k =
      gZ 0 + ∑' k : ℕ, gZ ((k + 1 : ℕ) : ℤ) + ∑' k : ℕ, gZ (-((k + 1 : ℕ) : ℤ)) := hZ_hs.tsum_eq
  change ∑' k : ℤ, gZ k = _
  rw [hZ_eq, hneg_eq, hpos_eq]
  have hg0 : gZ 0 = ((4 / t ^ 2 : ℝ) : ℂ) := by
    dsimp [gZ]; rw [Int.cast_zero]; exact fourier_h_zero t ht
  rw [hg0]
  push_cast; ring

private lemma gSeries_eq_gCont (t : ℝ) (ht : 0 < t) :
    (OMA.S_mo_267261_c2.gSeries t : ℂ) = OMA.S_mo_267261_c2.gCont (t : ℂ) := by
  let h : ℝ → ℂ := fun x => (Real.exp (-(t * Real.sqrt |x|)) : ℂ)
  have hc : Continuous h := by dsimp [h]; fun_prop
  have hO : IsBigO (cocompact ℝ) h (fun x : ℝ => |x| ^ (-(2 : ℝ))) := by
    refine IsBigO.of_bound (24 / t ^ 4) ?_
    have hev : ∀ᶠ x : ℝ in cocompact ℝ, 1 ≤ |x| := by
      rw [cocompact_eq_atBot_atTop, eventually_sup]
      constructor
      · filter_upwards [eventually_le_atBot (-1 : ℝ)] with x hx
        rw [abs_of_neg (by linarith)]; linarith
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        rw [abs_of_pos (by linarith)]; linarith
    filter_upwards [hev] with x hx
    have hxp : 0 < |x| := by linarith
    have hu : 0 ≤ t * Real.sqrt |x| := by positivity
    have hpoly : (t * Real.sqrt |x|) ^ 4 / 24 ≤ Real.exp (t * Real.sqrt |x|) := by
      have hs := Real.sum_le_exp_of_nonneg hu 5
      simp [Finset.sum_range_succ, Nat.factorial] at hs
      have hnon : 0 ≤ (t * Real.sqrt |x|) ^ 2 := by positivity
      have hnon3 : 0 ≤ (t * Real.sqrt |x|) ^ 3 := by positivity
      linarith
    have hsq4 : (Real.sqrt |x|) ^ 4 = |x| ^ 2 := by
      calc (Real.sqrt |x|) ^ 4 = ((Real.sqrt |x|) ^ 2) ^ 2 := by ring
        _ = |x| ^ 2 := by rw [Real.sq_sqrt hxp.le]
    have hbound : Real.exp (-(t * Real.sqrt |x|)) ≤ (24 / t ^ 4) * |x| ^ (-(2 : ℝ)) := by
      rw [Real.exp_neg, Real.rpow_neg hxp.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hden : t ^ 4 * |x| ^ 2 / 24 ≤ Real.exp (t * Real.sqrt |x|) := by
        calc t ^ 4 * |x| ^ 2 / 24 = (t * Real.sqrt |x|) ^ 4 / 24 := by rw [mul_pow, hsq4]
          _ ≤ Real.exp (t * Real.sqrt |x|) := hpoly
      rw [show (24 / t ^ 4) * (|x| ^ 2)⁻¹ = (t ^ 4 * |x| ^ 2 / 24)⁻¹ by field_simp]
      exact inv_anti₀ (by positivity) hden
    dsimp [h]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le,
      abs_of_nonneg (Real.rpow_nonneg hxp.le _)]
    exact hbound
  obtain ⟨hZ_sum, hZ_eq⟩ := summable_fourier_and_sum t ht
  have hpois := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hc
    (show (1 : ℝ) < 2 by norm_num) hO hZ_sum 0
  simp only [zero_add, fourier_eval_zero, mul_one, AddCircle.coe_zero] at hpois
  have hL_sum : Summable fun n : ℤ => h n :=
    summable_of_isBigO (Real.summable_abs_int_rpow (show (1 : ℝ) < 2 by norm_num))
      (hO.comp_tendsto Int.tendsto_coe_cofinite)
  have hsplitL : ∑' n : ℤ, h n = 2 * (OMA.S_mo_267261_c2.gSeries t : ℂ) - 1 := by
    have hnat : Summable fun n : ℕ => Real.exp (-(Real.sqrt (n : ℝ) * t)) := by
      have hc1 : Summable fun n : ℕ => h (n : ℤ) := hL_sum.comp_injective Nat.cast_injective
      refine (Complex.reCLM.summable hc1).congr fun n => ?_
      dsimp [h]; simp [mul_comm]
    let hZ : ℤ → ℂ := fun n => h (n : ℝ)
    have hpos_L : Summable fun n : ℕ => hZ ((n + 1 : ℕ) : ℤ) :=
      hL_sum.comp_injective fun a b hab => by dsimp at hab; omega
    have hneg_L : Summable fun n : ℕ => hZ (-((n + 1 : ℕ) : ℤ)) :=
      hL_sum.comp_injective fun a b hab => by dsimp at hab; omega
    have h0 : ∑' n : ℤ, hZ n =
        hZ 0 + ∑' n : ℕ, hZ ((n + 1 : ℕ) : ℤ) + ∑' n : ℕ, hZ (-((n + 1 : ℕ) : ℤ)) :=
      (hasSum_int_split (f := hZ) hpos_L hneg_L).tsum_eq
    have hev : ∑' n : ℕ, hZ (-((n + 1 : ℕ) : ℤ)) = ∑' n : ℕ, hZ ((n + 1 : ℕ) : ℤ) := by
      congr 1; funext n; dsimp [hZ, h]
      rw [Int.cast_neg, abs_neg]
    have hgs : (OMA.S_mo_267261_c2.gSeries t : ℂ) =
        hZ 0 + ∑' n : ℕ, hZ ((n + 1 : ℕ) : ℤ) := by
      unfold OMA.S_mo_267261_c2.gSeries
      rw [hnat.tsum_eq_zero_add, Complex.ofReal_add, Complex.ofReal_tsum]
      congr 1
      · dsimp [hZ, h]; simp
      · congr 1; funext n
        dsimp [hZ, h]
        rw [show (((n : ℤ) + 1 : ℤ) : ℝ) = ((n + 1 : ℕ) : ℝ) by push_cast; rfl]
        rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))]
        simp [mul_comm]
    have h0_eq : hZ 0 = 1 := by dsimp [hZ, h]; simp
    change ∑' n : ℤ, hZ n = _
    rw [h0, hev, hgs, h0_eq]; ring
  rw [hsplitL, hZ_eq] at hpois
  unfold OMA.S_mo_267261_c2.gCont OMA.S_mo_267261_c2.GEntire
  push_cast at hpois ⊢
  linear_combination hpois / 2

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_267261_c2.main := by
  refine ⟨⟨GEntire_differentiable, GEntire_zero⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro z hz
    have hdiv : DifferentiableAt ℂ (fun w : ℂ => 2 / w ^ 2) z :=
      (differentiableAt_const (2 : ℂ)).div (differentiableAt_pow 2) (pow_ne_zero 2 hz)
    exact (hdiv.add (GEntire_differentiable z)).differentiableWithinAt
  · exact fun t ht => gSeries_eq_gCont t ht
  · have hcont : Tendsto (fun t : ℂ => 2 + t ^ 2 * OMA.S_mo_267261_c2.GEntire t)
        (nhdsWithin 0 {0}ᶜ) (𝓝 2) := by
      have hc : Continuous (fun t : ℂ => 2 + t ^ 2 * OMA.S_mo_267261_c2.GEntire t) :=
        continuous_const.add ((continuous_pow 2).mul GEntire_differentiable.continuous)
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine hcont.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hne : t ≠ 0 := ht
    unfold OMA.S_mo_267261_c2.gCont
    field_simp [hne]
  · intro y hy
    have hz : Complex.I * (y : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hy)
    have hdiv : DifferentiableAt ℂ (fun w : ℂ => 2 / w ^ 2) (Complex.I * (y : ℂ)) :=
      (differentiableAt_const (2 : ℂ)).div (differentiableAt_pow 2) (pow_ne_zero 2 hz)
    exact hdiv.add (GEntire_differentiable _)
  · intro z hz
    have hden_ne : 1 - Complex.exp (-z) ≠ 0 := by
      intro heq
      have hexp : Complex.exp (-z) = 1 := (sub_eq_zero.mp heq).symm
      rw [Complex.exp_eq_one_iff] at hexp
      obtain ⟨k, hk⟩ := hexp
      apply hz (-k)
      have : z = -(2 * Real.pi * Complex.I * (k : ℂ)) := by linear_combination -hk
      push_cast; linear_combination this
    have hd : DifferentiableAt ℂ (fun w : ℂ => 1 - Complex.exp (-w)) z :=
      (differentiableAt_const (1 : ℂ)).sub (differentiableAt_id.neg.cexp)
    exact ((differentiableAt_const (1 : ℂ)).div hd hden_ne).differentiableWithinAt
  · intro k
    have hexp : Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ))) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨-k, by push_cast; ring⟩
    rw [hexp, sub_self]
  · intro t ht
    have hq_pos : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
    have hq_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    refine ⟨?_, ?_, ?_⟩
    · have hgeom : HasSum (fun n : ℕ => (Real.exp (-t)) ^ n) (1 - Real.exp (-t))⁻¹ :=
        hasSum_geometric_of_lt_one hq_pos hq_lt
      rw [one_div]
      refine hgeom.congr_fun fun n => ?_
      rw [← Real.exp_nat_mul]; congr 1; ring
    · have hne : 1 - Real.exp (-t) ≠ 0 := (sub_pos.mpr hq_lt).ne'
      have hne2 : Real.exp (t / 2) - Real.exp (-(t / 2)) ≠ 0 := by
        have hlt : Real.exp (-(t / 2)) < Real.exp (t / 2) := Real.exp_lt_exp.mpr (by linarith)
        linarith
      rw [div_eq_div_iff hne hne2]
      have h1 : Real.exp (t / 2) * Real.exp (-t) = Real.exp (-(t / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    · have hne : 1 - Real.exp (-t) ≠ 0 := (sub_pos.mpr hq_lt).ne'
      have hs : 2 * Real.sinh (t / 2) = Real.exp (t / 2) - Real.exp (-(t / 2)) := by
        rw [Real.sinh_eq]; ring
      rw [hs]
      have hne2 : Real.exp (t / 2) - Real.exp (-(t / 2)) ≠ 0 := by
        have hlt : Real.exp (-(t / 2)) < Real.exp (t / 2) := Real.exp_lt_exp.mpr (by linarith)
        linarith
      rw [div_eq_div_iff hne hne2]
      have h1 : Real.exp (t / 2) * Real.exp (-t) = Real.exp (-(t / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
