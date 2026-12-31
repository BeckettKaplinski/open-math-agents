import OMAStatements.S_mo_237552_c2

open OMA.S_mo_237552_c2 MeasureTheory Filter Real
open scoped Topology FourierTransform

namespace OMA.P_mo_237552_c2

/-! ### Part 1: Elementary Gaussian decay & summability helpers -/

lemma pow_mul_exp_neg_pi_sq_le (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    u ^ m * Real.exp (-Real.pi * u ^ 2) ≤ (m.factorial : ℝ) * Real.exp 1 * Real.exp (-u) := by
  have h1 : u ^ m ≤ (m.factorial : ℝ) * Real.exp u := by
    have := Real.pow_div_factorial_le_exp u hu m
    have hfac : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    calc u ^ m = (u ^ m / (m.factorial : ℝ)) * (m.factorial : ℝ) := by field_simp
      _ ≤ Real.exp u * (m.factorial : ℝ) := by gcongr
      _ = (m.factorial : ℝ) * Real.exp u := by ring
  have h2 : Real.exp u * Real.exp (-Real.pi * u ^ 2) ≤ Real.exp 1 * Real.exp (-u) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    nlinarith [sq_nonneg (u - 1)]
  calc u ^ m * Real.exp (-Real.pi * u ^ 2)
      ≤ ((m.factorial : ℝ) * Real.exp u) * Real.exp (-Real.pi * u ^ 2) := by
        gcongr
    _ = (m.factorial : ℝ) * (Real.exp u * Real.exp (-Real.pi * u ^ 2)) := by ring
    _ ≤ (m.factorial : ℝ) * (Real.exp 1 * Real.exp (-u)) := by gcongr
    _ = (m.factorial : ℝ) * Real.exp 1 * Real.exp (-u) := by ring

lemma integrableOn_pow_mul_exp_neg_pi_sq_scaled (m : ℕ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun u : ℝ => u ^ m * Real.exp (-Real.pi * t * u ^ 2)) (Set.Ioi 0) := by
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hdom : IntegrableOn (fun u : ℝ =>
      ((m.factorial : ℝ) * Real.exp 1 / Real.sqrt t ^ m) * Real.exp (-Real.sqrt t * u)) (Set.Ioi 0) :=
    Integrable.const_mul (integrableOn_exp_mul_Ioi (by linarith : -Real.sqrt t < 0) 0) _
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
  rw [Real.norm_of_nonneg (by positivity)]
  have h := pow_mul_exp_neg_pi_sq_le m (u := Real.sqrt t * u) (by positivity)
  have hsq : -Real.pi * (Real.sqrt t * u) ^ 2 = -Real.pi * t * u ^ 2 := by
    rw [mul_pow, Real.sq_sqrt ht.le]; ring
  rw [hsq, mul_pow] at h
  calc u ^ m * Real.exp (-Real.pi * t * u ^ 2)
      = (Real.sqrt t ^ m * u ^ m * Real.exp (-Real.pi * t * u ^ 2)) / Real.sqrt t ^ m := by
        field_simp
    _ ≤ ((m.factorial : ℝ) * Real.exp 1 * Real.exp (-(Real.sqrt t * u))) / Real.sqrt t ^ m := by
        gcongr
    _ = ((m.factorial : ℝ) * Real.exp 1 / Real.sqrt t ^ m) * Real.exp (-Real.sqrt t * u) := by
        rw [neg_mul]; ring

lemma integrableOn_pow_mul_exp_neg_pi_sq (m : ℕ) :
    IntegrableOn (fun u : ℝ => u ^ m * Real.exp (-Real.pi * u ^ 2)) (Set.Ioi 0) := by
  have := integrableOn_pow_mul_exp_neg_pi_sq_scaled m one_pos
  exact IntegrableOn.congr_fun this (fun u _ => by ring_nf) measurableSet_Ioi

lemma tendsto_pow_mul_exp_neg_pi_sq (m : ℕ) :
    Tendsto (fun u : ℝ => u ^ m * Real.exp (-Real.pi * u ^ 2)) atTop (nhds 0) := by
  refine squeeze_zero_norm' ?_ (by
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul
      ((m.factorial : ℝ) * Real.exp 1))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_mul_exp_neg_pi_sq_le m hu

lemma integrableOn_pow_mul_exp_neg_pi_sq_trig (m : ℕ) (g : ℝ → ℝ)
    (hg_cont : Continuous g) (hg_bd : ∀ u, |g u| ≤ 1) :
    IntegrableOn (fun u : ℝ => u ^ m * Real.exp (-Real.pi * u ^ 2) * g u) (Set.Ioi 0) := by
  refine (integrableOn_pow_mul_exp_neg_pi_sq m).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
  rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
  exact mul_le_of_le_one_right (by positivity) (hg_bd u)

lemma summable_pow_mul_exp_neg_pi_sq (m : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) ^ m * Real.exp (-Real.pi * ((k : ℝ) + 1) ^ 2 * t)) := by
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hdom : Summable (fun k : ℕ =>
      (m.factorial : ℝ) * Real.exp 1 / Real.sqrt t ^ m * Real.exp (-Real.sqrt t * ((k : ℝ) + 1))) := by
    have hr : Summable (fun k : ℕ => (Real.exp (-Real.sqrt t)) ^ k) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
    refine (hr.mul_left ((m.factorial : ℝ) * Real.exp 1 / Real.sqrt t ^ m * Real.exp (-Real.sqrt t))).congr
      fun k => ?_
    rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    congr 2; ring
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hdom
  have h := pow_mul_exp_neg_pi_sq_le m (u := Real.sqrt t * ((k : ℝ) + 1)) (by positivity)
  have hsq : -Real.pi * (Real.sqrt t * ((k : ℝ) + 1)) ^ 2 = -Real.pi * ((k : ℝ) + 1) ^ 2 * t := by
    rw [mul_pow, Real.sq_sqrt ht.le]; ring
  rw [hsq, mul_pow] at h
  have hpos : (0 : ℝ) < Real.sqrt t ^ m := by positivity
  calc ((k : ℝ) + 1) ^ m * Real.exp (-Real.pi * ((k : ℝ) + 1) ^ 2 * t)
      = (Real.sqrt t ^ m * ((k : ℝ) + 1) ^ m * Real.exp (-Real.pi * ((k : ℝ) + 1) ^ 2 * t)) /
          Real.sqrt t ^ m := by field_simp
    _ ≤ ((m.factorial : ℝ) * Real.exp 1 * Real.exp (-(Real.sqrt t * ((k : ℝ) + 1)))) /
          Real.sqrt t ^ m := by gcongr
    _ = (m.factorial : ℝ) * Real.exp 1 / Real.sqrt t ^ m *
          Real.exp (-Real.sqrt t * ((k : ℝ) + 1)) := by rw [neg_mul]; ring

/-! ### Part 2: Parent theorem (Theta modular relation & positive-index sum) -/

lemma tsum_int_even_eq {f : ℤ → ℝ} (heven : ∀ k : ℤ, f (-k) = f k)
    (hs : Summable (fun k : ℕ => f (k + 1 : ℕ))) :
    (∑' k : ℤ, f k) = f 0 + 2 * ∑' k : ℕ, f (k + 1 : ℕ) := by
  have hs_neg : Summable (fun k : ℕ => f (-(k + 1 : ℕ) : ℤ)) :=
    hs.congr fun k => (heven (k + 1 : ℕ)).symm
  have hs_nat : Summable (fun k : ℕ => f k) := by
    rw [← summable_nat_add_iff 1]; exact hs
  rw [tsum_of_nat_of_neg_add_one hs_nat hs_neg]
  rw [hs_nat.tsum_eq_zero_add]
  have hneg_eq : (∑' k : ℕ, f (-(↑k + 1) : ℤ)) = ∑' k : ℕ, f (k + 1 : ℕ) :=
    tsum_congr fun k => by simpa [Nat.cast_add, Nat.cast_one] using heven (↑k + 1 : ℤ)
  rw [hneg_eq]; push_cast; ring

lemma part1 (t : ℝ) (ht : 0 < t) :
    Theta (1 / t) = Real.sqrt t * Theta t ∧
    (∑' k : ℕ, Real.exp (-Real.pi * ((k : ℝ) + 1) ^ 2 * t)) = (Theta t - 1) / 2 := by
  constructor
  · have h := Real.tsum_exp_neg_mul_int_sq (a := t) ht
    have hL : Theta (1 / t) = ∑' k : ℤ, Real.exp (-Real.pi * (k : ℝ) ^ 2 / t) := by
      unfold Theta; congr 1; funext k; congr 1; ring
    have hR : Theta t = ∑' k : ℤ, Real.exp (-Real.pi * (k : ℝ) ^ 2 * t) := rfl
    rw [hL, hR]
    have h' : (∑' n : ℤ, Real.exp (-Real.pi * t * (n : ℝ) ^ 2)) =
        1 / Real.sqrt t * ∑' n : ℤ, Real.exp (-Real.pi / t * (n : ℝ) ^ 2) := by
      rw [Real.sqrt_eq_rpow]; simpa only [neg_mul, one_div] using h
    have h1 : (∑' k : ℤ, Real.exp (-Real.pi * (k : ℝ) ^ 2 * t)) =
        ∑' n : ℤ, Real.exp (-Real.pi * t * (n : ℝ) ^ 2) := by
      congr 1; funext k; congr 1; ring
    have h2 : (∑' k : ℤ, Real.exp (-Real.pi * (k : ℝ) ^ 2 / t)) =
        ∑' n : ℤ, Real.exp (-Real.pi / t * (n : ℝ) ^ 2) := by
      congr 1; funext k; congr 1; ring
    rw [h1, h2, h']
    have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    field_simp
  · have hs : Summable (fun k : ℕ =>
        Real.exp (-Real.pi * (((k + 1 : ℕ) : ℝ) ^ 2) * t)) := by
      simpa [Nat.cast_add, Nat.cast_one] using summable_pow_mul_exp_neg_pi_sq 0 ht
    have hsplit := tsum_int_even_eq
      (f := fun k : ℤ => Real.exp (-Real.pi * (k : ℝ) ^ 2 * t))
      (fun k => by push_cast; ring_nf)
      (by simpa [Nat.cast_add, Nat.cast_one] using hs)
    have h0 : Real.exp (-Real.pi * ((0 : ℤ) : ℝ) ^ 2 * t) = 1 := by simp
    unfold Theta
    rw [hsplit, h0]
    have heq : (∑' k : ℕ, Real.exp (-Real.pi * ((k : ℝ) + 1) ^ 2 * t)) =
        ∑' k : ℕ, Real.exp (-Real.pi * (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 * t) := by
      congr 1; funext k; push_cast; ring_nf
    linarith

/-! ### Part 3: Integration by parts on `Ioi 0` -/

lemma ibp_Ioi_cos {h h' : ℝ → ℝ} {a : ℝ} (ha : a ≠ 0)
    (hd : ∀ u : ℝ, 0 ≤ u → HasDerivAt h (h' u) u)
    (hh_int : IntegrableOn h (Set.Ioi 0))
    (hh'_int : IntegrableOn h' (Set.Ioi 0))
    (hh_lim : Tendsto h atTop (nhds 0))
    (hh_cont : Continuous h) (hh'_cont : Continuous h') :
    (∫ u in Set.Ioi (0 : ℝ), h u * Real.cos (a * u)) =
      -(1 / a) * ∫ u in Set.Ioi (0 : ℝ), h' u * Real.sin (a * u) := by
  let F : ℝ → ℝ := fun u => h u * Real.sin (a * u) / a
  let F' : ℝ → ℝ := fun u => h' u * Real.sin (a * u) / a + h u * Real.cos (a * u)
  have hF_deriv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt F (F' u) u := by
    intro u hu
    have h1 := hd u hu
    have h2 : HasDerivAt (fun x => Real.sin (a * x)) (Real.cos (a * u) * a) u :=
      (((hasDerivAt_id u).const_mul a).sin).congr_deriv (by simp only [id_eq]; ring)
    have h3 := (h1.mul h2).div_const a
    refine h3.congr_deriv ?_
    simp only [F']; field_simp
  have hF'_int : IntegrableOn F' (Set.Ioi 0) := by
    have hi1 : IntegrableOn (fun u => h' u * Real.sin (a * u) / a) (Set.Ioi 0) := by
      refine (hh'_int.div_const a).norm.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      rw [norm_div, norm_mul, norm_div]
      have hs : ‖Real.sin (a * u)‖ ≤ 1 := Real.abs_sin_le_one _
      calc ‖h' u‖ * ‖Real.sin (a * u)‖ / ‖a‖
          ≤ ‖h' u‖ * 1 / ‖a‖ := by gcongr
        _ = ‖h' u‖ / ‖a‖ := by ring
    have hi2 : IntegrableOn (fun u => h u * Real.cos (a * u)) (Set.Ioi 0) := by
      refine hh_int.norm.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      rw [norm_mul]
      calc ‖h u‖ * ‖Real.cos (a * u)‖ ≤ ‖h u‖ * 1 := by gcongr; exact Real.abs_cos_le_one _
        _ = ‖h u‖ := mul_one _
    exact hi1.add hi2
  have hF_lim : Tendsto F atTop (nhds 0) := by
    refine squeeze_zero_norm (fun u => ?_) (by simpa using hh_lim.norm.div_const |a|)
    simp only [F, norm_div, norm_mul, Real.norm_eq_abs]
    have hs : |Real.sin (a * u)| ≤ 1 := Real.abs_sin_le_one _
    calc |h u| * |Real.sin (a * u)| / |a|
        ≤ |h u| * 1 / |a| := by gcongr
      _ = |h u| / |a| := by ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv hF'_int hF_lim
  have hi1 : IntegrableOn (fun u => h' u * Real.sin (a * u)) (Set.Ioi 0) := by
    refine hh'_int.norm.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    rw [norm_mul]
    calc ‖h' u‖ * ‖Real.sin (a * u)‖ ≤ ‖h' u‖ * 1 := by gcongr; exact Real.abs_sin_le_one _
      _ = ‖h' u‖ := mul_one _
  have hi2 : IntegrableOn (fun u => h u * Real.cos (a * u)) (Set.Ioi 0) := by
    refine hh_int.norm.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    rw [norm_mul]
    calc ‖h u‖ * ‖Real.cos (a * u)‖ ≤ ‖h u‖ * 1 := by gcongr; exact Real.abs_cos_le_one _
      _ = ‖h u‖ := mul_one _
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero] at hftc
  simp only [F'] at hftc
  rw [integral_add (hi1.div_const a) hi2, integral_div] at hftc
  linarith [hftc, show (∫ u in Set.Ioi (0 : ℝ), h' u * Real.sin (a * u)) / a =
    (1 / a) * ∫ u in Set.Ioi (0 : ℝ), h' u * Real.sin (a * u) by ring]

lemma ibp_Ioi_sin {h h' : ℝ → ℝ} {a : ℝ} (ha : a ≠ 0)
    (hd : ∀ u : ℝ, 0 ≤ u → HasDerivAt h (h' u) u)
    (hh_int : IntegrableOn h (Set.Ioi 0))
    (hh'_int : IntegrableOn h' (Set.Ioi 0))
    (hh_lim : Tendsto h atTop (nhds 0))
    (hh_cont : Continuous h) (hh'_cont : Continuous h') :
    (∫ u in Set.Ioi (0 : ℝ), h u * Real.sin (a * u)) =
      h 0 / a + (1 / a) * ∫ u in Set.Ioi (0 : ℝ), h' u * Real.cos (a * u) := by
  let F : ℝ → ℝ := fun u => -(h u * Real.cos (a * u) / a)
  let F' : ℝ → ℝ := fun u => -(h' u * Real.cos (a * u) / a) + h u * Real.sin (a * u)
  have hF_deriv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt F (F' u) u := by
    intro u hu
    have h1 := hd u hu
    have h2 : HasDerivAt (fun x => Real.cos (a * x)) (-Real.sin (a * u) * a) u :=
      (((hasDerivAt_id u).const_mul a).cos).congr_deriv (by simp only [id_eq]; ring)
    have h3 := ((h1.mul h2).div_const a).neg
    refine h3.congr_deriv ?_
    simp only [F']; field_simp; ring
  have hi1 : IntegrableOn (fun u => h' u * Real.cos (a * u)) (Set.Ioi 0) := by
    refine hh'_int.norm.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    rw [norm_mul]
    calc ‖h' u‖ * ‖Real.cos (a * u)‖ ≤ ‖h' u‖ * 1 := by gcongr; exact Real.abs_cos_le_one _
      _ = ‖h' u‖ := mul_one _
  have hi2 : IntegrableOn (fun u => h u * Real.sin (a * u)) (Set.Ioi 0) := by
    refine hh_int.norm.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    rw [norm_mul]
    calc ‖h u‖ * ‖Real.sin (a * u)‖ ≤ ‖h u‖ * 1 := by gcongr; exact Real.abs_sin_le_one _
      _ = ‖h u‖ := mul_one _
  have hF'_int : IntegrableOn F' (Set.Ioi 0) := (hi1.div_const a).neg.add hi2
  have hF_lim : Tendsto F atTop (nhds 0) := by
    refine squeeze_zero_norm (fun u => ?_) (by simpa using hh_lim.norm.div_const |a|)
    simp only [F, norm_neg, norm_div, norm_mul, Real.norm_eq_abs]
    have hc : |Real.cos (a * u)| ≤ 1 := Real.abs_cos_le_one _
    calc |h u| * |Real.cos (a * u)| / |a|
        ≤ |h u| * 1 / |a| := by gcongr
      _ = |h u| / |a| := by ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv hF'_int hF_lim
  have hF0 : F 0 = -(h 0 / a) := by simp [F]
  rw [hF0, zero_sub, neg_neg] at hftc
  simp only [F'] at hftc
  have hneg_add : (∫ u in Set.Ioi (0 : ℝ), -(h' u * Real.cos (a * u) / a) + h u * Real.sin (a * u)) =
      -(∫ u in Set.Ioi (0 : ℝ), h' u * Real.cos (a * u)) / a +
      ∫ u in Set.Ioi (0 : ℝ), h u * Real.sin (a * u) := by
    have h1 := integral_add (μ := volume.restrict (Set.Ioi 0))
      (f := fun u => -(h' u * Real.cos (a * u) / a)) (g := fun u => h u * Real.sin (a * u))
      (hi1.div_const a).neg hi2
    rw [h1, integral_neg, integral_div]; ring
  rw [hneg_add] at hftc
  field_simp at hftc ⊢; linarith

/-! ### Part 4: Dawson function ODE & sine-transform identity -/

lemma hasDerivAt_dawsonAux (y : ℝ) : HasDerivAt dawsonAux (modKernel y) y := by
  have h1 : HasDerivAt (fun x : ℝ => Real.exp (-Real.pi * x ^ 2))
      (Real.exp (-Real.pi * y ^ 2) * (-2 * Real.pi * y)) y := by
    have hp : HasDerivAt (fun x : ℝ => -Real.pi * x ^ 2) (-2 * Real.pi * y) y := by
      have := ((hasDerivAt_pow 2 y).const_mul (-Real.pi))
      exact this.congr_deriv (by ring)
    exact hp.exp
  have h2 : HasDerivAt (fun x : ℝ => ∫ s in (0 : ℝ)..x, Real.exp (Real.pi * s ^ 2))
      (Real.exp (Real.pi * y ^ 2)) y := by
    exact intervalIntegral.integral_hasDerivAt_right
      ((by fun_prop : Continuous fun s : ℝ => Real.exp (Real.pi * s ^ 2)).intervalIntegrable 0 y)
      ((by fun_prop : Continuous fun s : ℝ => Real.exp (Real.pi * s ^ 2)).stronglyMeasurableAtFilter _ _)
      (by fun_prop : Continuous fun s : ℝ => Real.exp (Real.pi * s ^ 2)).continuousAt
  refine (h1.mul h2).congr_deriv ?_
  unfold modKernel dawsonAux
  have hcancel : Real.exp (-Real.pi * y ^ 2) * Real.exp (Real.pi * y ^ 2) = 1 := by
    rw [← Real.exp_add]; simp
  linarith [hcancel]

noncomputable def sineInt (y : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), Real.exp (-Real.pi * u ^ 2) * Real.sin (2 * Real.pi * y * u)

lemma hasDerivAt_sineInt (y : ℝ) :
    HasDerivAt sineInt
      (∫ u in Set.Ioi (0 : ℝ),
        2 * Real.pi * u * Real.exp (-Real.pi * u ^ 2) * Real.cos (2 * Real.pi * y * u)) y := by
  let F : ℝ → ℝ → ℝ := fun z u => Real.exp (-Real.pi * u ^ 2) * Real.sin (2 * Real.pi * z * u)
  let F' : ℝ → ℝ → ℝ := fun z u =>
    2 * Real.pi * u * Real.exp (-Real.pi * u ^ 2) * Real.cos (2 * Real.pi * z * u)
  let bound : ℝ → ℝ := fun u => 2 * Real.pi * (u ^ 1 * Real.exp (-Real.pi * u ^ 2))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Set.univ) (Filter.univ_mem)
    (Eventually.of_forall fun z => (by fun_prop : Continuous (F z)).aestronglyMeasurable)
    (by
      exact integrableOn_pow_mul_exp_neg_pi_sq_trig 0 (fun u => Real.sin (2 * Real.pi * y * u))
        (by fun_prop) (fun u => Real.abs_sin_le_one _)
        |>.congr_fun (fun u _ => by simp [F]) measurableSet_Ioi)
    (by fun_prop : Continuous (F' y)).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu z _
      have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
      simp only [F', norm_mul, Real.norm_eq_abs, pow_one,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos, abs_of_nonneg hu0,
        abs_of_pos (Real.exp_pos _)]
      calc 2 * Real.pi * u * Real.exp (-Real.pi * u ^ 2) * |Real.cos (2 * Real.pi * z * u)|
          ≤ 2 * Real.pi * u * Real.exp (-Real.pi * u ^ 2) :=
            mul_le_of_le_one_right (show 0 ≤ 2 * Real.pi * u * Real.exp (-Real.pi * u ^ 2) by positivity)
              (Real.abs_cos_le_one _)
        _ = 2 * Real.pi * (u * Real.exp (-Real.pi * u ^ 2)) := by ring)
    ((integrableOn_pow_mul_exp_neg_pi_sq 1).const_mul (2 * Real.pi))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _ z _
      have hd : HasDerivAt (fun w => 2 * Real.pi * w * u) (2 * Real.pi * u) z := by
        have := (hasDerivAt_id z).const_mul (2 * Real.pi) |>.mul_const u
        exact this.congr_deriv (by ring)
      exact ((Real.hasDerivAt_sin _).comp z hd).const_mul (Real.exp (-Real.pi * u ^ 2))
        |>.congr_deriv (by simp only [F']; ring))).2

lemma sineInt_deriv_eq (y : ℝ) :
    (∫ u in Set.Ioi (0 : ℝ),
      2 * Real.pi * u * Real.exp (-Real.pi * u ^ 2) * Real.cos (2 * Real.pi * y * u)) =
      1 - 2 * Real.pi * y * sineInt y := by
  let F : ℝ → ℝ := fun u => -(Real.exp (-Real.pi * u ^ 2) * Real.cos (2 * Real.pi * y * u))
  let F' : ℝ → ℝ := fun u =>
    2 * Real.pi * u * Real.exp (-Real.pi * u ^ 2) * Real.cos (2 * Real.pi * y * u) +
    2 * Real.pi * y * (Real.exp (-Real.pi * u ^ 2) * Real.sin (2 * Real.pi * y * u))
  have hF_deriv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt F (F' u) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (-Real.pi * x ^ 2))
        (Real.exp (-Real.pi * u ^ 2) * (-2 * Real.pi * u)) u :=
      (((hasDerivAt_pow 2 u).const_mul (-Real.pi)).congr_deriv (by ring)).exp
    have h2 : HasDerivAt (fun x : ℝ => Real.cos (2 * Real.pi * y * x))
        (-Real.sin (2 * Real.pi * y * u) * (2 * Real.pi * y)) u :=
      (((hasDerivAt_id u).const_mul (2 * Real.pi * y)).cos).congr_deriv (by simp only [id_eq]; ring)
    exact (h1.mul h2).neg.congr_deriv (by simp only [F']; ring)
  have hi1 : IntegrableOn (fun u =>
      2 * Real.pi * u * Real.exp (-Real.pi * u ^ 2) * Real.cos (2 * Real.pi * y * u)) (Set.Ioi 0) :=
    IntegrableOn.congr_fun
      ((integrableOn_pow_mul_exp_neg_pi_sq_trig 1 (fun u => Real.cos (2 * Real.pi * y * u))
        (by fun_prop) (fun u => Real.abs_cos_le_one _)).const_mul (2 * Real.pi))
      (fun u _ => by ring) measurableSet_Ioi
  have hi2 : IntegrableOn (fun u =>
      Real.exp (-Real.pi * u ^ 2) * Real.sin (2 * Real.pi * y * u)) (Set.Ioi 0) :=
    IntegrableOn.congr_fun
      (integrableOn_pow_mul_exp_neg_pi_sq_trig 0 (fun u => Real.sin (2 * Real.pi * y * u))
        (by fun_prop) (fun u => Real.abs_sin_le_one _))
      (fun u _ => by simp [pow_zero]) measurableSet_Ioi
  have hF_lim : Tendsto F atTop (nhds 0) := by
    refine squeeze_zero_norm (fun u => ?_)
      (by simpa only [pow_zero, one_mul] using tendsto_pow_mul_exp_neg_pi_sq 0)
    simp only [F, norm_neg, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv (hi1.add (hi2.const_mul (2 * Real.pi * y))) hF_lim
  have hF0 : F 0 = -1 := by simp [F]
  rw [hF0, zero_sub, neg_neg] at hftc
  simp only [F'] at hftc
  rw [integral_add hi1 (hi2.const_mul (2 * Real.pi * y)), integral_const_mul] at hftc
  unfold sineInt; linarith

lemma dawsonAux_eq_sineInt (y : ℝ) : dawsonAux y = sineInt y := by
  have hd : ∀ s : ℝ, HasDerivAt (fun x => Real.exp (Real.pi * x ^ 2) * sineInt x)
      (Real.exp (Real.pi * s ^ 2)) s := by
    intro s
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (Real.pi * x ^ 2))
        (Real.exp (Real.pi * s ^ 2) * (2 * Real.pi * s)) s :=
      (((hasDerivAt_pow 2 s).const_mul Real.pi).congr_deriv (by ring)).exp
    have h2 : HasDerivAt sineInt (1 - 2 * Real.pi * s * sineInt s) s := by
      rw [← sineInt_deriv_eq s]; exact hasDerivAt_sineInt s
    exact (h1.mul h2).congr_deriv (by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((by fun_prop : Continuous fun s : ℝ => Real.exp (Real.pi * s ^ 2)).intervalIntegrable 0 y)
  have hs0 : sineInt 0 = 0 := by simp [sineInt]
  rw [hs0, mul_zero, sub_zero] at hftc
  unfold dawsonAux
  rw [hftc, ← mul_assoc, ← Real.exp_add]; simp

lemma part2 (y : ℝ) :
    dawsonAux y =
      (∫ u in Set.Ioi (0 : ℝ), Real.exp (-Real.pi * u ^ 2) * Real.sin (2 * Real.pi * y * u)) ∧
    HasDerivAt dawsonAux (modKernel y) y :=
  ⟨dawsonAux_eq_sineInt y, hasDerivAt_dawsonAux y⟩

/-! ### Part 5: `modKernel` integral formula, evenness, `O(y⁻²)` and `O(y⁻³)` bounds -/

lemma modKernel_eq_integral (y : ℝ) :
    modKernel y =
      2 * Real.pi * ∫ u in Set.Ioi (0 : ℝ),
        u * Real.exp (-Real.pi * u ^ 2) * Real.cos (2 * Real.pi * y * u) := by
  unfold modKernel
  rw [dawsonAux_eq_sineInt y, ← sineInt_deriv_eq y]
  rw [← integral_const_mul]
  congr 1; funext u; ring

lemma modKernel_neg (y : ℝ) : modKernel (-y) = modKernel y := by
  rw [modKernel_eq_integral (-y), modKernel_eq_integral y]
  congr 1; congr 1; funext u
  rw [show 2 * Real.pi * (-y) * u = -(2 * Real.pi * y * u) by ring, Real.cos_neg]

lemma modKernel_zero : modKernel 0 = 1 := by
  simp [modKernel, dawsonAux]

lemma modKernel_ibp3 {y : ℝ} (hy : y ≠ 0) :
    let h2' : ℝ → ℝ := fun u => (-6 * Real.pi * u + 4 * Real.pi ^ 2 * u ^ 3) * Real.exp (-Real.pi * u ^ 2)
    let h3' : ℝ → ℝ := fun u => (-6 * Real.pi + 24 * Real.pi ^ 2 * u ^ 2 - 8 * Real.pi ^ 3 * u ^ 4) * Real.exp (-Real.pi * u ^ 2)
    modKernel y =
      -1 / (2 * Real.pi * y ^ 2) -
        (1 / (2 * Real.pi * y ^ 2)) * ∫ u in Set.Ioi (0 : ℝ), h2' u * Real.cos (2 * Real.pi * y * u) ∧
    modKernel y + 1 / (2 * Real.pi * y ^ 2) =
      (1 / (4 * Real.pi ^ 2 * y ^ 3)) * ∫ u in Set.Ioi (0 : ℝ), h3' u * Real.sin (2 * Real.pi * y * u) := by
  intro h2' h3'
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have ha' : 2 * Real.pi * y ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hpi.ne') hy
  let h1 : ℝ → ℝ := fun u => u * Real.exp (-Real.pi * u ^ 2)
  let h1' : ℝ → ℝ := fun u => (1 - 2 * Real.pi * u ^ 2) * Real.exp (-Real.pi * u ^ 2)
  have hh1_d : ∀ u : ℝ, 0 ≤ u → HasDerivAt h1 (h1' u) u := by
    intro u _
    have hp : HasDerivAt (fun x : ℝ => -Real.pi * x ^ 2) (-2 * Real.pi * u) u :=
      ((hasDerivAt_pow 2 u).const_mul (-Real.pi)).congr_deriv (by ring)
    exact ((hasDerivAt_id u).mul hp.exp).congr_deriv (by simp only [h1', id_eq]; ring)
  have hh1'_d : ∀ u : ℝ, 0 ≤ u → HasDerivAt h1' (h2' u) u := by
    intro u _
    have hp : HasDerivAt (fun x : ℝ => 1 - 2 * Real.pi * x ^ 2) (-4 * Real.pi * u) u :=
      (((hasDerivAt_pow 2 u).const_mul (2 * Real.pi)).const_sub 1).congr_deriv (by ring)
    have hp2 : HasDerivAt (fun x : ℝ => -Real.pi * x ^ 2) (-2 * Real.pi * u) u :=
      ((hasDerivAt_pow 2 u).const_mul (-Real.pi)).congr_deriv (by ring)
    exact (hp.mul hp2.exp).congr_deriv (by simp only [h2']; ring)
  have hh2'_d : ∀ u : ℝ, 0 ≤ u → HasDerivAt h2' (h3' u) u := by
    intro u _
    have hp : HasDerivAt (fun x : ℝ => -6 * Real.pi * x + 4 * Real.pi ^ 2 * x ^ 3)
        (-6 * Real.pi + 12 * Real.pi ^ 2 * u ^ 2) u := by
      have ha1 := (hasDerivAt_id u).const_mul (-6 * Real.pi)
      have ha2 := (hasDerivAt_pow 3 u).const_mul (4 * Real.pi ^ 2)
      exact (ha1.add ha2).congr_deriv (by ring)
    have hp2 : HasDerivAt (fun x : ℝ => -Real.pi * x ^ 2) (-2 * Real.pi * u) u :=
      ((hasDerivAt_pow 2 u).const_mul (-Real.pi)).congr_deriv (by ring)
    exact (hp.mul hp2.exp).congr_deriv (by simp only [h3']; ring)
  have hi_h1 : IntegrableOn h1 (Set.Ioi 0) := by
    simpa [h1] using integrableOn_pow_mul_exp_neg_pi_sq 1
  have hi_h1' : IntegrableOn h1' (Set.Ioi 0) :=
    IntegrableOn.congr_fun
      ((integrableOn_pow_mul_exp_neg_pi_sq 0).sub
        ((integrableOn_pow_mul_exp_neg_pi_sq 2).const_mul (2 * Real.pi)))
      (fun u _ => by simp only [h1', Pi.sub_apply, pow_zero, one_mul]; ring) measurableSet_Ioi
  have hi_h2' : IntegrableOn h2' (Set.Ioi 0) :=
    IntegrableOn.congr_fun
      (((integrableOn_pow_mul_exp_neg_pi_sq 1).const_mul (-6 * Real.pi)).add
        ((integrableOn_pow_mul_exp_neg_pi_sq 3).const_mul (4 * Real.pi ^ 2)))
      (fun u _ => by simp only [h2', Pi.add_apply, pow_one]; ring) measurableSet_Ioi
  have hi_h3' : IntegrableOn h3' (Set.Ioi 0) :=
    IntegrableOn.congr_fun
      ((((integrableOn_pow_mul_exp_neg_pi_sq 0).const_mul (-6 * Real.pi)).add
        ((integrableOn_pow_mul_exp_neg_pi_sq 2).const_mul (24 * Real.pi ^ 2))).sub
        ((integrableOn_pow_mul_exp_neg_pi_sq 4).const_mul (8 * Real.pi ^ 3)))
      (fun u _ => by simp only [h3', Pi.sub_apply, Pi.add_apply, pow_zero, one_mul]; ring) measurableSet_Ioi
  have hl_h1 : Tendsto h1 atTop (nhds 0) := by simpa [h1] using tendsto_pow_mul_exp_neg_pi_sq 1
  have hl_h1' : Tendsto h1' atTop (nhds 0) := by
    have := (tendsto_pow_mul_exp_neg_pi_sq 0).sub ((tendsto_pow_mul_exp_neg_pi_sq 2).const_mul (2 * Real.pi))
    simpa only [sub_zero, mul_zero] using this.congr fun u => by simp only [h1', pow_zero, one_mul]; ring
  have hl_h2' : Tendsto h2' atTop (nhds 0) := by
    have := ((tendsto_pow_mul_exp_neg_pi_sq 1).const_mul (-6 * Real.pi)).add
      ((tendsto_pow_mul_exp_neg_pi_sq 3).const_mul (4 * Real.pi ^ 2))
    simpa only [add_zero, mul_zero] using this.congr fun u => by simp only [h2', pow_one]; ring
  have s1 := ibp_Ioi_cos ha' hh1_d hi_h1 hi_h1' hl_h1 (by fun_prop) (by fun_prop)
  have s2 := ibp_Ioi_sin ha' hh1'_d hi_h1' hi_h2' hl_h1' (by fun_prop) (by fun_prop)
  have s3 := ibp_Ioi_cos ha' hh2'_d hi_h2' hi_h3' hl_h2' (by fun_prop) (by fun_prop)
  have h1'0 : h1' 0 = 1 := by simp [h1']
  rw [h1'0] at s2
  have hm : modKernel y = -1 / (2 * Real.pi * y ^ 2) -
      (1 / (2 * Real.pi * y ^ 2)) * ∫ u in Set.Ioi (0 : ℝ), h2' u * Real.cos (2 * Real.pi * y * u) := by
    rw [modKernel_eq_integral y]
    change 2 * Real.pi * (∫ u in Set.Ioi (0 : ℝ), h1 u * Real.cos (2 * Real.pi * y * u)) = _
    rw [s1, s2]
    field_simp; ring
  refine ⟨hm, ?_⟩
  rw [hm, s3]
  field_simp; ring

lemma modKernel_bound_inv_sq :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, y ≠ 0 → |modKernel y| ≤ C / y ^ 2 := by
  let h2' : ℝ → ℝ := fun u => (-6 * Real.pi * u + 4 * Real.pi ^ 2 * u ^ 3) * Real.exp (-Real.pi * u ^ 2)
  have hi_h2' : IntegrableOn h2' (Set.Ioi 0) :=
    IntegrableOn.congr_fun
      (((integrableOn_pow_mul_exp_neg_pi_sq 1).const_mul (-6 * Real.pi)).add
        ((integrableOn_pow_mul_exp_neg_pi_sq 3).const_mul (4 * Real.pi ^ 2)))
      (fun u _ => by simp only [h2', Pi.add_apply, pow_one]; ring) measurableSet_Ioi
  refine ⟨(1 + ∫ u in Set.Ioi (0 : ℝ), |h2' u|) / (2 * Real.pi), ?_, ?_⟩
  · have hnn : 0 ≤ ∫ u in Set.Ioi (0 : ℝ), |h2' u| := integral_nonneg fun u => abs_nonneg _
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  · intro y hy
    have hpi : 0 < Real.pi := Real.pi_pos
    have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
    have hm := (modKernel_ibp3 hy).1
    have hbd : |∫ u in Set.Ioi (0 : ℝ), h2' u * Real.cos (2 * Real.pi * y * u)| ≤
        ∫ u in Set.Ioi (0 : ℝ), |h2' u| := by
      calc |∫ u in Set.Ioi (0 : ℝ), h2' u * Real.cos (2 * Real.pi * y * u)|
          ≤ ∫ u in Set.Ioi (0 : ℝ), |h2' u * Real.cos (2 * Real.pi * y * u)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ u in Set.Ioi (0 : ℝ), |h2' u| := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
              hi_h2'.abs (Eventually.of_forall fun u => ?_)
            dsimp only; rw [abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    rw [hm, show -1 / (2 * Real.pi * y ^ 2) -
        1 / (2 * Real.pi * y ^ 2) * ∫ u in Set.Ioi (0 : ℝ), h2' u * Real.cos (2 * Real.pi * y * u) =
        -(1 + ∫ u in Set.Ioi (0 : ℝ), h2' u * Real.cos (2 * Real.pi * y * u)) /
          (2 * Real.pi * y ^ 2) by ring]
    rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi * y ^ 2)]
    calc |1 + ∫ u in Set.Ioi (0 : ℝ), h2' u * Real.cos (2 * Real.pi * y * u)| /
            (2 * Real.pi * y ^ 2)
        ≤ (1 + |∫ u in Set.Ioi (0 : ℝ), h2' u * Real.cos (2 * Real.pi * y * u)|) /
            (2 * Real.pi * y ^ 2) := by
          gcongr; exact (abs_add_le _ _).trans (by simp)
      _ ≤ (1 + ∫ u in Set.Ioi (0 : ℝ), |h2' u|) / (2 * Real.pi * y ^ 2) := by gcongr
      _ = (1 + ∫ u in Set.Ioi (0 : ℝ), |h2' u|) / (2 * Real.pi) / y ^ 2 := by ring

lemma modKernel_asymp_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 0 < y →
      |modKernel y + 1 / (2 * Real.pi * y ^ 2)| ≤ C / y ^ 3 := by
  let h3' : ℝ → ℝ := fun u =>
    (-6 * Real.pi + 24 * Real.pi ^ 2 * u ^ 2 - 8 * Real.pi ^ 3 * u ^ 4) * Real.exp (-Real.pi * u ^ 2)
  have hi_h3' : IntegrableOn h3' (Set.Ioi 0) :=
    IntegrableOn.congr_fun
      ((((integrableOn_pow_mul_exp_neg_pi_sq 0).const_mul (-6 * Real.pi)).add
        ((integrableOn_pow_mul_exp_neg_pi_sq 2).const_mul (24 * Real.pi ^ 2))).sub
        ((integrableOn_pow_mul_exp_neg_pi_sq 4).const_mul (8 * Real.pi ^ 3)))
      (fun u _ => by simp only [h3', Pi.sub_apply, Pi.add_apply, pow_zero, one_mul]; ring) measurableSet_Ioi
  refine ⟨1 + (∫ u in Set.Ioi (0 : ℝ), |h3' u|) / (4 * Real.pi ^ 2), ?_, ?_⟩
  · have hnn : 0 ≤ ∫ u in Set.Ioi (0 : ℝ), |h3' u| := integral_nonneg fun u => abs_nonneg _
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  · intro y hy
    have hpi : 0 < Real.pi := Real.pi_pos
    have hm := (modKernel_ibp3 hy.ne').2
    have hbd : |∫ u in Set.Ioi (0 : ℝ), h3' u * Real.sin (2 * Real.pi * y * u)| ≤
        ∫ u in Set.Ioi (0 : ℝ), |h3' u| := by
      calc |∫ u in Set.Ioi (0 : ℝ), h3' u * Real.sin (2 * Real.pi * y * u)|
          ≤ ∫ u in Set.Ioi (0 : ℝ), |h3' u * Real.sin (2 * Real.pi * y * u)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ u in Set.Ioi (0 : ℝ), |h3' u| := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
              hi_h3'.abs (Eventually.of_forall fun u => ?_)
            dsimp only; rw [abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    rw [hm, abs_mul, abs_of_pos (by positivity : 0 < 1 / (4 * Real.pi ^ 2 * y ^ 3))]
    calc 1 / (4 * Real.pi ^ 2 * y ^ 3) *
            |∫ u in Set.Ioi (0 : ℝ), h3' u * Real.sin (2 * Real.pi * y * u)|
        ≤ 1 / (4 * Real.pi ^ 2 * y ^ 3) * ∫ u in Set.Ioi (0 : ℝ), |h3' u| := by gcongr
      _ = (∫ u in Set.Ioi (0 : ℝ), |h3' u|) / (4 * Real.pi ^ 2) / y ^ 3 := by ring
      _ ≤ (1 + (∫ u in Set.Ioi (0 : ℝ), |h3' u|) / (4 * Real.pi ^ 2)) / y ^ 3 := by gcongr; linarith

/-! ### Part 6: Poisson-summation functional equation for `T(t)` -/

noncomputable def gFun (t : ℝ) (x : ℝ) : ℂ :=
  ((|x| * Real.exp (-Real.pi * t * x ^ 2) : ℝ) : ℂ)

lemma fourier_gFun {t : ℝ} (ht : 0 < t) (w : ℝ) :
    𝓕 (gFun t) w = ((modKernel (w / Real.sqrt t) / (Real.pi * t) : ℝ) : ℂ) := by
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpos : IntegrableOn (fun x : ℝ => |x| * Real.exp (-Real.pi * t * x ^ 2)) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (integrableOn_pow_mul_exp_neg_pi_sq_scaled 1 ht)
      (fun x hx => by rw [pow_one, abs_of_pos (Set.mem_Ioi.mp hx)]) measurableSet_Ioi
  have hint : Integrable (fun x : ℝ => |x| * Real.exp (-Real.pi * t * x ^ 2)) := by
    have hio : IntegrableOn (fun x : ℝ => |x| * Real.exp (-Real.pi * t * x ^ 2)) (Set.Iio 0) := by
      have hneg := hpos.comp_neg
      have hpre : -(Set.Ioi (0 : ℝ)) = Set.Iio 0 := by ext x; simp
      rw [hpre] at hneg
      exact IntegrableOn.congr_fun hneg (fun x _ => by simp [abs_neg]) measurableSet_Iio
    have hnic : IntegrableOn (fun x : ℝ => |x| * Real.exp (-Real.pi * t * x ^ 2)) (Set.Iic 0) :=
      hio.congr_set_ae Iio_ae_eq_Iic.symm
    have hunion := hnic.union hpos
    rw [Set.Iic_union_Ioi] at hunion
    exact integrableOn_univ.mp hunion
  have hF : 𝓕 (gFun t) w =
      ∫ x : ℝ, Complex.exp (-(2 * Real.pi * Complex.I * (x * w))) * gFun t x := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    congr 1; funext x
    simp [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc]
  rw [hF]
  have hre : (∫ x : ℝ, Complex.exp (-(2 * Real.pi * Complex.I * (x * w))) * gFun t x) =
      ((∫ x : ℝ, Real.cos (2 * Real.pi * w * x) * (|x| * Real.exp (-Real.pi * t * x ^ 2)) : ℝ) : ℂ) := by
    have hsplit : ∀ x : ℝ,
        Complex.exp (-(2 * Real.pi * Complex.I * (x * w))) * gFun t x =
        ((Real.cos (2 * Real.pi * w * x) * (|x| * Real.exp (-Real.pi * t * x ^ 2)) : ℝ) : ℂ) -
        Complex.I * ((Real.sin (2 * Real.pi * w * x) * (|x| * Real.exp (-Real.pi * t * x ^ 2)) : ℝ) : ℂ) := by
      intro x
      rw [show -(2 * Real.pi * Complex.I * (x * w)) = ((-(2 * Real.pi * w * x) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      rw [Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      simp only [gFun]; push_cast; ring
    have hc_int : Integrable (fun x : ℝ =>
        Real.cos (2 * Real.pi * w * x) * (|x| * Real.exp (-Real.pi * t * x ^ 2))) := by
      refine hint.norm.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
      rw [norm_mul]
      calc ‖Real.cos (2 * Real.pi * w * x)‖ * ‖|x| * Real.exp (-Real.pi * t * x ^ 2)‖
          ≤ 1 * ‖|x| * Real.exp (-Real.pi * t * x ^ 2)‖ := by gcongr; exact Real.abs_cos_le_one _
        _ = ‖|x| * Real.exp (-Real.pi * t * x ^ 2)‖ := one_mul _
    have hs_int : Integrable (fun x : ℝ =>
        Real.sin (2 * Real.pi * w * x) * (|x| * Real.exp (-Real.pi * t * x ^ 2))) := by
      refine hint.norm.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
      rw [norm_mul]
      calc ‖Real.sin (2 * Real.pi * w * x)‖ * ‖|x| * Real.exp (-Real.pi * t * x ^ 2)‖
          ≤ 1 * ‖|x| * Real.exp (-Real.pi * t * x ^ 2)‖ := by gcongr; exact Real.abs_sin_le_one _
        _ = ‖|x| * Real.exp (-Real.pi * t * x ^ 2)‖ := one_mul _
    have hsub_int : (∫ x : ℝ,
        ((Real.cos (2 * Real.pi * w * x) * (|x| * Real.exp (-Real.pi * t * x ^ 2)) : ℝ) : ℂ) -
        Complex.I * ((Real.sin (2 * Real.pi * w * x) * (|x| * Real.exp (-Real.pi * t * x ^ 2)) : ℝ) : ℂ)) =
        (∫ x : ℝ, ((Real.cos (2 * Real.pi * w * x) * (|x| * Real.exp (-Real.pi * t * x ^ 2)) : ℝ) : ℂ)) -
        ∫ x : ℝ, Complex.I * ((Real.sin (2 * Real.pi * w * x) * (|x| * Real.exp (-Real.pi * t * x ^ 2)) : ℝ) : ℂ) :=
      integral_sub hc_int.ofReal (hs_int.ofReal.const_mul Complex.I)
    have hc_ofR : (∫ x : ℝ, ((Real.cos (2 * Real.pi * w * x) * (|x| * Real.exp (-Real.pi * t * x ^ 2)) : ℝ) : ℂ)) =
        ((∫ x : ℝ, Real.cos (2 * Real.pi * w * x) * (|x| * Real.exp (-Real.pi * t * x ^ 2)) : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hc_int
    have hs_ofR : (∫ x : ℝ, ((Real.sin (2 * Real.pi * w * x) * (|x| * Real.exp (-Real.pi * t * x ^ 2)) : ℝ) : ℂ)) =
        ((∫ x : ℝ, Real.sin (2 * Real.pi * w * x) * (|x| * Real.exp (-Real.pi * t * x ^ 2)) : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hs_int
    simp_rw [hsplit]
    rw [hsub_int, integral_const_mul, hc_ofR, hs_ofR]
    have hodd : (∫ x : ℝ, Real.sin (2 * Real.pi * w * x) * (|x| * Real.exp (-Real.pi * t * x ^ 2))) = 0 := by
      have h1 : (∫ x : ℝ, Real.sin (2 * Real.pi * w * (-x)) * (|-x| * Real.exp (-Real.pi * t * (-x) ^ 2))) =
          ∫ x : ℝ, Real.sin (2 * Real.pi * w * x) * (|x| * Real.exp (-Real.pi * t * x ^ 2)) :=
        integral_neg_eq_self (fun x : ℝ => Real.sin (2 * Real.pi * w * x) * (|x| * Real.exp (-Real.pi * t * x ^ 2))) volume
      have h2 : ∀ x : ℝ, Real.sin (2 * Real.pi * w * (-x)) * (|-x| * Real.exp (-Real.pi * t * (-x) ^ 2)) =
          -(Real.sin (2 * Real.pi * w * x) * (|x| * Real.exp (-Real.pi * t * x ^ 2))) := by
        intro x; rw [show 2 * Real.pi * w * (-x) = -(2 * Real.pi * w * x) by ring, Real.sin_neg, abs_neg, neg_sq]; ring
      simp_rw [h2] at h1
      rw [integral_neg] at h1
      linarith
    rw [hodd]; simp
  rw [hre]; congr 1
  -- Even cosine integral: ∫_ℝ = 2 * ∫_{Ioi 0}
  have hc_int : Integrable (fun x : ℝ =>
      Real.cos (2 * Real.pi * w * x) * (|x| * Real.exp (-Real.pi * t * x ^ 2))) := by
    refine hint.norm.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    calc ‖Real.cos (2 * Real.pi * w * x)‖ * ‖|x| * Real.exp (-Real.pi * t * x ^ 2)‖
        ≤ 1 * ‖|x| * Real.exp (-Real.pi * t * x ^ 2)‖ := by gcongr; exact Real.abs_cos_le_one _
      _ = ‖|x| * Real.exp (-Real.pi * t * x ^ 2)‖ := one_mul _
  have htwo : (∫ x : ℝ, Real.cos (2 * Real.pi * w * x) * (|x| * Real.exp (-Real.pi * t * x ^ 2))) =
      2 * ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-Real.pi * t * x ^ 2) * Real.cos (2 * Real.pi * w * x) := by
    have hunion : (Set.Iic (0 : ℝ)) ∪ (Set.Ioi 0) = Set.univ := Set.Iic_union_Ioi
    rw [← setIntegral_univ, ← hunion,
        setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hc_int.integrableOn hc_int.integrableOn]
    have hl : (∫ x in Set.Iic (0 : ℝ), Real.cos (2 * Real.pi * w * x) * (|x| * Real.exp (-Real.pi * t * x ^ 2))) =
        ∫ x in Set.Ioi (0 : ℝ), Real.cos (2 * Real.pi * w * x) * (|x| * Real.exp (-Real.pi * t * x ^ 2)) := by
      rw [setIntegral_congr_set Iio_ae_eq_Iic.symm]
      let φ : ℝ → ℝ := fun x =>
        if 0 < x then Real.cos (2 * Real.pi * w * x) * (|x| * Real.exp (-Real.pi * t * x ^ 2)) else 0
      have hsm := Measure.integral_comp_smul volume φ (-1 : ℝ)
      simp only [smul_eq_mul, neg_one_mul, Module.finrank_self, pow_one, inv_neg, inv_one, abs_neg, abs_one] at hsm
      have h1 : (∫ x : ℝ, φ (-x)) = ∫ x in Set.Iio (0 : ℝ),
          Real.cos (2 * Real.pi * w * x) * (|x| * Real.exp (-Real.pi * t * x ^ 2)) := by
        rw [← integral_indicator measurableSet_Iio]
        congr 1; funext x
        simp only [φ, Set.indicator_apply, Set.mem_Iio, Left.neg_pos_iff]
        split_ifs
        · rw [show 2 * Real.pi * w * (-x) = -(2 * Real.pi * w * x) by ring,
              Real.cos_neg, abs_neg, neg_sq]
        · rfl
      have h2 : (∫ x : ℝ, φ x) = ∫ x in Set.Ioi (0 : ℝ),
          Real.cos (2 * Real.pi * w * x) * (|x| * Real.exp (-Real.pi * t * x ^ 2)) := by
        rw [← integral_indicator measurableSet_Ioi]; rfl
      linarith [hsm, h1, h2]
    rw [hl, ← two_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [abs_of_pos hx]; ring
  rw [htwo]
  -- Change of variables u = √t * x
  have hcov : (∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-Real.pi * t * x ^ 2) * Real.cos (2 * Real.pi * w * x)) =
      (1 / t) * ∫ u in Set.Ioi (0 : ℝ), u * Real.exp (-Real.pi * u ^ 2) * Real.cos (2 * Real.pi * (w / Real.sqrt t) * u) := by
    have hmul := Measure.integral_comp_smul volume
      (fun u : ℝ => if 0 < u then u * Real.exp (-Real.pi * u ^ 2) *
        Real.cos (2 * Real.pi * (w / Real.sqrt t) * u) else 0) (Real.sqrt t)
    simp only [smul_eq_mul, Module.finrank_self, pow_one, abs_inv, abs_of_pos hst] at hmul
    have hL : (∫ x : ℝ, (fun u : ℝ => if 0 < u then u * Real.exp (-Real.pi * u ^ 2) *
        Real.cos (2 * Real.pi * (w / Real.sqrt t) * u) else 0) (Real.sqrt t * x)) =
        Real.sqrt t * ∫ x in Set.Ioi (0 : ℝ),
          x * Real.exp (-Real.pi * t * x ^ 2) * Real.cos (2 * Real.pi * w * x) := by
      have : ∀ x : ℝ, (if 0 < Real.sqrt t * x then
          Real.sqrt t * x * Real.exp (-Real.pi * (Real.sqrt t * x) ^ 2) *
          Real.cos (2 * Real.pi * (w / Real.sqrt t) * (Real.sqrt t * x)) else 0) =
          Real.sqrt t * (if 0 < x then x * Real.exp (-Real.pi * t * x ^ 2) *
            Real.cos (2 * Real.pi * w * x) else 0) := by
        intro x
        have hiff : (0 < Real.sqrt t * x) ↔ (0 < x) := mul_pos_iff_of_pos_left hst
        simp only [hiff]
        split_ifs
        · rw [mul_pow, Real.sq_sqrt ht.le, show 2 * Real.pi * (w / Real.sqrt t) * (Real.sqrt t * x) =
            2 * Real.pi * w * x by field_simp]
          ring_nf
        · ring
      simp_rw [this]
      rw [integral_const_mul, ← integral_indicator measurableSet_Ioi]
      rfl
    have hR : (∫ u : ℝ, (if 0 < u then u * Real.exp (-Real.pi * u ^ 2) *
        Real.cos (2 * Real.pi * (w / Real.sqrt t) * u) else 0)) =
        ∫ u in Set.Ioi (0 : ℝ), u * Real.exp (-Real.pi * u ^ 2) *
          Real.cos (2 * Real.pi * (w / Real.sqrt t) * u) := by
      rw [← integral_indicator measurableSet_Ioi]; rfl
    rw [hL, hR] at hmul
    have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
    have hst_ne : Real.sqrt t ≠ 0 := hst.ne'
    calc ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-Real.pi * t * x ^ 2) * Real.cos (2 * Real.pi * w * x)
        = (1 / t) * (Real.sqrt t * (Real.sqrt t * ∫ x in Set.Ioi (0 : ℝ),
            x * Real.exp (-Real.pi * t * x ^ 2) * Real.cos (2 * Real.pi * w * x))) := by
          have : (1 / t) * (Real.sqrt t * (Real.sqrt t *
              ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-Real.pi * t * x ^ 2) * Real.cos (2 * Real.pi * w * x))) =
              ((Real.sqrt t * Real.sqrt t) / t) *
              ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-Real.pi * t * x ^ 2) * Real.cos (2 * Real.pi * w * x) := by
            ring
          rw [this, hsq, div_self ht.ne', one_mul]
      _ = (1 / t) * (Real.sqrt t * ((Real.sqrt t)⁻¹ * ∫ u in Set.Ioi (0 : ℝ),
            u * Real.exp (-Real.pi * u ^ 2) * Real.cos (2 * Real.pi * (w / Real.sqrt t) * u))) := by
          rw [hmul]
      _ = (1 / t) * ∫ u in Set.Ioi (0 : ℝ), u * Real.exp (-Real.pi * u ^ 2) *
            Real.cos (2 * Real.pi * (w / Real.sqrt t) * u) := by
          field_simp
          refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
          rw [show -(u ^ 2 * Real.pi) = -(Real.pi * u ^ 2) by ring,
              show u * Real.pi * 2 * w / Real.sqrt t = Real.pi * 2 * w * u / Real.sqrt t by ring]
  rw [hcov, modKernel_eq_integral (w / Real.sqrt t)]
  have hpi_ne : Real.pi ≠ 0 := hpi.ne'
  have ht_ne : t ≠ 0 := ht.ne'
  field_simp
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  rw [show 2 * u * Real.pi * w / Real.sqrt t = 2 * Real.pi * w * u / Real.sqrt t by ring,
      show u ^ 2 * Real.pi = Real.pi * u ^ 2 by ring]

lemma part3 (t : ℝ) (ht : 0 < t) :
    Summable (fun n : ℕ => modKernel (((n : ℝ) + 1) / Real.sqrt t)) ∧
    T t = 1 / (2 * Real.pi * t) +
      (1 / (Real.pi * t)) * ∑' n : ℕ, modKernel (((n : ℝ) + 1) / Real.sqrt t) := by
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hpi : 0 < Real.pi := Real.pi_pos
  obtain ⟨C, hCpos, hCbd⟩ := modKernel_bound_inv_sq
  have hsum : Summable (fun n : ℕ => modKernel (((n : ℝ) + 1) / Real.sqrt t)) := by
    have hz : Summable (fun n : ℕ => (C * t) / ((n : ℝ) + 1) ^ 2) := by
      have h1 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
        have := (hasSum_zeta_two.summable.comp_injective Nat.succ_injective)
        exact this.congr fun n => by simp [Nat.cast_add, Nat.cast_one]
      exact (h1.mul_left (C * t)).congr fun n => by ring
    refine Summable.of_norm_bounded hz fun n => ?_
    rw [Real.norm_eq_abs]
    have hne : ((n : ℝ) + 1) / Real.sqrt t ≠ 0 := by positivity
    calc |modKernel (((n : ℝ) + 1) / Real.sqrt t)|
        ≤ C / (((n : ℝ) + 1) / Real.sqrt t) ^ 2 := hCbd _ hne
      _ = C * t / ((n : ℝ) + 1) ^ 2 := by rw [div_pow, Real.sq_sqrt ht.le]; field_simp
  refine ⟨hsum, ?_⟩
  -- Apply Poisson summation to gFun t
  have hcont : Continuous (gFun t) := by unfold gFun; fun_prop
  have hev_abs : ∀ᶠ x : ℝ in cocompact ℝ, 1 < |x| := by
    rw [cocompact_eq_atBot_atTop, Filter.eventually_sup]
    refine ⟨?_, ?_⟩
    · filter_upwards [eventually_lt_atBot (-1 : ℝ)] with x hx
      rw [abs_of_neg (by linarith)]; linarith
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      rw [abs_of_pos (by linarith)]; exact hx
  have hf_big : gFun t =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) := by
    refine Asymptotics.isBigO_iff.mpr ⟨(3 : ℕ).factorial * Real.exp 1 / Real.sqrt t ^ 3, ?_⟩
    filter_upwards [hev_abs] with x hax
    have hbd := pow_mul_exp_neg_pi_sq_le 3 (u := Real.sqrt t * |x|) (by positivity)
    have hsq : -Real.pi * (Real.sqrt t * |x|) ^ 2 = -Real.pi * t * x ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ht.le, sq_abs]; ring
    rw [hsq, mul_pow] at hbd
    have hrp : |x| ^ (-(2 : ℝ)) = 1 / |x| ^ 2 := by
      rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (abs_nonneg x), Real.rpow_natCast, one_div]
    rw [hrp]
    have hnormL : ‖gFun t x‖ = |x| * Real.exp (-Real.pi * t * x ^ 2) := by
      simp only [gFun, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (Real.exp_pos _)]
    have hnormR : ‖(1 : ℝ) / |x| ^ 2‖ = 1 / |x| ^ 2 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (1 : ℝ) / |x| ^ 2 by positivity)]
    rw [hnormL, hnormR]
    have he1 : Real.exp (-(Real.sqrt t * |x|)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc |x| * Real.exp (-Real.pi * t * x ^ 2)
        = (Real.sqrt t ^ 3 * |x| ^ 3 * Real.exp (-Real.pi * t * x ^ 2)) / (Real.sqrt t ^ 3 * |x| ^ 2) := by
          field_simp
      _ ≤ ((3 : ℕ).factorial * Real.exp 1 * Real.exp (-(Real.sqrt t * |x|))) / (Real.sqrt t ^ 3 * |x| ^ 2) := by
          gcongr
      _ ≤ ((3 : ℕ).factorial * Real.exp 1 * 1) / (Real.sqrt t ^ 3 * |x| ^ 2) := by gcongr
      _ = (3 : ℕ).factorial * Real.exp 1 / Real.sqrt t ^ 3 * (1 / |x| ^ 2) := by ring
  have hFf_big : (𝓕 (gFun t)) =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) := by
    refine Asymptotics.isBigO_iff.mpr ⟨C / Real.pi, ?_⟩
    filter_upwards [hev_abs] with w haw
    have hwn : w ≠ 0 := by intro h; simp [h] at haw; linarith
    have hrp : |w| ^ (-(2 : ℝ)) = 1 / |w| ^ 2 := by
      rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (abs_nonneg w), Real.rpow_natCast, one_div]
    rw [fourier_gFun ht w, hrp]
    have hnormL : ‖((modKernel (w / Real.sqrt t) / (Real.pi * t) : ℝ) : ℂ)‖ =
        |modKernel (w / Real.sqrt t)| / (Real.pi * t) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hpi ht)]
    have hnormR : ‖(1 : ℝ) / |w| ^ 2‖ = 1 / |w| ^ 2 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (1 : ℝ) / |w| ^ 2 by positivity)]
    rw [hnormL, hnormR]
    have hbd := hCbd (w / Real.sqrt t) (div_ne_zero hwn hst.ne')
    rw [div_pow, Real.sq_sqrt ht.le, ← sq_abs w] at hbd
    calc |modKernel (w / Real.sqrt t)| / (Real.pi * t)
        ≤ (C / (|w| ^ 2 / t)) / (Real.pi * t) := by gcongr
      _ = C / Real.pi * (1 / |w| ^ 2) := by field_simp
  have hps := Real.tsum_eq_tsum_fourier_of_rpow_decay hcont (by norm_num : (1 : ℝ) < 2) hf_big hFf_big 0
  simp only [zero_add, QuotientAddGroup.mk_zero, fourier_eval_zero, mul_one] at hps
  have hps_re := congrArg Complex.re hps
  have hL_cast : (∑' n : ℤ, gFun t n).re =
      ∑' n : ℤ, |(n : ℝ)| * Real.exp (-Real.pi * t * (n : ℝ) ^ 2) := by
    have : (fun n : ℤ => gFun t n) = (fun n : ℤ => ((|(n : ℝ)| * Real.exp (-Real.pi * t * (n : ℝ) ^ 2) : ℝ) : ℂ)) := rfl
    rw [this, ← Complex.ofReal_tsum, Complex.ofReal_re]
  have hR_cast : (∑' n : ℤ, 𝓕 (gFun t) n).re =
      ∑' n : ℤ, modKernel ((n : ℝ) / Real.sqrt t) / (Real.pi * t) := by
    have : (fun n : ℤ => 𝓕 (gFun t) n) = (fun n : ℤ => ((modKernel ((n : ℝ) / Real.sqrt t) / (Real.pi * t) : ℝ) : ℂ)) := by
      funext n; exact fourier_gFun ht n
    rw [this, ← Complex.ofReal_tsum, Complex.ofReal_re]
  rw [hL_cast, hR_cast] at hps_re
  have hL_split := tsum_int_even_eq
    (f := fun n : ℤ => |(n : ℝ)| * Real.exp (-Real.pi * t * (n : ℝ) ^ 2))
    (fun n => by push_cast; simp [abs_neg])
    (by
      have := summable_pow_mul_exp_neg_pi_sq 1 ht
      exact this.congr fun n => by
        push_cast; rw [abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), pow_one]; ring_nf)
  have hR_split := tsum_int_even_eq
    (f := fun n : ℤ => modKernel ((n : ℝ) / Real.sqrt t) / (Real.pi * t))
    (fun n => by push_cast; rw [neg_div, modKernel_neg])
    ((hsum.div_const (Real.pi * t)).congr fun n => by push_cast; rfl)
  rw [hL_split, hR_split] at hps_re
  simp only [Int.cast_zero, abs_zero, zero_mul, zero_add, zero_div, modKernel_zero] at hps_re
  have hL_eq : (∑' k : ℕ, |(((k + 1 : ℕ) : ℤ) : ℝ)| *
      Real.exp (-Real.pi * t * (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2)) = T t := by
    unfold T; congr 1; funext k
    push_cast; rw [abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]; ring_nf
  have hR_eq : (∑' n : ℕ, modKernel ((((n + 1 : ℕ) : ℤ) : ℝ) / Real.sqrt t) / (Real.pi * t)) =
      (∑' n : ℕ, modKernel (((n : ℝ) + 1) / Real.sqrt t)) / (Real.pi * t) := by
    rw [tsum_div_const]; congr 1; congr 1; funext n; push_cast; rfl
  rw [hL_eq, hR_eq] at hps_re
  have hpi_ne : Real.pi ≠ 0 := hpi.ne'
  have ht_ne : t ≠ 0 := ht.ne'
  field_simp at hps_re ⊢; linarith

/-! ### Part 7: Exact `-1/12` limit as `t → 0+` -/

lemma part4 :
    (∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 0 < y →
      |modKernel y + 1 / (2 * Real.pi * y ^ 2)| ≤ C / y ^ 3) ∧
    Tendsto (fun t : ℝ => T t - 1 / (2 * Real.pi * t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1 / 12)) := by
  obtain ⟨C, hCpos, hCbd⟩ := modKernel_asymp_bound
  refine ⟨⟨C, hCpos, hCbd⟩, ?_⟩
  have hzeta2 : HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    have h0 := hasSum_zeta_two
    rw [← hasSum_nat_add_iff' 1] at h0
    simpa [Finset.sum_range_one, Nat.cast_add, Nat.cast_one] using h0
  have hzeta3 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 3) := by
    have h1 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := hzeta2.summable
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h1
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    gcongr
    nlinarith [sq_nonneg ((n : ℝ) + 1)]
  let K : ℝ := C / Real.pi * ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 3
  have htend_rhs : Tendsto (fun t : ℝ => K * Real.sqrt t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h1 : Tendsto (fun t : ℝ => Real.sqrt t) (nhds 0) (nhds 0) := by
      simpa using Real.continuous_sqrt.tendsto 0
    simpa using (h1.mono_left nhdsWithin_le_nhds).const_mul K
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ htend_rhs
  filter_upwards [self_mem_nhdsWithin] with t ht
  have htpos : 0 < t := ht
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr htpos
  have hpi : 0 < Real.pi := Real.pi_pos
  obtain ⟨hs_mod, hTeq⟩ := part3 t htpos
  have hs_z : Summable (fun n : ℕ => t / (2 * Real.pi * ((n : ℝ) + 1) ^ 2)) :=
    (hzeta2.summable.mul_left (t / (2 * Real.pi))).congr fun n => by field_simp
  have hval_z : (∑' n : ℕ, t / (2 * Real.pi * ((n : ℝ) + 1) ^ 2)) = Real.pi * t / 12 := by
    have : (fun n : ℕ => t / (2 * Real.pi * ((n : ℝ) + 1) ^ 2)) =
        (fun n : ℕ => (t / (2 * Real.pi)) * (1 / ((n : ℝ) + 1) ^ 2)) := by funext n; field_simp
    rw [this, tsum_mul_left, hzeta2.tsum_eq]; field_simp; ring
  have hdiff : T t - 1 / (2 * Real.pi * t) - (-1 / 12) =
      (1 / (Real.pi * t)) * ∑' n : ℕ,
        (modKernel (((n : ℝ) + 1) / Real.sqrt t) + t / (2 * Real.pi * ((n : ℝ) + 1) ^ 2)) := by
    rw [hTeq, hs_mod.tsum_add hs_z, hval_z]
    field_simp; ring
  rw [hdiff]
  simp only [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_pos (by positivity : 0 < 1 / (Real.pi * t))]
  have hs_rem : Summable (fun n : ℕ =>
      C * t * Real.sqrt t / ((n : ℝ) + 1) ^ 3) :=
    (hzeta3.mul_left (C * t * Real.sqrt t)).congr fun n => by ring
  have hterm_bd : ∀ n : ℕ,
      |modKernel (((n : ℝ) + 1) / Real.sqrt t) + t / (2 * Real.pi * ((n : ℝ) + 1) ^ 2)| ≤
        C * t * Real.sqrt t / ((n : ℝ) + 1) ^ 3 := by
    intro n
    have hy : 0 < ((n : ℝ) + 1) / Real.sqrt t := by positivity
    have h1 := hCbd _ hy
    have heq1 : 1 / (2 * Real.pi * (((n : ℝ) + 1) / Real.sqrt t) ^ 2) =
        t / (2 * Real.pi * ((n : ℝ) + 1) ^ 2) := by
      rw [div_pow, Real.sq_sqrt htpos.le]; field_simp
    have heq2 : C / (((n : ℝ) + 1) / Real.sqrt t) ^ 3 =
        C * t * Real.sqrt t / ((n : ℝ) + 1) ^ 3 := by
      rw [div_pow, show Real.sqrt t ^ 3 = Real.sqrt t ^ 2 * Real.sqrt t by ring,
          Real.sq_sqrt htpos.le]
      field_simp
    rwa [heq1, heq2] at h1
  have hs_abs : Summable (fun n : ℕ =>
      |modKernel (((n : ℝ) + 1) / Real.sqrt t) + t / (2 * Real.pi * ((n : ℝ) + 1) ^ 2)|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm_bd hs_rem
  have htsum_bd : |∑' n : ℕ,
      (modKernel (((n : ℝ) + 1) / Real.sqrt t) + t / (2 * Real.pi * ((n : ℝ) + 1) ^ 2))| ≤
      C * t * Real.sqrt t * ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 3 := by
    calc |∑' n : ℕ,
            (modKernel (((n : ℝ) + 1) / Real.sqrt t) + t / (2 * Real.pi * ((n : ℝ) + 1) ^ 2))|
        ≤ ∑' n : ℕ,
            |modKernel (((n : ℝ) + 1) / Real.sqrt t) + t / (2 * Real.pi * ((n : ℝ) + 1) ^ 2)| := by
          have h := norm_tsum_le_tsum_norm
            (f := fun n : ℕ => modKernel (((n : ℝ) + 1) / Real.sqrt t) + t / (2 * Real.pi * ((n : ℝ) + 1) ^ 2))
            (by simpa [Real.norm_eq_abs] using hs_abs)
          simpa [Real.norm_eq_abs] using h
      _ ≤ ∑' n : ℕ, C * t * Real.sqrt t / ((n : ℝ) + 1) ^ 3 :=
          hs_abs.tsum_le_tsum hterm_bd hs_rem
      _ = C * t * Real.sqrt t * ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 3 := by
          rw [← tsum_mul_left]; congr 1; funext n; ring
  calc 1 / (Real.pi * t) * |∑' n : ℕ,
          (modKernel (((n : ℝ) + 1) / Real.sqrt t) + t / (2 * Real.pi * ((n : ℝ) + 1) ^ 2))|
      ≤ 1 / (Real.pi * t) * (C * t * Real.sqrt t * ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 3) := by
        gcongr
    _ = K * Real.sqrt t := by simp only [K]; field_simp

/-! ### Part 8: Smooth integral relation between `T` and `deriv Theta` -/

lemma deriv_Theta_eq {v : ℝ} (hv : 0 < v) :
    deriv Theta v =
      -2 * Real.pi * ∑' k : ℕ, ((k : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((k : ℝ) + 1) ^ 2 * v) := by
  have hTheta_eq : ∀ w : ℝ, 0 < w →
      Theta w = 1 + 2 * ∑' k : ℕ, Real.exp (-Real.pi * ((k : ℝ) + 1) ^ 2 * w) := by
    intro w hw; linarith [(part1 w hw).2]
  have hev : Theta =ᶠ[nhds v] fun w : ℝ =>
      1 + 2 * ∑' k : ℕ, Real.exp (-Real.pi * ((k : ℝ) + 1) ^ 2 * w) := by
    filter_upwards [eventually_gt_nhds hv] with w hw
    exact hTheta_eq w hw
  have hsum_deriv : HasDerivAt
      (fun w : ℝ => ∑' k : ℕ, Real.exp (-Real.pi * ((k : ℝ) + 1) ^ 2 * w))
      (∑' k : ℕ, -Real.pi * ((k : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((k : ℝ) + 1) ^ 2 * v)) v := by
    have hs_v : Summable (fun k : ℕ =>
        Real.pi * (((k : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((k : ℝ) + 1) ^ 2 * (v / 2)))) :=
      (summable_pow_mul_exp_neg_pi_sq 2 (by linarith)).mul_left Real.pi
    refine hasDerivAt_tsum_of_isPreconnected
      (u := fun k : ℕ => Real.pi * (((k : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((k : ℝ) + 1) ^ 2 * (v / 2))))
      (g := fun (k : ℕ) (w : ℝ) => Real.exp (-Real.pi * ((k : ℝ) + 1) ^ 2 * w))
      (g' := fun (k : ℕ) (w : ℝ) => -Real.pi * ((k : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((k : ℝ) + 1) ^ 2 * w))
      (t := Set.Ioi (v / 2))
      (y₀ := v)
      hs_v
      isOpen_Ioi
      (convex_Ioi (v / 2)).isPreconnected
      (fun k w _ => by
        have hp : HasDerivAt (fun x : ℝ => -Real.pi * ((k : ℝ) + 1) ^ 2 * x)
            (-Real.pi * ((k : ℝ) + 1) ^ 2) w :=
          ((hasDerivAt_id w).const_mul (-Real.pi * ((k : ℝ) + 1) ^ 2)).congr_deriv (by ring)
        exact hp.exp.congr_deriv (by ring))
      (fun k w hw => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
            abs_of_pos Real.pi_pos, abs_of_nonneg (sq_nonneg _),
            abs_of_pos (Real.exp_pos _)]
        have hle : Real.exp (-Real.pi * ((k : ℝ) + 1) ^ 2 * w) ≤
            Real.exp (-Real.pi * ((k : ℝ) + 1) ^ 2 * (v / 2)) := by
          apply Real.exp_le_exp.mpr
          have hnn : 0 ≤ Real.pi * ((k : ℝ) + 1) ^ 2 := by positivity
          have : v / 2 < w := hw
          nlinarith
        calc Real.pi * ((k : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((k : ℝ) + 1) ^ 2 * w)
            ≤ Real.pi * ((k : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((k : ℝ) + 1) ^ 2 * (v / 2)) := by
              gcongr
          _ = Real.pi * (((k : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((k : ℝ) + 1) ^ 2 * (v / 2))) := by
              ring)
      (Set.mem_Ioi.mpr (by linarith))
      (by simpa only [pow_zero, one_mul] using summable_pow_mul_exp_neg_pi_sq 0 hv)
      (Set.mem_Ioi.mpr (by linarith))
  have hd : HasDerivAt
      (fun w : ℝ => 1 + 2 * ∑' k : ℕ, Real.exp (-Real.pi * ((k : ℝ) + 1) ^ 2 * w))
      (2 * ∑' k : ℕ, -Real.pi * ((k : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((k : ℝ) + 1) ^ 2 * v)) v :=
    (hasDerivAt_const v (1 : ℝ)).add (hsum_deriv.const_mul 2) |>.congr_deriv (by ring)
  rw [hev.deriv_eq, hd.deriv]
  have : (fun k : ℕ => -Real.pi * ((k : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((k : ℝ) + 1) ^ 2 * v)) =
      (fun k : ℕ => (-Real.pi) * (((k : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((k : ℝ) + 1) ^ 2 * v))) := by
    funext k; ring
  rw [this, tsum_mul_left]; ring

lemma part5 (t : ℝ) (ht : 0 < t) :
    T t = -(1 / Real.pi) * ∫ w in Set.Ioi (0 : ℝ), deriv Theta (t + w ^ 2) := by
  let term : ℕ → ℝ → ℝ := fun k w =>
    2 * ((k : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((k : ℝ) + 1) ^ 2 * (t + w ^ 2))
  have hterm_eq : ∀ w : ℝ, -(1 / Real.pi) * deriv Theta (t + w ^ 2) = ∑' k : ℕ, term k w := by
    intro w
    have htw : 0 < t + w ^ 2 := by positivity
    rw [deriv_Theta_eq htw]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    calc -(1 / Real.pi) * (-2 * Real.pi * ∑' k : ℕ,
            ((k : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((k : ℝ) + 1) ^ 2 * (t + w ^ 2)))
        = 2 * ∑' k : ℕ,
            ((k : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((k : ℝ) + 1) ^ 2 * (t + w ^ 2)) := by
          field_simp; congr 1; funext k; congr 2; ring
      _ = ∑' k : ℕ, term k w := by rw [← tsum_mul_left]; congr 1; funext k; simp only [term]; ring
  rw [← integral_const_mul]
  simp_rw [hterm_eq]
  have hterm_int : ∀ k : ℕ,
      (∫ w in Set.Ioi (0 : ℝ), term k w) =
        ((k : ℝ) + 1) * Real.exp (-Real.pi * ((k : ℝ) + 1) ^ 2 * t) := by
    intro k
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hfac : ∀ w : ℝ, term k w =
        (2 * ((k : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((k : ℝ) + 1) ^ 2 * t)) *
          Real.exp (-(Real.pi * ((k : ℝ) + 1) ^ 2) * w ^ 2) := by
      intro w; simp only [term, mul_assoc, ← Real.exp_add]; congr 2; ring
    simp_rw [hfac]
    rw [integral_const_mul, integral_gaussian_Ioi (Real.pi * ((k : ℝ) + 1) ^ 2)]
    have hsimp : Real.pi / (Real.pi * ((k : ℝ) + 1) ^ 2) = (1 / ((k : ℝ) + 1)) ^ 2 := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp
    rw [hsimp, Real.sqrt_sq (by positivity : 0 ≤ 1 / ((k : ℝ) + 1))]
    field_simp
  have hterm_integrable : ∀ k : ℕ, IntegrableOn (term k) (Set.Ioi 0) := by
    intro k
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h0 := integrableOn_pow_mul_exp_neg_pi_sq_scaled 0 (sq_pos_of_pos hk)
    have h1 := h0.const_mul (2 * ((k : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((k : ℝ) + 1) ^ 2 * t))
    refine IntegrableOn.congr_fun h1 (fun w _ => ?_) measurableSet_Ioi
    simp only [term, pow_zero, one_mul, mul_assoc, ← Real.exp_add]
    congr 2; ring
  have htsum_int : (∫ w in Set.Ioi (0 : ℝ), ∑' k : ℕ, term k w) =
      ∑' k : ℕ, ∫ w in Set.Ioi (0 : ℝ), term k w := by
    refine integral_tsum (fun k => (by fun_prop : Continuous (term k)).aestronglyMeasurable) ?_
    have hnn : ∀ k, (∫⁻ w in Set.Ioi (0 : ℝ), ‖term k w‖ₑ) =
        ENNReal.ofReal (((k : ℝ) + 1) * Real.exp (-Real.pi * ((k : ℝ) + 1) ^ 2 * t)) := by
      intro k
      have heq : (fun w : ℝ => ‖term k w‖ₑ) = (fun w : ℝ => ENNReal.ofReal (term k w)) := by
        funext w; rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
      rw [heq, ← ofReal_integral_eq_lintegral_ofReal (hterm_integrable k)
        (Eventually.of_forall fun w => by positivity), hterm_int k]
    simp_rw [hnn]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
      (by simpa only [pow_one] using summable_pow_mul_exp_neg_pi_sq 1 ht)]
    exact ENNReal.ofReal_ne_top
  rw [htsum_int]; unfold T; congr 1; funext k; exact (hterm_int k).symm

end OMA.P_mo_237552_c2

theorem OMA.solution : type_of% @OMA.S_mo_237552_c2.main :=
  ⟨OMA.P_mo_237552_c2.part1,
   OMA.P_mo_237552_c2.part2,
   OMA.P_mo_237552_c2.part3,
   OMA.P_mo_237552_c2.part4,
   OMA.P_mo_237552_c2.part5⟩
