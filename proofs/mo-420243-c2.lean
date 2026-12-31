import OMAStatements.S_mo_420243_c2

open OMA.S_mo_420243_c2 Filter Topology

/-! ### Helper lemmas for the regularized elliptic curve and integral identities -/

private lemma zReg_eq_Z (a b c u v : ℝ) (hu : u ≠ 0) (hv1 : 1 + v ≠ 0) (hv2 : v ^ 2 = pu a b c u) :
    zReg a b c u v = ((1 / u) ^ 2 - (v / u ^ 2) - a) / 2 := by
  unfold zReg pu at *
  have h1mv : (1 - v) * (1 + v) = u ^ 2 * (6 * a - 4 * b * u - c * u ^ 2) := by
    linear_combination -hv2
  field_simp [hu, hv1]
  linear_combination -h1mv

private lemma wReg_eq_W (a b c u v : ℝ) (hu : u ≠ 0) (hv1 : 1 + v ≠ 0) (hv2 : v ^ 2 = pu a b c u) :
    wReg a b c u v = (1 / u) ^ 3 - (1 / u) * (v / u ^ 2) - 3 * (1 / u) * a + b := by
  unfold wReg pu at *
  have h1mv : (1 - v) * (1 + v) = u ^ 2 * (6 * a - 4 * b * u - c * u ^ 2) := by
    linear_combination -hv2
  have hdiv : u ^ 2 * (6 * a - 4 * b * u - c * u ^ 2) / (1 + v) = 1 - v := by
    rw [div_eq_iff hv1]; linear_combination -h1mv
  have h1 : 3 * a * u * (6 * a - 4 * b * u - c * u ^ 2) / (1 + v) = 3 * a * (1 - v) / u := by
    rw [show 3 * a * u * (6 * a - 4 * b * u - c * u ^ 2) / (1 + v) =
          3 * a * (u ^ 2 * (6 * a - 4 * b * u - c * u ^ 2) / (1 + v)) / u by field_simp [hu, hv1], hdiv]
  have h2 : (6 * a - 4 * b * u - c * u ^ 2) / (1 + v) = (1 - v) / u ^ 2 := by
    rw [div_eq_div_iff hv1 (pow_ne_zero 2 hu)]; linear_combination -h1mv
  rw [h1]
  have h3 : (3 * a * (1 - v) / u - 4 * b - c * u) / (1 + v) =
      (6 * a - 4 * b * u - c * u ^ 2) / (u * (1 + v)) - 3 * a / u := by
    field_simp [hu, hv1]; ring
  rw [h3, show (6 * a - 4 * b * u - c * u ^ 2) / (u * (1 + v)) =
        (6 * a - 4 * b * u - c * u ^ 2) / (1 + v) / u by field_simp [hu, hv1], h2]
  field_simp [hu]

private lemma real_cubic_of_quartic (a b c x y : ℝ)
    (hy : y ^ 2 = x ^ 4 - 6 * a * x ^ 2 + 4 * b * x + c) :
    (x ^ 3 - x * y - 3 * x * a + b) ^ 2 = qc a b c ((x ^ 2 - y - a) / 2) := by
  unfold qc
  linear_combination -((1 / 2) * (x ^ 2 - y - 3 * a)) * hy

private lemma wPlus_sq_eq_qc (a b c u : ℝ) (hp : 0 < pu a b c u) :
    (wPlus a b c u) ^ 2 = qc a b c (zPlus a b c u) := by
  by_cases hu : u = 0
  · subst hu; unfold zPlus wPlus zReg wReg qc pu; norm_num; ring
  · have hv_pos : 0 < Real.sqrt (pu a b c u) := Real.sqrt_pos.mpr hp
    have hv1 : 1 + Real.sqrt (pu a b c u) ≠ 0 := by linarith
    have hv2 : (Real.sqrt (pu a b c u)) ^ 2 = pu a b c u := Real.sq_sqrt hp.le
    unfold zPlus wPlus
    rw [zReg_eq_Z a b c u _ hu hv1 hv2, wReg_eq_W a b c u _ hu hv1 hv2]
    refine real_cubic_of_quartic a b c (1 / u) (Real.sqrt (pu a b c u) / u ^ 2) ?_
    rw [div_pow, hv2]; unfold pu; field_simp [hu]

private lemma wMinus_sq_eq_qc (a b c u : ℝ) (hu : u ≠ 0) (hp : 0 < pu a b c u) :
    (wMinus a b c u) ^ 2 = qc a b c (zMinus a b c u) := by
  have hv2 : (Real.sqrt (pu a b c u)) ^ 2 = pu a b c u := Real.sq_sqrt hp.le
  unfold zMinus wMinus
  have h1 : (1 + Real.sqrt (pu a b c u)) / (2 * u ^ 2) - a / 2 =
      ((1 / u) ^ 2 - (-Real.sqrt (pu a b c u) / u ^ 2) - a) / 2 := by field_simp [hu]; ring
  have h2 : (1 + Real.sqrt (pu a b c u)) / u ^ 3 - 3 * a / u + b =
      (1 / u) ^ 3 - (1 / u) * (-Real.sqrt (pu a b c u) / u ^ 2) - 3 * (1 / u) * a + b := by
    field_simp [hu]; ring
  rw [h1, h2]
  refine real_cubic_of_quartic a b c (1 / u) (-Real.sqrt (pu a b c u) / u ^ 2) ?_
  rw [div_pow, neg_sq, hv2]; unfold pu; field_simp [hu]

private lemma hasDerivAt_pu (a b c u : ℝ) :
    HasDerivAt (pu a b c) (-12 * a * u + 12 * b * u ^ 2 + 4 * c * u ^ 3) u := by
  have h1 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 u := hasDerivAt_const u 1
  have h2 : HasDerivAt (fun t : ℝ => 6 * a * t ^ 2) (6 * a * (2 * u ^ 1)) u :=
    (hasDerivAt_pow 2 u).const_mul (6 * a)
  have h3 : HasDerivAt (fun t : ℝ => 4 * b * t ^ 3) (4 * b * (3 * u ^ 2)) u :=
    (hasDerivAt_pow 3 u).const_mul (4 * b)
  have h4 : HasDerivAt (fun t : ℝ => c * t ^ 4) (c * (4 * u ^ 3)) u :=
    (hasDerivAt_pow 4 u).const_mul c
  exact (((h1.sub h2).add h3).add h4).congr_deriv (by ring)

private lemma hasDerivAt_zMinus (a b c u : ℝ) (hu : u ≠ 0) (hp : 0 < pu a b c u) :
    HasDerivAt (zMinus a b c) (-(wMinus a b c u / Real.sqrt (pu a b c u))) u := by
  have hv_ne : Real.sqrt (pu a b c u) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hv2 : (Real.sqrt (pu a b c u)) ^ 2 = pu a b c u := Real.sq_sqrt hp.le
  have hsqrt : HasDerivAt (fun t => Real.sqrt (pu a b c t))
      ((-12 * a * u + 12 * b * u ^ 2 + 4 * c * u ^ 3) / (2 * Real.sqrt (pu a b c u))) u :=
    (hasDerivAt_pu a b c u).sqrt hp.ne'
  have hnum : HasDerivAt (fun t => 1 + Real.sqrt (pu a b c t))
      ((-12 * a * u + 12 * b * u ^ 2 + 4 * c * u ^ 3) / (2 * Real.sqrt (pu a b c u))) u :=
    ((hasDerivAt_const u (1 : ℝ)).add hsqrt).congr_deriv (by ring)
  have hden : HasDerivAt (fun t : ℝ => 2 * t ^ 2) (4 * u) u :=
    ((hasDerivAt_pow 2 u).const_mul (2 : ℝ)).congr_deriv (by ring)
  have hz := (hnum.div hden (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu))).sub
    (hasDerivAt_const u (a / 2))
  refine hz.congr_deriv ?_
  unfold wMinus
  field_simp [hu, hv_ne]
  have hpu : pu a b c u = 1 - 6 * a * u ^ 2 + 4 * b * u ^ 3 + c * u ^ 4 := rfl
  linear_combination -4 * (hv2.trans hpu)

private lemma hasDerivAt_zPlus (a b c u : ℝ) (hp : 0 < pu a b c u) :
    HasDerivAt (zPlus a b c) (wPlus a b c u / Real.sqrt (pu a b c u)) u := by
  have hv_pos : 0 < Real.sqrt (pu a b c u) := Real.sqrt_pos.mpr hp
  have hv_ne : Real.sqrt (pu a b c u) ≠ 0 := hv_pos.ne'
  have hv1 : 1 + Real.sqrt (pu a b c u) ≠ 0 := by linarith
  have hv2 : (Real.sqrt (pu a b c u)) ^ 2 = pu a b c u := Real.sq_sqrt hp.le
  have hsqrt : HasDerivAt (fun t => Real.sqrt (pu a b c t))
      ((-12 * a * u + 12 * b * u ^ 2 + 4 * c * u ^ 3) / (2 * Real.sqrt (pu a b c u))) u :=
    (hasDerivAt_pu a b c u).sqrt hp.ne'
  have hnum : HasDerivAt (fun t => 6 * a - 4 * b * t - c * t ^ 2) (-4 * b - 2 * c * u) u :=
    (((hasDerivAt_const u (6 * a)).sub ((hasDerivAt_id u).const_mul (4 * b))).sub
      ((hasDerivAt_pow 2 u).const_mul c)).congr_deriv (by ring)
  have hden : HasDerivAt (fun t => 2 * (1 + Real.sqrt (pu a b c t)))
      (2 * ((-12 * a * u + 12 * b * u ^ 2 + 4 * c * u ^ 3) / (2 * Real.sqrt (pu a b c u)))) u :=
    (((hasDerivAt_const u (1 : ℝ)).add hsqrt).congr_deriv (by ring)).const_mul 2
  have hz := (hnum.div hden (mul_ne_zero (by norm_num) hv1)).sub (hasDerivAt_const u (a / 2))
  refine hz.congr_deriv ?_
  unfold wPlus wReg
  field_simp [hv_ne, hv1]
  have hpu : pu a b c u = 1 - 6 * a * u ^ 2 + 4 * b * u ^ 3 + c * u ^ 4 := rfl
  linear_combination -4 * (3 * b + c * u) * (hv2.trans hpu)

private lemma continuous_pu (a b c : ℝ) : Continuous (pu a b c) := by unfold pu; fun_prop
private lemma continuous_qq (a b c : ℝ) : Continuous (qq a b c) := by unfold qq; fun_prop
private lemma continuous_qc (a b c : ℝ) : Continuous (qc a b c) := by unfold qc; fun_prop

private lemma qq_eq_pu_div (a b c u : ℝ) (hu : u ≠ 0) :
    qq a b c (1 / u) = pu a b c u / u ^ 4 := by
  unfold qq pu; field_simp [hu]

private lemma quartic_eq_u_integral (a b c u₁ u₂ : ℝ) (hu₁ : 0 < u₁) (hle : u₁ ≤ u₂)
    (hp : ∀ t ∈ Set.Icc 0 u₂, 0 < pu a b c t) :
    ∫ x in (1 / u₂)..(1 / u₁), (Real.sqrt (qq a b c x))⁻¹ =
      ∫ t in u₁..u₂, (Real.sqrt (pu a b c t))⁻¹ := by
  have hderiv : ∀ t ∈ Set.uIcc u₁ u₂, HasDerivAt (fun s : ℝ => 1 / s) (-(1 / t ^ 2)) t := by
    intro t ht; rw [Set.uIcc_of_le hle] at ht
    simpa [one_div] using hasDerivAt_inv (lt_of_lt_of_le hu₁ ht.1).ne'
  have hcont_d : ContinuousOn (fun t : ℝ => -(1 / t ^ 2)) (Set.uIcc u₁ u₂) := by
    rw [Set.uIcc_of_le hle]
    exact ContinuousOn.neg (ContinuousOn.div continuousOn_const (continuousOn_pow 2)
      fun t ht => pow_ne_zero 2 (lt_of_lt_of_le hu₁ ht.1).ne')
  have hcont_g : ContinuousOn (fun x : ℝ => (Real.sqrt (qq a b c x))⁻¹)
      ((fun s : ℝ => 1 / s) '' Set.uIcc u₁ u₂) := by
    rw [Set.uIcc_of_le hle]
    refine ContinuousOn.inv₀ ((continuous_qq a b c).sqrt.continuousOn) ?_
    rintro _ ⟨t, ht, rfl⟩
    have ht_pos : 0 < t := lt_of_lt_of_le hu₁ ht.1
    rw [qq_eq_pu_div a b c t ht_pos.ne']
    exact (Real.sqrt_pos.mpr (div_pos (hp t ⟨ht_pos.le, ht.2⟩) (pow_pos ht_pos 4))).ne'
  have hsub := intervalIntegral.integral_comp_mul_deriv' hderiv hcont_d hcont_g
  rw [intervalIntegral.integral_symm (1 / u₁) (1 / u₂), ← hsub, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le hle] at ht
  have ht_pos : 0 < t := lt_of_lt_of_le hu₁ ht.1
  have hpt : 0 < pu a b c t := hp t ⟨ht_pos.le, ht.2⟩
  dsimp only [Function.comp_apply]
  rw [qq_eq_pu_div a b c t ht_pos.ne', Real.sqrt_div hpt.le,
    show t ^ 4 = (t ^ 2) ^ 2 by ring, Real.sqrt_sq (pow_pos ht_pos 2).le]
  field_simp [ht_pos.ne', (Real.sqrt_pos.mpr hpt).ne']

private lemma tendsto_integral_inv_sqrt_pu_zero (a b c u₀ : ℝ) (hu₀ : 0 < u₀)
    (hp : ∀ t ∈ Set.Icc 0 u₀, 0 < pu a b c t) :
    Tendsto (fun u₂ : ℝ => ∫ t in (0 : ℝ)..u₂, (Real.sqrt (pu a b c t))⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hcont : ContinuousOn (fun t : ℝ => (Real.sqrt (pu a b c t))⁻¹) (Set.Icc 0 u₀) :=
    ((continuous_pu a b c).sqrt.continuousOn).inv₀ fun t ht => (Real.sqrt_pos.mpr (hp t ht)).ne'
  have hprim : ContinuousOn (fun u : ℝ => ∫ t in (0 : ℝ)..u, (Real.sqrt (pu a b c t))⁻¹)
      (Set.uIcc 0 u₀) :=
    intervalIntegral.continuousOn_primitive_interval (by rw [Set.uIcc_of_le hu₀.le]; exact hcont.integrableOn_Icc)
  rw [Set.uIcc_of_le hu₀.le] at hprim
  have h0 : ∫ t in (0 : ℝ)..(0 : ℝ), (Real.sqrt (pu a b c t))⁻¹ = 0 := by simp
  have hnhds : Tendsto (fun u : ℝ => ∫ t in (0 : ℝ)..u, (Real.sqrt (pu a b c t))⁻¹)
      (nhdsWithin 0 (Set.Icc 0 u₀)) (nhds 0) := by
    have hc := hprim.continuousWithinAt ⟨le_rfl, hu₀.le⟩
    dsimp only [ContinuousWithinAt] at hc
    rwa [h0] at hc
  refine hnhds.mono_left (le_inf nhdsWithin_le_nhds ?_)
  rw [le_principal_iff]
  filter_upwards [Ioo_mem_nhdsGT hu₀] with x hx
  exact ⟨hx.1.le, hx.2.le⟩

private lemma tendsto_pu_one (a b c : ℝ) :
    Tendsto (pu a b c) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have : pu a b c 0 = 1 := by simp [pu]
  rw [← this]; exact (continuous_pu a b c).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_zMinus_atTop (a b c : ℝ) :
    Tendsto (zMinus a b c) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hnum : Tendsto (fun u => 1 + Real.sqrt (pu a b c u)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).add
      (Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_pu_one a b c))
    have : Tendsto (fun u => 1 + Real.sqrt (pu a b c u)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 + 1)) := by
      simpa [Real.sqrt_one] using this
    rwa [one_add_one_eq_two] at this
  have hden : Tendsto (fun u : ℝ => 2 * u ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun u : ℝ => 2 * u ^ 2) := by fun_prop
      exact (show Tendsto (fun u : ℝ => 2 * u ^ 2) (nhds 0) (nhds 0) by
        simpa using hc.continuousAt (x := 0).tendsto).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      have hu' : 0 < u := hu
      exact mul_pos (by norm_num) (pow_pos hu' 2)
  have hinv : Tendsto (fun u : ℝ => (2 * u ^ 2)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hden
  have hdiv : Tendsto (fun u => (1 + Real.sqrt (pu a b c u)) / (2 * u ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    (hnum.pos_mul_atTop (by norm_num : (0 : ℝ) < 2) hinv).congr fun u => (div_eq_mul_inv _ _).symm
  exact (hdiv.atTop_add (tendsto_const_nhds (x := -(a / 2)))).congr fun u => by unfold zMinus; ring

private lemma tendsto_wMinus_atTop (a b c : ℝ) :
    Tendsto (wMinus a b c) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hnum : Tendsto (fun u : ℝ => 1 + Real.sqrt (pu a b c u) - 3 * a * u ^ 2 + b * u ^ 3)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add
      (Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_pu_one a b c))
    have hc2 : Continuous (fun u : ℝ => 3 * a * u ^ 2) := by fun_prop
    have hc3 : Continuous (fun u : ℝ => b * u ^ 3) := by fun_prop
    have h2 : Tendsto (fun u : ℝ => 3 * a * u ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have ht := (hc2.continuousAt (x := 0)).tendsto
      rw [show (3 * a * (0 : ℝ) ^ 2) = 0 by ring] at ht; exact ht.mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (fun u : ℝ => b * u ^ 3) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have ht := (hc3.continuousAt (x := 0)).tendsto
      rw [show (b * (0 : ℝ) ^ 3) = 0 by ring] at ht; exact ht.mono_left nhdsWithin_le_nhds
    have hres := (h1.sub h2).add h3
    simpa [Real.sqrt_one, one_add_one_eq_two] using hres
  have hden : Tendsto (fun u : ℝ => u ^ 3) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun u : ℝ => u ^ 3) := by fun_prop
      have ht := (hc.continuousAt (x := 0)).tendsto
      rw [show ((0 : ℝ) ^ 3) = 0 by ring] at ht; exact ht.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      have hu' : 0 < u := hu
      exact pow_pos hu' 3
  have hinv : Tendsto (fun u : ℝ => (u ^ 3)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hden
  refine (hnum.pos_mul_atTop (by norm_num : (0 : ℝ) < 2) hinv).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu_ne : u ≠ 0 := ne_of_gt hu
  unfold wMinus; field_simp [hu_ne]

private lemma tendsto_ratio_zero (a b c : ℝ) :
    Tendsto (fun u => -2 * zMinus a b c u / wMinus a b c u)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hnum : Tendsto (fun u : ℝ => -u * (1 + Real.sqrt (pu a b c u) - a * u ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h1 : Tendsto (fun u : ℝ => -u) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      (by simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto :
        Tendsto (fun u : ℝ => -u) (nhds 0) (nhds 0)).mono_left nhdsWithin_le_nhds
    have hca : Continuous (fun u : ℝ => a * u ^ 2) := by fun_prop
    have ha : Tendsto (fun u : ℝ => a * u ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have ht := (hca.continuousAt (x := 0)).tendsto
      rw [show (a * (0 : ℝ) ^ 2) = 0 by ring] at ht; exact ht.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun u : ℝ => 1 + Real.sqrt (pu a b c u) - a * u ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
      have hres := ((tendsto_const_nhds (x := (1 : ℝ))).add
        (Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_pu_one a b c))).sub ha
      simpa [Real.sqrt_one, one_add_one_eq_two] using hres
    simpa using h1.mul h2
  have hden : Tendsto (fun u : ℝ => 1 + Real.sqrt (pu a b c u) - 3 * a * u ^ 2 + b * u ^ 3)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add
      (Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_pu_one a b c))
    have hc2 : Continuous (fun u : ℝ => 3 * a * u ^ 2) := by fun_prop
    have hc3 : Continuous (fun u : ℝ => b * u ^ 3) := by fun_prop
    have h2 : Tendsto (fun u : ℝ => 3 * a * u ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have ht := (hc2.continuousAt (x := 0)).tendsto
      rw [show (3 * a * (0 : ℝ) ^ 2) = 0 by ring] at ht; exact ht.mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (fun u : ℝ => b * u ^ 3) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have ht := (hc3.continuousAt (x := 0)).tendsto
      rw [show (b * (0 : ℝ) ^ 3) = 0 by ring] at ht; exact ht.mono_left nhdsWithin_le_nhds
    have hres := (h1.sub h2).add h3
    simpa [Real.sqrt_one, one_add_one_eq_two] using hres
  have hq : Tendsto (fun u : ℝ => (-u * (1 + Real.sqrt (pu a b c u) - a * u ^ 2)) /
      (1 + Real.sqrt (pu a b c u) - 3 * a * u ^ 2 + b * u ^ 3))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [Pi.div_def] using hnum.div hden (by norm_num : (2 : ℝ) ≠ 0)
  refine hq.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hden.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) < 2))] with u hu hpos
  have hu_ne : u ≠ 0 := ne_of_gt hu
  unfold zMinus wMinus
  have hw_eq : (1 + Real.sqrt (pu a b c u)) / u ^ 3 - 3 * a / u + b =
      (1 + Real.sqrt (pu a b c u) - 3 * a * u ^ 2 + b * u ^ 3) / u ^ 3 := by
    field_simp [hu_ne]
  rw [hw_eq]
  field_simp [hu_ne, hpos.ne']

private lemma tendsto_comp_inv_atTop (f : ℝ → ℝ) (L : ℝ)
    (hf : Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds L)) :
    Tendsto (fun R : ℝ => f R⁻¹) atTop (nhds L) := by
  refine hf.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_inv_atTop_zero ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact inv_pos.mpr hR

private lemma qc_lower_bound (a b c : ℝ) :
    ∃ M : ℝ, max 1 a ≤ M ∧ ∀ z : ℝ, M ≤ z → z ^ 3 ≤ qc a b c z := by
  let C1 : ℝ := |3 * a ^ 2 + c|
  let C2 : ℝ := |a ^ 3 - a * c - b ^ 2|
  let M : ℝ := max (max 1 a) (max C1 C2 + 1)
  refine ⟨M, le_max_left _ _, fun z hz => ?_⟩
  have h1 : 1 ≤ z := le_trans (le_max_left 1 a) (le_trans (le_max_left _ _) hz)
  have hC1 : C1 ≤ z := le_trans (le_max_left _ _) (by linarith [le_trans (le_max_right _ _) hz])
  have hC2 : C2 ≤ z := le_trans (le_max_right _ _) (by linarith [le_trans (le_max_right _ _) hz])
  have hz_pos : 0 ≤ z := by linarith
  have hlin : z * (3 * a ^ 2 + c) ≤ z ^ 2 := by
    calc z * (3 * a ^ 2 + c) ≤ z * |3 * a ^ 2 + c| := mul_le_mul_of_nonneg_left (le_abs_self _) hz_pos
      _ ≤ z * z := mul_le_mul_of_nonneg_left hC1 hz_pos
      _ = z ^ 2 := by ring
  have hcon : a ^ 3 - a * c - b ^ 2 ≤ z := le_trans (le_abs_self _) hC2
  have hz2_le : z ^ 2 ≤ z ^ 3 := by nlinarith
  have hz_le : z ≤ z ^ 3 := by nlinarith
  unfold qc; linarith

private lemma exists_improper_qc_pos (a b c : ℝ) (hqc : ∀ z : ℝ, a ≤ z → 0 < qc a b c z) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      Tendsto (fun S : ℝ => ∫ z in a..S, (Real.sqrt (qc a b c z))⁻¹) atTop (nhds C₀) := by
  let g : ℝ → ℝ := fun z => (Real.sqrt (qc a b c z))⁻¹
  have hg_cont : ContinuousOn g (Set.Ici a) :=
    ((continuous_qc a b c).sqrt.continuousOn).inv₀ fun z hz => (Real.sqrt_pos.mpr (hqc z hz)).ne'
  have hg_nonneg : ∀ z : ℝ, a ≤ z → 0 ≤ g z := fun _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _)
  obtain ⟨M, hMa, hbound⟩ := qc_lower_bound a b c
  have hM1 : 1 ≤ M := le_trans (le_max_left 1 a) hMa
  have haM : a ≤ M := le_trans (le_max_right 1 a) hMa
  have hupper : ∀ S : ℝ, a ≤ S →
      ∫ z in a..S, g z ≤ (∫ z in a..M, g z) + 2 / Real.sqrt M := by
    intro S hS
    by_cases hSM : S ≤ M
    · have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        ((hg_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hS)
        ((hg_cont.mono (fun z hz => le_trans hS hz.1)).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hSM)
      have hnn : 0 ≤ ∫ z in S..M, g z :=
        intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hSM fun z hz => hg_nonneg z (le_trans hS hz.1)
      linarith [show (0 : ℝ) ≤ 2 / Real.sqrt M by positivity]
    · push Not at hSM
      have hsplit : ∫ z in a..S, g z = (∫ z in a..M, g z) + ∫ z in M..S, g z :=
        (intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
          ((hg_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc haM)
          ((hg_cont.mono (fun z hz => le_trans haM hz.1)).intervalIntegrable_of_Icc hSM.le)).symm
      rw [hsplit]
      have htail : ∫ z in M..S, g z ≤ ∫ z in M..S, (z : ℝ) ^ (-(3 / 2 : ℝ)) := by
        refine intervalIntegral.integral_mono_on hSM.le
          ((hg_cont.mono (fun z hz => le_trans haM hz.1)).intervalIntegrable_of_Icc hSM.le) ?_ ?_
        · exact (ContinuousOn.rpow_const continuousOn_id fun z hz =>
            Or.inl (by dsimp only [id]; linarith [hz.1])).intervalIntegrable_of_Icc hSM.le
        · intro z hz
          have hz_pos : 0 < z := by linarith [hz.1]
          have hinv_le : g z ≤ (Real.sqrt (z ^ 3))⁻¹ :=
            inv_anti₀ (Real.sqrt_pos.mpr (pow_pos hz_pos 3)) (Real.sqrt_le_sqrt (hbound z hz.1))
          refine hinv_le.trans_eq ?_
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast z 3, ← Real.rpow_mul hz_pos.le,
            ← Real.rpow_neg hz_pos.le]
          norm_num
      have hftc : ∫ z in M..S, (z : ℝ) ^ (-(3 / 2 : ℝ)) = 2 / Real.sqrt M - 2 / Real.sqrt S := by
        have hder : ∀ z ∈ Set.uIcc M S,
            HasDerivAt (fun t : ℝ => -2 * t ^ (-(1 / 2 : ℝ))) (z ^ (-(3 / 2 : ℝ))) z := by
          intro z hz
          rw [Set.uIcc_of_le hSM.le] at hz
          have hz_pos : 0 < z := by linarith [hz.1]
          refine ((Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hz_pos.ne')).const_mul (-2)).congr_deriv ?_
          rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]; ring
        have hcont_r : ContinuousOn (fun z : ℝ => z ^ (-(3 / 2 : ℝ))) (Set.uIcc M S) := by
          rw [Set.uIcc_of_le hSM.le]
          exact ContinuousOn.rpow_const continuousOn_id fun z hz => Or.inl (by linarith [hz.1])
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont_r.intervalIntegrable]
        have hM_pos : 0 < M := by linarith
        have hS_pos : 0 < S := by linarith
        rw [show M ^ (-(1 / 2 : ℝ)) = (Real.sqrt M)⁻¹ by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hM_pos.le],
            show S ^ (-(1 / 2 : ℝ)) = (Real.sqrt S)⁻¹ by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hS_pos.le]]
        ring
      linarith [show (0 : ℝ) ≤ 2 / Real.sqrt S by positivity]
  let F : ℝ → ℝ := fun S => ∫ z in a..S, g z
  have hmono : MonotoneOn F (Set.Ici a) := by
    intro S₁ hS₁ S₂ _ h12
    have hsplit : F S₂ = F S₁ + ∫ z in S₁..S₂, g z :=
      (intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        ((hg_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hS₁)
        ((hg_cont.mono (fun z hz => le_trans hS₁ hz.1)).intervalIntegrable_of_Icc h12)).symm
    rw [hsplit]
    linarith [intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) h12 fun z hz => hg_nonneg z (le_trans hS₁ hz.1)]
  have hbdd : BddAbove (F '' Set.Ici a) :=
    ⟨(∫ z in a..M, g z) + 2 / Real.sqrt M, by rintro _ ⟨S, hS, rfl⟩; exact hupper S hS⟩
  let C₀ : ℝ := sSup (F '' Set.Ici a)
  have htend : Tendsto F atTop (nhds C₀) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨_, ⟨S₀, hS₀, rfl⟩, hy⟩ := exists_lt_of_lt_csSup (Set.Nonempty.image F ⟨a, le_rfl⟩)
      (show C₀ - ε < C₀ by linarith)
    refine ⟨S₀, fun S hS => ?_⟩
    have hle1 : F S₀ ≤ F S := hmono hS₀ (le_trans hS₀ hS) hS
    have hle2 : F S ≤ C₀ := le_csSup hbdd ⟨S, le_trans hS₀ hS, rfl⟩
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
  have hC₀_pos : 0 < C₀ := by
    have hpos1 : 0 < F (a + 1) := by
      refine intervalIntegral.integral_pos (by linarith) (hg_cont.mono fun z hz => hz.1)
        (fun z hz => hg_nonneg z hz.1.le) ⟨a + 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
      exact inv_pos.mpr (Real.sqrt_pos.mpr (hqc (a + 1 / 2) (by linarith)))
    exact lt_of_lt_of_le hpos1 (le_csSup hbdd ⟨a + 1, show a ≤ a + 1 by linarith, rfl⟩)
  exact ⟨C₀, hC₀_pos, htend⟩

theorem OMA.solution : type_of% @OMA.S_mo_420243_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: regularization at ∞_+ and ∞_-, curve equations, ODEs, limits
    intro a b c
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, tendsto_zMinus_atTop a b c,
      tendsto_wMinus_atTop a b c, ?_, tendsto_ratio_zero a b c⟩
    · unfold zReg; norm_num; ring
    · unfold wReg; norm_num; ring
    · unfold zPlus zReg pu; norm_num; ring
    · unfold wPlus wReg pu; norm_num; ring
    · intro u v hu hv1 hv2
      exact ⟨zReg_eq_Z a b c u v hu hv1 hv2, wReg_eq_W a b c u v hu hv1 hv2⟩
    · intro u hp
      exact ⟨wPlus_sq_eq_qc a b c u hp, hasDerivAt_zPlus a b c u hp⟩
    · intro u hu hp
      exact ⟨wMinus_sq_eq_qc a b c u hu hp, hasDerivAt_zMinus a b c u hu hp⟩
    · exact tendsto_inv_atTop_zero.comp (tendsto_zMinus_atTop a b c)
  · -- Part 2: quartic-to-u-chart integral identity and limit as R → +∞
    intro a b c u₂ hu₂ hp
    refine ⟨fun u₁ hu₁ hle => quartic_eq_u_integral a b c u₁ u₂ hu₁ hle hp, ?_⟩
    have hcont : ContinuousOn (fun t : ℝ => (Real.sqrt (pu a b c t))⁻¹) (Set.Icc 0 u₂) :=
      ((continuous_pu a b c).sqrt.continuousOn).inv₀ fun t ht => (Real.sqrt_pos.mpr (hp t ht)).ne'
    have hlim_u : Tendsto (fun u₁ : ℝ => ∫ t in u₁..u₂, (Real.sqrt (pu a b c t))⁻¹)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ t in (0 : ℝ)..u₂, (Real.sqrt (pu a b c t))⁻¹)) := by
      have h1 : ContinuousOn (fun u₁ : ℝ => ∫ t in (0 : ℝ)..u₁, (Real.sqrt (pu a b c t))⁻¹)
          (Set.uIcc 0 u₂) :=
        intervalIntegral.continuousOn_primitive_interval (by rw [Set.uIcc_of_le hu₂.le]; exact hcont.integrableOn_Icc)
      rw [Set.uIcc_of_le hu₂.le] at h1
      have hprim : ContinuousOn (fun u₁ : ℝ => ∫ t in u₁..u₂, (Real.sqrt (pu a b c t))⁻¹)
          (Set.Icc 0 u₂) := ((continuousOn_const (c := ∫ t in (0 : ℝ)..u₂, (Real.sqrt (pu a b c t))⁻¹)).sub h1).congr fun u₁ hu₁ => by
        have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
          ((hcont.mono (fun t ht => ⟨ht.1, le_trans ht.2 hu₁.2⟩)).intervalIntegrable_of_Icc hu₁.1)
          ((hcont.mono (fun t ht => ⟨le_trans hu₁.1 ht.1, ht.2⟩)).intervalIntegrable_of_Icc hu₁.2)
        dsimp only [Pi.sub_apply]
        linarith
      refine (hprim.continuousWithinAt ⟨le_rfl, hu₂.le⟩).mono_left (le_inf nhdsWithin_le_nhds ?_)
      rw [le_principal_iff]
      filter_upwards [Ioo_mem_nhdsGT hu₂] with x hx
      exact ⟨hx.1.le, hx.2.le⟩
    refine (tendsto_comp_inv_atTop _ _ hlim_u).congr' ?_
    filter_upwards [eventually_ge_atTop (1 / u₂)] with R hR
    have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) hR
    have hinv_le : R⁻¹ ≤ u₂ := by
      have := (div_le_iff₀ hu₂).mp hR
      exact (inv_le_iff_one_le_mul₀ hR_pos).mpr (by linarith)
    simpa [one_div] using (quartic_eq_u_integral a b c R⁻¹ u₂ (inv_pos.mpr hR_pos) hinv_le hp).symm
  · -- Part 2b: vanishing as u₂ → 0⁺
    exact tendsto_integral_inv_sqrt_pu_zero
  · -- Part 3: sheet ∞_- exact equality with zero shift
    intro a b c u₂ hu₂ hp hwpos
    have hsub_z : ∀ u₁ : ℝ, 0 < u₁ → u₁ ≤ u₂ →
        ∫ z in (zMinus a b c u₂)..(zMinus a b c u₁), (Real.sqrt (qc a b c z))⁻¹ =
          ∫ t in u₁..u₂, (Real.sqrt (pu a b c t))⁻¹ := by
      intro u₁ hu₁ hle
      have hderiv : ∀ t ∈ Set.uIcc u₁ u₂,
          HasDerivAt (zMinus a b c) (-(wMinus a b c t / Real.sqrt (pu a b c t))) t := by
        intro t ht; rw [Set.uIcc_of_le hle] at ht
        exact hasDerivAt_zMinus a b c t (lt_of_lt_of_le hu₁ ht.1).ne'
          (hp t ⟨(lt_of_lt_of_le hu₁ ht.1).le, ht.2⟩)
      have hcont_d : ContinuousOn (fun t => -(wMinus a b c t / Real.sqrt (pu a b c t)))
          (Set.uIcc u₁ u₂) := by
        rw [Set.uIcc_of_le hle]
        refine ContinuousOn.neg (ContinuousOn.div ?_ (continuous_pu a b c).sqrt.continuousOn ?_)
        · unfold wMinus
          exact (((continuousOn_const.add (continuous_pu a b c).sqrt.continuousOn).div
            (continuousOn_pow 3) (fun t ht => pow_ne_zero 3 (lt_of_lt_of_le hu₁ ht.1).ne')).sub
            (continuousOn_const.div continuousOn_id (fun t ht => (lt_of_lt_of_le hu₁ ht.1).ne'))).add
            continuousOn_const
        · intro t ht; exact (Real.sqrt_pos.mpr (hp t ⟨(lt_of_lt_of_le hu₁ ht.1).le, ht.2⟩)).ne'
      have hcont_g : ContinuousOn (fun z : ℝ => (Real.sqrt (qc a b c z))⁻¹)
          (zMinus a b c '' Set.uIcc u₁ u₂) := by
        rw [Set.uIcc_of_le hle]
        refine ((continuous_qc a b c).sqrt.continuousOn).inv₀ ?_
        rintro _ ⟨t, ht, rfl⟩
        have ht_pos : 0 < t := lt_of_lt_of_le hu₁ ht.1
        rw [← wMinus_sq_eq_qc a b c t ht_pos.ne' (hp t ⟨ht_pos.le, ht.2⟩),
          Real.sqrt_sq (hwpos t ⟨ht_pos, ht.2⟩).le]
        exact (hwpos t ⟨ht_pos, ht.2⟩).ne'
      have hch := intervalIntegral.integral_comp_mul_deriv' hderiv hcont_d hcont_g
      rw [intervalIntegral.integral_symm (zMinus a b c u₁) (zMinus a b c u₂), ← hch,
        ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hle] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le hu₁ ht.1
      dsimp only [Function.comp_apply]
      rw [← wMinus_sq_eq_qc a b c t ht_pos.ne' (hp t ⟨ht_pos.le, ht.2⟩),
        Real.sqrt_sq (hwpos t ⟨ht_pos, ht.2⟩).le]
      field_simp [(hwpos t ⟨ht_pos, ht.2⟩).ne', (Real.sqrt_pos.mpr (hp t ⟨ht_pos.le, ht.2⟩)).ne']
    refine ⟨fun u₁ hu₁ hle => (hsub_z u₁ hu₁ hle).trans (quartic_eq_u_integral a b c u₁ u₂ hu₁ hle hp).symm, ?_⟩
    have hcont_p : ContinuousOn (fun t : ℝ => (Real.sqrt (pu a b c t))⁻¹) (Set.Icc 0 u₂) :=
      ((continuous_pu a b c).sqrt.continuousOn).inv₀ fun t ht => (Real.sqrt_pos.mpr (hp t ht)).ne'
    have hcont_z : ContinuousOn (zMinus a b c) (Set.Ioc 0 u₂) := by
      unfold zMinus
      exact ((continuousOn_const.add (continuous_pu a b c).sqrt.continuousOn).div
        (continuousOn_const.mul (continuousOn_pow 2))
        (fun t ht => mul_ne_zero (by norm_num) (pow_ne_zero 2 ht.1.ne'))).sub continuousOn_const
    have hanti : StrictAntiOn (zMinus a b c) (Set.Ioc 0 u₂) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioc 0 u₂) hcont_z ?_
      intro t ht; rw [interior_Ioc] at ht
      rw [(hasDerivAt_zMinus a b c t ht.1.ne' (hp t ⟨ht.1.le, ht.2.le⟩)).deriv]
      exact neg_lt_zero.mpr (div_pos (hwpos t ⟨ht.1, ht.2.le⟩)
        (Real.sqrt_pos.mpr (hp t ⟨ht.1.le, ht.2.le⟩)))
    have hlim_u : Tendsto (fun u₁ : ℝ => ∫ t in u₁..u₂, (Real.sqrt (pu a b c t))⁻¹)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ t in (0 : ℝ)..u₂, (Real.sqrt (pu a b c t))⁻¹)) := by
      have h1 : ContinuousOn (fun u₁ : ℝ => ∫ t in (0 : ℝ)..u₁, (Real.sqrt (pu a b c t))⁻¹)
          (Set.uIcc 0 u₂) :=
        intervalIntegral.continuousOn_primitive_interval (by rw [Set.uIcc_of_le hu₂.le]; exact hcont_p.integrableOn_Icc)
      rw [Set.uIcc_of_le hu₂.le] at h1
      have hprim : ContinuousOn (fun u₁ : ℝ => ∫ t in u₁..u₂, (Real.sqrt (pu a b c t))⁻¹)
          (Set.Icc 0 u₂) := ((continuousOn_const (c := ∫ t in (0 : ℝ)..u₂, (Real.sqrt (pu a b c t))⁻¹)).sub h1).congr fun u₁ hu₁ => by
        have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
          ((hcont_p.mono (fun t ht => ⟨ht.1, le_trans ht.2 hu₁.2⟩)).intervalIntegrable_of_Icc hu₁.1)
          ((hcont_p.mono (fun t ht => ⟨le_trans hu₁.1 ht.1, ht.2⟩)).intervalIntegrable_of_Icc hu₁.2)
        dsimp only [Pi.sub_apply]
        linarith
      refine (hprim.continuousWithinAt ⟨le_rfl, hu₂.le⟩).mono_left (le_inf nhdsWithin_le_nhds ?_)
      rw [le_principal_iff]
      filter_upwards [Ioo_mem_nhdsGT hu₂] with x hx
      exact ⟨hx.1.le, hx.2.le⟩
    have hS_ivt : ∀ S : ℝ, zMinus a b c u₂ ≤ S →
        ∃ u₁ ∈ Set.Ioc 0 u₂, zMinus a b c u₁ = S := by
      intro S hS
      obtain ⟨u₀, hu₀_ge, hu₀_mem⟩ :=
        (((tendsto_zMinus_atTop a b c).eventually_ge_atTop S).and (Ioo_mem_nhdsGT hu₂)).exists
      have hsub : Set.Icc u₀ u₂ ⊆ Set.Ioc 0 u₂ := fun t ht => ⟨lt_of_lt_of_le hu₀_mem.1 ht.1, ht.2⟩
      obtain ⟨u₁, hu₁, heq⟩ := intermediate_value_Icc' hu₀_mem.2.le (hcont_z.mono hsub) ⟨hS, hu₀_ge⟩
      exact ⟨u₁, hsub hu₁, heq⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨uδ, huδ_close, huδ_mem⟩ :=
      ((hlim_u.eventually (Metric.ball_mem_nhds _ hε)).and (Ioo_mem_nhdsGT hu₂)).exists
    refine ⟨zMinus a b c uδ, fun S hS => ?_⟩
    have hS_ge : zMinus a b c u₂ ≤ S :=
      le_trans (hanti.antitoneOn ⟨huδ_mem.1, huδ_mem.2.le⟩ ⟨hu₂, le_rfl⟩ huδ_mem.2.le) hS
    obtain ⟨u₁, hu₁, hu₁_eq⟩ := hS_ivt S hS_ge
    have hu₁_le_δ : u₁ ≤ uδ := by
      by_contra hgt; push Not at hgt
      have := hanti ⟨huδ_mem.1, huδ_mem.2.le⟩ hu₁ hgt
      rw [hu₁_eq] at this; linarith
    have heq_S : ∫ z in (zMinus a b c u₂)..S, (Real.sqrt (qc a b c z))⁻¹ =
        ∫ t in u₁..u₂, (Real.sqrt (pu a b c t))⁻¹ := by
      rw [← hu₁_eq]; exact hsub_z u₁ hu₁.1 hu₁.2
    rw [heq_S, Real.dist_eq]
    have hle1 : ∫ t in uδ..u₂, (Real.sqrt (pu a b c t))⁻¹ ≤
        ∫ t in u₁..u₂, (Real.sqrt (pu a b c t))⁻¹ := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        ((hcont_p.mono (fun t ht => ⟨le_trans hu₁.1.le ht.1, le_trans ht.2 huδ_mem.2.le⟩)).intervalIntegrable_of_Icc hu₁_le_δ)
        ((hcont_p.mono (fun t ht => ⟨le_trans huδ_mem.1.le ht.1, ht.2⟩)).intervalIntegrable_of_Icc huδ_mem.2.le)
      linarith [intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hu₁_le_δ fun t _ => inv_nonneg.mpr (Real.sqrt_nonneg (pu a b c t))]
    have hle2 : ∫ t in u₁..u₂, (Real.sqrt (pu a b c t))⁻¹ ≤
        ∫ t in (0 : ℝ)..u₂, (Real.sqrt (pu a b c t))⁻¹ := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        ((hcont_p.mono (fun t ht => ⟨ht.1, le_trans ht.2 hu₁.2⟩)).intervalIntegrable_of_Icc hu₁.1.le)
        ((hcont_p.mono (fun t ht => ⟨le_trans hu₁.1.le ht.1, ht.2⟩)).intervalIntegrable_of_Icc hu₁.2)
      linarith [intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hu₁.1.le fun t _ => inv_nonneg.mpr (Real.sqrt_nonneg (pu a b c t))]
    have hclose' : |(∫ t in uδ..u₂, (Real.sqrt (pu a b c t))⁻¹) -
        ∫ t in (0 : ℝ)..u₂, (Real.sqrt (pu a b c t))⁻¹| < ε := by
      simpa [Real.dist_eq] using huδ_close
    rw [abs_of_nonpos (by linarith)] at hclose' ⊢
    linarith
  · -- Part 4a: sheet ∞_+ with wPlus < 0
    intro a b c u₂ hu₂ hp hwneg
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) u₂,
        HasDerivAt (zPlus a b c) (wPlus a b c t / Real.sqrt (pu a b c t)) t := by
      intro t ht; rw [Set.uIcc_of_le hu₂.le] at ht
      exact hasDerivAt_zPlus a b c t (hp t ht)
    have hcont_w : ContinuousOn (wPlus a b c) (Set.Icc 0 u₂) := by
      unfold wPlus wReg
      have h1v : ∀ t ∈ Set.Icc 0 u₂, 1 + Real.sqrt (pu a b c t) ≠ 0 :=
        fun t ht => by linarith [Real.sqrt_pos.mpr (hp t ht)]
      have hc1 : ContinuousOn (fun t => 1 + Real.sqrt (pu a b c t)) (Set.Icc 0 u₂) :=
        continuousOn_const.add (continuous_pu a b c).sqrt.continuousOn
      have hc2 : ContinuousOn (fun t => 6 * a - 4 * b * t - c * t ^ 2) (Set.Icc 0 u₂) :=
        Continuous.continuousOn (by fun_prop)
      refine (((((Continuous.continuousOn (by fun_prop)).mul hc2).div hc1 h1v).sub
        (Continuous.continuousOn (by fun_prop))).sub (Continuous.continuousOn (by fun_prop))).div hc1 h1v |>.add continuousOn_const
    have hcont_d : ContinuousOn (fun t => wPlus a b c t / Real.sqrt (pu a b c t)) (Set.uIcc 0 u₂) := by
      rw [Set.uIcc_of_le hu₂.le]
      exact hcont_w.div (continuous_pu a b c).sqrt.continuousOn fun t ht => (Real.sqrt_pos.mpr (hp t ht)).ne'
    have hcont_g : ContinuousOn (fun z : ℝ => (Real.sqrt (qc a b c z))⁻¹)
        (zPlus a b c '' Set.uIcc 0 u₂) := by
      rw [Set.uIcc_of_le hu₂.le]
      refine ((continuous_qc a b c).sqrt.continuousOn).inv₀ ?_
      rintro _ ⟨t, ht, rfl⟩
      rw [← wPlus_sq_eq_qc a b c t (hp t ht), ← neg_sq (wPlus a b c t),
        Real.sqrt_sq (by linarith [hwneg t ht])]
      linarith [hwneg t ht]
    have hz0 : zPlus a b c 0 = a := by unfold zPlus zReg pu; norm_num; ring
    have heq_int : ∫ z in (zPlus a b c u₂)..a, (Real.sqrt (qc a b c z))⁻¹ =
        ∫ t in (0 : ℝ)..u₂, (Real.sqrt (pu a b c t))⁻¹ := by
      have hch := intervalIntegral.integral_comp_mul_deriv' hderiv hcont_d hcont_g
      rw [hz0] at hch
      rw [intervalIntegral.integral_symm a (zPlus a b c u₂), ← hch, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hu₂.le] at ht
      dsimp only [Function.comp_apply]
      rw [← wPlus_sq_eq_qc a b c t (hp t ht), ← neg_sq (wPlus a b c t),
        Real.sqrt_sq (by linarith [hwneg t ht])]
      field_simp [(hwneg t ht).ne, (Real.sqrt_pos.mpr (hp t ht)).ne']
    refine ⟨heq_int, fun hqc => ?_⟩
    obtain ⟨C₀, hC₀_pos, htend⟩ := exists_improper_qc_pos a b c hqc
    refine ⟨C₀, hC₀_pos, htend, ?_⟩
    have hcont_z : ContinuousOn (zPlus a b c) (Set.Icc 0 u₂) :=
      fun t ht => (hasDerivAt_zPlus a b c t (hp t ht)).continuousAt.continuousWithinAt
    have hz_anti : AntitoneOn (zPlus a b c) (Set.Icc 0 u₂) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 u₂) hcont_z
        (fun t ht => (hasDerivAt_zPlus a b c t (hp t (interior_subset ht))).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hasDerivAt_zPlus a b c t (hp t (interior_subset ht))).deriv]
          exact (div_neg_of_neg_of_pos (hwneg t (interior_subset ht))
            (Real.sqrt_pos.mpr (hp t (interior_subset ht)))).le)
    have hqc_Icc : ∀ z ∈ Set.Icc (zPlus a b c u₂) a, 0 < qc a b c z := by
      intro z hz
      have hz' : z ∈ Set.Icc (zPlus a b c u₂) (zPlus a b c 0) := by rwa [hz0]
      obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc' hu₂.le hcont_z hz'
      rw [← wPlus_sq_eq_qc a b c t (hp t ht)]
      exact sq_pos_of_ne_zero (hwneg t ht).ne
    have hz_le : zPlus a b c u₂ ≤ a := by
      calc zPlus a b c u₂ ≤ zPlus a b c 0 := hz_anti ⟨le_rfl, hu₂.le⟩ ⟨hu₂.le, le_rfl⟩ hu₂.le
        _ = a := hz0
    have hint1 : IntervalIntegrable (fun z => (Real.sqrt (qc a b c z))⁻¹)
        MeasureTheory.volume (zPlus a b c u₂) a :=
      (((continuous_qc a b c).sqrt.continuousOn).inv₀
        (fun z hz => (Real.sqrt_pos.mpr (hqc_Icc z hz)).ne')).intervalIntegrable_of_Icc hz_le
    have hshift : Tendsto (fun S : ℝ => (∫ z in a..S, (Real.sqrt (qc a b c z))⁻¹) +
        ∫ z in (zPlus a b c u₂)..a, (Real.sqrt (qc a b c z))⁻¹)
        atTop (nhds (C₀ + ∫ t in (0 : ℝ)..u₂, (Real.sqrt (pu a b c t))⁻¹)) := by
      rw [← heq_int]; exact htend.add tendsto_const_nhds
    refine hshift.congr' ?_
    filter_upwards [eventually_ge_atTop a] with S hS
    have hint2 : IntervalIntegrable (fun z => (Real.sqrt (qc a b c z))⁻¹)
        MeasureTheory.volume a S :=
      (((continuous_qc a b c).sqrt.continuousOn).inv₀
        (fun z hz => (Real.sqrt_pos.mpr (hqc z hz.1)).ne')).intervalIntegrable_of_Icc hS
    linarith [intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume) hint1 hint2]
  · -- Part 4b: sheet ∞_+ with wPlus > 0
    intro a b c u₂ hu₂ hp hwpos
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) u₂,
        HasDerivAt (zPlus a b c) (wPlus a b c t / Real.sqrt (pu a b c t)) t := by
      intro t ht; rw [Set.uIcc_of_le hu₂.le] at ht
      exact hasDerivAt_zPlus a b c t (hp t ht)
    have hcont_w : ContinuousOn (wPlus a b c) (Set.Icc 0 u₂) := by
      unfold wPlus wReg
      have h1v : ∀ t ∈ Set.Icc 0 u₂, 1 + Real.sqrt (pu a b c t) ≠ 0 :=
        fun t ht => by linarith [Real.sqrt_pos.mpr (hp t ht)]
      have hc1 : ContinuousOn (fun t => 1 + Real.sqrt (pu a b c t)) (Set.Icc 0 u₂) :=
        continuousOn_const.add (continuous_pu a b c).sqrt.continuousOn
      have hc2 : ContinuousOn (fun t => 6 * a - 4 * b * t - c * t ^ 2) (Set.Icc 0 u₂) :=
        Continuous.continuousOn (by fun_prop)
      refine (((((Continuous.continuousOn (by fun_prop)).mul hc2).div hc1 h1v).sub
        (Continuous.continuousOn (by fun_prop))).sub (Continuous.continuousOn (by fun_prop))).div hc1 h1v |>.add continuousOn_const
    have hcont_d : ContinuousOn (fun t => wPlus a b c t / Real.sqrt (pu a b c t)) (Set.uIcc 0 u₂) := by
      rw [Set.uIcc_of_le hu₂.le]
      exact hcont_w.div (continuous_pu a b c).sqrt.continuousOn fun t ht => (Real.sqrt_pos.mpr (hp t ht)).ne'
    have hcont_g : ContinuousOn (fun z : ℝ => (Real.sqrt (qc a b c z))⁻¹)
        (zPlus a b c '' Set.uIcc 0 u₂) := by
      rw [Set.uIcc_of_le hu₂.le]
      refine ((continuous_qc a b c).sqrt.continuousOn).inv₀ ?_
      rintro _ ⟨t, ht, rfl⟩
      rw [← wPlus_sq_eq_qc a b c t (hp t ht), Real.sqrt_sq (hwpos t ht).le]
      exact (hwpos t ht).ne'
    have hz0 : zPlus a b c 0 = a := by unfold zPlus zReg pu; norm_num; ring
    have hch := intervalIntegral.integral_comp_mul_deriv' hderiv hcont_d hcont_g
    rw [hz0] at hch
    rw [← hch]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hu₂.le] at ht
    dsimp only [Function.comp_apply]
    rw [← wPlus_sq_eq_qc a b c t (hp t ht), Real.sqrt_sq (hwpos t ht).le]
    field_simp [(hwpos t ht).ne', (Real.sqrt_pos.mpr (hp t ht)).ne']
  · -- Part 5: All six clauses of parent mo-420243 verbatim
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b c z w h hza
      unfold cubic quartic X Y Z W at *
      have h2 : 2 * (z - a) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hza)
      refine ⟨?_, ?_, ?_⟩
      · field_simp [h2]; linear_combination -256 * (z - a) ^ 3 * h
      · field_simp [h2]; ring
      · field_simp [h2]; ring
    · intro a b c x y h hden
      unfold cubic quartic X Y Z W at *
      have hza : (x ^ 2 - y - a) / 2 - a ≠ 0 := fun h0 => hden (by linear_combination 2 * h0)
      have hden' : x ^ 2 - y - a * 3 ≠ 0 := by rwa [show x ^ 2 - y - a * 3 = x ^ 2 - y - 3 * a by ring]
      have hX : (x ^ 3 - x * y - 3 * x * a + b - b) / (2 * ((x ^ 2 - y - a) / 2 - a)) = x := by
        rw [show 2 * ((x ^ 2 - y - a) / 2 - a) = x ^ 2 - y - 3 * a by ring,
            show x ^ 3 - x * y - 3 * x * a + b - b = x * (x ^ 2 - y - 3 * a) by ring,
            mul_div_cancel_right₀ _ hden]
      refine ⟨?_, fun h0 => hza (sub_eq_zero.mpr h0), hX, ?_⟩
      · linear_combination -((1 / 2) * (x ^ 2 - y - 3 * a)) * h
      · have hdiv : ((x ^ 3 - x * y - 3 * x * a + b - b) ^ 2 / (4 * ((x ^ 2 - y - a) / 2 - a) ^ 2)) =
              ((x ^ 3 - x * y - 3 * x * a + b - b) / (2 * ((x ^ 2 - y - a) / 2 - a))) ^ 2 := by
          field_simp [hza]; ring
        rw [hdiv, hX]; ring
    · intro a b c z w dz dw h hza hd
      unfold cubic Y at *
      have h2 : 2 * (z - a) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hza)
      field_simp [h2]
      linear_combination 2 * (z - a) * hd - 2 * dz * h
    · intro a b c z w h hza hwb
      unfold cubic X at *
      have h2 : 2 * (z - a) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hza)
      have hwb2 : 2 * (w + b) ≠ 0 := mul_ne_zero (by norm_num) hwb
      rw [div_eq_div_iff h2 hwb2]
      linear_combination 2 * h
    · intro a b c x y h hx
      unfold quartic at *
      dsimp only
      refine ⟨by field_simp [hx]; linear_combination h, fun dx => ?_⟩
      by_cases hy : y = 0
      · simp [hy]
      · field_simp [hx, hy]
    · intro a b c
      refine ⟨by simp [H], ?_, ?_, ?_⟩
      · have heq : (fun u : ℂ => H a b c u 1 0) = fun u => -(u ^ 4) := by
          funext u; unfold H; ring
        have hd : HasDerivAt (fun u : ℂ => -u ^ 4) (-(4 * (0 : ℂ) ^ 3)) 0 :=
          (hasDerivAt_pow 4 (0 : ℂ)).neg
        rw [heq, hd.deriv]; norm_num
      · have heq : (fun v : ℂ => H a b c 0 v 0) = fun _ => 0 := by
          funext v; unfold H; ring
        rw [heq, deriv_const]
      · have heq : (fun t : ℂ => H a b c 0 1 t) = fun t => t ^ 2 - c * t ^ 4 := by
          funext t; unfold H; ring
        have hd : HasDerivAt (fun t : ℂ => t ^ 2 - c * t ^ 4) (2 * (0 : ℂ) ^ 1 - c * (4 * (0 : ℂ) ^ 3)) 0 :=
          (hasDerivAt_pow 2 (0 : ℂ)).sub ((hasDerivAt_pow 4 (0 : ℂ)).const_mul c)
        rw [heq, hd.deriv]; norm_num
