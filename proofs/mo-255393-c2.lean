import OMAStatements.S_mo_255393_c2
open Filter Topology MeasureTheory
open OMA.S_mo_255393_c2
noncomputable section
namespace Fourier
def density (Y L t : ℝ) : ℝ :=
  1 / t^2 * (2 * Real.cos (t^3/3 + Y*t + L^2/(4*t)))

lemma paired (Y L t : ℝ) :
    integrand Y L (-t) + integrand Y L t = (density Y L t : ℂ) := by
  have he : (-t)^3/3 + Y*(-t) + L^2/(4*(-t)) =
      -(t^3/3 + Y*t + L^2/(4*t)) := by
    rw [mul_neg, mul_neg, div_neg_eq_neg_div]
    ring
  unfold integrand density
  rw [he, Complex.ofReal_neg, Complex.ofReal_neg, neg_sq, mul_neg, ← mul_add]
  generalize t^3/3 + Y*t + L^2/(4*t) = p
  rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_one,
    Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos, Complex.ofReal_ofNat]
  rw [mul_comm Complex.I]
  ring_nf

lemma dint (Y L : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (density Y L) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  intro t ht
  have ht' := ha.trans_le ht.1
  apply ContinuousAt.continuousWithinAt
  unfold density
  fun_prop (disch := positivity)

lemma periods (c M : ℝ) (hc : 0 ≤ c) :
    ∃ (x : ℝ) (n : ℕ), M < x ∧ c*x = n*(2*Real.pi) := by
  rcases hc.eq_or_lt with h | h
  · exact ⟨M+1, 0, by linarith, by simp [← h]⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (M*c/(2*Real.pi))
  exact ⟨n*(2*Real.pi)/c, n, (lt_div_iff₀ h).2
    ((div_lt_iff₀ (by positivity : 0 < 2*Real.pi)).1 hn), by field_simp⟩

lemma cut_re (Y L : ℝ) {a R : ℝ} (ha : 0 < a) (har : a ≤ R) :
    (cutoff Y L R a).re = ∫ t in a..R, density Y L t := by
  have hi : IntervalIntegrable (integrand Y L) volume a R := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le har]
    intro t ht
    have ht' := ha.trans_le ht.1
    apply ContinuousAt.continuousWithinAt
    unfold integrand
    fun_prop (disch := first | positivity | exact_mod_cast pow_ne_zero 2 ht'.ne')
  have hj : IntervalIntegrable (fun t => integrand Y L (-t)) volume a R := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le har]
    intro t ht
    have ht' := ha.trans_le ht.1
    have hn : (-t : ℝ) ≠ 0 := neg_ne_zero.mpr ht'.ne'
    apply ContinuousAt.continuousWithinAt
    unfold integrand
    fun_prop (disch := first | positivity | exact_mod_cast pow_ne_zero 2 hn)
  unfold cutoff
  rw [← intervalIntegral.integral_comp_neg, ← intervalIntegral.integral_add hj hi]
  simp_rw [paired]
  rw [intervalIntegral.integral_ofReal, Complex.ofReal_re]

lemma mass {x d : ℝ} (hx : 0 < x) (hd : 0 < d) :
    (∫ t in (x+d)⁻¹..x⁻¹, 1 / t^2) = d := by
  have hab : (x+d)⁻¹ ≤ x⁻¹ := inv_anti₀ hx (by linarith)
  have hpos : ∀ t ∈ Set.uIcc (x+d)⁻¹ x⁻¹, 0 < t := by
    rw [Set.uIcc_of_le hab]
    exact fun t ht => lt_of_lt_of_le (by positivity) ht.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => -t⁻¹)]
  · simp
  · intro t ht
    simpa [neg_div] using! ((hasDerivAt_id' t).inv (hpos t ht).ne').neg
  · apply ContinuousOn.intervalIntegrable
    intro t ht
    have := hpos t ht
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)

lemma lower (Y L x d t : ℝ) (n : ℕ) (hx : 0 < x) (hd : 0 < d)
    (hp : L^2/4*x = n*(2*Real.pi)) (hsmall : L^2/4*d ≤ 1/2)
    (ht : t ∈ Set.Icc (x+d)⁻¹ x⁻¹) (hs : |t^3/3 + Y*t| < 1/2) :
    1/t^2 ≤ density Y L t := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht.1
  have h1 : x ≤ t⁻¹ := by
    simpa using (inv_anti₀ ht0 ht.2)
  have h2 : t⁻¹ ≤ x+d := by
    simpa using (inv_anti₀ (by positivity : 0 < (x+d)⁻¹) ht.1)
  have hc : 0 ≤ L^2/4 := by positivity
  let p := t^3/3 + Y*t + L^2/(4*t)
  have he : p = t^3/3 + Y*t + L^2/4*t⁻¹ := by
    unfold p
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hb : |p - n*(2*Real.pi)| ≤ Real.pi/3 := by
    rw [he, ← hp]
    obtain ⟨hl, hu⟩ := abs_lt.mp hs
    apply abs_le.mpr
    constructor
    · linarith [mul_le_mul_of_nonneg_left h1 hc, Real.pi_gt_three]
    · linarith [mul_le_mul_of_nonneg_left h2 hc, Real.pi_gt_three]
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    (by linarith [Real.pi_gt_three] : Real.pi/3 ≤ Real.pi) hb
  rw [Real.cos_pi_div_three, Real.cos_abs, ← Real.cos_add_nat_mul_two_pi (p - n*(2*Real.pi)) n,
    sub_add_cancel] at hcos
  change 1/t^2 ≤ 1/t^2 * (2 * Real.cos p)
  exact le_mul_of_one_le_right (by positivity) (by linarith)


end Fourier
open Fourier

theorem OMA.solution : type_of% @OMA.S_mo_255393_c2.main := by
  intro Y L z
  let d := 1 / (2 * (L^2/4 + 1))
  have hd : 0 < d := by unfold d; positivity
  have hsmall : L^2/4*d ≤ 1/2 := by
    unfold d
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hp : Tendsto (fun t : ℝ => t^3/3 + Y*t) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => t^3/3 + Y*t) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  suffices bad : ∀ R : ℝ, 0 < R →
      (∀ᶠ t in 𝓝[>] (0 : ℝ), |(cutoff Y L R t).re - z.re| < d/2) → False by
    constructor
    · intro R hR hz
      apply bad R hR
      simpa [Real.dist_eq, Function.comp_def] using
        Metric.tendsto_nhds.mp (Complex.continuous_re.continuousAt.tendsto.comp hz)
          (d/2) (by positivity)
    · intro hz
      have hclose := Metric.tendsto_nhds.mp
        (Complex.continuous_re.continuousAt.tendsto.comp hz) (d/2) (by positivity)
      obtain ⟨S, hS, T, hT, hsub⟩ := Filter.mem_prod_iff.mp hclose
      obtain ⟨R, hRS, hR⟩ := (show ∀ᶠ R : ℝ in atTop, R ∈ S ∧ 0 < R from
        Eventually.and hS (eventually_gt_atTop 0)).exists
      apply bad R hR
      filter_upwards [hT] with t ht
      have h := hsub (show (R,t) ∈ S ×ˢ T from ⟨hRS, ht⟩)
      change dist (cutoff Y L R t).re z.re < d/2 at h
      rwa [Real.dist_eq] at h
  intro R hR hclose
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < R ∧ |t^3/3 + Y*t| < 1/2 ∧
      |(cutoff Y L R t).re - z.re| < d/2 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR),
      Metric.tendsto_nhds.mp hp (1/2) (by norm_num), hclose] with t ht h1 h2
    exact ⟨ht, by simpa [Real.dist_eq] using h1, h2⟩
  obtain ⟨δ, hδ, hall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  change 0 < δ at hδ
  obtain ⟨x, n, hxl, hphase⟩ := periods (L^2/4) δ⁻¹ (by positivity)
  have hx : 0 < x := lt_trans (by positivity) hxl
  let a := (x+d)⁻¹
  let b := x⁻¹
  have ha : 0 < a := by unfold a; positivity
  have hab : a ≤ b := inv_anti₀ hx (by linarith : x ≤ x+d)
  have hb : b < δ := (inv_lt_comm₀ hx hδ).2 hxl
  obtain ⟨_, _, ha'⟩ := hall (show a ∈ Set.Ioo 0 δ from ⟨ha, hab.trans_lt hb⟩)
  obtain ⟨hbR, _, hb'⟩ := hall (show b ∈ Set.Ioo 0 δ from ⟨ha.trans_le hab, hb⟩)
  have hbound : d ≤ ∫ t in a..b, density Y L t := by
    refine (mass hx hd).ge.trans (intervalIntegral.integral_mono_on hab ?_ (dint Y L ha hab) ?_)
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hab]
      intro t ht
      have := ha.trans_le ht.1
      apply ContinuousAt.continuousWithinAt
      fun_prop (disch := positivity)
    · intro t ht
      exact lower Y L x d t n hx hd hphase hsmall ht
        (hall (show t ∈ Set.Ioo 0 δ from ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩)).2.1
  rw [cut_re Y L ha (hab.trans hbR.le)] at ha'
  rw [cut_re Y L (ha.trans_le hab) hbR.le] at hb'
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (dint Y L ha hab) (dint Y L (ha.trans_le hab) hbR.le)
  linarith [(abs_lt.mp ha').2, (abs_lt.mp hb').1]

