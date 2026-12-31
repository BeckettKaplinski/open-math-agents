import OMAStatements.S_mo_38821_c2

open MeasureTheory ProbabilityTheory Real Set Filter OMA.S_mo_38821_c2
open scoped ENNReal

namespace MixedWaitingTime

/- 以下至 joint_measurable 的计算改编自 proofs/mo-38821.lean，用于求边缘分布。 -/

private theorem positive_mass {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫⁻ x : ℝ in Ioi 0, gammaPDF a r x) = 1 := by
  have hzero : (∫⁻ x : ℝ in Iio 0, gammaPDF a r x) = 0 :=
    lintegral_gammaPDF_of_nonpos (le_refl 0)
  have htotal := lintegral_add_compl (μ := (volume : Measure ℝ))
    (gammaPDF a r) (A := Iio (0 : ℝ)) measurableSet_Iio
  rw [hzero, zero_add, compl_Iio, lintegral_gammaPDF_eq_one ha hr] at htotal
  simpa [Measure.restrict_congr_set Ioi_ae_eq_Ici] using htotal

private theorem density_measurable (k r : ℝ) (n : ℕ) : Measurable (rateDensity k r n) := by
  unfold rateDensity
  fun_prop

private theorem factor {k r y x : ℝ} {n : ℕ} (hk : 0 < k) (hr : 0 < r)
    (hn : k < (n : ℝ)) (hx : 0 < x) (hy : 0 < y) :
    rateDensity k r n y * gammaPDF (n : ℝ) (r + y) x =
      gammaPDF k r x * gammaPDF ((n : ℝ) - k) x y := by
  have hn' : 0 < (n : ℝ) := hk.trans hn
  have hb := Real.Gamma_pos_of_pos (sub_pos.mpr hn)
  have ha := Real.Gamma_pos_of_pos hk
  have hN := Real.Gamma_pos_of_pos hn'
  have hpow := Real.rpow_pos_of_pos (add_pos hr hy) (n : ℝ)
  have hw : 0 ≤ r ^ k * Gamma (n : ℝ) / (Gamma k * Gamma ((n : ℝ) - k)) *
      y ^ ((n : ℝ) - k - 1) / (r + y) ^ (n : ℝ) := by positivity
  rw [rateDensity, gammaPDF_of_nonneg hx.le, gammaPDF_of_nonneg hx.le, gammaPDF_of_nonneg hy.le,
    ← ENNReal.ofReal_mul hw, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hxp : x ^ ((n : ℝ) - 1) = x ^ (k - 1) * x ^ ((n : ℝ) - k) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  rw [hxp, show -((r + y) * x) = -(r * x) + -(x * y) by ring, Real.exp_add]
  field_simp

private theorem pdf_measurable (a r : ℝ) : Measurable (gammaPDF a r) :=
  (measurable_gammaPDFReal a r).ennreal_ofReal

private theorem marginal {k r : ℝ} {n : ℕ} (hk : 0 < k) (hr : 0 < r)
    (hn : k < (n : ℝ)) (x : ℝ) (hx : 0 < x) :
    (∫⁻ y : ℝ in Ioi 0, rateDensity k r n y * gammaPDF (n : ℝ) (r + y) x) =
      gammaPDF k r x := by
  calc
    _ = ∫⁻ y : ℝ in Ioi 0, gammaPDF k r x * gammaPDF ((n : ℝ) - k) x y :=
      setLIntegral_congr_fun measurableSet_Ioi fun _ hy => factor hk hr hn hx hy
    _ = _ := by
      rw [lintegral_const_mul _ (pdf_measurable _ _), positive_mass (sub_pos.mpr hn) hx,
        mul_one]

private theorem joint_measurable (k r : ℝ) (n : ℕ) :
    Measurable (fun z : ℝ × ℝ => rateDensity k r n z.1 * gammaPDF (n : ℝ) (r + z.1) z.2) := by
  apply Measurable.mul ((density_measurable _ _ _).comp measurable_fst)
  unfold gammaPDF gammaPDFReal
  apply Measurable.ennreal_ofReal
  apply Measurable.ite (measurableSet_le measurable_const measurable_snd)
  · fun_prop
  · fun_prop

private theorem gamma_positive {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    ∀ᵐ x ∂gammaMeasure a q, x ∈ Ioi (0 : ℝ) := by
  have := isProbabilityMeasure_gammaMeasure ha hq
  rw [ae_mem_iff_measure_eq measurableSet_Ioi.nullMeasurableSet, measure_univ,
    gammaMeasure, withDensity_apply _ measurableSet_Ioi]
  exact positive_mass ha hq

private theorem gamma_apply {a q : ℝ} (ha : 0 < a) (hq : 0 < q)
    {s : Set ℝ} (hs : MeasurableSet s) :
    gammaMeasure a q s = ∫⁻ x in s ∩ Ioi 0, gammaPDF a q x := by
  rw [← Measure.restrict_eq_self_of_ae_mem (gamma_positive ha hq),
    Measure.restrict_apply hs, gammaMeasure, withDensity_apply _ (hs.inter measurableSet_Ioi)]

/- 对任意可测时间集计算边缘概率。取全集也给出速率密度的归一化。 -/
private theorem mix {k r : ℝ} {n : ℕ} (hk : 0 < k) (hr : 0 < r) (hn : k < (n : ℝ))
    {s : Set ℝ} (hs : MeasurableSet s) :
    (∫⁻ y in Ioi 0, rateDensity k r n y * gammaMeasure (n : ℝ) (r + y) s) =
      gammaMeasure k r s := by
  calc
    _ = ∫⁻ y in Ioi 0, ∫⁻ x in s ∩ Ioi 0,
        rateDensity k r n y * gammaPDF (n : ℝ) (r + y) x := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro y hy
      dsimp only
      rw [gamma_apply (hk.trans hn) (add_pos hr hy) hs,
        lintegral_const_mul _ (pdf_measurable _ _)]
    _ = ∫⁻ x in s ∩ Ioi 0, ∫⁻ y in Ioi 0,
        rateDensity k r n y * gammaPDF (n : ℝ) (r + y) x :=
      lintegral_lintegral_swap (joint_measurable k r n).aemeasurable
    _ = _ := by
      rw [gamma_apply hk hr hs]
      exact setLIntegral_congr_fun (hs.inter measurableSet_Ioi)
        fun x hx => marginal hk hr hn x hx.2

private theorem excess_prob {k r : ℝ} {n : ℕ} (hk : 0 < k) (hr : 0 < r)
    (hn : k < (n : ℝ)) : IsProbabilityMeasure (excessLaw k r n) where
  measure_univ := by
    have := isProbabilityMeasure_gammaMeasure hk hr
    rw [excessLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← @measure_univ _ _ (gammaMeasure k r) _, ← mix hk hr hn MeasurableSet.univ]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro y hy
    have := isProbabilityMeasure_gammaMeasure (hk.trans hn) (add_pos hr hy)
    simp only [measure_univ, mul_one]

/- 一个指数间隔的加入使整数形状加一。 -/
private theorem power_mass (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∫⁻ u : ℝ in Icc 0 x, ENNReal.ofReal (u ^ m)) =
      ENNReal.ofReal (x ^ (m + 1) / ((m : ℝ) + 1)) := by
  have hi : IntegrableOn (fun u : ℝ => u ^ m) (Icc 0 x) :=
    (continuous_id.pow m).continuousOn.integrableOn_Icc
  have hp : 0 ≤ᵐ[volume.restrict (Icc 0 x)] (fun u : ℝ => u ^ m) :=
    (ae_restrict_mem measurableSet_Icc).mono fun u hu => pow_nonneg hu.1 _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hx, integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]

private theorem erlang_step (m : ℕ) {q : ℝ} (hq : 0 < q) :
    gammaMeasure ((m : ℝ) + 1) q ∗ expMeasure q = gammaMeasure ((m : ℝ) + 1 + 1) q := by
  unfold expMeasure gammaMeasure
  rw [conv_withDensity_eq_lconvolution (pdf_measurable _ _) (pdf_measurable _ _)]
  congr 1
  funext x
  let c := q ^ ((m : ℝ) + 1) / Gamma ((m : ℝ) + 1) * q * exp (-(q * x))
  have hG := Gamma_pos_of_pos (show 0 < (m : ℝ) + 1 by positivity)
  have hc : 0 ≤ c := by unfold c; positivity
  rw [lconvolution_def]
  have eq : (fun u => gammaPDF ((m : ℝ) + 1) q u * gammaPDF 1 q (-u + x)) =
      (Icc 0 x).indicator (fun u => ENNReal.ofReal c * ENNReal.ofReal (u ^ m)) := by
    funext u
    by_cases hu : u ∈ Icc 0 x
    · have hu0 : 0 ≤ u := hu.1
      rw [indicator_of_mem hu, gammaPDF_of_nonneg hu.1, gammaPDF_of_nonneg
        (show 0 ≤ -u + x by linarith [hu.2])]
      simp only [add_sub_cancel_right, Real.rpow_one, Gamma_one,
        div_one, sub_self, Real.rpow_zero, mul_one]
      rw [Real.rpow_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc]
      congr 1
      unfold c
      rw [show -(q * x) = -(q * u) + -(q * (-u + x)) by ring, Real.exp_add]
      ring
    · rw [indicator_of_notMem hu]
      rcases lt_or_ge u 0 with hu' | hu'
      · rw [gammaPDF_of_neg hu', zero_mul]
      · have hux : x < u := lt_of_not_ge fun h => hu ⟨hu', h⟩
        rw [gammaPDF_of_neg (show -u + x < 0 by linarith), mul_zero]
  rw [eq, lintegral_indicator measurableSet_Icc]
  rcases lt_or_ge x 0 with hx | hx
  · simp [Icc_eq_empty_of_lt hx, gammaPDF_of_neg hx]
  rw [lintegral_const_mul _ (by fun_prop), power_mass m hx, ← ENNReal.ofReal_mul hc,
    gammaPDF_of_nonneg hx, add_sub_cancel_right, Gamma_add_one (by positivity : (m : ℝ) + 1 ≠ 0),
    Real.rpow_add hq, Real.rpow_one,
    show x ^ ((m : ℝ) + 1) = x ^ (m + 1) by rw [← Nat.cast_add_one, Real.rpow_natCast]]
  congr 1
  unfold c
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem clocks_prob : IsProbabilityMeasure clocks := by
  have := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  unfold clocks
  infer_instance

private theorem coord_map (i : ℕ) :
    clocks.map (fun w => w i) = expMeasure 1 := by
  have := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  exact Measure.infinitePi_map_eval (fun _ : ℕ => expMeasure 1) i

private theorem gap_indep (q : ℝ) : iIndepFun (gap q) clocks := by
  have := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  exact iIndepFun_infinitePi (P := fun _ : ℕ => expMeasure 1)
    (X := fun _ z => z / q) (by fun_prop)

private theorem gap_law {q : ℝ} (hq : 0 < q) (i : ℕ) :
    HasLaw (gap q i) (expMeasure q) clocks := by
  have := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  have := isProbabilityMeasure_expMeasure hq
  let f := fun x : ℝ => x / q
  have hf : Measurable f := by unfold f; fun_prop
  refine ⟨(hf.comp (measurable_pi_apply i)).aemeasurable, ?_⟩
  change clocks.map (f ∘ (fun w => w i)) = _
  rw [← Measure.map_map hf (measurable_pi_apply i), coord_map]
  have := Measure.isProbabilityMeasure_map (μ := expMeasure 1) hf.aemeasurable
  apply Measure.eq_of_cdf
  ext x
  have hp : f ⁻¹' Iic x = Iic (x * q) := by
    ext z
    exact div_le_iff₀ hq
  rw [cdf_eq_real, map_measureReal_apply hf measurableSet_Iic, hp,
    ← cdf_eq_real, cdf_expMeasure_eq zero_lt_one, cdf_expMeasure_eq hq,
    one_mul]
  simp only [mul_nonneg_iff_of_pos_right hq]
  rw [mul_comm x q]

private theorem gap_sum {q : ℝ} (hq : 0 < q) (m : ℕ) :
    HasLaw (∑ i ∈ Finset.range (m + 1), gap q i)
      (gammaMeasure ((m : ℝ) + 1) q) clocks := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, zero_add, Finset.sum_range_one]
    exact gap_law hq 0
  | succ m ih =>
    have := isProbabilityMeasure_gammaMeasure (show 0 < (m : ℝ) + 1 by positivity) hq
    have := isProbabilityMeasure_expMeasure hq
    have hi := (gap_indep q).indepFun_finsetSum_of_notMem
      (fun i => by unfold gap; fun_prop) (i := m + 1) (s := Finset.range (m + 1))
      Finset.notMem_range_self
    rw [Finset.sum_range_succ, Nat.cast_succ, ← erlang_step m hq]
    exact hi.hasLaw_add ih (gap_law hq _)

private theorem arrival_meas (r : ℝ) (j : ℕ) : Measurable (arrival r j) := by
  unfold arrival gap
  fun_prop

private theorem arrival_law {k r : ℝ} {n : ℕ} (hk : 0 < k) (hr : 0 < r)
    (hn : k < (n : ℝ)) :
    HasLaw (arrival r n) (gammaMeasure k r) ((excessLaw k r n).prod clocks) := by
  have := clocks_prob
  refine ⟨(arrival_meas r n).aemeasurable, ?_⟩
  ext s hs
  have hA := arrival_meas r n hs
  rw [Measure.map_apply (arrival_meas r n) hs, Measure.prod_apply hA,
    excessLaw, lintegral_withDensity_eq_lintegral_mul _ (density_measurable _ _ _)
      (measurable_measure_prodMk_left hA), ← mix hk hr hn hs]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro y hy
  simp only [Pi.mul_apply]
  congr 1
  cases n with
  | zero => simp at hn; linarith
  | succ m =>
    have heq : (fun w => arrival r (m + 1) (y, w)) =
        ∑ i ∈ Finset.range (m + 1), gap (r + y) i := by
      funext w
      simp only [Finset.sum_apply, arrival]
    change clocks ((fun w => arrival r (m + 1) (y, w)) ⁻¹' s) = _
    rw [heq, Nat.cast_succ, ← (gap_sum (add_pos hr hy) m).map_eq,
      Measure.map_apply_of_aemeasurable (gap_sum (add_pos hr hy) m).aemeasurable hs]

private theorem excess_positive (k r : ℝ) (n : ℕ) :
    ∀ᵐ y ∂excessLaw k r n, 0 < y :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

private theorem clocks_positive : ∀ᵐ w ∂clocks, ∀ i, 0 < w i := by
  refine ae_all_iff.mpr fun i => ?_
  apply ae_of_ae_map (measurable_pi_apply i).aemeasurable
  rw [coord_map]
  exact gamma_positive zero_lt_one zero_lt_one

private theorem exp_tail : expMeasure 1 (Ioi 1) ≠ 0 := by
  have := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  intro h
  have hu := measure_add_measure_compl (μ := expMeasure 1) (s := Iic 1) measurableSet_Iic
  rw [compl_Iic, h, add_zero, measure_univ] at hu
  have ht := cdf_expMeasure_eq (r := 1) zero_lt_one 1
  rw [cdf_eq_real, measureReal_def, hu, ENNReal.toReal_one, if_pos zero_le_one] at ht
  linarith [Real.exp_pos (-((1 : ℝ) * 1))]

/- 第二 Borel–Cantelli 引理保证有无穷多个单位时钟超过 1，故不可能爆炸。 -/
private theorem clocks_diverge :
    ∀ᵐ w ∂clocks, Tendsto (fun n => ∑ i ∈ Finset.range n, w i) atTop atTop := by
  have := clocks_prob
  let E : ℕ → Set (ℕ → ℝ) := fun i => (fun w => w i) ⁻¹' Ioi 1
  have hm : ∀ i, MeasurableSet (E i) := fun i => (measurable_pi_apply i) measurableSet_Ioi
  have hi : iIndepSet E clocks := by
    have := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
    have hind : iIndepFun (fun (i : ℕ) (w : ℕ → ℝ) => w i) clocks :=
      iIndepFun_infinitePi (P := fun _ : ℕ => expMeasure 1) (X := fun _ z => z) (by fun_prop)
    exact (iIndepSet_iff_meas_biInter hm).mpr fun S =>
      hind.measure_inter_preimage_eq_mul S (sets := fun _ => Ioi 1) fun _ _ => measurableSet_Ioi
  have hmass : ∀ i, clocks (E i) = expMeasure 1 (Ioi 1) := by
    intro i
    unfold E
    rw [← Measure.map_apply (measurable_pi_apply i) measurableSet_Ioi, coord_map]
  have hsum : (∑' i, clocks (E i)) = ∞ := by
    simp_rw [hmass]
    exact ENNReal.tsum_const_eq_top_of_ne_zero exp_tail
  have hlim : ∀ᵐ w ∂clocks, w ∈ limsup E atTop := by
    rw [ae_mem_iff_measure_eq (MeasurableSet.measurableSet_limsup hm).nullMeasurableSet,
      measure_univ, measure_limsup_eq_one hm hi hsum]
  filter_upwards [clocks_positive, hlim] with w hw he
  apply (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun i => (hw i).le)).mp
  intro hs
  exact (mem_limsup_iff_frequently_mem.mp he)
    ((hs.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)).mono
      fun i hi' => not_lt.mpr (le_of_lt hi'))

private theorem arrival_paths (r : ℝ) (hr : 0 < r) (k : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂(excessLaw k r n).prod clocks, StrictMono (fun j => arrival r j ω) ∧
      Tendsto (fun j => arrival r j ω) atTop atTop := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (excess_positive k r n),
    Measure.quasiMeasurePreserving_snd.ae clocks_positive,
    Measure.quasiMeasurePreserving_snd.ae clocks_diverge] with ω hy hw hd
  have hq := add_pos hr hy
  constructor
  · apply strictMono_nat_of_lt_succ
    intro j
    simp only [arrival, Finset.sum_range_succ, lt_add_iff_pos_right, gap]
    exact div_pos (hw j) hq
  · simpa only [arrival, gap, Finset.sum_div] using hd.atTop_div_const hq

private theorem measurable_count (r t : ℝ) : Measurable (countAt r t) := by
  unfold countAt
  exact Measurable.iSup fun j => Measurable.ite
    (measurableSet_le (arrival_meas r j) measurable_const) measurable_const measurable_const

private theorem count_iff {r : ℝ} {ω : ℝ × (ℕ → ℝ)}
    (hm : StrictMono (fun j => arrival r j ω))
    (hd : Tendsto (fun j => arrival r j ω) atTop atTop) (j : ℕ) (hj : 0 < j) (t : ℝ) :
    j ≤ countAt r t ω ↔ arrival r j ω ≤ t := by
  let f := fun i : ℕ => if arrival r i ω ≤ t then i else 0
  have hb : BddAbove (range f) := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hd.eventually (eventually_gt_atTop t))
    refine ⟨N, ?_⟩
    rintro _ ⟨i, rfl⟩
    unfold f
    split_ifs with hi
    · exact le_of_not_ge fun h => (hN i h).not_ge hi
    · exact Nat.zero_le _
  change j ≤ iSup f ↔ _
  constructor
  · intro h
    obtain ⟨i, he⟩ := Nat.sSup_mem (range_nonempty f) hb
    change f i = iSup f at he
    rw [← he] at h
    unfold f at h
    split_ifs at h with hi
    · exact (hm.monotone h).trans hi
    · exact (hj.not_ge h).elim
  · intro h
    exact (show j = f j from (if_pos h).symm).le.trans (le_ciSup hb j)

private theorem first_hit {r : ℝ} {n : ℕ} {ω : ℝ × (ℕ → ℝ)} (hn : 0 < n)
    (hm : StrictMono (fun j => arrival r j ω))
    (hd : Tendsto (fun j => arrival r j ω) atTop atTop) :
    IsLeast {t : ℝ | 0 ≤ t ∧ n ≤ countAt r t ω} (arrival r n ω) := by
  have h0 : arrival r 0 ω = 0 := by simp [arrival]
  exact ⟨⟨h0.symm.le.trans (hm hn).le, (count_iff hm hd n hn _).mpr le_rfl⟩,
    fun t ht => (count_iff hm hd n hn t).mp ht.2⟩

end MixedWaitingTime

open MixedWaitingTime in
theorem OMA.solution : type_of% @OMA.S_mo_38821_c2.main := by
  intro k r hk hr hnonint
  let n := ⌈k⌉₊
  have hkn : k < (n : ℝ) := lt_of_le_of_ne (Nat.le_ceil k) (hnonint n)
  have hn : 0 < n := Nat.cast_pos.mp (hk.trans hkn)
  have hμ := excess_prob hk hr hkn
  have := clocks_prob
  have hpaths := arrival_paths r hr k n
  refine ⟨hμ, inferInstance, ?_, measurable_count r, ?_, ?_⟩
  · filter_upwards [excess_positive k r n] with y hy
    exact ⟨hy, gap_indep _, gap_law (add_pos hr hy)⟩
  · filter_upwards [hpaths] with ω hω
    obtain ⟨hm, hd⟩ := hω
    refine ⟨hm, hd, ?_, ?_, count_iff hm hd, first_hit hn hm hd⟩
    · have h0 : arrival r 0 ω = 0 := by simp [arrival]
      by_contra h
      have hj := Nat.pos_of_ne_zero h
      exact (hm hj).not_ge (((count_iff hm hd _ hj 0).mp le_rfl).trans h0.ge)
    · intro s t hst
      rcases Nat.eq_zero_or_pos (countAt r s ω) with h | h
      · exact h.le.trans (Nat.zero_le _)
      · exact (count_iff hm hd _ h t).mpr (((count_iff hm hd _ h s).mp le_rfl).trans hst)
  · apply (arrival_law hk hr hkn).congr
    filter_upwards [hpaths] with ω hω
    exact (first_hit hn hω.1 hω.2).csInf_eq
