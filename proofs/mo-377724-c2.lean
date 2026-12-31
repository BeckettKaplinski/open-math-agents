import OMAStatements.S_mo_377724_c2

/-! # Proof of `mo-377724-c2`

Complete characterization of `C^2` potentials on `ℝ^d` whose gradient flow preserves
log-concavity of strongly log-concave initial laws:
1. Unit-covariance Gaussians `N(a, I_d)` are `1`-strongly log-concave densities.
2. Self-contained `d`-dimensional Prékopa–Leindler inequality (for compactly supported,
   nonnegative, upper semicontinuous functions, via 1D Brunn–Minkowski + layer-cake +
   weighted AM-GM + induction on `d` with Tonelli and reverse Fatou) implies every
   strongly log-concave density defines a Borell log-concave measure.
3. Every quadratic potential `f(x) = c_0 + ⟨b, x⟩ + (1/2) ⟨L x, x⟩` generates the global
   invertible affine flow `X_t(x) = exp(-t L) (x - ∫_0^t exp(s L) b ds)`, which preserves
   both Borell log-concavity and strong log-concavity for all `t : ℝ`.
4. Conversely, if a forward `C^1` gradient flow `X` on `[0, T)` sends every `N(a, I_d)` to a
   Borell log-concave measure for all `t ∈ (0, T)`, then testing `a = M w` with `M → ∞`
   on small balls inside `range (X_t)` shows `X_t⁻¹` is locally affine, hence `fderiv X_t`
   is locally constant on connected `ℝ^d`, hence `X_t` is globally affine; differentiating
   at `t = 0⁺` shows `∇f` is affine, and symmetry of `Hess f` + FTC shows `f` is quadratic.
-/

open scoped Pointwise ENNReal
open MeasureTheory Filter Topology OMA.S_mo_377724_c2

namespace Mo377724Proof

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Part 1: Unit-covariance Gaussians are `1`-strongly log-concave -/

private noncomputable def gaussDensity {d : ℕ} (a : Euc d) (x : Euc d) : ℝ :=
  (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 2) * ‖x - a‖ ^ 2)

private theorem gaussDensity_pos {d : ℕ} (a x : Euc d) : 0 < gaussDensity a x :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

private theorem hasFDerivAt_half_norm_sq {d : ℕ} (a x : Euc d) :
    HasFDerivAt (fun y : Euc d => (1 / 2 : ℝ) * ‖y - a‖ ^ 2) (innerSL ℝ (x - a)) x := by
  have h1 : HasFDerivAt (fun y : Euc d => y - a) (ContinuousLinearMap.id ℝ (Euc d)) x :=
    (hasFDerivAt_id x).sub_const a
  exact (h1.norm_sq.const_mul (1 / 2 : ℝ)).congr_fderiv (by ext v; simp)

private theorem gauss_integral_eq_one {d : ℕ} (a : Euc d) :
    Integrable (gaussDensity a) ∧ ∫ x, gaussDensity a x = 1 := by
  let e : Euc d ≃ᵐ (Fin d → ℝ) := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hvp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  let g : (Fin d → ℝ) → ℝ := fun y =>
    ∏ i : Fin d, Real.exp (-(1 / 2 : ℝ) * (y i - a i) ^ 2)
  have hfactor : ∀ x : Euc d,
      Real.exp (-(1 / 2 : ℝ) * ‖x - a‖ ^ 2) = g (e x) := by
    intro x
    simp only [g, ← Real.exp_sum, ← Finset.mul_sum]
    congr 2
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Real.norm_eq_abs, sq_abs, e]
  have hgi : ∀ i : Fin d, Integrable (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * (t - a i) ^ 2)) := by
    intro i
    have h0 : Integrable (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) :=
      integrable_exp_neg_mul_sq (by norm_num)
    exact h0.comp_sub_right (a i)
  have hg_int : Integrable g volume := by
    haveI : ∀ _ : Fin d, SigmaFinite (volume : Measure ℝ) := fun _ => inferInstance
    exact Integrable.fintype_prod (E := ℝ)
      (mE := inferInstance)
      (f := fun (i : Fin d) (t : ℝ) => Real.exp (-(1 / 2 : ℝ) * (t - a i) ^ 2))
      (μ := fun _ : Fin d => (volume : Measure ℝ)) hgi
  have hg_val : ∫ y, g y = (2 * Real.pi) ^ ((d : ℝ) / 2) := by
    have hprod : ∫ y, g y = ∏ i : Fin d, ∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * (t - a i) ^ 2) :=
      MeasureTheory.integral_fintype_prod_eq_prod
        (μ := fun _ : Fin d => (volume : Measure ℝ))
        (fun (i : Fin d) (t : ℝ) => Real.exp (-(1 / 2 : ℝ) * (t - a i) ^ 2))
    rw [hprod]
    have heach : ∀ i : Fin d,
        ∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * (t - a i) ^ 2) = Real.sqrt (2 * Real.pi) := by
      intro i
      rw [MeasureTheory.integral_sub_right_eq_self (fun t => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) (a i)]
      rw [integral_gaussian (1 / 2)]
      congr 1; ring
    simp only [heach, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hE_int : Integrable (fun x : Euc d => Real.exp (-(1 / 2 : ℝ) * ‖x - a‖ ^ 2)) := by
    have := (hvp.integrable_comp_emb e.measurableEmbedding).mpr hg_int
    exact this.congr (Filter.Eventually.of_forall fun x => (hfactor x).symm)
  have hE_val : ∫ x : Euc d, Real.exp (-(1 / 2 : ℝ) * ‖x - a‖ ^ 2) =
      (2 * Real.pi) ^ ((d : ℝ) / 2) := by
    calc ∫ x : Euc d, Real.exp (-(1 / 2 : ℝ) * ‖x - a‖ ^ 2)
        = ∫ x : Euc d, g (e x) := integral_congr_ae (Eventually.of_forall hfactor)
      _ = ∫ y, g y := hvp.integral_comp' g
      _ = (2 * Real.pi) ^ ((d : ℝ) / 2) := hg_val
  refine ⟨hE_int.const_mul _, ?_⟩
  rw [show gaussDensity a = fun x =>
    (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * ‖x - a‖ ^ 2) from rfl]
  rw [integral_const_mul, hE_val, ← Real.rpow_add (by positivity)]
  have hzero : -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 := by ring
  rw [hzero, Real.rpow_zero]

private theorem gaussian_isStronglyLogConcave {d : ℕ} (a : Euc d) :
    IsStronglyLogConcaveDensity 1 (gaussDensity a) := by
  refine ⟨one_pos, fun x => (1 / 2 : ℝ) * ‖x - a‖ ^ 2 + ((d : ℝ) / 2) * Real.log (2 * Real.pi),
    ?_, ?_, ?_, (gauss_integral_eq_one a).1, (gauss_integral_eq_one a).2⟩
  · have hc : ContDiff ℝ 2 (fun x : Euc d => ‖x - a‖ ^ 2) :=
      (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
    exact (contDiff_const.mul hc).add contDiff_const
  · intro x
    simp only [gaussDensity, neg_add, Real.exp_add]
    rw [mul_comm (Real.exp (-((1 / 2 : ℝ) * ‖x - a‖ ^ 2)))]
    refine congrArg₂ (· * ·) ?_ (by congr 1; ring)
    rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    congr 1; ring
  · intro x v
    have hfd : fderiv ℝ (fun y : Euc d =>
        (1 / 2 : ℝ) * ‖y - a‖ ^ 2 + ((d : ℝ) / 2) * Real.log (2 * Real.pi)) =
        fun y => innerSL ℝ (y - a) := by
      funext y
      exact ((hasFDerivAt_half_norm_sq a y).add_const _).fderiv
    rw [hfd]
    have h2 : HasFDerivAt (fun y : Euc d => innerSL ℝ (y - a))
        ((innerSL ℝ : Euc d →L[ℝ] Euc d →L[ℝ] ℝ)) x := by
      have hlin := (innerSL ℝ : Euc d →L[ℝ] Euc d →L[ℝ] ℝ).hasFDerivAt (x := x - a)
      exact (hlin.comp x ((hasFDerivAt_id x).sub_const a)).congr_fderiv (by ext y; rfl)
    rw [h2.fderiv]
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, one_mul]

/-! ### Part 2: `d`-dimensional Prékopa–Leindler inequality and log-concave measures -/

private theorem brunn_minkowski_1d {K L : Set ℝ}
    (hK : IsCompact K) (hL : IsCompact L) (hKne : K.Nonempty) (hLne : L.Nonempty) :
    volume K + volume L ≤ volume (K + L) := by
  let m := sSup K
  let n := sInf L
  have hm : m ∈ K := hK.sSup_mem hKne
  have hn : n ∈ L := hL.sInf_mem hLne
  let K' : Set ℝ := (· - m) '' K
  let L' : Set ℝ := (· - n) '' L
  have hK'sub : K' ⊆ Set.Iic 0 := by
    rintro _ ⟨x, hx, rfl⟩
    exact sub_nonpos.mpr (le_csSup hK.bddAbove hx)
  have hL'sub : L' ⊆ Set.Ici 0 := by
    rintro _ ⟨y, hy, rfl⟩
    exact sub_nonneg.mpr (csInf_le hL.bddBelow hy)
  have h0K' : (0 : ℝ) ∈ K' := ⟨m, hm, sub_self m⟩
  have h0L' : (0 : ℝ) ∈ L' := ⟨n, hn, sub_self n⟩
  have hUsub : K' ∪ L' ⊆ K' + L' := by
    rintro z (hz | hz)
    · exact ⟨z, hz, 0, h0L', add_zero z⟩
    · exact ⟨0, h0K', z, hz, zero_add z⟩
  have hIsub : K' ∩ L' ⊆ {0} := by
    rintro z ⟨hz1, hz2⟩
    exact le_antisymm (hK'sub hz1) (hL'sub hz2)
  have hK'eq : K' = (· + (-m)) '' K := by simp [K', sub_eq_add_neg]
  have hL'eq : L' = (· + (-n)) '' L := by simp [L', sub_eq_add_neg]
  have hvolK : volume K' = volume K := by
    rw [hK'eq, Set.image_add_right, measure_preimage_add_right]
  have hvolL : volume L' = volume L := by
    rw [hL'eq, Set.image_add_right, measure_preimage_add_right]
  have hvolKL : volume (K' + L') = volume (K + L) := by
    have heq : K' + L' = (· + (-(m + n))) '' (K + L) := by
      ext z; constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨x + y, Set.add_mem_add hx hy, by ring⟩
      · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
        exact ⟨x - m, ⟨x, hx, rfl⟩, y - n, ⟨y, hy, rfl⟩, by ring⟩
    rw [heq, Set.image_add_right, measure_preimage_add_right]
  have hmeasL' : MeasurableSet L' := (hL.image (continuous_id.sub continuous_const)).measurableSet
  calc volume K + volume L
      = volume K' + volume L' := by rw [hvolK, hvolL]
    _ = volume (K' ∪ L') + volume (K' ∩ L') := (measure_union_add_inter K' hmeasL').symm
    _ = volume (K' ∪ L') := by
        have h0 : volume (K' ∩ L') = 0 :=
          measure_mono_null hIsub (by simp)
        simp [h0]
    _ ≤ volume (K' + L') := measure_mono hUsub
    _ = volume (K + L) := hvolKL

private theorem usc_compact_support_lintegral_eq_layercake {f : ℝ → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_le : ∀ x, f x ≤ 1) (hf_usc : UpperSemicontinuous f) :
    ∫⁻ x, ENNReal.ofReal (f x) = ∫⁻ s in Set.Ioo (0 : ℝ) 1, volume {x | s ≤ f x} := by
  have hmeas : Measurable f := hf_usc.measurable
  rw [MeasureTheory.lintegral_eq_lintegral_meas_le volume
    (Eventually.of_forall hf_nn) hmeas.aemeasurable]
  have heq : ∫⁻ s in Set.Ioi (0 : ℝ), volume {x | s ≤ f x} =
      ∫⁻ s in Set.Ioo (0 : ℝ) 1, volume {x | s ≤ f x} := by
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioo 0 1 ∪ Set.Ici 1 := by
      ext s; constructor
      · intro hs
        by_cases h1 : s < 1
        · exact Or.inl ⟨hs, h1⟩
        · exact Or.inr (le_of_not_gt h1)
      · rintro (⟨h0, _⟩ | h1)
        · exact h0
        · exact lt_of_lt_of_le zero_lt_one (Set.mem_Ici.mp h1)
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) 1) (Set.Ici 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h2 h1.2
    rw [hsplit, lintegral_union measurableSet_Ici hdisj]
    have htail : ∫⁻ s in Set.Ici (1 : ℝ), volume {x | s ≤ f x} = 0 := by
      have hsub : ∫⁻ s in Set.Ici (1 : ℝ), volume {x | s ≤ f x} =
          ∫⁻ s in Set.Ioi (1 : ℝ), volume {x | s ≤ f x} :=
        setLIntegral_congr Ioi_ae_eq_Ici.symm
      rw [hsub]
      refine setLIntegral_eq_zero measurableSet_Ioi fun s hs => ?_
      have : {x | s ≤ f x} = ∅ := by
        ext x; simp; linarith [hf_le x, Set.mem_Ioi.mp hs]
      simp [this]
    simp [htail]
  exact heq

private theorem prekopa_leindler_1d {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {f g h : ℝ → ℝ} {K L : Set ℝ}
    (hK : IsCompact K) (hL : IsCompact L)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ y, 0 ≤ g y) (hh_nn : ∀ z, 0 ≤ h z)
    (hf_supp : ∀ x, x ∉ K → f x = 0) (hg_supp : ∀ y, y ∉ L → g y = 0)
    (hf_usc : UpperSemicontinuous f) (hg_usc : UpperSemicontinuous g)
    (hh_usc : UpperSemicontinuous h)
    (hineq : ∀ x y, f x ^ (1 - θ) * g y ^ θ ≤ h ((1 - θ) * x + θ * y)) :
    (∫⁻ x, ENNReal.ofReal (f x)) ^ (1 - θ) * (∫⁻ y, ENNReal.ofReal (g y)) ^ θ ≤
      ∫⁻ z, ENNReal.ofReal (h z) := by
  have h1θ0 : 0 < 1 - θ := sub_pos.mpr hθ1
  by_cases hfp : ∃ x ∈ K, 0 < f x
  swap
  · push_neg at hfp
    have hf0 : ∀ x, f x = 0 := fun x => by
      by_cases hx : x ∈ K
      · exact le_antisymm (hfp x hx) (hf_nn x)
      · exact hf_supp x hx
    simp [hf0, ENNReal.zero_rpow_of_pos h1θ0]
  by_cases hgp : ∃ y ∈ L, 0 < g y
  swap
  · push_neg at hgp
    have hg0 : ∀ y, g y = 0 := fun y => by
      by_cases hy : y ∈ L
      · exact le_antisymm (hgp y hy) (hg_nn y)
      · exact hg_supp y hy
    simp [hg0, ENNReal.zero_rpow_of_pos hθ0]
  obtain ⟨x0, hx0K, hx0p⟩ := hfp
  obtain ⟨y0, hy0L, hy0p⟩ := hgp
  obtain ⟨xm, hxmK, hxmax⟩ := hf_usc.upperSemicontinuousOn K |>.exists_isMaxOn ⟨x0, hx0K⟩ hK
  obtain ⟨ym, hymL, hymax⟩ := hg_usc.upperSemicontinuousOn L |>.exists_isMaxOn ⟨y0, hy0L⟩ hL
  set Mf := f xm
  set Mg := g ym
  have hMf : 0 < Mf := lt_of_lt_of_le hx0p (hxmax hx0K)
  have hMg : 0 < Mg := lt_of_lt_of_le hy0p (hymax hy0L)
  set Mh := Mf ^ (1 - θ) * Mg ^ θ
  have hMh : 0 < Mh := mul_pos (Real.rpow_pos_of_pos hMf _) (Real.rpow_pos_of_pos hMg _)
  let f' : ℝ → ℝ := fun x => f x / Mf
  let g' : ℝ → ℝ := fun y => g y / Mg
  let h' : ℝ → ℝ := fun z => h z / Mh
  have hf'_nn : ∀ x, 0 ≤ f' x := fun x => div_nonneg (hf_nn x) hMf.le
  have hg'_nn : ∀ y, 0 ≤ g' y := fun y => div_nonneg (hg_nn y) hMg.le
  have hh'_nn : ∀ z, 0 ≤ h' z := fun z => div_nonneg (hh_nn z) hMh.le
  have hf'_le : ∀ x, f' x ≤ 1 := fun x => by
    by_cases hx : x ∈ K
    · exact (div_le_one hMf).mpr (hxmax hx)
    · simp [f', hf_supp x hx]
  have hg'_le : ∀ y, g' y ≤ 1 := fun y => by
    by_cases hy : y ∈ L
    · exact (div_le_one hMg).mpr (hymax hy)
    · simp [g', hg_supp y hy]
  have hf'_usc : UpperSemicontinuous f' := by
    intro x c hc
    have := hf_usc x (c * Mf) ((div_lt_iff₀ hMf).mp hc)
    filter_upwards [this] with x' hx'
    exact (div_lt_iff₀ hMf).mpr hx'
  have hg'_usc : UpperSemicontinuous g' := by
    intro y c hc
    have := hg_usc y (c * Mg) ((div_lt_iff₀ hMg).mp hc)
    filter_upwards [this] with y' hy'
    exact (div_lt_iff₀ hMg).mpr hy'
  have hh'_usc : UpperSemicontinuous h' := by
    intro z c hc
    have := hh_usc z (c * Mh) ((div_lt_iff₀ hMh).mp hc)
    filter_upwards [this] with z' hz'
    exact (div_lt_iff₀ hMh).mpr hz'
  have hlc_f' := usc_compact_support_lintegral_eq_layercake hf'_nn hf'_le hf'_usc
  have hlc_g' := usc_compact_support_lintegral_eq_layercake hg'_nn hg'_le hg'_usc
  have hlc_h' : ∫⁻ s in Set.Ioo (0 : ℝ) 1, volume {z | s ≤ h' z} ≤
      ∫⁻ z, ENNReal.ofReal (h' z) := by
    rw [MeasureTheory.lintegral_eq_lintegral_meas_le volume
      (Eventually.of_forall hh'_nn) hh'_usc.measurable.aemeasurable]
    exact lintegral_mono_set Set.Ioo_subset_Ioi_self
  have hslice : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (1 - θ) * volume {x | s ≤ f' x} +
        ENNReal.ofReal θ * volume {y | s ≤ g' y} ≤
      volume {z | s ≤ h' z} := by
    intro s hs
    have hKs_sub : {x | s ≤ f' x} ⊆ K := by
      intro x hx; by_contra hxK
      have := hf_supp x hxK
      simp [f', this] at hx; linarith [hs.1]
    have hLs_sub : {y | s ≤ g' y} ⊆ L := by
      intro y hy; by_contra hyL
      have := hg_supp y hyL
      simp [g', this] at hy; linarith [hs.1]
    have hKs_cp : IsCompact {x | s ≤ f' x} :=
      hK.of_isClosed_subset (hf'_usc.isClosed_preimage s) hKs_sub
    have hLs_cp : IsCompact {y | s ≤ g' y} :=
      hL.of_isClosed_subset (hg'_usc.isClosed_preimage s) hLs_sub
    have hKs_ne : {x | s ≤ f' x}.Nonempty :=
      ⟨xm, by show s ≤ Mf / Mf; rw [div_self hMf.ne']; exact hs.2.le⟩
    have hLs_ne : {y | s ≤ g' y}.Nonempty :=
      ⟨ym, by show s ≤ Mg / Mg; rw [div_self hMg.ne']; exact hs.2.le⟩
    have hsub : (1 - θ) • {x | s ≤ f' x} + θ • {y | s ≤ g' y} ⊆ {z | s ≤ h' z} := by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      show s ≤ h ((1 - θ) * x + θ * y) / Mh
      have hprod : (f' x) ^ (1 - θ) * (g' y) ^ θ ≤ h' ((1 - θ) * x + θ * y) := by
        simp only [f', g', h', Mh]
        rw [Real.div_rpow (hf_nn x) hMf.le, Real.div_rpow (hg_nn y) hMg.le,
          div_mul_div_comm]
        exact div_le_div_of_nonneg_right (hineq x y) hMh.le
      calc s = s ^ (1 - θ) * s ^ θ := by
              rw [← Real.rpow_add hs.1]; simp
        _ ≤ (f' x) ^ (1 - θ) * (g' y) ^ θ :=
              mul_le_mul (Real.rpow_le_rpow hs.1.le hx h1θ0.le)
                (Real.rpow_le_rpow hs.1.le hy hθ0.le)
                (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg (hf'_nn x) _)
        _ ≤ h' ((1 - θ) * x + θ * y) := hprod
    have hsm1 : volume ((1 - θ) • {x | s ≤ f' x}) =
        ENNReal.ofReal (1 - θ) * volume {x | s ≤ f' x} := by
      rw [Measure.addHaar_smul_of_nonneg volume h1θ0.le]
      simp [Real.enorm_of_nonneg h1θ0.le]
    have hsm2 : volume (θ • {y | s ≤ g' y}) =
        ENNReal.ofReal θ * volume {y | s ≤ g' y} := by
      rw [Measure.addHaar_smul_of_nonneg volume hθ0.le]
      simp [Real.enorm_of_nonneg hθ0.le]
    calc ENNReal.ofReal (1 - θ) * volume {x | s ≤ f' x} +
            ENNReal.ofReal θ * volume {y | s ≤ g' y}
        = volume ((1 - θ) • {x | s ≤ f' x}) + volume (θ • {y | s ≤ g' y}) := by
            rw [hsm1, hsm2]
      _ ≤ volume ((1 - θ) • {x | s ≤ f' x} + θ • {y | s ≤ g' y}) :=
            brunn_minkowski_1d (hKs_cp.smul _) (hLs_cp.smul _)
              (hKs_ne.smul_set) (hLs_ne.smul_set)
      _ ≤ volume {z | s ≤ h' z} := measure_mono hsub
  have hmeas_f' : Measurable (fun s : ℝ => volume {x | s ≤ f' x}) :=
    Antitone.measurable (fun _ _ hab => measure_mono fun _ hx => le_trans hab hx)
  have hmeas_g' : Measurable (fun s : ℝ => volume {y | s ≤ g' y}) :=
    Antitone.measurable (fun _ _ hab => measure_mono fun _ hy => le_trans hab hy)
  have hsum_le :
      ENNReal.ofReal (1 - θ) * (∫⁻ x, ENNReal.ofReal (f' x)) +
        ENNReal.ofReal θ * (∫⁻ y, ENNReal.ofReal (g' y)) ≤
      ∫⁻ z, ENNReal.ofReal (h' z) := by
    rw [hlc_f', hlc_g']
    rw [← lintegral_const_mul _ hmeas_f', ← lintegral_const_mul _ hmeas_g',
      ← lintegral_add_left (hmeas_f'.const_mul _)]
    exact le_trans (setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall hslice)) hlc_h'
  have hfin_f' : ∫⁻ x, ENNReal.ofReal (f' x) ≠ ⊤ := by
    have hle : ∫⁻ x, ENNReal.ofReal (f' x) ≤ volume K := by
      calc ∫⁻ x, ENNReal.ofReal (f' x)
          ≤ ∫⁻ x, K.indicator (fun _ => (1 : ℝ≥0∞)) x :=
            lintegral_mono fun x => by
              by_cases hx : x ∈ K
              · simp [hx, ENNReal.ofReal_le_one.mpr (hf'_le x)]
              · simp [hx, f', hf_supp x hx]
        _ = volume K := by simp [hK.measurableSet]
    exact ne_top_of_le_ne_top hK.measure_lt_top.ne hle
  have hfin_g' : ∫⁻ y, ENNReal.ofReal (g' y) ≠ ⊤ := by
    have hle : ∫⁻ y, ENNReal.ofReal (g' y) ≤ volume L := by
      calc ∫⁻ y, ENNReal.ofReal (g' y)
          ≤ ∫⁻ y, L.indicator (fun _ => (1 : ℝ≥0∞)) y :=
            lintegral_mono fun y => by
              by_cases hy : y ∈ L
              · simp [hy, ENNReal.ofReal_le_one.mpr (hg'_le y)]
              · simp [hy, g', hg_supp y hy]
        _ = volume L := by simp [hL.measurableSet]
    exact ne_top_of_le_ne_top hL.measure_lt_top.ne hle
  have hamgm :
      (∫⁻ x, ENNReal.ofReal (f' x)) ^ (1 - θ) * (∫⁻ y, ENNReal.ofReal (g' y)) ^ θ ≤
        ENNReal.ofReal (1 - θ) * (∫⁻ x, ENNReal.ofReal (f' x)) +
          ENNReal.ofReal θ * (∫⁻ y, ENNReal.ofReal (g' y)) := by
    set A := (∫⁻ x, ENNReal.ofReal (f' x)).toReal
    set B := (∫⁻ y, ENNReal.ofReal (g' y)).toReal
    have hA : ENNReal.ofReal A = ∫⁻ x, ENNReal.ofReal (f' x) := ENNReal.ofReal_toReal hfin_f'
    have hB : ENNReal.ofReal B = ∫⁻ y, ENNReal.ofReal (g' y) := ENNReal.ofReal_toReal hfin_g'
    rw [← hA, ← hB, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg h1θ0.le,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hθ0.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _),
      ← ENNReal.ofReal_mul h1θ0.le, ← ENNReal.ofReal_mul hθ0.le,
      ← ENNReal.ofReal_add (mul_nonneg h1θ0.le ENNReal.toReal_nonneg)
        (mul_nonneg hθ0.le ENNReal.toReal_nonneg)]
    exact ENNReal.ofReal_le_ofReal (Real.geom_mean_le_arith_mean2_weighted
      h1θ0.le hθ0.le ENNReal.toReal_nonneg ENNReal.toReal_nonneg (by ring))
  have hnorm' :
      (∫⁻ x, ENNReal.ofReal (f' x)) ^ (1 - θ) * (∫⁻ y, ENNReal.ofReal (g' y)) ^ θ ≤
        ∫⁻ z, ENNReal.ofReal (h' z) := le_trans hamgm hsum_le
  have hsc_f : ∫⁻ x, ENNReal.ofReal (f x) = ENNReal.ofReal Mf * ∫⁻ x, ENNReal.ofReal (f' x) := by
    rw [← lintegral_const_mul _ (hf'_usc.measurable.ennreal_ofReal)]
    congr 1; funext x
    rw [← ENNReal.ofReal_mul hMf.le]; simp [f', mul_div_cancel₀ _ hMf.ne']
  have hsc_g : ∫⁻ y, ENNReal.ofReal (g y) = ENNReal.ofReal Mg * ∫⁻ y, ENNReal.ofReal (g' y) := by
    rw [← lintegral_const_mul _ (hg'_usc.measurable.ennreal_ofReal)]
    congr 1; funext y
    rw [← ENNReal.ofReal_mul hMg.le]; simp [g', mul_div_cancel₀ _ hMg.ne']
  have hsc_h : ∫⁻ z, ENNReal.ofReal (h z) = ENNReal.ofReal Mh * ∫⁻ z, ENNReal.ofReal (h' z) := by
    rw [← lintegral_const_mul _ (hh'_usc.measurable.ennreal_ofReal)]
    congr 1; funext z
    rw [← ENNReal.ofReal_mul hMh.le]; simp [h', mul_div_cancel₀ _ hMh.ne']
  rw [hsc_f, hsc_g, hsc_h, ENNReal.mul_rpow_of_nonneg _ _ h1θ0.le,
    ENNReal.mul_rpow_of_nonneg _ _ hθ0.le]
  calc (ENNReal.ofReal Mf ^ (1 - θ) * (∫⁻ x, ENNReal.ofReal (f' x)) ^ (1 - θ)) *
          (ENNReal.ofReal Mg ^ θ * (∫⁻ y, ENNReal.ofReal (g' y)) ^ θ)
      = (ENNReal.ofReal Mf ^ (1 - θ) * ENNReal.ofReal Mg ^ θ) *
          ((∫⁻ x, ENNReal.ofReal (f' x)) ^ (1 - θ) * (∫⁻ y, ENNReal.ofReal (g' y)) ^ θ) := by
          ring
    _ = ENNReal.ofReal Mh *
          ((∫⁻ x, ENNReal.ofReal (f' x)) ^ (1 - θ) * (∫⁻ y, ENNReal.ofReal (g' y)) ^ θ) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hMf.le h1θ0.le,
            ENNReal.ofReal_rpow_of_nonneg hMg.le hθ0.le,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hMf.le _)]
    _ ≤ ENNReal.ofReal Mh * ∫⁻ z, ENNReal.ofReal (h' z) := mul_le_mul_right hnorm' _

private theorem usc_slice_lintegral {d : ℕ} {f : (Fin (d + 1) → ℝ) → ℝ} {K : Set (Fin (d + 1) → ℝ)}
    (hK : IsCompact K) (hf_nn : ∀ x, 0 ≤ f x) (hf_supp : ∀ x, x ∉ K → f x = 0)
    (hf_usc : UpperSemicontinuous f) :
    UpperSemicontinuous (fun s : ℝ => (∫⁻ y : Fin d → ℝ, ENNReal.ofReal (f (Fin.cons s y))).toReal) := by
  by_cases hKne : K.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    have : (fun s : ℝ => (∫⁻ y : Fin d → ℝ, ENNReal.ofReal (f (Fin.cons s y))).toReal) = 0 := by
      funext s; simp [hf_supp _ (by simp [hKne])]
    rw [this]; exact upperSemicontinuous_const
  obtain ⟨xm, _, hxmax⟩ := hf_usc.upperSemicontinuousOn K |>.exists_isMaxOn hKne hK
  set M := f xm
  have hM_nn : 0 ≤ M := hf_nn xm
  have hf_le : ∀ x, f x ≤ M := fun x => by
    by_cases hx : x ∈ K
    · exact hxmax hx
    · rw [hf_supp x hx]; exact hM_nn
  let K2 : Set (Fin d → ℝ) := Fin.tail '' K
  have hK2 : IsCompact K2 := hK.image (continuous_pi fun i => continuous_apply i.succ)
  have hsupp2 : ∀ s y, y ∉ K2 → f (Fin.cons s y) = 0 := by
    intro s y hy
    refine hf_supp (Fin.cons s y) fun hmem => hy ⟨Fin.cons s y, hmem, by ext i; simp⟩
  let F : ℝ → ℝ := fun s => (∫⁻ y : Fin d → ℝ, ENNReal.ofReal (f (Fin.cons s y))).toReal
  have hF_fin : ∀ s, ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (f (Fin.cons s y)) ≠ ⊤ := fun s => by
    have hle : ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (f (Fin.cons s y)) ≤
        ENNReal.ofReal M * volume K2 := by
      calc ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (f (Fin.cons s y))
          ≤ ∫⁻ y : Fin d → ℝ, K2.indicator (fun _ => ENNReal.ofReal M) y :=
            lintegral_mono fun y => by
              by_cases hy : y ∈ K2
              · simp [hy, ENNReal.ofReal_le_ofReal (hf_le _)]
              · simp [hy, hsupp2 s y hy]
        _ = ENNReal.ofReal M * volume K2 := by simp [hK2.measurableSet]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK2.measure_lt_top.ne) hle
  intro s c hc
  by_contra hnot
  have hfreq : ∃ᶠ t in 𝓝 s, c ≤ F t := by
    rw [Filter.Frequently]
    intro hev
    apply hnot
    filter_upwards [hev] with t ht
    exact lt_of_not_ge ht
  have hseq : ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 s) →
      ∀ c : ℝ, F s < c → ∀ᶠ n in atTop, F (u n) < c := by
    intro u hu c hc
    -- Reverse Fatou via `lintegral_liminf_le` on `M - f (Fin.cons (u n) y)` over `K2`
    let G : ℕ → (Fin d → ℝ) → ℝ≥0∞ := fun n y =>
      K2.indicator (fun y => ENNReal.ofReal (M - f (Fin.cons (u n) y))) y
    let G0 : (Fin d → ℝ) → ℝ≥0∞ := fun y =>
      K2.indicator (fun y => ENNReal.ofReal (M - f (Fin.cons s y))) y
    have hG_meas : ∀ n, Measurable (G n) := fun n => by
      have hcont : Continuous (fun y : Fin d → ℝ => (Fin.cons (u n) y : Fin (d + 1) → ℝ)) :=
        continuous_pi fun i => by
          refine Fin.cases ?_ ?_ i
          · change Continuous (fun _ : Fin d → ℝ => u n); exact continuous_const
          · intro j; change Continuous (fun y : Fin d → ℝ => y j); exact continuous_apply j
      exact ((measurable_const.sub (hf_usc.measurable.comp hcont.measurable)).ennreal_ofReal).indicator
        hK2.measurableSet
    have hpt : ∀ y, G0 y ≤ Filter.liminf (fun n => G n y) atTop := by
      intro y
      by_cases hy : y ∈ K2
      · simp only [G, G0, Set.indicator_of_mem hy]
        rw [Filter.le_liminf_iff]
        intro a ha
        have hMlt : 0 ≤ M - f (Fin.cons s y) := sub_nonneg.mpr (hf_le _)
        have hlt_real : a.toReal < M - f (Fin.cons s y) := by
          have ha_fin : a ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le ha le_top)
          rw [← ENNReal.ofReal_toReal ha_fin] at ha
          exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg
            (by exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mp ha))).mp ha
        have hflt : f (Fin.cons s y) < M - a.toReal := by linarith
        have hev := (hf_usc (Fin.cons s y) (M - a.toReal) hflt)
        have htend : Tendsto (fun n => (Fin.cons (u n) y : Fin (d + 1) → ℝ)) atTop (𝓝 (Fin.cons s y)) :=
          tendsto_pi_nhds.mpr fun i => by
            refine Fin.cases ?_ ?_ i
            · change Tendsto u atTop (𝓝 s); exact hu
            · intro j; change Tendsto (fun _ : ℕ => y j) atTop (𝓝 (y j)); exact tendsto_const_nhds
        filter_upwards [htend.eventually hev] with n hn
        have ha_fin : a ≠ ⊤ := ne_top_of_lt ha
        rw [← ENNReal.ofReal_toReal ha_fin]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr (by linarith)
      · simp [G, G0, hy]
    have hfatou : ∫⁻ y, G0 y ≤ Filter.liminf (fun n => ∫⁻ y, G n y) atTop :=
      le_trans (lintegral_mono hpt) (lintegral_liminf_le hG_meas)
    have hG_eq : ∀ t, (∫⁻ y, K2.indicator (fun y => ENNReal.ofReal (M - f (Fin.cons t y))) y) +
        (∫⁻ y, ENNReal.ofReal (f (Fin.cons t y))) = ENNReal.ofReal M * volume K2 := by
      intro t
      have hcont_t : Continuous (fun y : Fin d → ℝ => (Fin.cons t y : Fin (d + 1) → ℝ)) :=
        continuous_pi fun i => by
          refine Fin.cases ?_ ?_ i
          · change Continuous (fun _ : Fin d → ℝ => t); exact continuous_const
          · intro j; change Continuous (fun y : Fin d → ℝ => y j); exact continuous_apply j
      have hmeas_t : Measurable (fun y : Fin d → ℝ => ENNReal.ofReal (f (Fin.cons t y))) :=
        (hf_usc.measurable.comp hcont_t.measurable).ennreal_ofReal
      rw [← lintegral_add_right _ hmeas_t]
      calc ∫⁻ y, (K2.indicator (fun y => ENNReal.ofReal (M - f (Fin.cons t y))) y +
              ENNReal.ofReal (f (Fin.cons t y)))
          = ∫⁻ y, K2.indicator (fun _ => ENNReal.ofReal M) y :=
            lintegral_congr fun y => by
              by_cases hy : y ∈ K2
              · simp only [Set.indicator_of_mem hy]
                rw [← ENNReal.ofReal_add (sub_nonneg.mpr (hf_le _)) (hf_nn _), sub_add_cancel]
              · simp [hy, hsupp2 t y hy]
        _ = ENNReal.ofReal M * volume K2 := by simp [hK2.measurableSet]
    set C := (ENNReal.ofReal M * volume K2).toReal
    have hC_fin : ENNReal.ofReal M * volume K2 ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK2.measure_lt_top.ne
    by_cases hCc : 0 ≤ C - c
    · have hG0_lt : ENNReal.ofReal (C - c) < ∫⁻ y, G0 y := by
        have hsum0 := hG_eq s
        have hfin_G0 : ∫⁻ y, G0 y ≠ ⊤ :=
          ne_top_of_le_ne_top hC_fin (le_of_le_of_eq le_self_add hsum0)
        have hadd_real : (∫⁻ y, G0 y).toReal + F s = C := by
          have := congrArg ENNReal.toReal hsum0
          rwa [ENNReal.toReal_add hfin_G0 (hF_fin s)] at this
        have hlt0 : C - c < (∫⁻ y, G0 y).toReal := by linarith
        rw [← ENNReal.ofReal_toReal hfin_G0]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hCc).mpr hlt0
      have hev_lt : ∀ᶠ n in atTop, ENNReal.ofReal (C - c) < ∫⁻ y, G n y :=
        Filter.eventually_lt_of_lt_liminf (lt_of_lt_of_le hG0_lt hfatou)
      filter_upwards [hev_lt] with n hn
      have hsumn := hG_eq (u n)
      have hfin_Gn : ∫⁻ y, G n y ≠ ⊤ :=
        ne_top_of_le_ne_top hC_fin (le_of_le_of_eq le_self_add hsumn)
      have haddn : (∫⁻ y, G n y).toReal + F (u n) = C := by
        have := congrArg ENNReal.toReal hsumn
        rwa [ENNReal.toReal_add hfin_Gn (hF_fin (u n))] at this
      have : C - c < (∫⁻ y, G n y).toReal := by
        rw [← ENNReal.ofReal_toReal hfin_Gn] at hn
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hCc).mp hn
      linarith
    · push_neg at hCc
      filter_upwards with n
      have hsumn := hG_eq (u n)
      have hfin_Gn : ∫⁻ y, G n y ≠ ⊤ :=
        ne_top_of_le_ne_top hC_fin (le_of_le_of_eq le_self_add hsumn)
      have haddn : (∫⁻ y, G n y).toReal + F (u n) = C := by
        have := congrArg ENNReal.toReal hsumn
        rwa [ENNReal.toReal_add hfin_Gn (hF_fin (u n))] at this
      have : F (u n) ≤ C := by linarith [ENNReal.toReal_nonneg (a := ∫⁻ y, G n y)]
      linarith
  have hex_seq : ∀ n : ℕ, ∃ t ∈ Metric.ball s (1 / (n + 1 : ℝ)), c ≤ F t := fun n => by
    have hball : Metric.ball s (1 / (n + 1 : ℝ)) ∈ 𝓝 s := Metric.ball_mem_nhds s (by positivity)
    obtain ⟨t, ht1, ht2⟩ := (hfreq.and_eventually hball).exists
    exact ⟨t, ht2, ht1⟩
  choose u hu_ball hu_ge using hex_seq
  have hu_tend : Tendsto u atTop (𝓝 s) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => lt_trans (hu_ball n) ?_⟩
    exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)) hN
  have hev := hseq u hu_tend c hc
  obtain ⟨n, hn1, hn2⟩ := (hev.and (Eventually.of_forall hu_ge)).exists
  exact not_lt_of_ge hn2 hn1

private theorem prekopa_leindler_pi : ∀ (d : ℕ) {θ : ℝ}, 0 < θ → θ < 1 →
    ∀ {f g h : (Fin d → ℝ) → ℝ} {K L : Set (Fin d → ℝ)},
    IsCompact K → IsCompact L →
    (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) → (∀ z, 0 ≤ h z) →
    (∀ x, x ∉ K → f x = 0) → (∀ y, y ∉ L → g y = 0) →
    UpperSemicontinuous f → UpperSemicontinuous g → UpperSemicontinuous h →
    (∀ x y, f x ^ (1 - θ) * g y ^ θ ≤ h ((1 - θ) • x + θ • y)) →
    (∫⁻ x, ENNReal.ofReal (f x)) ^ (1 - θ) * (∫⁻ y, ENNReal.ofReal (g y)) ^ θ ≤
      ∫⁻ z, ENNReal.ofReal (h z)
  | 0, θ, hθ0, hθ1, f, g, h, _, _, _, _, hf_nn, hg_nn, hh_nn, _, _, _, _, _, hineq => by
      have huniq : ∀ x : Fin 0 → ℝ, x = 0 := fun x => Subsingleton.elim _ _
      simp only [lintegral_fintype, Finset.univ_unique, Finset.sum_singleton]
      have hvol0 : ∀ x : Fin 0 → ℝ, (volume : Measure (Fin 0 → ℝ)) {x} = 1 := fun x => by
        rw [show ({x} : Set (Fin 0 → ℝ)) = Set.univ by
          ext y; simp [huniq y, huniq x]]
        change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
        rw [Measure.pi_univ]
        simp
      simp_rw [hvol0, mul_one]
      have h1 : f default ^ (1 - θ) * g default ^ θ ≤ h default := by
        have := hineq default default
        rwa [huniq ((1 - θ) • default + θ • default), ← huniq default] at this
      have hf0 : ∀ x, f x = f 0 := fun x => congrArg f (huniq x)
      have hg0 : ∀ x, g x = g 0 := fun x => congrArg g (huniq x)
      have hh0 : ∀ x, h x = h 0 := fun x => congrArg h (huniq x)
      simp_rw [hf0, hg0, hh0]
      rw [ENNReal.ofReal_rpow_of_nonneg (hf_nn 0) (sub_pos.mpr hθ1).le,
        ENNReal.ofReal_rpow_of_nonneg (hg_nn 0) hθ0.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (hf_nn 0) _)]
      exact ENNReal.ofReal_le_ofReal h1
  | d + 1, θ, hθ0, hθ1, f, g, h, K, L, hK, hL,
    hf_nn, hg_nn, hh_nn, hf_supp, hg_supp, hf_usc, hg_usc, hh_usc, hineq => by
      -- For h, bound by a compact set? Wait: we only need usc_slice_lintegral on h!
      -- Restrict h to the compact set M = (1 - θ) • K + θ • L!
      let M : Set (Fin (d + 1) → ℝ) := (1 - θ) • K + θ • L
      have hM : IsCompact M := (hK.smul _).add (hL.smul _)
      let hM_fn : (Fin (d + 1) → ℝ) → ℝ := M.indicator h
      have hhM_nn : ∀ z, 0 ≤ hM_fn z := fun z =>
        Set.indicator_nonneg (fun _ _ => hh_nn _) z
      have hhM_le : ∀ z, hM_fn z ≤ h z := fun z =>
        Set.indicator_le_self' (fun _ _ => hh_nn _) z
      have hhM_supp : ∀ z, z ∉ M → hM_fn z = 0 := fun z hz => Set.indicator_of_notMem hz _
      have hhM_usc : UpperSemicontinuous hM_fn := by
        intro z c hc
        by_cases hc0 : 0 < c
        · by_cases hzM : z ∈ M
          · simp only [hM_fn, Set.indicator_of_mem hzM] at hc
            filter_upwards [hh_usc z c hc] with z' hz'
            by_cases hz'M : z' ∈ M
            · simp [hM_fn, hz'M, hz']
            · simp only [hM_fn, Set.indicator_of_notMem hz'M]
              exact hc0
          · simp only [hM_fn, Set.indicator_of_notMem hzM] at hc
            filter_upwards [hM.isClosed.isOpen_compl.mem_nhds hzM] with z' hz'
            simp only [hM_fn, Set.indicator_of_notMem hz']
            exact hc0
        · push_neg at hc0
          exact absurd hc (not_lt_of_ge (le_trans hc0 (hhM_nn z)))
      have hineqM : ∀ x y, f x ^ (1 - θ) * g y ^ θ ≤ hM_fn ((1 - θ) • x + θ • y) := by
        intro x y
        by_cases hx : x ∈ K
        · by_cases hy : y ∈ L
          · have hmem : (1 - θ) • x + θ • y ∈ M := Set.add_mem_add ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
            simp only [hM_fn, Set.indicator_of_mem hmem]
            exact hineq x y
          · simp [hg_supp y hy, Real.zero_rpow hθ0.ne', hhM_nn]
        · simp [hf_supp x hx, Real.zero_rpow (sub_pos.mpr hθ1).ne', hhM_nn]
      let F : ℝ → ℝ := fun s => (∫⁻ y : Fin d → ℝ, ENNReal.ofReal (f (Fin.cons s y))).toReal
      let G : ℝ → ℝ := fun t => (∫⁻ y : Fin d → ℝ, ENNReal.ofReal (g (Fin.cons t y))).toReal
      let H : ℝ → ℝ := fun u => (∫⁻ y : Fin d → ℝ, ENNReal.ofReal (hM_fn (Fin.cons u y))).toReal
      have hK1 : IsCompact ((fun x : Fin (d + 1) → ℝ => x 0) '' K) :=
        hK.image (continuous_apply 0)
      have hL1 : IsCompact ((fun x : Fin (d + 1) → ℝ => x 0) '' L) :=
        hL.image (continuous_apply 0)
      have hF_supp : ∀ s, s ∉ (fun x : Fin (d + 1) → ℝ => x 0) '' K → F s = 0 := by
        intro s hs
        simp only [F]
        have : ∀ y : Fin d → ℝ, f (Fin.cons s y) = 0 := fun y =>
          hf_supp _ fun hmem => hs ⟨Fin.cons s y, hmem, by simp⟩
        simp [this]
      have hG_supp : ∀ t, t ∉ (fun x : Fin (d + 1) → ℝ => x 0) '' L → G t = 0 := by
        intro t ht
        simp only [G]
        have : ∀ y : Fin d → ℝ, g (Fin.cons t y) = 0 := fun y =>
          hg_supp _ fun hmem => ht ⟨Fin.cons t y, hmem, by simp⟩
        simp [this]
      have hK2 : IsCompact (Fin.tail '' K) := hK.image (continuous_pi fun i => continuous_apply i.succ)
      have hL2 : IsCompact (Fin.tail '' L) := hL.image (continuous_pi fun i => continuous_apply i.succ)
      have hF_fin : ∀ s, ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (f (Fin.cons s y)) ≠ ⊤ := fun s => by
        by_cases hKne : K.Nonempty
        · obtain ⟨xm, _, hxmax⟩ := hf_usc.upperSemicontinuousOn K |>.exists_isMaxOn hKne hK
          have hle : ∫⁻ y, ENNReal.ofReal (f (Fin.cons s y)) ≤
              ENNReal.ofReal (f xm) * volume (Fin.tail '' K) := by
            calc ∫⁻ y, ENNReal.ofReal (f (Fin.cons s y))
                ≤ ∫⁻ y, (Fin.tail '' K).indicator (fun _ => ENNReal.ofReal (f xm)) y :=
                  lintegral_mono fun y => by
                    by_cases hy : y ∈ Fin.tail '' K
                    · simp only [Set.indicator_of_mem hy]
                      exact ENNReal.ofReal_le_ofReal (by
                        by_cases hmem : Fin.cons s y ∈ K
                        · exact hxmax hmem
                        · rw [hf_supp _ hmem]; exact hf_nn xm)
                    · simp only [Set.indicator_of_notMem hy]
                      rw [hf_supp _ (fun hmem => hy ⟨Fin.cons s y, hmem, by ext i; simp⟩)]; simp
              _ = ENNReal.ofReal (f xm) * volume (Fin.tail '' K) := by simp [hK2.measurableSet]
          exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK2.measure_lt_top.ne) hle
        · rw [Set.not_nonempty_iff_eq_empty] at hKne
          simp [hf_supp _ (by simp [hKne])]
      have hG_fin : ∀ t, ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (g (Fin.cons t y)) ≠ ⊤ := fun t => by
        by_cases hLne : L.Nonempty
        · obtain ⟨ym, _, hymax⟩ := hg_usc.upperSemicontinuousOn L |>.exists_isMaxOn hLne hL
          have hle : ∫⁻ y, ENNReal.ofReal (g (Fin.cons t y)) ≤
              ENNReal.ofReal (g ym) * volume (Fin.tail '' L) := by
            calc ∫⁻ y, ENNReal.ofReal (g (Fin.cons t y))
                ≤ ∫⁻ y, (Fin.tail '' L).indicator (fun _ => ENNReal.ofReal (g ym)) y :=
                  lintegral_mono fun y => by
                    by_cases hy : y ∈ Fin.tail '' L
                    · simp only [Set.indicator_of_mem hy]
                      exact ENNReal.ofReal_le_ofReal (by
                        by_cases hmem : Fin.cons t y ∈ L
                        · exact hymax hmem
                        · rw [hg_supp _ hmem]; exact hg_nn ym)
                    · simp only [Set.indicator_of_notMem hy]
                      rw [hg_supp _ (fun hmem => hy ⟨Fin.cons t y, hmem, by ext i; simp⟩)]; simp
              _ = ENNReal.ofReal (g ym) * volume (Fin.tail '' L) := by simp [hL2.measurableSet]
          exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hL2.measure_lt_top.ne) hle
        · rw [Set.not_nonempty_iff_eq_empty] at hLne
          simp [hg_supp _ (by simp [hLne])]
      have hM2 : IsCompact (Fin.tail '' M) := hM.image (continuous_pi fun i => continuous_apply i.succ)
      have hH_fin : ∀ u, ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (hM_fn (Fin.cons u y)) ≠ ⊤ := fun u => by
        by_cases hMne : M.Nonempty
        · obtain ⟨zm, _, hzmax⟩ := hhM_usc.upperSemicontinuousOn M |>.exists_isMaxOn hMne hM
          have hle : ∫⁻ y, ENNReal.ofReal (hM_fn (Fin.cons u y)) ≤
              ENNReal.ofReal (hM_fn zm) * volume (Fin.tail '' M) := by
            calc ∫⁻ y, ENNReal.ofReal (hM_fn (Fin.cons u y))
                ≤ ∫⁻ y, (Fin.tail '' M).indicator (fun _ => ENNReal.ofReal (hM_fn zm)) y :=
                  lintegral_mono fun y => by
                    by_cases hy : y ∈ Fin.tail '' M
                    · simp only [Set.indicator_of_mem hy]
                      exact ENNReal.ofReal_le_ofReal (by
                        by_cases hmem : Fin.cons u y ∈ M
                        · exact hzmax hmem
                        · rw [hhM_supp _ hmem]; exact hhM_nn zm)
                    · simp only [Set.indicator_of_notMem hy]
                      rw [hhM_supp _ (fun hmem => hy ⟨Fin.cons u y, hmem, by ext i; simp⟩)]; simp
              _ = ENNReal.ofReal (hM_fn zm) * volume (Fin.tail '' M) := by simp [hM2.measurableSet]
          exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM2.measure_lt_top.ne) hle
        · rw [Set.not_nonempty_iff_eq_empty] at hMne
          simp [hhM_supp _ (by simp [hMne])]
      have hF_usc : UpperSemicontinuous F := usc_slice_lintegral hK hf_nn hf_supp hf_usc
      have hG_usc : UpperSemicontinuous G := usc_slice_lintegral hL hg_nn hg_supp hg_usc
      have hH_usc : UpperSemicontinuous H := usc_slice_lintegral hM hhM_nn hhM_supp hhM_usc
      have hcons_cont : ∀ s : ℝ, Continuous (fun y : Fin d → ℝ => (Fin.cons s y : Fin (d + 1) → ℝ)) := fun s =>
        continuous_pi fun i => by
          refine Fin.cases ?_ ?_ i
          · change Continuous (fun _ : Fin d → ℝ => s); exact continuous_const
          · intro j; change Continuous (fun y : Fin d → ℝ => y j); exact continuous_apply j
      have hFGH : ∀ s t : ℝ, F s ^ (1 - θ) * G t ^ θ ≤ H ((1 - θ) * s + θ * t) := by
        intro s t
        have hih := prekopa_leindler_pi d hθ0 hθ1 hK2 hL2
          (fun y => hf_nn (Fin.cons s y))
          (fun y => hg_nn (Fin.cons t y))
          (fun y => hhM_nn (Fin.cons ((1 - θ) * s + θ * t) y))
          (fun y hy => hf_supp _ fun hmem => hy ⟨Fin.cons s y, hmem, by ext i; simp⟩)
          (fun y hy => hg_supp _ fun hmem => hy ⟨Fin.cons t y, hmem, by ext i; simp⟩)
          (hf_usc.comp (hcons_cont s))
          (hg_usc.comp (hcons_cont t))
          (hhM_usc.comp (hcons_cont _))
          (fun x y => by
            have := hineqM (Fin.cons s x) (Fin.cons t y)
            convert this using 2
            ext i; refine Fin.cases ?_ ?_ i <;> simp)
        rw [← ENNReal.ofReal_toReal (hF_fin s), ← ENNReal.ofReal_toReal (hG_fin t),
          ← ENNReal.ofReal_toReal (hH_fin ((1 - θ) * s + θ * t))] at hih
        rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (sub_pos.mpr hθ1).le,
          ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hθ0.le,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _)] at hih
        exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hih
      have h1d := prekopa_leindler_1d hθ0 hθ1 hK1 hL1
        (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
        (fun _ => ENNReal.toReal_nonneg)
        hF_supp hG_supp hF_usc hG_usc hH_usc hFGH
      have hvp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
      have hton : ∀ (φ : (Fin (d + 1) → ℝ) → ℝ), Measurable φ →
          ∫⁻ x, ENNReal.ofReal (φ x) =
            ∫⁻ s : ℝ, ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (φ (Fin.cons s y)) := by
        intro φ hφ
        have hcomp : ∫⁻ x, ENNReal.ofReal (φ x) =
            ∫⁻ p : ℝ × (Fin d → ℝ), ENNReal.ofReal (φ (Fin.cons p.1 p.2)) := by
          have := hvp.symm.lintegral_comp_emb
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm.measurableEmbedding
            (fun x => ENNReal.ofReal (φ x))
          refine this.symm.trans (lintegral_congr fun p => ?_)
          exact congrArg (fun z => ENNReal.ofReal (φ z)) (by
            ext i; refine Fin.cases ?_ ?_ i <;> simp [MeasurableEquiv.piFinSuccAbove_symm_apply])
        rw [hcomp]
        have hm : Measurable (fun p : ℝ × (Fin d → ℝ) => ENNReal.ofReal (φ (Fin.cons p.1 p.2 : Fin (d + 1) → ℝ))) :=
          hφ.ennreal_ofReal.comp (continuous_pi fun i => by
            refine Fin.cases ?_ ?_ i
            · change Continuous (fun p : ℝ × (Fin d → ℝ) => p.1); exact continuous_fst
            · intro j; change Continuous (fun p : ℝ × (Fin d → ℝ) => p.2 j)
              exact (continuous_apply j).comp continuous_snd).measurable
        exact lintegral_prod _ hm.aemeasurable
      have hFeq : ∫⁻ s, ENNReal.ofReal (F s) = ∫⁻ x, ENNReal.ofReal (f x) := by
        rw [hton f hf_usc.measurable]
        exact lintegral_congr fun s => ENNReal.ofReal_toReal (hF_fin s)
      have hGeq : ∫⁻ t, ENNReal.ofReal (G t) = ∫⁻ y, ENNReal.ofReal (g y) := by
        rw [hton g hg_usc.measurable]
        exact lintegral_congr fun t => ENNReal.ofReal_toReal (hG_fin t)
      have hHeq : ∫⁻ u, ENNReal.ofReal (H u) = ∫⁻ z, ENNReal.ofReal (hM_fn z) := by
        rw [hton hM_fn hhM_usc.measurable]
        exact lintegral_congr fun u => ENNReal.ofReal_toReal (hH_fin u)
      rw [hFeq, hGeq, hHeq] at h1d
      exact le_trans h1d (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hhM_le z))

private theorem stronglyLogConcave_convexOn {d : ℕ} {c : ℝ} {U : Euc d → ℝ}
    (hc : 0 < c) (hU : ContDiff ℝ 2 U)
    (hH : ∀ x v, c * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v) :
    ConvexOn ℝ Set.univ U := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  let g : ℝ → ℝ := fun t => U ((1 - t) • x + t • y)
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (1 - s) • x + s • y) (y - x) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => (1 - s) • x) (((0 : ℝ) - 1) • x) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const x
    have h2 : HasDerivAt (fun s : ℝ => s • y) ((1 : ℝ) • y) t :=
      (hasDerivAt_id t).smul_const y
    exact (h1.add h2).congr_deriv (by module)
  have hd1 : ∀ t : ℝ, HasDerivAt g (fderiv ℝ U ((1 - t) • x + t • y) (y - x)) t := by
    intro t
    have hdiff : DifferentiableAt ℝ U ((1 - t) • x + t • y) :=
      (hU.differentiable (by norm_num)).differentiableAt
    exact hdiff.hasFDerivAt.comp_hasDerivAt t (hline t)
  have hg_d1 : deriv g = fun t => fderiv ℝ U ((1 - t) • x + t • y) (y - x) :=
    funext fun t => (hd1 t).deriv
  have hd2 : ∀ t : ℝ,
      HasDerivAt (deriv g) (fderiv ℝ (fderiv ℝ U) ((1 - t) • x + t • y) (y - x) (y - x)) t := by
    intro t
    rw [hg_d1]
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ U) ((1 - t) • x + t • y) :=
      (hU.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) _
    have hcomp := hfd_diff.hasFDerivAt.comp_hasDerivAt t (hline t)
    exact (ContinuousLinearMap.apply ℝ ℝ (y - x)).hasFDerivAt.comp_hasDerivAt t hcomp
  have hg_d2 : ∀ t : ℝ, 0 ≤ deriv (deriv g) t := by
    intro t
    rw [(hd2 t).deriv]
    exact le_trans (mul_nonneg hc.le (sq_nonneg _)) (hH _ _)
  have hconv : ConvexOn ℝ Set.univ g :=
    convexOn_of_deriv2_nonneg convex_univ
      (hU.continuous.comp (by fun_prop)).continuousOn
      (fun t _ => (hd1 t).differentiableAt.differentiableWithinAt)
      (fun t _ => (hd2 t).differentiableAt.differentiableWithinAt)
      (fun t _ => hg_d2 t)
  have := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) ha hb hab
  simp only [g, mul_zero, mul_one, zero_add, sub_zero, zero_smul, one_smul, add_zero, sub_self] at this
  have hax : a = 1 - b := by linarith
  simpa [hax] using this

private theorem stronglyLogConcave_isLogConcaveMeasure {d : ℕ} {c : ℝ} {p : Euc d → ℝ}
    (hp : IsStronglyLogConcaveDensity c p) :
    IsLogConcaveMeasure (volume.withDensity (fun x => ENNReal.ofReal (p x))) := by
  obtain ⟨hc, U, hU, hpU, hH, hint, _⟩ := hp
  have hconv : ConvexOn ℝ Set.univ U := stronglyLogConcave_convexOn hc hU hH
  let ν := volume.withDensity (fun x => ENNReal.ofReal (p x))
  have hfin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lt_of_le_of_lt (lintegral_mono fun x => Real.ofReal_le_enorm _) hint.2
  haveI : IsFiniteMeasure ν := hfin
  haveI : Measure.InnerRegularCompactLTTop ν := inferInstance
  intro A B hA hB θ hθ0 hθ1
  have h1θ0 : 0 < 1 - θ := sub_pos.mpr hθ1
  have hp_cont : Continuous p := by
    rw [show p = fun x => Real.exp (-U x) from funext hpU]
    exact Real.continuous_exp.comp hU.continuous.neg
  have hp_nn : ∀ x, 0 ≤ p x := fun x => by rw [hpU]; exact (Real.exp_pos _).le
  have hcpct : ∀ K L : Set (Euc d), IsCompact K → IsCompact L → K ⊆ A → L ⊆ B →
      ν K ^ (1 - θ) * ν L ^ θ ≤ ν ((1 - θ) • A + θ • B) := by
    intro K L hK hL hKA hLB
    let eL : (Fin d → ℝ) ≃ₜ Euc d := (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).symm
    have hvp : MeasurePreserving eL volume volume :=
      PiLp.volume_preserving_toLp (Fin d)
    let K' := eL ⁻¹' K
    let L' := eL ⁻¹' L
    have hK' : IsCompact K' := eL.isCompact_preimage.mpr hK
    have hL' : IsCompact L' := eL.isCompact_preimage.mpr hL
    let M' := (1 - θ) • K' + θ • L'
    have hM' : IsCompact M' := (hK'.smul _).add (hL'.smul _)
    have husc_ind : ∀ S : Set (Fin d → ℝ), IsCompact S →
        UpperSemicontinuous (S.indicator (fun x => p (eL x))) := by
      intro S hS x a ha
      by_cases ha0 : 0 < a
      · by_cases hx : x ∈ S
        · simp only [Set.indicator_of_mem hx] at ha
          filter_upwards [(hp_cont.comp eL.continuous).continuousAt.eventually
            (gt_mem_nhds ha)] with x' hx'
          by_cases hx'S : x' ∈ S
          · simp only [Set.indicator_of_mem hx'S]; exact hx'
          · simp only [Set.indicator_of_notMem hx'S]; exact ha0
        · simp only [Set.indicator_of_notMem hx] at ha
          filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hx] with x' hx'
          simp only [Set.indicator_of_notMem hx']; exact ha0
      · push_neg at ha0
        exact absurd ha (not_lt_of_ge (le_trans ha0 (Set.indicator_nonneg (fun _ _ => hp_nn _) x)))
    have hineq : ∀ x y : Fin d → ℝ,
        (K'.indicator (fun x => p (eL x)) x) ^ (1 - θ) *
          (L'.indicator (fun y => p (eL y)) y) ^ θ ≤
        M'.indicator (fun z => p (eL z)) ((1 - θ) • x + θ • y) := by
      intro x y
      by_cases hx : x ∈ K'
      · by_cases hy : y ∈ L'
        · have hmem : (1 - θ) • x + θ • y ∈ M' := Set.add_mem_add ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
          simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hy, Set.indicator_of_mem hmem, hpU]
          rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hconv_ineq := hconv.2 (Set.mem_univ (eL x)) (Set.mem_univ (eL y)) h1θ0.le hθ0.le (by ring)
          simp only [smul_eq_mul] at hconv_ineq
          have hmap : eL ((1 - θ) • x + θ • y) = (1 - θ) • eL x + θ • eL y := rfl
          rw [hmap]; linarith
        · simp [hy, Real.zero_rpow hθ0.ne', Set.indicator_nonneg (fun _ _ => hp_nn _)]
      · simp [hx, Real.zero_rpow h1θ0.ne', Set.indicator_nonneg (fun _ _ => hp_nn _)]
    have hpl := prekopa_leindler_pi d hθ0 hθ1 hK' hL'
      (fun x => Set.indicator_nonneg (fun _ _ => hp_nn _) x)
      (fun y => Set.indicator_nonneg (fun _ _ => hp_nn _) y)
      (fun z => Set.indicator_nonneg (fun _ _ => hp_nn _) z)
      (fun x hx => Set.indicator_of_notMem hx _)
      (fun y hy => Set.indicator_of_notMem hy _)
      (husc_ind K' hK') (husc_ind L' hL') (husc_ind M' hM') hineq
    have hνeq : ∀ S : Set (Euc d), MeasurableSet S →
        ν S = ∫⁻ x : Fin d → ℝ, ENNReal.ofReal ((eL ⁻¹' S).indicator (fun x => p (eL x)) x) := by
      intro S hS
      rw [withDensity_apply _ hS, ← lintegral_indicator hS]
      have hcomp := hvp.lintegral_comp_emb eL.measurableEmbedding
        (S.indicator fun x => ENNReal.ofReal (p x))
      rw [← hcomp]
      refine lintegral_congr fun x => ?_
      by_cases hx : eL x ∈ S <;> simp [hx]
    have hMsub : eL '' M' ⊆ (1 - θ) • A + θ • B := by
      rintro _ ⟨_, ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      refine Set.add_mem_add ⟨eL x, hKA hx, rfl⟩ ⟨eL y, hLB hy, rfl⟩
    have hMeq : eL ⁻¹' (eL '' M') = M' := Set.preimage_image_eq M' eL.injective
    have hMcp : IsCompact (eL '' M') := hM'.image eL.continuous
    calc ν K ^ (1 - θ) * ν L ^ θ
        = (∫⁻ x, ENNReal.ofReal (K'.indicator (fun x => p (eL x)) x)) ^ (1 - θ) *
            (∫⁻ y, ENNReal.ofReal (L'.indicator (fun y => p (eL y)) y)) ^ θ := by
            rw [hνeq K hK.measurableSet, hνeq L hL.measurableSet]
      _ ≤ ∫⁻ z, ENNReal.ofReal (M'.indicator (fun z => p (eL z)) z) := hpl
      _ = ν (eL '' M') := by rw [hνeq _ hMcp.measurableSet, hMeq]
      _ ≤ ν ((1 - θ) • A + θ • B) := measure_mono hMsub
  -- Inner regularity over compact K ⊆ A and L ⊆ B
  have hsupA : ν A = ⨆ (K : Set (Euc d)) (_ : K ⊆ A) (_ : IsCompact K), ν K :=
    hA.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top ν A)
  have hsupB : ν B = ⨆ (L : Set (Euc d)) (_ : L ⊆ B) (_ : IsCompact L), ν L :=
    hB.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top ν B)
  set RHS := ν ((1 - θ) • A + θ • B)
  have hstep1 : ∀ L : Set (Euc d), IsCompact L → L ⊆ B →
      ν A ^ (1 - θ) * ν L ^ θ ≤ RHS := by
    intro L hL hLB
    by_cases hL0 : ν L = 0
    · rw [hL0, ENNReal.zero_rpow_of_pos hθ0, mul_zero]; exact bot_le
    have hLfin : ν L ≠ ⊤ := measure_ne_top ν L
    have hLp_pos : 0 < ν L ^ θ := ENNReal.rpow_pos (pos_iff_ne_zero.mpr hL0) hLfin
    have hLp_fin : ν L ^ θ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hθ0.le hLfin
    rw [← ENNReal.le_div_iff_mul_le (Or.inl hLp_pos.ne') (Or.inl hLp_fin)]
    have hrhs_le : ν A ≤ (RHS / ν L ^ θ) ^ (1 - θ)⁻¹ := by
      rw [hsupA]
      refine iSup_le fun K => iSup_le fun hKA => iSup_le fun hK => ?_
      have h1 : ν K ^ (1 - θ) ≤ RHS / ν L ^ θ :=
        (ENNReal.le_div_iff_mul_le (Or.inl hLp_pos.ne') (Or.inl hLp_fin)).mpr (hcpct K L hK hL hKA hLB)
      have := ENNReal.rpow_le_rpow h1 (inv_nonneg.mpr h1θ0.le)
      rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ h1θ0.ne', ENNReal.rpow_one] at this
    have := ENNReal.rpow_le_rpow hrhs_le h1θ0.le
    rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ h1θ0.ne', ENNReal.rpow_one] at this
  by_cases hA0 : ν A = 0
  · rw [hA0, ENNReal.zero_rpow_of_pos h1θ0, zero_mul]; exact bot_le
  have hAfin : ν A ≠ ⊤ := measure_ne_top ν A
  have hAp_pos : 0 < ν A ^ (1 - θ) := ENNReal.rpow_pos (pos_iff_ne_zero.mpr hA0) hAfin
  have hAp_fin : ν A ^ (1 - θ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg h1θ0.le hAfin
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hAp_pos.ne') (Or.inl hAp_fin)]
  have hrhs_B : ν B ≤ (RHS / ν A ^ (1 - θ)) ^ θ⁻¹ := by
    rw [hsupB]
    refine iSup_le fun L => iSup_le fun hLB => iSup_le fun hL => ?_
    have h1 : ν L ^ θ ≤ RHS / ν A ^ (1 - θ) :=
      (ENNReal.le_div_iff_mul_le (Or.inl hAp_pos.ne') (Or.inl hAp_fin)).mpr (by rw [mul_comm]; exact hstep1 L hL hLB)
    have := ENNReal.rpow_le_rpow h1 (inv_nonneg.mpr hθ0.le)
    rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ hθ0.ne', ENNReal.rpow_one] at this
  have := ENNReal.rpow_le_rpow hrhs_B hθ0.le
  rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ hθ0.ne', ENNReal.rpow_one] at this

/-! ### Part 3: Quadratic potentials generate global affine flows preserving log-concavity -/

private theorem hasGradientAt_quadratic {d : ℕ} (c0 : ℝ) (b : Euc d)
    (L : Euc d →L[ℝ] Euc d) (hsym : ∀ x y, inner ℝ (L x) y = inner ℝ x (L y)) (x : Euc d) :
    gradient (fun y => c0 + inner ℝ b y + (1 / 2) * inner ℝ (L y) y) x = b + L x := by
  have h1 : HasFDerivAt (fun y : Euc d => inner ℝ b y) (innerSL ℝ b) x :=
    (innerSL ℝ b).hasFDerivAt
  have h2 : HasFDerivAt (fun y : Euc d => inner ℝ (L y) y)
      (innerSL ℝ (L x) + (innerSL ℝ (L x))) x := by
    have hp := (hasFDerivAt_id x).inner ℝ (L.hasFDerivAt)
    have hp' := hp.congr_of_eventuallyEq (Eventually.of_forall fun y => (hsym y y))
    exact hp'.congr_fderiv (by
      ext v
      simp only [ContinuousLinearMap.add_apply, innerSL_apply_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
        id_eq]
      rw [← hsym x v, real_inner_comm v (L x)])
  have h3 : HasFDerivAt (fun y : Euc d => c0 + inner ℝ b y + (1 / 2) * inner ℝ (L y) y)
      (innerSL ℝ (b + L x)) x := by
    have hsum := ((hasFDerivAt_const c0 x).add h1).add (h2.const_mul (1 / 2))
    exact hsum.congr_fderiv (by ext v; simp [inner_add_left]; ring)
  rw [gradient, h3.fderiv]
  exact (InnerProductSpace.toDual ℝ (Euc d)).symm_apply_eq.mpr rfl

private theorem snd_fderiv_comp_affine {d : ℕ} {U : Euc d → ℝ} {c0 : ℝ}
    (hU : ContDiff ℝ 2 U) (M : Euc d →L[ℝ] Euc d) (u : Euc d) (y w : Euc d) :
    fderiv ℝ (fderiv ℝ (fun z => U (M z + u) - c0)) y w w =
      fderiv ℝ (fderiv ℝ U) (M y + u) (M w) (M w) := by
  have hfd1 : fderiv ℝ (fun z => U (M z + u) - c0) = fun z => (fderiv ℝ U (M z + u)).comp M := by
    funext z
    have hYd : HasFDerivAt (fun x => M x + u) M z := M.hasFDerivAt.add_const u
    have hUd : HasFDerivAt U (fderiv ℝ U (M z + u)) (M z + u) :=
      (hU.differentiable (by norm_num) _).hasFDerivAt
    exact ((hUd.comp z hYd).sub_const c0).fderiv
  rw [hfd1]
  have hYd : HasFDerivAt (fun x => M x + u) M y := M.hasFDerivAt.add_const u
  have hUd2 : HasFDerivAt (fderiv ℝ U) (fderiv ℝ (fderiv ℝ U) (M y + u)) (M y + u) :=
    ((hU.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) _).hasFDerivAt
  have hcc := (hUd2.comp y hYd).clm_comp (hasFDerivAt_const M y)
  have h1 := congrArg (fun T : Euc d →L[ℝ] Euc d →L[ℝ] ℝ => T w w) hcc.fderiv
  simpa using h1

private theorem quadratic_flow_props {d : ℕ} {f : Euc d → ℝ} (hq : IsQuadratic f) :
    ∃ X : ℝ → Euc d → Euc d,
      (∀ T : ℝ, 0 < T → IsForwardGradFlow f T X) ∧
      (∀ t : ℝ, ∀ ν : Measure (Euc d), IsLogConcaveMeasure ν →
        IsLogConcaveMeasure (Measure.map (X t) ν)) ∧
      (∀ t : ℝ, ∀ c : ℝ, ∀ p : Euc d → ℝ,
        IsStronglyLogConcaveDensity c p →
        ∃ c' : ℝ, ∃ pt : Euc d → ℝ,
          IsStronglyLogConcaveDensity c' pt ∧
          Measure.map (X t) (volume.withDensity (fun x => ENNReal.ofReal (p x))) =
            volume.withDensity (fun y => ENNReal.ofReal (pt y))) := by
  obtain ⟨c0, b, L, hsym, hf⟩ := hq
  let A : ℝ → (Euc d →L[ℝ] Euc d) := fun t => NormedSpace.exp ((-t) • L)
  let v : ℝ → Euc d := fun t => ∫ s in (0 : ℝ)..t, NormedSpace.exp (s • L) b
  let X : ℝ → Euc d → Euc d := fun t x => A t (x - v t)
  let Y : ℝ → Euc d → Euc d := fun t y => A (-t) y + v t
  have hA_inv : ∀ t : ℝ, (A t).comp (A (-t)) = ContinuousLinearMap.id ℝ (Euc d) := by
    intro t
    have hc : Commute ((-t) • L) ((- -t) • L) := by
      show ((-t) • L) * ((- -t) • L) = ((- -t) • L) * ((-t) • L)
      ext w
      simp [ContinuousLinearMap.mul_apply, smul_smul, mul_comm]
    change NormedSpace.exp ((-t) • L) * NormedSpace.exp ((- -t) • L) = 1
    rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hc
      ((NormedSpace.expSeries_radius_eq_top ℝ (Euc d →L[ℝ] Euc d)).symm ▸ edist_lt_top _ _)
      ((NormedSpace.expSeries_radius_eq_top ℝ (Euc d →L[ℝ] Euc d)).symm ▸ edist_lt_top _ _)]
    rw [show ((-t) • L) + ((- -t) • L) = 0 by ext w; simp, NormedSpace.exp_zero]
  have hA_inv' : ∀ t : ℝ, (A (-t)).comp (A t) = ContinuousLinearMap.id ℝ (Euc d) := by
    intro t; simpa using hA_inv (-t)
  have hXY : ∀ t x, Y t (X t x) = x := by
    intro t x
    have := DFunLike.congr_fun (hA_inv' t) (x - v t)
    simp [X, Y] at this ⊢
    rw [this]; abel
  have hYX : ∀ t y, X t (Y t y) = y := by
    intro t y
    have := DFunLike.congr_fun (hA_inv t) y
    simp [X, Y] at this ⊢
    exact this
  have hX_deriv : ∀ t x, HasDerivAt (fun s => X s x) (-gradient f (X t x)) t := by
    intro t x
    have hgrad : gradient f (X t x) = b + L (X t x) := by
      rw [show f = fun y => c0 + inner ℝ b y + (1 / 2) * inner ℝ (L y) y from funext hf]
      exact hasGradientAt_quadratic c0 b L hsym (X t x)
    rw [hgrad]
    have hA_d : HasDerivAt A (-L * A t) t := by
      have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) L (-t)
      have h2 := h1.scomp t (hasDerivAt_id t).neg
      refine h2.congr_deriv ?_
      have hcom : Commute (NormedSpace.exp ((-t) • L)) L :=
        (show Commute ((-t) • L) L by
          show ((-t) • L) * L = L * ((-t) • L)
          ext w
          simp).exp_left
      show (-1 : ℝ) • (NormedSpace.exp ((-t) • L) * L) = -L * NormedSpace.exp ((-t) • L)
      rw [show (-1 : ℝ) • (NormedSpace.exp ((-t) • L) * L) =
        -(NormedSpace.exp ((-t) • L) * L) by ext w; simp, hcom.eq]
      ext w; simp
    have hv_cont : Continuous (fun s : ℝ => NormedSpace.exp (s • L) b) :=
      (ContinuousLinearMap.apply ℝ (Euc d) b).continuous.comp
        (continuous_iff_continuousAt.mpr fun s => (hasDerivAt_exp_smul_const (𝕂 := ℝ) L s).continuousAt)
    have hv_d : HasDerivAt v (NormedSpace.exp (t • L) b) t :=
      intervalIntegral.integral_hasDerivAt_right
        (hv_cont.intervalIntegrable _ _) (hv_cont.stronglyMeasurableAtFilter _ _) hv_cont.continuousAt
    have hsub_d : HasDerivAt (fun s => x - v s) (-NormedSpace.exp (t • L) b) t :=
      ((hasDerivAt_const t x).sub hv_d).congr_deriv (by simp)
    have hclm := hA_d.clm_apply hsub_d
    refine hclm.congr_deriv ?_
    have hcancel : A t (NormedSpace.exp (t • L) b) = b := by
      have := DFunLike.congr_fun (hA_inv t) b
      simpa [A] using this
    simp only [X, neg_add, hcancel, ContinuousLinearMap.neg_apply, ContinuousLinearMap.mul_apply,
      map_neg, neg_neg]
    module
  have hdetA : ∀ t : ℝ, (A t).toLinearMap.det ≠ 0 := by
    intro t h0
    have := congrArg LinearMap.det (congrArg ContinuousLinearMap.toLinearMap (hA_inv t))
    simp [LinearMap.det_comp, h0] at this
  have hdetA' : ∀ t : ℝ, (A (-t)).toLinearMap.det ≠ 0 := fun t => by simpa using hdetA (-t)
  have hmeas_X : ∀ t : ℝ, Measurable (X t) := fun t =>
    ((A t).continuous.comp (continuous_id.sub continuous_const)).measurable
  refine ⟨X, ?_, ?_, ?_⟩
  · intro T hT
    refine ⟨hT, ?_, ?_, ?_, ?_, fun x t _ => hX_deriv t x, fun x => ?_⟩
    · intro x
      simp only [X, A, v, neg_zero, intervalIntegral.integral_same, sub_zero]
      rw [show (0 : ℝ) • L = 0 by ext w; simp, NormedSpace.exp_zero]; rfl
    · intro t _; exact (A t).contDiff.comp (contDiff_id.sub contDiff_const)
    · intro t _ x1 x2 h12; simpa [hXY] using congrArg (Y t) h12
    · intro t _ x
      have hfd : fderiv ℝ (X t) x = A t :=
        ((A t).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const (v t))).fderiv
      rw [hfd]; exact hdetA t
    · have h0 : X 0 x = x := by
        simp only [X, A, v, neg_zero, intervalIntegral.integral_same, sub_zero]
        rw [show (0 : ℝ) • L = 0 by ext w; simp, NormedSpace.exp_zero]; rfl
      have hd0 : HasDerivWithinAt (fun s => X s x) (-gradient f (X 0 x)) (Set.Ico 0 T) 0 :=
        (hX_deriv 0 x).hasDerivWithinAt
      rwa [h0] at hd0
  · intro t ν hν S T hS hT θ hθ0 hθ1
    have hpre : X t ⁻¹' ((1 - θ) • S + θ • T) = (1 - θ) • (X t ⁻¹' S) + θ • (X t ⁻¹' T) := by
      ext x; constructor
      · rintro ⟨_, ⟨y1, hy1, rfl⟩, _, ⟨y2, hy2, rfl⟩, heq⟩
        refine ⟨(1 - θ) • Y t y1, ⟨Y t y1, by simpa [hYX] using hy1, rfl⟩,
          θ • Y t y2, ⟨Y t y2, by simpa [hYX] using hy2, rfl⟩, ?_⟩
        have hx' : x = Y t ((1 - θ) • y1 + θ • y2) :=
          (hXY t x).symm.trans (congrArg (Y t) heq.symm)
        rw [hx']
        simp only [Y, map_add, map_smul, smul_add]
        have hv : (1 - θ) • v t + θ • v t = v t := by rw [← add_smul]; ring_nf; simp
        calc (1 - θ) • A (-t) y1 + (1 - θ) • v t + (θ • A (-t) y2 + θ • v t)
            = (1 - θ) • A (-t) y1 + θ • A (-t) y2 + ((1 - θ) • v t + θ • v t) := by abel
          _ = (1 - θ) • A (-t) y1 + θ • A (-t) y2 + v t := by rw [hv]
      · rintro ⟨_, ⟨x1, hx1, rfl⟩, _, ⟨x2, hx2, rfl⟩, rfl⟩
        refine ⟨(1 - θ) • X t x1, ⟨X t x1, hx1, rfl⟩, θ • X t x2, ⟨X t x2, hx2, rfl⟩, ?_⟩
        simp only [X, map_add, map_sub, map_smul]
        have : (1 - θ) • A t (v t) + θ • A t (v t) = A t (v t) := by
          rw [← add_smul]; ring_nf; simp
        rw [show (1 - θ) • (A t x1 - A t (v t)) + θ • (A t x2 - A t (v t)) =
          (1 - θ) • A t x1 + θ • A t x2 - ((1 - θ) • A t (v t) + θ • A t (v t)) by module, this]
    rw [Measure.map_apply (hmeas_X t) hS, Measure.map_apply (hmeas_X t) hT]
    calc ν (X t ⁻¹' S) ^ (1 - θ) * ν (X t ⁻¹' T) ^ θ
        ≤ ν ((1 - θ) • (X t ⁻¹' S) + θ • (X t ⁻¹' T)) :=
          hν _ _ (hmeas_X t hS) (hmeas_X t hT) θ hθ0 hθ1
      _ = ν (X t ⁻¹' ((1 - θ) • S + θ • T)) := by rw [hpre]
      _ ≤ Measure.map (X t) ν ((1 - θ) • S + θ • T) :=
          Measure.le_map_apply (hmeas_X t).aemeasurable _
  · intro t c p hp
    obtain ⟨hc, U, hU, hpU, hH, hint, h1⟩ := hp
    set J := |(A (-t)).toLinearMap.det|
    have hJ : 0 < J := abs_pos.mpr (hdetA' t)
    let pt : Euc d → ℝ := fun y => p (Y t y) * J
    let Ut : Euc d → ℝ := fun y => U (Y t y) - Real.log J
    let c' : ℝ := c / (‖A t‖ ^ 2 + 1)
    have hc' : 0 < c' := div_pos hc (by positivity)
    have hmap : Measure.map (X t) (volume.withDensity (fun x => ENNReal.ofReal (p x))) =
        volume.withDensity (fun y => ENNReal.ofReal (pt y)) := by
      ext S hS
      rw [Measure.map_apply (hmeas_X t) hS, withDensity_apply _ (hmeas_X t hS),
        withDensity_apply _ hS]
      have hfdY : ∀ y ∈ S, HasFDerivWithinAt (Y t) (A (-t)) S y := fun y _ =>
        (((A (-t)).hasFDerivAt.add_const (v t)).hasFDerivWithinAt)
      have hYinj : Set.InjOn (Y t) S := fun y1 _ y2 _ h12 => by simpa [hYX] using congrArg (X t) h12
      have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
        volume hS hfdY hYinj (fun x => ENNReal.ofReal (p x))
      have himg : Y t '' S = X t ⁻¹' S := by
        ext x; constructor
        · rintro ⟨y, hy, rfl⟩; simpa [hYX] using hy
        · intro hx; exact ⟨X t x, hx, hXY t x⟩
      rw [← himg, hcov]
      refine lintegral_congr fun y => ?_
      rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
    have hpt_int : Integrable pt ∧ ∫ y, pt y = 1 := by
      have hpt_nn : ∀ y, 0 ≤ pt y := fun y => mul_nonneg (by rw [hpU]; exact (Real.exp_pos _).le) hJ.le
      have hpt_cont : Continuous pt := by
        have hp_cont : Continuous p := by
          rw [show p = fun x => Real.exp (-U x) from funext hpU]
          exact Real.continuous_exp.comp hU.continuous.neg
        exact (hp_cont.comp ((A (-t)).continuous.add continuous_const)).mul continuous_const
      have hlint : ∫⁻ y, ENNReal.ofReal (pt y) = ∫⁻ x, ENNReal.ofReal (p x) := by
        have := congrArg (fun m => m Set.univ) hmap
        simpa [Measure.map_apply (hmeas_X t) MeasurableSet.univ,
          withDensity_apply _ MeasurableSet.univ] using this.symm
      have hlint_one : ∫⁻ x, ENNReal.ofReal (p x) = 1 := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun x => by rw [hpU]; exact (Real.exp_pos _).le), h1]; simp
      have hlint_pt : ∫⁻ y, ENNReal.ofReal (pt y) = 1 := hlint.trans hlint_one
      have hpt_i : Integrable pt := by
        refine ⟨hpt_cont.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hpt_nn), hlint_pt]
        exact ENNReal.one_lt_top
      have hpt_v : ∫ y, pt y = 1 := by
        have := ofReal_integral_eq_lintegral_ofReal hpt_i (Eventually.of_forall hpt_nn)
        rw [hlint_pt] at this
        have hnn : 0 ≤ ∫ y, pt y := integral_nonneg hpt_nn
        exact (ENNReal.ofReal_eq_one.mp this)
      exact ⟨hpt_i, hpt_v⟩
    refine ⟨c', pt, ⟨hc', Ut, ?_, ?_, ?_, hpt_int.1, hpt_int.2⟩, hmap⟩
    · exact (hU.comp ((A (-t)).contDiff.add contDiff_const)).sub contDiff_const
    · intro y
      simp only [pt, Ut, hpU, neg_sub, sub_eq_add_neg]
      rw [neg_add, neg_neg, Real.exp_add, Real.exp_log hJ, mul_comm]
    · intro y w
      change c' * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (fun z => U (A (-t) z + v t) - Real.log J)) y w w
      rw [snd_fderiv_comp_affine hU (A (-t)) (v t) y w]
      set nA : ℝ := ‖A t‖
      set nB : ℝ := ‖A (-t) w‖
      have hbound : ‖w‖ ≤ nA * nB := by
        have heq : A t (A (-t) w) = w := DFunLike.congr_fun (hA_inv t) w
        calc ‖w‖ = ‖A t (A (-t) w)‖ := congrArg norm heq.symm
          _ ≤ nA * nB := ContinuousLinearMap.le_opNorm (A t) (A (-t) w)
      have hsq : ‖w‖ ^ 2 ≤ (nA ^ 2 + 1) * nB ^ 2 := by
        calc ‖w‖ ^ 2 ≤ (nA * nB) ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hbound 2
          _ = nA ^ 2 * nB ^ 2 := mul_pow nA nB 2
          _ ≤ (nA ^ 2 + 1) * nB ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg nB)
      have hposA : 0 < nA ^ 2 + 1 := by positivity
      calc c' * ‖w‖ ^ 2 = c * (‖w‖ ^ 2 / (nA ^ 2 + 1)) := by
            change (c / (nA ^ 2 + 1)) * ‖w‖ ^ 2 = c * (‖w‖ ^ 2 / (nA ^ 2 + 1)); ring
        _ ≤ c * nB ^ 2 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hposA).mpr (by linarith [hsq])) hc.le
        _ ≤ fderiv ℝ (fderiv ℝ U) (Y t y) (A (-t) w) (A (-t) w) := hH _ _

/-! ### Part 4: Gaussian log-concavity forces `f` to be quadratic -/

private theorem density_ball_tendsto {d : ℕ} {Ω : Set (Euc d)} {q : Euc d → ℝ}
    {y : Euc d} (hy : y ∈ Ω) (hΩ : IsOpen Ω) (hq_cont : ContinuousOn q Ω) (hq_nn : ∀ z ∈ Ω, 0 ≤ q z)
    {μ : Measure (Euc d)}
    (hμ : ∀ S : Set (Euc d), MeasurableSet S → S ⊆ Ω →
      μ S = ∫⁻ z in S, ENNReal.ofReal (q z)) :
    Tendsto (fun r : ℝ => (μ (Metric.ball y r) / volume (Metric.ball (0 : Euc d) r)).toReal)
      (𝓝[>] 0) (𝓝 (q y)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ1, hδ1, hballΩ⟩ := Metric.isOpen_iff.mp hΩ y hy
  have hc_at : ContinuousAt q y := hq_cont.continuousAt (hΩ.mem_nhds hy)
  obtain ⟨δ2, hδ2, hqclose⟩ := Metric.continuousAt_iff.mp hc_at (ε / 2) (half_pos hε)
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun r hr hdist => ?_⟩
  have hr_pos : 0 < r := hr
  have hr1 : r < δ1 := lt_of_lt_of_le (by simpa [Real.dist_eq, abs_of_pos hr_pos] using hdist)
    (min_le_left _ _)
  have hr2 : r < δ2 := lt_of_lt_of_le (by simpa [Real.dist_eq, abs_of_pos hr_pos] using hdist)
    (min_le_right _ _)
  have hsubΩ : Metric.ball y r ⊆ Ω := fun z hz => hballΩ (Metric.ball_subset_ball hr1.le hz)
  have hμeq := hμ (Metric.ball y r) Metric.isOpen_ball.measurableSet hsubΩ
  have hvpos : 0 < volume (Metric.ball (0 : Euc d) r) := Metric.measure_ball_pos volume 0 hr_pos
  have hvfin : volume (Metric.ball (0 : Euc d) r) ≠ ⊤ :=
    ne_top_of_le_ne_top (ProperSpace.isCompact_closedBall (0 : Euc d) r).measure_lt_top.ne
      (measure_mono Metric.ball_subset_closedBall)
  have hv_eq : volume (Metric.ball y r) = volume (Metric.ball (0 : Euc d) r) := by
    rw [Measure.addHaar_ball_of_pos volume y hr_pos, Measure.addHaar_ball_of_pos volume 0 hr_pos]
  have hup : μ (Metric.ball y r) ≤
      ENNReal.ofReal (q y + ε / 2) * volume (Metric.ball (0 : Euc d) r) := by
    rw [hμeq, ← hv_eq]
    calc ∫⁻ z in Metric.ball y r, ENNReal.ofReal (q z)
        ≤ ∫⁻ _ in Metric.ball y r, ENNReal.ofReal (q y + ε / 2) :=
          setLIntegral_mono' Metric.isOpen_ball.measurableSet fun z hz => by
            have := hqclose (lt_trans hz hr2)
            rw [Real.dist_eq] at this
            exact ENNReal.ofReal_le_ofReal (by linarith [(abs_lt.mp this).2])
      _ = ENNReal.ofReal (q y + ε / 2) * volume (Metric.ball y r) := by simp
  have hlo : ENNReal.ofReal (max 0 (q y - ε / 2)) * volume (Metric.ball (0 : Euc d) r) ≤
      μ (Metric.ball y r) := by
    rw [hμeq, ← hv_eq]
    calc ENNReal.ofReal (max 0 (q y - ε / 2)) * volume (Metric.ball y r)
        = ∫⁻ _ in Metric.ball y r, ENNReal.ofReal (max 0 (q y - ε / 2)) := by simp
      _ ≤ ∫⁻ z in Metric.ball y r, ENNReal.ofReal (q z) :=
          setLIntegral_mono' Metric.isOpen_ball.measurableSet fun z hz => by
            have := hqclose (lt_trans hz hr2)
            rw [Real.dist_eq] at this
            exact ENNReal.ofReal_le_ofReal (max_le (hq_nn z (hsubΩ hz))
              (by linarith [(abs_lt.mp this).1]))
  have hdiv_up : μ (Metric.ball y r) / volume (Metric.ball (0 : Euc d) r) ≤
      ENNReal.ofReal (q y + ε / 2) :=
    (ENNReal.div_le_iff_le_mul (Or.inl hvpos.ne') (Or.inl hvfin)).mpr hup
  have hdiv_lo : ENNReal.ofReal (max 0 (q y - ε / 2)) ≤
      μ (Metric.ball y r) / volume (Metric.ball (0 : Euc d) r) :=
    (ENNReal.le_div_iff_mul_le (Or.inl hvpos.ne') (Or.inl hvfin)).mpr hlo
  have hup_r : (μ (Metric.ball y r) / volume (Metric.ball (0 : Euc d) r)).toReal ≤ q y + ε / 2 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdiv_up
    rwa [ENNReal.toReal_ofReal (by linarith [hq_nn y hy])] at this
  have hlo_r : q y - ε / 2 ≤ (μ (Metric.ball y r) / volume (Metric.ball (0 : Euc d) r)).toReal := by
    have hfin_d : μ (Metric.ball y r) / volume (Metric.ball (0 : Euc d) r) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdiv_up
    have := ENNReal.toReal_mono hfin_d hdiv_lo
    rw [ENNReal.toReal_ofReal (le_max_left _ _)] at this
    linarith [le_max_right (0 : ℝ) (q y - ε / 2)]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private theorem gaussian_lc_implies_quadratic {d : ℕ} {f : Euc d → ℝ} {T : ℝ}
    {X : ℝ → Euc d → Euc d} (hf : ContDiff ℝ 2 f) (hflow : IsForwardGradFlow f T X)
    (hlc : ∀ t ∈ Set.Ioo 0 T, ∀ a : Euc d,
      IsLogConcaveMeasure (Measure.map (X t) (gaussianMeasure a))) :
    IsQuadratic f := by
  obtain ⟨hT, hX0, hXC1, hXinj, hXdet, _, hXderiv0⟩ := hflow
  -- Helper: ContinuousLinearEquiv from a CLM with nonzero det
  have mkCLE : ∀ (M : Euc d →L[ℝ] Euc d), M.toLinearMap.det ≠ 0 →
      ∃ e : Euc d ≃L[ℝ] Euc d, e.toContinuousLinearMap = M := by
    intro M hdet
    have hu : IsUnit M.toLinearMap :=
      (LinearMap.isUnit_iff_isUnit_det M.toLinearMap).mpr (isUnit_iff_ne_zero.mpr hdet)
    obtain ⟨u, hu_eq⟩ := hu
    have hbij : Function.Bijective M := by
      refine ⟨fun x y hxy => ?_, fun y => ⟨(u⁻¹ : (Euc d →ₗ[ℝ] Euc d)ˣ).val y, ?_⟩⟩
      · have hmul : ((u⁻¹ : (Euc d →ₗ[ℝ] Euc d)ˣ).val * u.val) = 1 := u.inv_mul
        have hxy' : u.val x = u.val y := by
          change M.toLinearMap x = M.toLinearMap y at hxy
          rwa [← hu_eq] at hxy
        have h1 := congrArg (u⁻¹ : (Euc d →ₗ[ℝ] Euc d)ˣ).val hxy'
        change ((u⁻¹ : (Euc d →ₗ[ℝ] Euc d)ˣ).val * u.val) x =
          ((u⁻¹ : (Euc d →ₗ[ℝ] Euc d)ˣ).val * u.val) y at h1
        simpa [hmul] using h1
      · have hmul : (u.val * (u⁻¹ : (Euc d →ₗ[ℝ] Euc d)ˣ).val) = 1 := u.mul_inv
        have hM : M ((u⁻¹ : (Euc d →ₗ[ℝ] Euc d)ˣ).val y) = u.val ((u⁻¹ : (Euc d →ₗ[ℝ] Euc d)ˣ).val y) := by
          change M.toLinearMap _ = u.val _; rw [← hu_eq]
        rw [hM]
        change (u.val * (u⁻¹ : (Euc d →ₗ[ℝ] Euc d)ˣ).val) y = y
        rw [hmul]; rfl
    refine ⟨LinearEquiv.toContinuousLinearEquivOfContinuous
      (LinearEquiv.ofBijective M.toLinearMap hbij) M.continuous, ?_⟩
    ext x; rfl
  -- Step 1: For every t ∈ (0, T), X t preserves convex combinations
  have hX_affine : ∀ t ∈ Set.Ioo 0 T, ∀ x1 x2 : Euc d, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      X t ((1 - θ) • x1 + θ • x2) = (1 - θ) • X t x1 + θ • X t x2 := by
    intro t ht
    have htIco : t ∈ Set.Ico 0 T := ⟨ht.1.le, ht.2⟩
    have hfd_loc : ∀ x0 : Euc d, ∃ δ > 0, ∀ x ∈ Metric.ball x0 δ,
        fderiv ℝ (X t) x = fderiv ℝ (X t) x0 := by
      intro x0
      have hC1 : ContDiff ℝ 1 (X t) := hXC1 t htIco
      obtain ⟨e0, he0⟩ := mkCLE (fderiv ℝ (X t) x0) (hXdet t htIco x0)
      have hfd0 : HasFDerivAt (X t) (e0 : Euc d →L[ℝ] Euc d) x0 := by
        rw [he0]; exact (hC1.differentiable one_ne_zero x0).hasFDerivAt
      have hstrict0 : HasStrictFDerivAt (X t) (e0 : Euc d →L[ℝ] Euc d) x0 :=
        hC1.contDiffAt.hasStrictFDerivAt' hfd0 one_ne_zero
      let φ := hstrict0.toOpenPartialHomeomorph (X t)
      have hx0_src : x0 ∈ φ.source := hstrict0.mem_toOpenPartialHomeomorph_source
      have hy0_tgt : X t x0 ∈ φ.target := hstrict0.image_mem_toOpenPartialHomeomorph_target
      obtain ⟨ρ, hρ, hball_tgt⟩ := Metric.isOpen_iff.mp φ.open_target (X t x0) hy0_tgt
      let Ω := Metric.ball (X t x0) ρ
      let Y : Euc d → Euc d := φ.symm
      have hY_right : ∀ y ∈ Ω, X t (Y y) = y := fun y hy => φ.right_inv (hball_tgt hy)
      have hY_left : ∀ x, X t x ∈ Ω → Y (X t x) = x := by
        intro x hx
        have hmem : X t x ∈ φ.target := hball_tgt hx
        exact hXinj t htIco (φ.right_inv hmem)
      have hY_fderiv : ∀ y ∈ Ω, ∃ eY : Euc d ≃L[ℝ] Euc d, HasFDerivAt Y (eY : Euc d →L[ℝ] Euc d) y := by
        intro y hy
        set x := Y y
        obtain ⟨ex, hex⟩ := mkCLE (fderiv ℝ (X t) x) (hXdet t htIco x)
        have hfdx : HasFDerivAt (X t) (ex : Euc d →L[ℝ] Euc d) x := by
          rw [hex]; exact (hC1.differentiable one_ne_zero x).hasFDerivAt
        have hstrx : HasStrictFDerivAt (X t) (ex : Euc d →L[ℝ] Euc d) x :=
          hC1.contDiffAt.hasStrictFDerivAt' hfdx one_ne_zero
        have hY_eq_ev : Y =ᶠ[𝓝 y] hstrx.localInverse (X t) ex x := by
          have htgt_n : Ω ∈ 𝓝 y := Metric.isOpen_ball.mem_nhds hy
          have hinv_n : (hstrx.toOpenPartialHomeomorph (X t)).target ∈ 𝓝 y := by
            have := hstrx.image_mem_toOpenPartialHomeomorph_target
            rw [hY_right y hy] at this
            exact (hstrx.toOpenPartialHomeomorph (X t)).open_target.mem_nhds this
          filter_upwards [htgt_n, hinv_n] with z hzΩ hzin
          exact hXinj t htIco (by
            rw [hY_right z hzΩ]
            have h1 := (hstrx.toOpenPartialHomeomorph (X t)).right_inv hzin
            exact h1.symm)
        have hYd : HasFDerivAt Y (ex.symm : Euc d →L[ℝ] Euc d) y := by
          have hloc := hstrx.to_localInverse.hasFDerivAt
          rw [hY_right y hy] at hloc
          exact hloc.congr_of_eventuallyEq hY_eq_ev
        exact ⟨ex.symm, hYd⟩
      have hY_diff : ∀ y ∈ Ω, DifferentiableAt ℝ Y y := fun y hy =>
        let ⟨_, h⟩ := hY_fderiv y hy; h.differentiableAt
      have hY_C1 : ContDiffOn ℝ 1 Y Ω := by
        intro y hy
        set x := Y y
        obtain ⟨ex, hex⟩ := mkCLE (fderiv ℝ (X t) x) (hXdet t htIco x)
        have hfdx : HasFDerivAt (X t) (ex : Euc d →L[ℝ] Euc d) x := by
          rw [hex]; exact (hC1.differentiable one_ne_zero x).hasFDerivAt
        have hstrx : HasStrictFDerivAt (X t) (ex : Euc d →L[ℝ] Euc d) x :=
          hC1.contDiffAt.hasStrictFDerivAt' hfdx one_ne_zero
        have hY_eq_ev : Y =ᶠ[𝓝 y] (hC1.contDiffAt (x := x)).localInverse hfdx one_ne_zero := by
          have hinv_n : ((hC1.contDiffAt (x := x)).toOpenPartialHomeomorph (X t) hfdx one_ne_zero).target ∈ 𝓝 y := by
            have := (hC1.contDiffAt (x := x)).image_mem_toOpenPartialHomeomorph_target hfdx one_ne_zero
            rw [hY_right y hy] at this
            exact ((hC1.contDiffAt (x := x)).toOpenPartialHomeomorph (X t) hfdx one_ne_zero).open_target.mem_nhds this
          filter_upwards [Metric.isOpen_ball.mem_nhds hy, hinv_n] with z hzΩ hzin
          exact hXinj t htIco (by
            rw [hY_right z hzΩ]
            have h1 := ((hC1.contDiffAt (x := x)).toOpenPartialHomeomorph (X t) hfdx one_ne_zero).right_inv hzin
            exact h1.symm)
        have hc : ContDiffAt ℝ 1 ((hC1.contDiffAt (x := x)).localInverse hfdx one_ne_zero) y := by
          have := (hC1.contDiffAt (x := x)).to_localInverse hfdx one_ne_zero
          rw [hY_right y hy] at this
          exact this
        exact (hc.congr_of_eventuallyEq hY_eq_ev).contDiffWithinAt
      have hY_det_ne : ∀ y ∈ Ω, (fderiv ℝ Y y).toLinearMap.det ≠ 0 := by
        intro y hy
        obtain ⟨eY, heY⟩ := hY_fderiv y hy
        rw [heY.fderiv]
        intro h0
        have hcomp : eY.toContinuousLinearMap.comp eY.symm.toContinuousLinearMap =
            ContinuousLinearMap.id ℝ (Euc d) := by ext v; simp
        have h1 := congrArg (fun M : Euc d →L[ℝ] Euc d => M.toLinearMap.det) hcomp
        change (eY.toContinuousLinearMap.toLinearMap.comp eY.symm.toContinuousLinearMap.toLinearMap).det =
          (LinearMap.id : Euc d →ₗ[ℝ] Euc d).det at h1
        rw [LinearMap.det_comp, LinearMap.det_id, h0, zero_mul] at h1
        exact zero_ne_one h1
      have hY_cont : ContinuousOn Y Ω := hY_C1.continuousOn
      have hdet_cont : ContinuousOn (fun y => |(fderiv ℝ Y y).toLinearMap.det|) Ω := by
        have hfd_cont : ContinuousOn (fderiv ℝ Y) Ω :=
          (hY_C1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl)
        exact ContinuousLinearMap.continuous_det.abs.comp_continuousOn hfd_cont
      -- Change of variables on subsets of Ω
      have hcov_a : ∀ a : Euc d, ∀ S : Set (Euc d), MeasurableSet S → S ⊆ Ω →
          Measure.map (X t) (gaussianMeasure a) S =
            ∫⁻ y in S, ENNReal.ofReal (gaussDensity a (Y y) * |(fderiv ℝ Y y).toLinearMap.det|) := by
        intro a S hS hSΩ
        rw [Measure.map_apply hC1.continuous.measurable hS, gaussianMeasure,
          withDensity_apply _ (hC1.continuous.measurable hS)]
        have hYinj : Set.InjOn Y S := fun y1 hy1 y2 hy2 h12 => by
          rw [← hY_right y1 (hSΩ hy1), ← hY_right y2 (hSΩ hy2), h12]
        have hfdS : ∀ y ∈ S, HasFDerivWithinAt Y (fderiv ℝ Y y) S y := fun y hy =>
          (hY_diff y (hSΩ hy)).hasFDerivAt.hasFDerivWithinAt
        have himg : Y '' S = X t ⁻¹' S := by
          ext x; constructor
          · rintro ⟨y, hy, rfl⟩; simpa [hY_right y (hSΩ hy)] using hy
          · intro hx; exact ⟨X t x, hx, hY_left x (hSΩ hx)⟩
        rw [← himg, MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
          volume hS hfdS hYinj]
        refine lintegral_congr fun y => ?_
        rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
        rfl
      -- Y preserves convex combinations on Ω
      have hY_aff : ∀ y1 ∈ Ω, ∀ y2 ∈ Ω, ∀ θ : ℝ, 0 < θ → θ < 1 →
          Y ((1 - θ) • y1 + θ • y2) = (1 - θ) • Y y1 + θ • Y y2 := by
        intro y1 hy1 y2 hy2 θ hθ0 hθ1
        have h1θ0 : 0 < 1 - θ := sub_pos.mpr hθ1
        set yθ := (1 - θ) • y1 + θ • y2
        have hyθ : yθ ∈ Ω := (convex_ball (X t x0) ρ) hy1 hy2 h1θ0.le hθ0.le (by ring)
        -- Pointwise density log-concavity for every a
        have hdens_lc : ∀ a : Euc d,
            (gaussDensity a (Y y1) * |(fderiv ℝ Y y1).toLinearMap.det|) ^ (1 - θ) *
              (gaussDensity a (Y y2) * |(fderiv ℝ Y y2).toLinearMap.det|) ^ θ ≤
            gaussDensity a (Y yθ) * |(fderiv ℝ Y yθ).toLinearMap.det| := by
          intro a
          let q : Euc d → ℝ := fun y => gaussDensity a (Y y) * |(fderiv ℝ Y y).toLinearMap.det|
          have hq_cont : ContinuousOn q Ω := by
            have hg_c : Continuous (gaussDensity a) :=
              continuous_const.mul (Real.continuous_exp.comp
                (continuous_const.mul (((continuous_id.sub continuous_const).norm).pow 2)))
            exact (hg_c.comp_continuousOn hY_cont).mul hdet_cont
          have hq_nn : ∀ y ∈ Ω, 0 ≤ q y := fun y _ =>
            mul_nonneg (gaussDensity_pos a _).le (abs_nonneg _)
          let F : Euc d → ℝ → ℝ := fun y r =>
            (Measure.map (X t) (gaussianMeasure a) (Metric.ball y r) /
              volume (Metric.ball (0 : Euc d) r)).toReal
          have ht1 := density_ball_tendsto hy1 Metric.isOpen_ball hq_cont hq_nn (hcov_a a)
          have ht2 := density_ball_tendsto hy2 Metric.isOpen_ball hq_cont hq_nn (hcov_a a)
          have htθ := density_ball_tendsto hyθ Metric.isOpen_ball hq_cont hq_nn (hcov_a a)
          have hball_ineq : ∀ᶠ r : ℝ in 𝓝[>] 0,
              F y1 r ^ (1 - θ) * F y2 r ^ θ ≤ F yθ r := by
            filter_upwards [self_mem_nhdsWithin] with r hr
            have hr_pos : 0 < r := hr
            have hvpos : 0 < volume (Metric.ball (0 : Euc d) r) :=
              Metric.measure_ball_pos volume 0 hr_pos
            have hvfin : volume (Metric.ball (0 : Euc d) r) ≠ ⊤ :=
              ne_top_of_le_ne_top (ProperSpace.isCompact_closedBall (0 : Euc d) r).measure_lt_top.ne
                (measure_mono Metric.ball_subset_closedBall)
            have hsub : (1 - θ) • Metric.ball y1 r + θ • Metric.ball y2 r ⊆ Metric.ball yθ r := by
              rintro _ ⟨_, ⟨z1, hz1, rfl⟩, _, ⟨z2, hz2, rfl⟩, rfl⟩
              rw [Metric.mem_ball, dist_eq_norm] at hz1 hz2 ⊢
              have hdiff : ((1 - θ) • z1 + θ • z2) - yθ =
                  (1 - θ) • (z1 - y1) + θ • (z2 - y2) := by simp [yθ]; module
              rw [hdiff]
              calc ‖(1 - θ) • (z1 - y1) + θ • (z2 - y2)‖
                  ≤ ‖(1 - θ) • (z1 - y1)‖ + ‖θ • (z2 - y2)‖ := norm_add_le _ _
                _ = (1 - θ) * ‖z1 - y1‖ + θ * ‖z2 - y2‖ := by
                    simp [norm_smul, abs_of_pos h1θ0, abs_of_pos hθ0]
                _ < (1 - θ) * r + θ * r := by nlinarith
                _ = r := by ring
            have hlc_b := le_trans (hlc t ht a (Metric.ball y1 r) (Metric.ball y2 r)
              Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet θ hθ0 hθ1)
              (measure_mono hsub)
            set v := volume (Metric.ball (0 : Euc d) r)
            have hdiv :
                (Measure.map (X t) (gaussianMeasure a) (Metric.ball y1 r) / v) ^ (1 - θ) *
                  (Measure.map (X t) (gaussianMeasure a) (Metric.ball y2 r) / v) ^ θ ≤
                Measure.map (X t) (gaussianMeasure a) (Metric.ball yθ r) / v := by
              rw [ENNReal.div_rpow_of_nonneg _ _ h1θ0.le, ENNReal.div_rpow_of_nonneg _ _ hθ0.le]
              have hvpow : v ^ (1 - θ) * v ^ θ = v := by
                rw [← ENNReal.rpow_add _ _ hvpos.ne' hvfin]; simp
              calc (Measure.map (X t) (gaussianMeasure a) (Metric.ball y1 r) ^ (1 - θ) / v ^ (1 - θ)) *
                      (Measure.map (X t) (gaussianMeasure a) (Metric.ball y2 r) ^ θ / v ^ θ)
                  = (Measure.map (X t) (gaussianMeasure a) (Metric.ball y1 r) ^ (1 - θ) *
                      Measure.map (X t) (gaussianMeasure a) (Metric.ball y2 r) ^ θ) /
                      (v ^ (1 - θ) * v ^ θ) := by
                      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
                        ENNReal.mul_inv (Or.inl (ENNReal.rpow_pos hvpos hvfin).ne')
                          (Or.inl (ENNReal.rpow_ne_top_of_nonneg h1θ0.le hvfin))]
                      ring
                _ = (Measure.map (X t) (gaussianMeasure a) (Metric.ball y1 r) ^ (1 - θ) *
                      Measure.map (X t) (gaussianMeasure a) (Metric.ball y2 r) ^ θ) / v := by
                      rw [hvpow]
                _ ≤ Measure.map (X t) (gaussianMeasure a) (Metric.ball yθ r) / v :=
                      ENNReal.div_le_div_right hlc_b v
            have hfin_tot : ∀ y, Measure.map (X t) (gaussianMeasure a) (Metric.ball y r) / v ≠ ⊤ := by
              intro y
              have hprob : Measure.map (X t) (gaussianMeasure a) Set.univ ≤ 1 := by
                rw [Measure.map_apply hC1.continuous.measurable MeasurableSet.univ,
                  Set.preimage_univ, gaussianMeasure, withDensity_apply _ MeasurableSet.univ,
                  Measure.restrict_univ]
                change ∫⁻ x, ENNReal.ofReal (gaussDensity a x) ≤ 1
                rw [← ofReal_integral_eq_lintegral_ofReal (gauss_integral_eq_one a).1
                  (Eventually.of_forall fun x => (gaussDensity_pos a x).le),
                  (gauss_integral_eq_one a).2]; simp
              exact ENNReal.div_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top
                (le_trans (measure_mono (Set.subset_univ _)) hprob)) hvpos.ne'
            have htoR := ENNReal.toReal_mono (hfin_tot yθ) hdiv
            rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at htoR
            simpa only [F] using htoR
          have hLHS_tend : Tendsto (fun r => F y1 r ^ (1 - θ) * F y2 r ^ θ)
              (𝓝[>] 0) (𝓝 (q y1 ^ (1 - θ) * q y2 ^ θ)) :=
            (ht1.rpow_const (Or.inr h1θ0.le)).mul (ht2.rpow_const (Or.inr hθ0.le))
          exact le_of_tendsto_of_tendsto hLHS_tend htθ hball_ineq
        -- Take log with a = M • w and send M → +∞
        have hinner_le : ∀ w : Euc d,
            (1 - θ) * inner ℝ w (Y y1) + θ * inner ℝ w (Y y2) ≤ inner ℝ w (Y yθ) := by
          intro w
          have hineq_M : ∀ M : ℝ, 0 < M →
              (1 - θ) * inner ℝ w (Y y1) + θ * inner ℝ w (Y y2) - inner ℝ w (Y yθ) ≤
                ((1 - θ) * ((1 / 2 : ℝ) * ‖Y y1‖ ^ 2 - Real.log |(fderiv ℝ Y y1).toLinearMap.det|) +
                  θ * ((1 / 2 : ℝ) * ‖Y y2‖ ^ 2 - Real.log |(fderiv ℝ Y y2).toLinearMap.det|) -
                  ((1 / 2 : ℝ) * ‖Y yθ‖ ^ 2 - Real.log |(fderiv ℝ Y yθ).toLinearMap.det|)) / M := by
            intro M hM
            have h1 := hdens_lc (M • w)
            have hp1 : 0 < gaussDensity (M • w) (Y y1) * |(fderiv ℝ Y y1).toLinearMap.det| :=
              mul_pos (gaussDensity_pos _ _) (abs_pos.mpr (hY_det_ne y1 hy1))
            have hp2 : 0 < gaussDensity (M • w) (Y y2) * |(fderiv ℝ Y y2).toLinearMap.det| :=
              mul_pos (gaussDensity_pos _ _) (abs_pos.mpr (hY_det_ne y2 hy2))
            have hpθ : 0 < gaussDensity (M • w) (Y yθ) * |(fderiv ℝ Y yθ).toLinearMap.det| :=
              mul_pos (gaussDensity_pos _ _) (abs_pos.mpr (hY_det_ne yθ hyθ))
            have hlog := Real.log_le_log
              (mul_pos (Real.rpow_pos_of_pos hp1 _) (Real.rpow_pos_of_pos hp2 _)) h1
            rw [Real.log_mul (Real.rpow_pos_of_pos hp1 _).ne' (Real.rpow_pos_of_pos hp2 _).ne',
              Real.log_rpow hp1, Real.log_rpow hp2] at hlog
            have hlog_eq : ∀ y ∈ Ω,
                Real.log (gaussDensity (M • w) (Y y) * |(fderiv ℝ Y y).toLinearMap.det|) =
                  -(d : ℝ) / 2 * Real.log (2 * Real.pi) - (1 / 2 : ℝ) * ‖Y y‖ ^ 2 +
                    M * inner ℝ w (Y y) - (M ^ 2 / 2) * ‖w‖ ^ 2 +
                    Real.log |(fderiv ℝ Y y).toLinearMap.det| := by
              intro y hy
              rw [Real.log_mul (gaussDensity_pos _ _).ne' (abs_pos.mpr (hY_det_ne y hy)).ne',
                gaussDensity, Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne'
                  (Real.exp_pos _).ne',
                Real.log_rpow (by positivity), Real.log_exp, norm_sub_sq_real, real_inner_smul_right,
                norm_smul, Real.norm_of_nonneg hM.le, real_inner_comm]
              ring
            rw [hlog_eq y1 hy1, hlog_eq y2 hy2, hlog_eq yθ hyθ] at hlog
            exact (le_div_iff₀ hM).mpr (by linarith)
          set K := (1 - θ) * ((1 / 2 : ℝ) * ‖Y y1‖ ^ 2 - Real.log |(fderiv ℝ Y y1).toLinearMap.det|) +
            θ * ((1 / 2 : ℝ) * ‖Y y2‖ ^ 2 - Real.log |(fderiv ℝ Y y2).toLinearMap.det|) -
            ((1 / 2 : ℝ) * ‖Y yθ‖ ^ 2 - Real.log |(fderiv ℝ Y yθ).toLinearMap.det|)
          have ht0 : Tendsto (fun M : ℝ => K / M) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_id
          have hle0 : (1 - θ) * inner ℝ w (Y y1) + θ * inner ℝ w (Y y2) - inner ℝ w (Y yθ) ≤ 0 :=
            ge_of_tendsto ht0 (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM; exact hineq_M M hM)
          linarith
        refine ext_inner_left ℝ fun w => ?_
        have hpos := hinner_le w
        have hneg := hinner_le (-w)
        simp only [inner_neg_left, inner_add_right, inner_smul_right] at hneg ⊢
        linarith
      -- Therefore fderiv (X t) is constant on a ball around x0
      have hU_open : IsOpen (X t ⁻¹' Ω) := Metric.isOpen_ball.preimage hC1.continuous
      have hx0_U : x0 ∈ X t ⁻¹' Ω := by
        rw [Set.mem_preimage]; exact Metric.mem_ball_self hρ
      obtain ⟨δ, hδ, hballU⟩ := Metric.isOpen_iff.mp hU_open x0 hx0_U
      refine ⟨δ, hδ, fun x hx => ?_⟩
      refine ContinuousLinearMap.ext fun v => ?_
      have hdiff_eq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
          ε⁻¹ • (X t (x + ε • v) - X t x) = ε⁻¹ • (X t (x0 + ε • v) - X t x0) := by
        have hmem_x : ∀ᶠ ε : ℝ in 𝓝[>] 0, x + ε • v ∈ Metric.ball x0 δ := by
          have hc : Continuous (fun ε : ℝ => x + ε • v) := continuous_const.add (continuous_id.smul continuous_const)
          exact (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
            (show Metric.ball x0 δ ∈ 𝓝 (x + (0 : ℝ) • v) by
              simpa using Metric.isOpen_ball.mem_nhds hx)
        have hmem_x0 : ∀ᶠ ε : ℝ in 𝓝[>] 0, x0 + ε • v ∈ Metric.ball x0 δ := by
          have hc : Continuous (fun ε : ℝ => x0 + ε • v) := continuous_const.add (continuous_id.smul continuous_const)
          exact (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
            (show Metric.ball x0 δ ∈ 𝓝 (x0 + (0 : ℝ) • v) by
              simpa using Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
        filter_upwards [hmem_x, hmem_x0] with ε hxε hx0ε
        have hyx : X t x ∈ Ω := hballU hx
        have hyx0 : X t x0 ∈ Ω := hballU (Metric.mem_ball_self hδ)
        have hyxε : X t (x + ε • v) ∈ Ω := hballU hxε
        have hyx0ε : X t (x0 + ε • v) ∈ Ω := hballU hx0ε
        have hmid1 := hY_aff (X t (x0 + ε • v)) hyx0ε (X t x) hyx (1 / 2) (by norm_num) (by norm_num)
        have hmid2 := hY_aff (X t (x + ε • v)) hyxε (X t x0) hyx0 (1 / 2) (by norm_num) (by norm_num)
        rw [hY_left _ hyx0ε, hY_left _ hyx] at hmid1
        rw [hY_left _ hyxε, hY_left _ hyx0] at hmid2
        have hpt_eq : (1 - (1 / 2 : ℝ)) • (x0 + ε • v) + (1 / 2 : ℝ) • x =
            (1 - (1 / 2 : ℝ)) • (x + ε • v) + (1 / 2 : ℝ) • x0 := by module
        rw [hpt_eq] at hmid1
        have hXmid := congrArg (X t) (hmid1.trans hmid2.symm)
        have hm1Ω : (1 - (1 / 2 : ℝ)) • X t (x0 + ε • v) + (1 / 2 : ℝ) • X t x ∈ Ω :=
          (convex_ball (X t x0) ρ) hyx0ε hyx (by norm_num) (by norm_num) (by norm_num)
        have hm2Ω : (1 - (1 / 2 : ℝ)) • X t (x + ε • v) + (1 / 2 : ℝ) • X t x0 ∈ Ω :=
          (convex_ball (X t x0) ρ) hyxε hyx0 (by norm_num) (by norm_num) (by norm_num)
        rw [hY_right _ hm1Ω, hY_right _ hm2Ω] at hXmid
        have hsub : X t (x + ε • v) - X t x = X t (x0 + ε • v) - X t x0 := by
          have := congrArg (fun z : Euc d => (2 : ℝ) • z) hXmid
          simp only [smul_add, smul_smul] at this
          norm_num at this
          exact (sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using this.symm))
        rw [hsub]
      have hd_lim : ∀ y : Euc d,
          Tendsto (fun ε : ℝ => ε⁻¹ • (X t (y + ε • v) - X t y)) (𝓝[>] 0) (𝓝 (fderiv ℝ (X t) y v)) := by
        intro y
        have hline : HasDerivAt (fun ε : ℝ => X t (y + ε • v)) (fderiv ℝ (X t) y v) 0 := by
          have h1 : HasDerivAt (fun ε : ℝ => y + ε • v) v 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
          have hfdy : HasFDerivAt (X t) (fderiv ℝ (X t) y) (y + (0 : ℝ) • v) := by
            simpa using (hC1.differentiable one_ne_zero y).hasFDerivAt
          exact (hfdy.comp_hasDerivAt 0 h1).congr_deriv (by simp)
        have hs := (hasDerivAt_iff_tendsto_slope.mp hline).mono_left
          (nhdsWithin_mono 0 fun _ h => ne_of_gt h)
        change Tendsto (slope (fun ε : ℝ => X t (y + ε • v)) 0) (𝓝[>] 0) _ at hs
        have hslope_eq : slope (fun ε : ℝ => X t (y + ε • v)) 0 =
            fun ε : ℝ => ε⁻¹ • (X t (y + ε • v) - X t y) := by
          funext ε; simp [slope_def_module, sub_zero]
        rwa [hslope_eq] at hs
      exact tendsto_nhds_unique (hd_lim x) ((hd_lim x0).congr' (hdiff_eq.mono fun _ h => h.symm))
    -- Connectedness: fderiv (X t) is globally constant!
    have hlc_fd : IsLocallyConstant (fderiv ℝ (X t)) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro x0
      obtain ⟨δ, hδ, hconst⟩ := hfd_loc x0
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)] with x hx
      exact hconst x hx
    have hconst_fd : ∀ x : Euc d, fderiv ℝ (X t) x = fderiv ℝ (X t) 0 :=
      fun x => hlc_fd.apply_eq_of_preconnectedSpace x 0
    have hlin : ∀ x : Euc d, X t x = X t 0 + fderiv ℝ (X t) 0 x := by
      let g : Euc d → Euc d := fun x => X t x - (X t 0 + fderiv ℝ (X t) 0 x)
      have hgd : ∀ x : Euc d, fderiv ℝ g x = 0 := fun x => by
        have h1 : HasFDerivAt (X t) (fderiv ℝ (X t) 0) x := by
          rw [← hconst_fd x]; exact ((hXC1 t htIco).differentiable one_ne_zero x).hasFDerivAt
        have h2 : HasFDerivAt (fun y => X t 0 + fderiv ℝ (X t) 0 y) (fderiv ℝ (X t) 0) x :=
          (fderiv ℝ (X t) 0).hasFDerivAt.const_add _
        exact (h1.sub h2).fderiv.trans (by simp)
      have hg_diff : Differentiable ℝ g := fun x =>
        (((hXC1 t htIco).differentiable one_ne_zero x).sub
          ((differentiableAt_const _).add (fderiv ℝ (X t) 0).differentiableAt))
      intro x
      have h0 : g x = g 0 := is_const_of_fderiv_eq_zero hg_diff hgd x 0
      simp only [g, map_zero, add_zero, sub_self] at h0
      exact sub_eq_zero.mp h0
    intro x1 x2 θ _ _
    rw [hlin x1, hlin x2, hlin ((1 - θ) • x1 + θ • x2), map_add, map_smul, map_smul]
    have : (1 - θ) • X t 0 + θ • X t 0 = X t 0 := by rw [← add_smul]; ring_nf; simp
    rw [show (1 - θ) • (X t 0 + fderiv ℝ (X t) 0 x1) + θ • (X t 0 + fderiv ℝ (X t) 0 x2) =
      ((1 - θ) • X t 0 + θ • X t 0) + ((1 - θ) • fderiv ℝ (X t) 0 x1 + θ • fderiv ℝ (X t) 0 x2) by module,
      this]
  -- Step 2: Differentiate at t = 0⁺ to show gradient f preserves convex combinations
  have hgrad_aff : ∀ x1 x2 : Euc d, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      gradient f ((1 - θ) • x1 + θ • x2) = (1 - θ) • gradient f x1 + θ • gradient f x2 := by
    intro x1 x2 θ hθ0 hθ1
    let φ : ℝ → Euc d := fun s =>
      X s ((1 - θ) • x1 + θ • x2) - ((1 - θ) • X s x1 + θ • X s x2)
    have hφ_zero : Set.EqOn φ 0 (Set.Ico 0 T) := by
      intro s hs
      by_cases hs0 : s = 0
      · simp [φ, hs0, hX0]
      · exact sub_eq_zero.mpr (hX_affine s ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), hs.2⟩ x1 x2 θ hθ0 hθ1)
    have hd1 : HasDerivWithinAt φ
        (-gradient f ((1 - θ) • x1 + θ • x2) -
          ((1 - θ) • (-gradient f x1) + θ • (-gradient f x2))) (Set.Ico 0 T) 0 :=
      (hXderiv0 _).sub (((hXderiv0 x1).const_smul (1 - θ)).add ((hXderiv0 x2).const_smul θ))
    have hd2 : HasDerivWithinAt φ 0 (Set.Ico 0 T) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Ico 0 T) (0 : Euc d)).congr hφ_zero
        (hφ_zero ⟨le_rfl, hT⟩)
    have heq : -gradient f ((1 - θ) • x1 + θ • x2) -
        ((1 - θ) • (-gradient f x1) + θ • (-gradient f x2)) = 0 := by
      have hU := (uniqueDiffOn_Ico 0 T).uniqueDiffWithinAt ⟨le_rfl, hT⟩
      have hfeq := hU.eq hd1.hasFDerivWithinAt hd2.hasFDerivWithinAt
      simpa using congrArg (fun M : ℝ →L[ℝ] Euc d => M 1) hfeq
    have : -gradient f ((1 - θ) • x1 + θ • x2) = -((1 - θ) • gradient f x1 + θ • gradient f x2) := by
      simp only [smul_neg] at heq ⊢
      exact sub_eq_zero.mp (by convert heq using 1; abel)
    exact neg_injective this
  -- Step 3: L_lin x = gradient f x - gradient f 0 is ℝ-linear, hence CLM
  let b : Euc d := gradient f 0
  let Lfun : Euc d → Euc d := fun x => gradient f x - b
  have hL_conv : ∀ x1 x2 : Euc d, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      Lfun ((1 - θ) • x1 + θ • x2) = (1 - θ) • Lfun x1 + θ • Lfun x2 := by
    intro x1 x2 θ hθ0 hθ1
    simp only [Lfun, hgrad_aff x1 x2 θ hθ0 hθ1, smul_sub]
    have : (1 - θ) • b + θ • b = b := by rw [← add_smul]; ring_nf; simp
    rw [show (1 - θ) • gradient f x1 - (1 - θ) • b + (θ • gradient f x2 - θ • b) =
      (1 - θ) • gradient f x1 + θ • gradient f x2 - ((1 - θ) • b + θ • b) by module, this]
  have hL0 : Lfun 0 = 0 := sub_self _
  have hL_smul_pos : ∀ (r : ℝ) (x : Euc d), 0 ≤ r → Lfun (r • x) = r • Lfun x := by
    intro r x hr
    by_cases hr1 : r ≤ 1
    · simpa [hL0] using hL_conv 0 x r hr hr1
    · have hrp : 0 < r := by linarith
      have hi : r⁻¹ ∈ Set.Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr hrp.le, inv_le_one_of_one_le₀ (le_of_not_ge hr1)⟩
      have := hL_conv 0 (r • x) r⁻¹ hi.1 hi.2
      simp only [hL0, smul_zero, zero_add, smul_smul, inv_mul_cancel₀ hrp.ne', one_smul] at this
      have := congrArg (fun z => r • z) this
      simpa [smul_smul, mul_inv_cancel₀ hrp.ne'] using this.symm
  have hL_neg : ∀ x : Euc d, Lfun (-x) = -Lfun x := by
    intro x
    have := hL_conv x (-x) (1 / 2) (by norm_num) (by norm_num)
    have hz : (1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • (-x) = 0 := by module
    rw [hz, hL0] at this
    have h2 := congrArg (fun z : Euc d => (2 : ℝ) • z) this
    simp only [smul_zero, smul_add, smul_smul] at h2
    norm_num at h2
    exact eq_neg_of_add_eq_zero_right h2.symm
  have hL_smul : ∀ (r : ℝ) (x : Euc d), Lfun (r • x) = r • Lfun x := by
    intro r x
    by_cases hr : 0 ≤ r
    · exact hL_smul_pos r x hr
    · push_neg at hr
      rw [show r • x = -((-r) • x) by module, hL_neg, hL_smul_pos (-r) x (by linarith)]
      module
  have hL_add : ∀ x y : Euc d, Lfun (x + y) = Lfun x + Lfun y := by
    intro x y
    have := hL_conv x y (1 / 2) (by norm_num) (by norm_num)
    have hmid : (1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y = (1 / 2 : ℝ) • (x + y) := by module
    rw [hmid, hL_smul] at this
    have h2 := congrArg (fun z : Euc d => (2 : ℝ) • z) this
    simp only [smul_add, smul_smul] at h2
    norm_num at h2
    exact h2
  let Llin : Euc d →ₗ[ℝ] Euc d :=
    { toFun := Lfun, map_add' := hL_add, map_smul' := fun r x => by simpa using hL_smul r x }
  let L : Euc d →L[ℝ] Euc d := Llin.toContinuousLinearMap
  have hgrad_eq : ∀ x : Euc d, gradient f x = b + L x := by
    intro x; simp [L, Llin, Lfun]
  have hf_fderiv : ∀ x : Euc d, fderiv ℝ f x = innerSL ℝ (b + L x) := by
    intro x
    have := hgrad_eq x
    rw [gradient] at this
    have h := congrArg (InnerProductSpace.toDual ℝ (Euc d)) this
    ext v
    have hv := congrArg (fun M : Euc d →L[ℝ] ℝ => M v) h
    simpa [InnerProductSpace.toDual_apply_apply] using hv
  -- Step 4: Symmetry of L from Clairaut's theorem
  have hsym : ∀ x y : Euc d, inner ℝ (L x) y = inner ℝ x (L y) := by
    have h2d : HasFDerivAt (fderiv ℝ f) ((innerSL ℝ : Euc d →L[ℝ] Euc d →L[ℝ] ℝ).comp L) 0 := by
      have heq : fderiv ℝ f = fun x => innerSL ℝ (b + L x) := funext hf_fderiv
      rw [heq]
      have h1 : HasFDerivAt (fun x : Euc d => b + L x) L 0 := L.hasFDerivAt.const_add b
      exact (innerSL ℝ : Euc d →L[ℝ] Euc d →L[ℝ] ℝ).hasFDerivAt.comp 0 h1
    have hs := (hf.contDiffAt (x := 0)).isSymmSndFDerivAt (by norm_num)
    intro x y
    have h := hs.eq x y
    rw [h2d.fderiv] at h
    simpa [real_inner_comm] using h
  -- Step 5: Recover f by FTC along rays s ↦ f (s • x)
  refine ⟨f 0, b, L, hsym, fun x => ?_⟩
  have hray : ∀ s : ℝ, HasDerivAt (fun t : ℝ => f (t • x))
      (inner ℝ b x + s * inner ℝ (L x) x) s := by
    intro s
    have h1 : HasDerivAt (fun t : ℝ => t • x) x s := by
      simpa using (hasDerivAt_id s).smul_const x
    have h2 : HasFDerivAt f (innerSL ℝ (b + L (s • x))) (s • x) := by
      rw [← hf_fderiv]; exact (hf.differentiable (by norm_num) _).hasFDerivAt
    exact (h2.comp_hasDerivAt s h1).congr_deriv (by
      simp [map_smul, inner_add_left, inner_smul_left])
  have hcont : Continuous (fun s : ℝ => inner ℝ b x + s * inner ℝ (L x) x) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hray s) (hcont.intervalIntegrable 0 1)
  simp only [one_smul, zero_smul] at hftc
  have hint_val : ∫ s in (0 : ℝ)..1, (inner ℝ b x + s * inner ℝ (L x) x) =
      inner ℝ b x + (1 / 2 : ℝ) * inner ℝ (L x) x := by
    have hf1 : IntervalIntegrable (fun _ : ℝ => inner ℝ b x) volume 0 1 :=
      continuous_const.intervalIntegrable 0 1
    have hf2 : IntervalIntegrable (fun s : ℝ => s * inner ℝ (L x) x) volume 0 1 :=
      (continuous_id.mul continuous_const).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add hf1 hf2]
    have h1 : ∫ _ in (0 : ℝ)..1, inner ℝ b x = inner ℝ b x := by
      rw [intervalIntegral.integral_const]; norm_num
    have h2 : ∫ s in (0 : ℝ)..1, s * inner ℝ (L x) x = (1 / 2 : ℝ) * inner ℝ (L x) x := by
      rw [intervalIntegral.integral_mul_const, integral_id]; norm_num
    rw [h1, h2]
  linarith

private theorem flow_unique_of_quadratic {d : ℕ} {f : Euc d → ℝ} {T : ℝ}
    {X1 X2 : ℝ → Euc d → Euc d} (hq : IsQuadratic f)
    (h1 : IsForwardGradFlow f T X1) (h2 : IsForwardGradFlow f T X2) :
    ∀ t ∈ Set.Ico 0 T, ∀ x : Euc d, X1 t x = X2 t x := by
  obtain ⟨c0, b, L, hsym, hf⟩ := hq
  have hgrad : ∀ y : Euc d, -gradient f y = -(b + L y) := fun y => by
    rw [show f = fun z => c0 + inner ℝ b z + (1 / 2) * inner ℝ (L z) z from funext hf,
      hasGradientAt_quadratic c0 b L hsym y]
  have hlip : LipschitzWith ‖L‖₊ (fun y : Euc d => -gradient f y) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [hgrad x, hgrad y, dist_eq_norm, dist_eq_norm]
    have : -(b + L x) - -(b + L y) = L (y - x) := by simp [map_sub]; abel
    rw [this]
    simpa [NNReal.coe_mk, norm_sub_rev] using ContinuousLinearMap.le_opNorm L (y - x)
  intro t ht x
  by_cases ht0 : t = 0
  · simp [ht0, h1.2.1, h2.2.1]
  have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have hsub : Set.Icc 0 t ⊆ Set.Ico 0 T := fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
  have hcont1 : ContinuousOn (fun s => X1 s x) (Set.Icc 0 t) := by
    intro s hs
    by_cases hs0 : s = 0
    · rw [hs0]; exact (h1.2.2.2.2.2.2 x).continuousWithinAt.mono hsub
    · exact (h1.2.2.2.2.2.1 x s ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_lt hs.2 ht.2⟩).continuousAt.continuousWithinAt
  have hcont2 : ContinuousOn (fun s => X2 s x) (Set.Icc 0 t) := by
    intro s hs
    by_cases hs0 : s = 0
    · rw [hs0]; exact (h2.2.2.2.2.2.2 x).continuousWithinAt.mono hsub
    · exact (h2.2.2.2.2.2.1 x s ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_lt hs.2 ht.2⟩).continuousAt.continuousWithinAt
  have hd1 : ∀ s ∈ Set.Ico 0 t,
      HasDerivWithinAt (fun r => X1 r x) (-gradient f (X1 s x)) (Set.Ici s) s := by
    intro s hs
    by_cases hs0 : s = 0
    · rw [hs0, h1.2.1]
      exact (h1.2.2.2.2.2.2 x).mono_of_mem_nhdsWithin (Ico_mem_nhdsGE h1.1)
    · exact (h1.2.2.2.2.2.1 x s ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_trans hs.2 ht.2⟩).hasDerivWithinAt
  have hd2 : ∀ s ∈ Set.Ico 0 t,
      HasDerivWithinAt (fun r => X2 r x) (-gradient f (X2 s x)) (Set.Ici s) s := by
    intro s hs
    by_cases hs0 : s = 0
    · rw [hs0, h2.2.1]
      exact (h2.2.2.2.2.2.2 x).mono_of_mem_nhdsWithin (Ico_mem_nhdsGE h2.1)
    · exact (h2.2.2.2.2.2.1 x s ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_trans hs.2 ht.2⟩).hasDerivWithinAt
  have huniq := ODE_solution_unique_of_mem_Icc_right (v := fun _ y => -gradient f y)
    (s := fun _ => Set.univ) (K := ‖L‖₊)
    (fun _ _ => hlip.lipschitzOnWith) hcont1 hd1 (fun _ _ => Set.mem_univ _)
    hcont2 hd2 (fun _ _ => Set.mem_univ _) (by rw [h1.2.1, h2.2.1])
  exact huniq ⟨ht.1, le_rfl⟩

end Mo377724Proof

theorem OMA.solution : type_of% @OMA.S_mo_377724_c2.main := by
  refine ⟨?_, ?_⟩
  · intro d a
    exact ⟨Mo377724Proof.gaussDensity a, Mo377724Proof.gaussian_isStronglyLogConcave a, rfl⟩
  · intro d f hf
    refine ⟨Mo377724Proof.quadratic_flow_props, fun T X hflow => ⟨⟨?_, ?_⟩, ?_⟩⟩
    · intro hq t ht c p hp
      obtain ⟨X0, hX0f, hX0lc, _⟩ := Mo377724Proof.quadratic_flow_props hq
      have hEq : X t = X0 t := funext (Mo377724Proof.flow_unique_of_quadratic hq hflow (hX0f T hflow.1) t ⟨ht.1.le, ht.2⟩)
      rw [hEq]
      exact hX0lc t _ (Mo377724Proof.stronglyLogConcave_isLogConcaveMeasure hp)
    · intro hpres
      exact Mo377724Proof.gaussian_lc_implies_quadratic hf hflow fun t ht a =>
        hpres t ht 1 (Mo377724Proof.gaussDensity a) (Mo377724Proof.gaussian_isStronglyLogConcave a)
    · exact Mo377724Proof.gaussian_lc_implies_quadratic hf hflow

