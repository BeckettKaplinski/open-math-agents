import OMAStatements.S_mo_403930

-- Reduction mo-403930.R1 of A simple question on the Navier-Stokes system
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_403930_R1

open OMA.S_mo_403930 MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff InnerProductSpace

/- Write u = v − w and E = ∫ ‖u‖². With cutoff φ let X and D denote the
   squared norms of φu and φ∇u. The observation scale will be √(r−s).
   No global supremum of a velocity or its gradient is used. -/

/-- Control of the boundary flux for arbitrary pairs. The pressure q is the
    pressure difference. The term 12νE pays for the derivatives of the cutoff.
    The desired time primitive A has increments little-o of the observation
    scale. The spatial estimate suggested by Hölder uses exponents 3, 2, 6
    for transport and 6/5, 6 for pressure, with a Sobolev estimate on φu. -/
def H1 : Prop :=
  ∀ (ν T : ℝ), 0 < ν → 0 < T → ∀ v w : ℝ → Space → Space,
    SmoothLeray ν T v → SmoothLeray ν T w → ∀ q : ℝ → Space → ℝ,
    (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (q t) ∧ ∀ x : Space,
        deriv (fun a => (v - w) a x) t + fderiv ℝ ((v - w) t) x (v t x) +
          fderiv ℝ (w t) x ((v - w) t x) +
          (WithLp.toLp 2 fun i : Fin 3 => partialDeriv i (q t) x) =
          ν • ∑ i : Fin 3, partialDeriv i (partialDeriv i ((v - w) t)) x) →
    ∃ A : ℝ → ℝ, ContinuousOn A (Icc 0 T) ∧
      (∀ s ∈ Ico 0 T, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioc s T,
        r - s < δ → A r - A s ≤ ε * Real.sqrt (r - s)) ∧
      ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ A t ∧ 0 ≤ deriv A t ∧
        ∀ φ : Space → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
          (∀ i x, |partialDeriv i φ x| ≤ 1) →
          12 * ν * (energy (v - w) t).toReal +
            (∫ x, ∑ i : Fin 3, 2 * φ x * partialDeriv i φ x *
              (v t x i * ‖(v - w) t x‖ ^ 2 + 2 * q t x * ((v - w) t x) i)) ≤
          ν / 2 * (∑ i : Fin 3, ∫ x, φ x ^ 2 * ‖partialDeriv i ((v - w) t) x‖ ^ 2) + deriv A t * (energy (v - w) t).toReal

/-- A spatial observation on arbitrarily short windows. The rate k only
    measures adverse stretching on u after deducting half the dissipation
    budget. One cutoff suffices per window and its support can move out.
    For example, a cutoff of height R on a shell with terminal share m
    of the peak energy gains a factor m R² before the exponential loss. -/
def H2 : Prop :=
  ∀ (ν T : ℝ), 0 < ν → 0 < T → ∀ v w : ℝ → Space → Space,
    SmoothLeray ν T v → SmoothLeray ν T w → ∀ s ∈ Ico 0 T,
      ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ →
        ∃ r ∈ Ioc s T, r - s < δ ∧ ∃ (φ : Space → ℝ) (k : ℝ → ℝ),
          ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
          (∀ i x, |partialDeriv i φ x| ≤ 1) ∧
          ContinuousOn k (Icc s r) ∧ (∀ t ∈ Icc s r, 0 ≤ k t) ∧
          (∀ t ∈ Ioo s r,
            0 ≤ k t * (∫ x, φ x ^ 2 * ‖(v - w) t x‖ ^ 2) +
              (∫ x, φ x ^ 2 * (2 * ⟪(v - w) t x, fderiv ℝ (w t) x ((v - w) t x)⟫_ℝ)) +
              ν / 2 * (∑ i : Fin 3, ∫ x, φ x ^ 2 * ‖partialDeriv i ((v - w) t) x‖ ^ 2)) ∧
          ∀ t ∈ Icc s r, Real.sqrt (r - s) * (energy (v - w) t).toReal ≤
            C * (Real.exp (-(∫ a in s..r, k a)) * (∫ x, φ x ^ 2 * ‖(v - w) r x‖ ^ 2))

variable {ν T : ℝ} {v w : ℝ → Space → Space}

lemma sliceCont (hv : SmoothLeray ν T v) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Continuous (v t) := by
  obtain ⟨_, hd, _⟩ := hv
  exact hd.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
    (fun x => ⟨ht, mem_univ x⟩)

lemma finiteEnergy (hv : SmoothLeray ν T v) {t : ℝ} (ht : t ∈ Icc 0 T) :
    energy v t < ⊤ := by
  obtain ⟨_, _, _, _, ⟨C, hC, h⟩, _⟩ := hv
  exact lt_of_le_of_lt (h t ht) hC

lemma energyLe (hv : SmoothLeray ν T v) {t : ℝ} (ht : t ∈ Icc 0 T) :
    energy v t ≤ energy v 0 := by
  obtain ⟨_, _, _, _, _, _, h, _⟩ := hv
  exact le_trans le_self_add (h t ht)

lemma para (hv : SmoothLeray ν T v) (hw : SmoothLeray ν T w)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    energy (v + w) t + energy (v - w) t = 2 * (energy v t + energy w t) := by
  have hv' := sliceCont hv ht
  have hw' := sliceCont hw ht
  unfold energy
  simp only [Pi.add_apply, Pi.sub_apply]
  have hab : Measurable (fun x => ENNReal.ofReal (‖v t x + w t x‖ ^ 2)) := by fun_prop
  have ha : Measurable (fun x => ENNReal.ofReal (‖v t x‖ ^ 2)) := by fun_prop
  rw [← lintegral_add_left hab, ← lintegral_add_left ha,
    ← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), parallelogram_law_with_norm ℝ,
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

lemma finiteDiff (hv : SmoothLeray ν T v) (hw : SmoothLeray ν T w)
    {t : ℝ} (ht : t ∈ Icc 0 T) : energy (v - w) t < ⊤ := by
  refine lt_of_le_of_lt (le_add_self : energy (v - w) t ≤ energy (v + w) t + _) ?_
  rw [para hv hw ht]
  exact ENNReal.mul_lt_top (by norm_num)
    (ENNReal.add_lt_top.mpr ⟨finiteEnergy hv ht, finiteEnergy hw ht⟩)

lemma atPoint (hv : SmoothLeray ν T v) {s : ℝ} (hs : s ∈ Icc 0 T) (x : Space) :
    Tendsto (fun t => v t x) (𝓝[Icc 0 T] s) (𝓝 (v s x)) := by
  obtain ⟨_, hd, _⟩ := hv
  exact (hd.continuousOn (s, x) ⟨hs, mem_univ x⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨((continuous_id.prodMk (continuous_const (y := x))).tendsto s).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun _ h => ⟨h, mem_univ x⟩⟩)

-- Fatou on the sum avoids assuming any spatially uniform bound at time zero.
lemma plusFatou (hv : SmoothLeray ν T v) (hw : SmoothLeray ν T w)
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    energy (v + w) s ≤ liminf (energy (v + w)) (𝓝[Icc 0 T] s) := by
  classical
  let F := 𝓝[Icc 0 T] s
  have : F.NeBot := nhdsWithin_neBot_of_mem hs
  let g : ℝ → Space → ℝ≥0∞ := fun t x =>
    if t ∈ Icc 0 T then ENNReal.ofReal (‖v t x + w t x‖ ^ 2) else 0
  have gm : ∀ t, Measurable (g t) := by
    intro t
    by_cases ht : t ∈ Icc 0 T
    · simp only [g, if_pos ht]
      have ha := sliceCont hv ht
      have hb := sliceCont hw ht
      fun_prop
    · simp only [g, if_neg ht]
      exact measurable_const
  have h := lintegral_liminf_le (μ := volume) (u := F) gm
  have L (x : Space) : liminf (fun t => g t x) F =
      ENNReal.ofReal (‖v s x + w s x‖ ^ 2) := by
    apply Tendsto.liminf_eq
    refine (ENNReal.tendsto_ofReal (((atPoint hv hs x).add (atPoint hw hs x)).norm.pow 2)).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    simp only [g, if_pos ht]
  simp_rw [L] at h
  apply h.trans_eq
  apply liminf_congr
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  simp only [g, if_pos ht, energy, Pi.add_apply]

lemma zeroEnergy (h : v 0 = w 0) : energy (v - w) 0 = 0 := by
  simp [energy, h]

-- A complementary initial trace estimate. It does not give a power rate in time.
lemma initialTrace (hv : SmoothLeray ν T v) (hw : SmoothLeray ν T w)
    (hT : 0 < T) (h : v 0 = w 0) :
    Tendsto (energy (v - w)) (𝓝[Icc 0 T] 0) (𝓝 0) := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  let C := energy (v + w) 0
  have ce : C = 2 * (energy v 0 + energy w 0) := by
    simpa [C, zeroEnergy h] using para hv hw h0
  have cf : C < ⊤ := ce.symm ▸ ENNReal.mul_lt_top (by norm_num)
    (ENNReal.add_lt_top.mpr ⟨finiteEnergy hv h0, finiteEnergy hw h0⟩)
  have ub {t : ℝ} (ht : t ∈ Icc 0 T) :
      energy (v + w) t + energy (v - w) t ≤ C := by
    rw [para hv hw ht, ce]
    gcongr
    · exact energyLe hv ht
    · exact energyLe hw ht
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  by_cases cz : C = 0
  · filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact le_add_self.trans ((ub ht).trans (cz.le.trans hε.le))
  have hen := eventually_lt_of_lt_liminf
    ((ENNReal.sub_lt_self cf.ne cz hε.ne').trans_le (plusFatou hv hw h0))
  filter_upwards [eventually_mem_nhdsWithin, hen] with t ht hlt
  have hf := (le_self_add.trans (ub ht)).trans_lt cf
  exact ENNReal.le_of_add_le_add_left hf.ne ((ub ht).trans (tsub_le_iff_right.mp hlt.le))

lemma eq_at_zero (hv : SmoothLeray ν T v) (hw : SmoothLeray ν T w)
    {t : ℝ} (ht : t ∈ Icc 0 T) (h : (energy (v - w) t).toReal = 0) : v t = w t := by
  have ca := sliceCont hv ht
  have cb := sliceCont hw ht
  have z := (ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right (finiteDiff hv hw ht).ne
  have hm : Measurable (fun x => ENNReal.ofReal (‖v t x - w t x‖ ^ 2)) := by fun_prop
  have ha := (lintegral_eq_zero_iff (μ := volume) hm).mp z
  apply (Continuous.ae_eq_iff_eq volume ca cb).mp
  filter_upwards [ha] with x hx
  have hz : ‖v t x - w t x‖ ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp hx
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖v t x - w t x‖]))

lemma integralDiff (hv : SmoothLeray ν T v) (hw : SmoothLeray ν T w)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (fun x => ‖v t x - w t x‖ ^ 2) ∧
    (∫ x, ‖v t x - w t x‖ ^ 2) = (energy (v - w) t).toReal := by
  have ca := sliceCont hv ht
  have cb := sliceCont hw ht
  have hm : Continuous (fun x => ‖v t x - w t x‖ ^ 2) := by fun_prop
  have hn : (0 : Space → ℝ) ≤ᵐ[volume] (fun x => ‖v t x - w t x‖ ^ 2) :=
    Eventually.of_forall fun _ => sq_nonneg _
  refine ⟨?_, integral_eq_lintegral_of_nonneg_ae hn hm.aestronglyMeasurable⟩
  exact (hasFiniteIntegral_iff_ofReal hn).mpr (finiteDiff hv hw ht) |>
    fun h => ⟨hm.aestronglyMeasurable, h⟩

lemma diffBound (hv : SmoothLeray ν T v) (hw : SmoothLeray ν T w)
    (hT : 0 < T) : ∃ M : ℝ, ∀ t ∈ Icc 0 T, (energy (v - w) t).toReal ≤ M := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hu : 2 * (energy v 0 + energy w 0) < ⊤ :=
    ENNReal.mul_lt_top (by norm_num)
      (ENNReal.add_lt_top.mpr ⟨finiteEnergy hv h0, finiteEnergy hw h0⟩)
  refine ⟨_, fun t ht => ENNReal.toReal_mono hu.ne ?_⟩
  refine (le_add_self : energy (v - w) t ≤ energy (v + w) t + _).trans ?_
  rw [para hv hw ht]
  gcongr
  · exact energyLe hv ht
  · exact energyLe hw ht

lemma eq_closed (hv : SmoothLeray ν T v) (hw : SmoothLeray ν T w) :
    IsClosed ({t | v t = w t} ∩ Icc 0 T) := by
  have ca : ContinuousOn v (Icc 0 T) := continuousOn_pi.mpr fun x t ht => atPoint hv ht x
  have cb : ContinuousOn w (Icc 0 T) := continuousOn_pi.mpr fun x t ht => atPoint hw ht x
  apply isClosed_of_closure_subset
  intro t ht
  have hm : t ∈ Icc 0 T := closure_minimal inter_subset_right isClosed_Icc ht
  let F := 𝓝[{s | v s = w s} ∩ Icc 0 T] t
  have : F.NeBot := mem_closure_iff_nhdsWithin_neBot.mp ht
  have hF : F ≤ 𝓝[Icc 0 T] t := nhdsWithin_mono t inter_subset_right
  have heq : v =ᶠ[F] w := eventually_mem_nhdsWithin.mono fun _ h => h.1
  exact ⟨tendsto_nhds_unique ((ca t hm).mono_left hF) (((cb t hm).mono_left hF).congr' heq.symm), hm⟩

-- Propagate a right interval of agreement from each coincidence time.
lemma extendEq (hv : SmoothLeray ν T v) (hw : SmoothLeray ν T w) (h : v 0 = w 0)
    (he : ∀ s ∈ Ico 0 T, v s = w s → ∃ r ∈ Ioc s T, EqOn v w (Icc s r)) :
    EqOn v w (Icc 0 T) := by
  intro t ht
  apply (eq_closed hv hw).Icc_subset_of_forall_exists_gt (show (0 : ℝ) ∈ {s | v s = w s} from h) _ ht
  rintro x ⟨hx, hxT⟩ y hy
  obtain ⟨r, hr, her⟩ := he x hxT hx
  have hl : x < min r y := lt_min hr.1 hy
  exact ⟨min r y, her ⟨hl.le, min_le_left _ _⟩, hl, min_le_right _ _⟩

lemma sliceDiff (hv : SmoothLeray ν T v) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContDiff ℝ ∞ (v t) := by
  obtain ⟨_, hd, _⟩ := hv
  exact hd.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x => ⟨ht, mem_univ x⟩)

lemma pd_smooth {u : Space → Space} (hu : ContDiff ℝ ∞ u) (i : Fin 3) :
    ContDiff ℝ ∞ (partialDeriv i u) := by
  exact (hu.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))).clm_apply contDiff_const

lemma compact_inner {A B : Space → Space} (ha : Continuous A) (hb : Continuous B)
    (h : HasCompactSupport A) : Integrable (fun x => ⟪A x, B x⟫_ℝ) := by
  apply (ha.inner hb).integrable_of_hasCompactSupport
  refine h.mono' fun x hx => subset_closure (s := Function.support A) ?_
  intro hz
  exact hx (by simp [show A x = 0 from hz])

lemma compactDom {f : ℝ → Space → ℝ} {I : Set ℝ} {K : Set Space}
    (hi : IsCompact I) (hk : IsCompact K)
    (hc : ContinuousOn (Function.uncurry f) (I ×ˢ (univ : Set Space)))
    (hz : ∀ t x, x ∉ K → f t x = 0) :
    ∃ b : Space → ℝ, Integrable b ∧ ∀ x t, t ∈ I → ‖f t x‖ ≤ b x := by
  obtain ⟨C, hC⟩ := (hi.prod hk).exists_bound_of_continuousOn
    (hc.mono (prod_mono Subset.rfl (subset_univ K)))
  refine ⟨K.indicator (fun _ => C), ?_, ?_⟩
  · exact (integrable_indicator_iff hk.measurableSet).mpr
      (continuousOn_const.integrableOn_compact hk)
  intro x t ht
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx]
    exact hC (t, x) ⟨ht, hx⟩
  · rw [indicator_of_notMem hx, hz t x hx, norm_zero]

lemma localCont {u : ℝ → Space → Space} (hu : ContDiffOn ℝ ∞
    (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set Space)))
    {φ : Space → ℝ} (hc : Continuous φ) (hk : HasCompactSupport φ) :
    ContinuousOn (fun t => ∫ x, φ x ^ 2 * ‖u t x‖ ^ 2) (Icc 0 T) := by
  let f := fun t x => φ x ^ 2 * ‖u t x‖ ^ 2
  have hf : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ (univ : Set Space)) :=
    ((hc.comp continuous_snd).pow 2).continuousOn.mul (hu.continuousOn.norm.pow 2)
  obtain ⟨b, hb, hb'⟩ := compactDom isCompact_Icc hk.isCompact hf
    (fun t x hx => by
      have z : φ x = 0 := by
        by_contra hn
        exact hx (subset_closure (s := Function.support φ) hn)
      simp [f, z])
  exact continuousOn_of_dominated (bound := b)
    (fun t ht => (hf.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨ht, mem_univ x⟩)).aestronglyMeasurable)
    (fun t ht => Eventually.of_forall fun x => hb' x t ht) hb
    (Eventually.of_forall fun x => hf.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht, mem_univ x⟩))

-- The weight has compact support. Differentiate in time only in the open cylinder.
lemma localDer {u : ℝ → Space → Space} (hu : ContDiffOn ℝ ∞
    (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set Space)))
    {φ : Space → ℝ} (hc : Continuous φ) (hk : HasCompactSupport φ)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => ∫ x, φ x ^ 2 * ‖u s x‖ ^ 2)
      (∫ x, φ x ^ 2 * (2 * ⟪u t x, deriv (fun s => u s x) t⟫_ℝ)) t := by
  let Z := Ioo 0 T ×ˢ (univ : Set Space)
  have ho : IsOpen Z := isOpen_Ioo.prod isOpen_univ
  have hu' : ContDiffOn ℝ ∞ (Function.uncurry u) Z :=
    hu.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)
  let D := fun s x => fderiv ℝ (Function.uncurry u) (s, x) (1, 0)
  have hd : ContinuousOn (Function.uncurry D) Z :=
    (hu'.continuousOn_fderiv_of_isOpen ho (by simp)).clm_apply continuousOn_const
  have hder (s : ℝ) (hs : s ∈ Ioo 0 T) (x : Space) :
      HasDerivAt (fun a => u a x) (D s x) s := by
    have h := (hu'.contDiffAt (ho.mem_nhds (show (s, x) ∈ Z from ⟨hs, mem_univ _⟩)))
    exact (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))
  obtain ⟨a, b, ht', hI, hi⟩ := exists_Icc_mem_subset_of_mem_nhds (isOpen_Ioo.mem_nhds ht)
  let f := fun s x => φ x ^ 2 * ‖u s x‖ ^ 2
  let g := fun s x => φ x ^ 2 * (2 * ⟪u s x, D s x⟫_ℝ)
  have hf : ContinuousOn (Function.uncurry f) Z :=
    ((hc.comp continuous_snd).pow 2).continuousOn.mul (hu'.continuousOn.norm.pow 2)
  have hg : ContinuousOn (Function.uncurry g) Z :=
    ((hc.comp continuous_snd).pow 2).continuousOn.mul
      (continuousOn_const.mul (hu'.continuousOn.inner hd))
  have hfs (s) (hs : s ∈ Icc a b) : Continuous (f s) :=
    hf.comp_continuous (continuous_const.prodMk continuous_id) (fun x => ⟨hi hs, mem_univ x⟩)
  have hgs : Continuous (g t) :=
    hg.comp_continuous (continuous_const.prodMk continuous_id) (fun x => ⟨ht, mem_univ x⟩)
  obtain ⟨B, hB, hB'⟩ := compactDom isCompact_Icc hk.isCompact
    (f := g) (hg.mono (prod_mono hi Subset.rfl)) (fun s x hx => by
      have z : φ x = 0 := by
        by_contra hn
        exact hx (subset_closure (s := Function.support φ) hn)
      simp [g, z])
  have hfint : Integrable (f t) := by
    apply (hfs t ht').integrable_of_hasCompactSupport
    refine hk.mono' fun x hx => subset_closure (s := Function.support φ) ?_
    intro hz
    exact hx (by simp [f, show φ x = 0 from hz])
  have hvd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := g) hI
    (Eventually.mono (show ∀ᶠ s in 𝓝 t, s ∈ Icc a b from hI) fun s hs =>
      (hfs s hs).aestronglyMeasurable) hfint hgs.aestronglyMeasurable
    (Eventually.of_forall hB') hB (Eventually.of_forall fun x s hs =>
      ((hder s (hi hs) x).norm_sq.const_mul (φ x ^ 2)))
  have he (x : Space) : deriv (fun s => u s x) t = D t x := (hder t ht x).deriv
  simp_rw [he]
  exact hvd.2

lemma pd_scalar {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    ContDiff ℝ ∞ (partialDeriv i f) := by
  exact (hf.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))).clm_apply contDiff_const

lemma divIntegral {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (i : Fin 3) :
    Integrable (partialDeriv i f) ∧ (∫ x, partialDeriv i f x) = 0 := by
  have hi := hf.continuous.integrable_of_hasCompactSupport (μ := volume) hk
  have hk' : HasCompactSupport (partialDeriv i f) := by
    refine (hk.fderiv ℝ).mono' fun x hx => subset_closure (s := Function.support (fderiv ℝ f)) ?_
    intro hz
    exact hx (by simp [partialDeriv, show fderiv ℝ f x = 0 from hz])
  have hi' := (pd_scalar hf i).continuous.integrable_of_hasCompactSupport (μ := volume) hk'
  refine ⟨hi', ?_⟩
  have hl := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (v := axis i) (f := fun _ => (1 : ℝ)) (g := f)
    (by simp) (by simp only [one_mul]; exact hi') (by simpa using hi)
    (fun _ _ => differentiableAt_const _) (fun x _ => hf.differentiable (by simp) x)
  simpa [partialDeriv] using hl

lemma axis_sum (x : Space) : ∑ i : Fin 3, x i • axis i = x := by
  ext j
  simp [axis, Pi.single_apply]

lemma dot_sum (x y : Space) : ⟪x, y⟫_ℝ = ∑ i : Fin 3, x i * y i := by
  rw [PiLp.inner_apply]
  simp [mul_comm]

-- Differentiate the flux in one direction before using either divergence condition.
lemma divAxis {u a : Space → Space} {q φ : Space → ℝ}
    (hu : ContDiff ℝ ∞ u) (ha : ContDiff ℝ ∞ a) (hq : ContDiff ℝ ∞ q)
    (hc : ContDiff ℝ ∞ φ) (i : Fin 3) (x : Space) :
    partialDeriv i (fun y => φ y ^ 2 * (a y i * ‖u y‖ ^ 2 + 2 * q y * u y i)) x =
      2 * φ x * partialDeriv i φ x * (a x i * ‖u x‖ ^ 2 + 2 * q x * u x i) +
      φ x ^ 2 * ((partialDeriv i a x) i * ‖u x‖ ^ 2 + 2 * q x * (partialDeriv i u x) i +
        2 * (a x i * ⟪u x, partialDeriv i u x⟫_ℝ + u x i * partialDeriv i q x)) := by
  have du := (hu.differentiable (by simp) x).hasFDerivAt
  have da := (ha.differentiable (by simp) x).hasFDerivAt
  have dq := (hq.differentiable (by simp) x).hasFDerivAt
  have dc := (hc.differentiable (by simp) x).hasFDerivAt
  let P : Space →L[ℝ] ℝ := EuclideanSpace.proj i
  have D := (dc.pow 2).mul (((P.hasFDerivAt.comp x da).mul du.norm_sq).add
    (((hasFDerivAt_const (2 : ℝ) x).mul dq).mul (P.hasFDerivAt.comp x du)))
  have hd := congrArg (fun L : Space →L[ℝ] ℝ => L (axis i)) D.fderiv
  change (fderiv ℝ (fun y => φ y ^ 2 * (a y i * ‖u y‖ ^ 2 + 2 * q y * u y i)) x) (axis i) = _ at hd
  unfold partialDeriv
  rw [hd]
  simp [P, EuclideanSpace.proj]
  ring

lemma velocity_sum {u : Space → Space} (x b : Space) :
    fderiv ℝ u x b = ∑ i : Fin 3, b i • partialDeriv i u x := by
  conv_lhs => rw [← axis_sum b]
  rw [map_sum]
  simp [partialDeriv]

lemma divTotal {u a : Space → Space} {q φ : Space → ℝ}
    (hu : ContDiff ℝ ∞ u) (ha : ContDiff ℝ ∞ a) (hq : ContDiff ℝ ∞ q)
    (hc : ContDiff ℝ ∞ φ) (x : Space)
    (hdu : ∑ i : Fin 3, partialDeriv i u x i = 0)
    (hda : ∑ i : Fin 3, partialDeriv i a x i = 0) :
    (∑ i : Fin 3, partialDeriv i (fun y => φ y ^ 2 * (a y i * ‖u y‖ ^ 2 + 2 * q y * u y i)) x) =
      (∑ i : Fin 3, 2 * φ x * partialDeriv i φ x * (a x i * ‖u x‖ ^ 2 + 2 * q x * u x i)) +
      φ x ^ 2 * (2 * ⟪u x, fderiv ℝ u x (a x) +
        (WithLp.toLp 2 fun i : Fin 3 => partialDeriv i q x)⟫_ℝ) := by
  simp_rw [divAxis hu ha hq hc]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, hda, ← Finset.mul_sum, hdu,
    ← Finset.mul_sum, Finset.sum_add_distrib, inner_add_right,
    velocity_sum, inner_sum, dot_sum (u x) (WithLp.toLp 2 _)]
  simp only [real_inner_smul_right,  zero_mul, mul_zero, zero_add, add_zero]

-- Move both transport and pressure onto the boundary of the cutoff.
lemma flux_cancel {u a : Space → Space} {q φ : Space → ℝ}
    (hu : ContDiff ℝ ∞ u) (ha : ContDiff ℝ ∞ a) (hq : ContDiff ℝ ∞ q)
    (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hdu : ∀ x, ∑ i : Fin 3, partialDeriv i u x i = 0)
    (hda : ∀ x, ∑ i : Fin 3, partialDeriv i a x i = 0) :
    (∫ x, φ x ^ 2 * (2 * ⟪u x, fderiv ℝ u x (a x) +
      (WithLp.toLp 2 fun i : Fin 3 => partialDeriv i q x)⟫_ℝ)) =
    -(∫ x, ∑ i : Fin 3, 2 * φ x * partialDeriv i φ x *
      (a x i * ‖u x‖ ^ 2 + 2 * q x * u x i)) := by
  let F := fun i : Fin 3 => fun y => φ y ^ 2 * (a y i * ‖u y‖ ^ 2 + 2 * q y * u y i)
  have hi (i : Fin 3) :
      Integrable (partialDeriv i (F i)) ∧ (∫ x, partialDeriv i (F i) x) = 0 := by
    apply divIntegral
    · have hu' : ContDiff ℝ ∞ (fun x => u x i) :=
        (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp hu
      have ha' : ContDiff ℝ ∞ (fun x => a x i) :=
        (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp ha
      exact (hc.pow 2).mul ((ha'.mul (hu.norm_sq (𝕜 := ℝ))).add ((contDiff_const.mul hq).mul hu'))
    · refine hk.mono' fun x hx => subset_closure (s := Function.support φ) ?_
      intro hz
      exact hx (by simp [F, show φ x = 0 from hz])
  let G := fun x => ∑ i : Fin 3, 2 * φ x * partialDeriv i φ x *
      (a x i * ‖u x‖ ^ 2 + 2 * q x * u x i)
  have gc : Continuous G := by
    apply continuous_finsetSum
    intro i _
    have hc' := (pd_scalar hc i).continuous
    have hc₀ := hc.continuous
    have h₁ := hu.continuous
    have h₂ := ha.continuous
    have h₃ := hq.continuous
    fun_prop
  have gi : Integrable G := by
    apply gc.integrable_of_hasCompactSupport
    refine hk.mono' fun x hx => subset_closure (s := Function.support φ) ?_
    intro hz
    exact hx (by simp [G, show φ x = 0 from hz])
  have eq (x) : φ x ^ 2 * (2 * ⟪u x, fderiv ℝ u x (a x) +
      (WithLp.toLp 2 fun i : Fin 3 => partialDeriv i q x)⟫_ℝ) =
      (∑ i : Fin 3, partialDeriv i (F i) x) - G x :=
    by rw [divTotal hu ha hq hc x (hdu x) (hda x)]; exact (add_sub_cancel_left _ _).symm
  have hh : ∀ i ∈ (Finset.univ : Finset (Fin 3)), Integrable (partialDeriv i (F i)) :=
    fun i _ => (hi i).1
  simp_rw [eq]
  rw [integral_sub (integrable_finsetSum _ hh) gi, integral_finsetSum _ hh]
  simp_rw [fun i => (hi i).2]
  simp [G]

lemma wtInt {φ : Space → ℝ} (hc : Continuous φ) (hk : HasCompactSupport φ)
    {f : Space → ℝ} (hf : Continuous f) : Integrable (fun x => φ x ^ 2 * f x) := by
  apply ((hc.pow 2).mul hf).integrable_of_hasCompactSupport
  refine hk.mono' fun x hx => subset_closure (s := Function.support φ) ?_
  intro hz
  exact hx (by simp [show φ x = 0 from hz])

-- Complete a square after one integration by parts. The loss is at most 4E per axis.
lemma one_axis {u : Space → Space} (hu : ContDiff ℝ ∞ u) (hi : Integrable (fun x => ‖u x‖ ^ 2))
    {φ : Space → ℝ} (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hb : ∀ i x, |partialDeriv i φ x| ≤ 1) (i : Fin 3) :
    (∫ x, φ x ^ 2 * (2 * ⟪u x, partialDeriv i (partialDeriv i u) x⟫_ℝ)) +
    (∫ x, φ x ^ 2 * ‖partialDeriv i u x‖ ^ 2) ≤ 4 * ∫ x, ‖u x‖ ^ 2 := by
  let A := fun x => (φ x)^2 • u x
  let B := partialDeriv i u
  have hA : ContDiff ℝ ∞ A := (hc.pow 2).smul hu
  have hB : ContDiff ℝ ∞ B := pd_smooth hu i
  have hA' := pd_smooth hA i
  have hB' := pd_smooth hB i
  have ka : HasCompactSupport A := by
    refine hk.mono' fun x hx => subset_closure (s := Function.support φ) ?_
    intro hz
    exact hx (by simp [A, show φ x = 0 from hz])
  have ka' : HasCompactSupport (partialDeriv i A) := by
    refine (ka.fderiv ℝ).mono' fun x hx => subset_closure (s := Function.support (fderiv ℝ A)) ?_
    intro hz
    exact hx (by simp [partialDeriv, show fderiv ℝ A x = 0 from hz])
  have hab := compact_inner hA.continuous hB.continuous ka
  have hab' := compact_inner hA.continuous hB'.continuous ka
  have ha'b := compact_inner hA'.continuous hB.continuous ka'
  have hparts : (∫ x, ⟪A x, partialDeriv i B x⟫_ℝ) =
      -(∫ x, ⟪partialDeriv i A x, B x⟫_ℝ) :=
    integral_bilinear_fderiv_right_eq_neg_left_of_integrable
      (B := innerSL ℝ) (v := axis i) (f := A) (g := B) ha'b hab' hab
      (fun x _ => hA.differentiable (by simp) x)
      (fun x _ => hB.differentiable (by simp) x)
  have heq : (fun x => φ x ^ 2 * (2 * ⟪u x, partialDeriv i (partialDeriv i u) x⟫_ℝ)) =
      (fun x => 2 * ⟪A x, partialDeriv i B x⟫_ℝ) := by
    funext x
    simp only [A, B, real_inner_smul_left]
    ring
  have hd (x) : partialDeriv i A x =
      (2 * φ x * partialDeriv i φ x) • u x + φ x ^ 2 • B x := by
    have hf := hc.differentiable (by simp) x
    have hg := hu.differentiable (by simp) x
    unfold partialDeriv A
    change (fderiv ℝ ((fun y => φ y ^ 2) • u) x) (axis i) = _
    rw [((hf.hasFDerivAt.pow 2).smul hg.hasFDerivAt).fderiv]
    simp [B, partialDeriv, add_comm]
  have hBi : Integrable (fun x => φ x ^ 2 * ‖partialDeriv i u x‖ ^ 2) :=
    wtInt hc.continuous hk (f := fun x => ‖partialDeriv i u x‖ ^ 2) (hB.continuous.norm.pow 2)
  rw [heq, integral_const_mul, hparts, mul_neg, ← neg_mul, ← integral_const_mul,
    ← integral_add (ha'b.const_mul _) hBi, ← integral_const_mul]
  apply integral_mono ((ha'b.const_mul _).add hBi) (hi.const_mul _)
  intro x
  change - (2 : ℝ) * ⟪partialDeriv i A x, B x⟫_ℝ + φ x ^ 2 * ‖B x‖ ^ 2 ≤ 4 * ‖u x‖ ^ 2
  rw [hd, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have aux : -(φ x * partialDeriv i φ x * ⟪u x, B x⟫_ℝ) ≤ |φ x| * (‖u x‖ * ‖B x‖) := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, abs_mul]
    exact mul_le_mul (by simpa using mul_le_mul_of_nonneg_left (hb i x) (abs_nonneg (φ x)))
      (abs_real_inner_le_norm _ _) (abs_nonneg _) (abs_nonneg _)
  nlinarith [sq_nonneg (|φ x| * ‖B x‖ - 2 * ‖u x‖), sq_abs (φ x),
    congrArg (fun r : ℝ => r * ‖B x‖ ^ 2) (sq_abs (φ x))]

lemma diss_est {u : Space → Space} (hu : ContDiff ℝ ∞ u) (hi : Integrable (fun x => ‖u x‖ ^ 2))
    {φ : Space → ℝ} (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hb : ∀ i x, |partialDeriv i φ x| ≤ 1) :
    (∫ x, φ x ^ 2 * (2 * ⟪u x, ∑ i : Fin 3, partialDeriv i (partialDeriv i u) x⟫_ℝ)) +
    (∑ i : Fin 3, ∫ x, φ x ^ 2 * ‖partialDeriv i u x‖ ^ 2) ≤ 12 * ∫ x, ‖u x‖ ^ 2 := by
  let L := fun (i : Fin 3) x => partialDeriv i (partialDeriv i u) x
  have hl (i) : Continuous (L i) := (pd_smooth (pd_smooth hu i) i).continuous
  have hf (i) : Integrable (fun x => φ x ^ 2 * (2 * ⟪u x, L i x⟫_ℝ)) :=
    wtInt hc.continuous hk (f := fun x => 2 * ⟪u x, L i x⟫_ℝ)
      (continuous_const.mul (hu.continuous.inner (hl i)))
  simp_rw [inner_sum, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hf i), ← Finset.sum_add_distrib]
  refine le_trans (Finset.sum_le_sum (fun i _ => one_axis hu hi hc hk hb i)) ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  linarith

-- Local energy inequality with the exact signed stretching term on the left.
lemma balance {u a b z : Space → Space} {q φ : Space → ℝ} (hν : 0 < ν)
    (hu : ContDiff ℝ ∞ u) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hq : ContDiff ℝ ∞ q) (hi : Integrable (fun x => ‖u x‖ ^ 2))
    (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hg : ∀ i x, |partialDeriv i φ x| ≤ 1)
    (hdu : ∀ x, ∑ i : Fin 3, partialDeriv i u x i = 0)
    (hda : ∀ x, ∑ i : Fin 3, partialDeriv i a x i = 0)
    (he : ∀ x, z x + fderiv ℝ u x (a x) + fderiv ℝ b x (u x) +
      (WithLp.toLp 2 fun i : Fin 3 => partialDeriv i q x) =
        ν • ∑ i : Fin 3, partialDeriv i (partialDeriv i u) x) :
    (∫ x, φ x ^ 2 * (2 * ⟪u x, z x⟫_ℝ)) +
    (∫ x, φ x ^ 2 * (2 * ⟪u x, fderiv ℝ b x (u x)⟫_ℝ)) +
    ν * (∑ i : Fin 3, ∫ x, φ x ^ 2 * ‖partialDeriv i u x‖ ^ 2) ≤
    12 * ν * (∫ x, ‖u x‖ ^ 2) +
    (∫ x, ∑ i : Fin 3, 2 * φ x * partialDeriv i φ x *
      (a x i * ‖u x‖ ^ 2 + 2 * q x * u x i)) := by
  let L := fun x => ∑ i : Fin 3, partialDeriv i (partialDeriv i u) x
  let J := fun x => fderiv ℝ b x (u x)
  let G := fun x => fderiv ℝ u x (a x) +
      (WithLp.toLp 2 fun i : Fin 3 => partialDeriv i q x)
  have cl : Continuous L :=
    continuous_finsetSum _ (fun i _ => (pd_smooth (pd_smooth hu i) i).continuous)
  have cj : Continuous J := (hb.continuous_fderiv (by simp)).clm_apply hu.continuous
  have cq : Continuous (fun x => (WithLp.toLp 2 (fun i : Fin 3 => partialDeriv i q x) : Space)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (pd_scalar hq i).continuous)
  have cg : Continuous G := ((hu.continuous_fderiv (by simp)).clm_apply ha.continuous).add cq
  let F := fun (g : Space → Space) (x : Space) => φ x ^ 2 * (2 * ⟪u x, g x⟫_ℝ)
  have ι (g) (h : Continuous g) : Integrable (F g) :=
    wtInt hc.continuous hk (f := fun x => 2 * ⟪u x, g x⟫_ℝ)
      (continuous_const.mul (hu.continuous.inner h))
  have heq : (∫ x, φ x ^ 2 * (2 * ⟪u x, z x⟫_ℝ)) =
      ν * (∫ x, F L x) - (∫ x, F G x) - (∫ x, F J x) := by
    have hLG : Integrable (fun x => ν * F L x - F G x) := ((ι L cl).const_mul ν).sub (ι G cg)
    rw [← integral_const_mul, ← integral_sub ((ι L cl).const_mul _) (ι G cg),
      ← integral_sub hLG (ι J cj)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have h : z x = ν • L x - G x - J x := by
      dsimp [L, G, J]
      rw [← he x]
      abel
    simp only [h, F, inner_sub_right, real_inner_smul_right]
    ring
  have hf : (∫ x, F G x) = _ := flux_cancel hu ha hq hc hk hdu hda
  have hl : (∫ x, F L x) + (∑ i : Fin 3, ∫ x, φ x ^ 2 * ‖partialDeriv i u x‖ ^ 2)
      ≤ 12 * ∫ x, ‖u x‖ ^ 2 := diss_est hu hi hc hk hg
  rw [heq, hf]
  change _ - (∫ x, F J x) + (∫ x, F J x) + _ ≤ _
  linarith only [mul_le_mul_of_nonneg_left hl hν.le]

lemma pd_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Space → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 3) :
    partialDeriv i (f - g) = partialDeriv i f - partialDeriv i g := by
  ext x
  rw [partialDeriv, fderiv_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

lemma timeDiff (hv : SmoothLeray ν T v) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : Space) :
    DifferentiableAt ℝ (fun s => v s x) t := by
  obtain ⟨_, hd, _⟩ := hv
  have h : (Icc 0 T ×ˢ (univ : Set Space)) ∈ 𝓝 (t, x) :=
    prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) univ_mem
  exact (((hd.contDiffAt h).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))).differentiableAt

lemma diffDiv (hv : SmoothLeray ν T v) (hw : SmoothLeray ν T w)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (x : Space) :
    (∑ i : Fin 3, partialDeriv i ((v - w) t) x i) = 0 := by
  have ha := sliceDiff hv (Ioo_subset_Icc_self ht)
  have hb := sliceDiff hw (Ioo_subset_Icc_self ht)
  obtain ⟨_, _, _, ev, _⟩ := hv
  obtain ⟨_, _, _, ew, _⟩ := hw
  simp only [Pi.sub_apply, pd_sub ha hb, PiLp.sub_apply, Finset.sum_sub_distrib,
    (ev t ht x).1, (ew t ht x).1, sub_self]

-- Subtract the two equations, retaining the advecting velocity v.
lemma diffEq (hv : SmoothLeray ν T v) (hw : SmoothLeray ν T w) :
    ∃ q : ℝ → Space → ℝ, ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (q t) ∧ ∀ x : Space,
        deriv (fun a => (v - w) a x) t + fderiv ℝ ((v - w) t) x (v t x) +
          fderiv ℝ (w t) x ((v - w) t x) +
          (WithLp.toLp 2 fun i : Fin 3 => partialDeriv i (q t) x) =
          ν • ∑ i : Fin 3, partialDeriv i (partialDeriv i ((v - w) t)) x := by
  obtain ⟨p, hv₁, hp, ev, _⟩ := id hv
  obtain ⟨r, hw₁, hr, ew, _⟩ := id hw
  refine ⟨p-r, fun t ht => ?_⟩
  have hp' : ContDiff ℝ ∞ (p t) :=
    hp.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x => ⟨ht, mem_univ x⟩)
  have hr' : ContDiff ℝ ∞ (r t) :=
    hr.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x => ⟨ht, mem_univ x⟩)
  refine ⟨hp'.sub hr', fun x => ?_⟩
  have ha := sliceDiff hv (Ioo_subset_Icc_self ht)
  have hb := sliceDiff hw (Ioo_subset_Icc_self ht)
  have d : deriv (fun a => (v - w) a x) t =
      deriv (fun a => v a x) t - deriv (fun a => w a x) t :=
    deriv_sub (timeDiff hv ht x) (timeDiff hw ht x)
  have L (i : Fin 3) :
      partialDeriv i (partialDeriv i ((v - w) t)) x =
      partialDeriv i (partialDeriv i (v t)) x - partialDeriv i (partialDeriv i (w t)) x := by
    rw [Pi.sub_apply, pd_sub ha hb, pd_sub (pd_smooth ha i) (pd_smooth hb i)]
    rfl
  have P : (WithLp.toLp 2 (fun i : Fin 3 => partialDeriv i ((p-r) t) x) : Space) =
      (WithLp.toLp 2 fun i : Fin 3 => partialDeriv i (p t) x) -
      (WithLp.toLp 2 fun i : Fin 3 => partialDeriv i (r t) x) := by
    ext i
    simp only [Pi.sub_apply, pd_sub hp' hr', PiLp.sub_apply]
  rw [d, P]
  simp_rw [L]
  rw [Finset.sum_sub_distrib, smul_sub, ← (ev t ht x).2, ← (ew t ht x).2,
    Pi.sub_apply, fderiv_sub (ha.differentiable (by simp) x) (hb.differentiable (by simp) x),
    sub_apply, Pi.sub_apply, map_sub]
  abel

-- A scalar comparison on a closed interval requires derivatives only in the interior.
lemma compare_weight {s r M : ℝ} (hsr : s < r) (X A P : ℝ → ℝ)
    (hx : ContinuousOn X (Icc s r)) (ha : ContinuousOn A (Icc s r))
    (hp : ContinuousOn P (Icc s r)) (h0 : X s = 0)
    (hd : ∀ t ∈ Ioo s r, ∃ d : ℝ, HasDerivAt X d t ∧ DifferentiableAt ℝ A t ∧
      DifferentiableAt ℝ P t ∧ deriv P t * X t + P t * d ≤ deriv A t * M) :
    P r * X r ≤ (A r - A s) * M := by
  let f := fun t => P t * X t - A t * M
  have hf : ContinuousOn f (Icc s r) := (hp.mul hx).sub (ha.mul continuousOn_const)
  have hdec (t) (ht : t ∈ Ioo s r) : DifferentiableAt ℝ f t ∧ deriv f t ≤ 0 := by
    obtain ⟨d, hx', ha', hp', h⟩ := hd t ht
    have hh : HasDerivAt f (deriv P t * X t + P t * d - deriv A t * M) t :=
      (hp'.hasDerivAt.mul hx').sub (ha'.hasDerivAt.mul_const M)
    exact ⟨hh.differentiableAt, hh.deriv.trans_le (sub_nonpos.mpr h)⟩
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope f hsr hf
    (fun t ht => (hdec t ht).1.differentiableWithinAt)
  have hle := (div_le_iff₀ (sub_pos.mpr hsr)).mp (he.ge.trans (hdec t ht).2)
  rw [zero_mul] at hle
  dsimp [f] at hle
  rw [h0] at hle
  linarith

lemma squeeze_obs {s r C M Z : ℝ} (hc : 0 < C) (hsr : s < r) (hm : 0 ≤ M)
    (ha : Z ≤ (1 / (2 * C)) * Real.sqrt (r - s))
    (hb : Real.sqrt (r - s) * M ≤ C * (Z * M)) : M = 0 := by
  have hpos : 0 < Real.sqrt (r - s) := Real.sqrt_pos.2 (sub_pos.mpr hsr)
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha hm) hc.le
  have he : C * (1 / (2 * C) * Real.sqrt (r - s) * M) = Real.sqrt (r - s) * M / 2 := by
    field_simp
  rw [he] at h1
  by_contra hn
  linarith [mul_pos hpos (lt_of_le_of_ne hm (Ne.symm hn))]

lemma weighted_step {X Y D P A : ℝ → ℝ} {s r M : ℝ}
    (hsr : s < r) (hX : ContinuousOn X (Icc s r)) (h0 : X s = 0)
    (hA : ContinuousOn A (Icc s r)) (hP : ContinuousOn P (Icc s r))
    (hp : ∀ t ∈ Icc s r, P t ∈ Icc (0 : ℝ) 1)
    (hp' : ∀ t ∈ Ioo s r, DifferentiableAt ℝ P t ∧
      deriv P t * X t ≤ P t * (Y t + ν / 2 * D t))
    (hm : 0 ≤ M)
    (he : ∀ t ∈ Ioo s r, DifferentiableAt ℝ A t ∧ 0 ≤ deriv A t ∧
      ∃ d : ℝ, HasDerivAt X d t ∧ d + Y t + ν / 2 * D t ≤ deriv A t * M) :
    P r * X r ≤ (A r - A s) * M := by
  apply compare_weight hsr X A P hX hA hP h0
  intro t ht
  obtain ⟨had, hap, d, hd, h⟩ := he t ht
  obtain ⟨hpd, hp1⟩ := hp' t ht
  obtain ⟨hp2, hp3⟩ := hp t (Ioo_subset_Icc_self ht)
  refine ⟨d, hd, had, hpd, ?_⟩
  have hmax := mul_le_of_le_one_left (mul_nonneg hap hm) hp3
  linarith only [hp1, hmax, mul_le_mul_of_nonneg_left h hp2]

-- Split the remaining dissipation equally between boundary flux and stretching.
lemma local_growth (hν : 0 < ν) (hv : SmoothLeray ν T v) (hw : SmoothLeray ν T w)
    {q : ℝ → Space → ℝ} (hq : ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (q t) ∧ ∀ x : Space,
        deriv (fun a => (v - w) a x) t + fderiv ℝ ((v - w) t) x (v t x) +
          fderiv ℝ (w t) x ((v - w) t x) +
          (WithLp.toLp 2 fun i : Fin 3 => partialDeriv i (q t) x) =
          ν • ∑ i : Fin 3, partialDeriv i (partialDeriv i ((v - w) t)) x)
    {A : ℝ → ℝ} (ha : ContinuousOn A (Icc 0 T) ∧
      (∀ s ∈ Ico 0 T, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioc s T,
        r - s < δ → A r - A s ≤ ε * Real.sqrt (r - s)) ∧
      ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ A t ∧ 0 ≤ deriv A t ∧
        ∀ φ : Space → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
          (∀ i x, |partialDeriv i φ x| ≤ 1) →
          12 * ν * (energy (v - w) t).toReal +
            (∫ x, ∑ i : Fin 3, 2 * φ x * partialDeriv i φ x *
              (v t x i * ‖(v - w) t x‖ ^ 2 + 2 * q t x * ((v - w) t x) i)) ≤
          ν / 2 * (∑ i : Fin 3, ∫ x, φ x ^ 2 * ‖partialDeriv i ((v - w) t) x‖ ^ 2) + deriv A t * (energy (v - w) t).toReal)
    {φ : Space → ℝ} (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hg : ∀ i x, |partialDeriv i φ x| ≤ 1)
    {s r M : ℝ} (hs : s ∈ Ico 0 T) (hr : r ∈ Ioc s T) (hsw : v s = w s)
    (hm : 0 ≤ M) (hu : ∀ t ∈ Icc s r, (energy (v - w) t).toReal ≤ M)
    {P : ℝ → ℝ} (hp : ContinuousOn P (Icc s r))
    (hp1 : ∀ t ∈ Icc s r, P t ∈ Icc (0 : ℝ) 1)
    (hp2 : ∀ t ∈ Ioo s r, DifferentiableAt ℝ P t ∧
      deriv P t * (∫ x, φ x ^ 2 * ‖(v - w) t x‖ ^ 2) ≤
        P t * ((∫ x, φ x ^ 2 * (2 * ⟪(v - w) t x, fderiv ℝ (w t) x ((v - w) t x)⟫_ℝ)) +
          ν / 2 * (∑ i : Fin 3, ∫ x, φ x ^ 2 * ‖partialDeriv i ((v - w) t) x‖ ^ 2))) :
    P r * (∫ x, φ x ^ 2 * ‖(v - w) r x‖ ^ 2) ≤ (A r - A s) * M := by
  have hsub : Icc s r ⊆ Icc 0 T := Icc_subset_Icc hs.1 hr.2
  have du : ContDiffOn ℝ ∞ (Function.uncurry (v - w)) (Icc 0 T ×ˢ (univ : Set Space)) := by
    obtain ⟨_, cv, _⟩ := id hv
    obtain ⟨_, cw, _⟩ := id hw
    exact cv.sub cw
  refine weighted_step (ν := ν) (X := fun t => (∫ x, φ x ^ 2 * ‖(v - w) t x‖ ^ 2))
    (Y := fun t => (∫ x, φ x ^ 2 * (2 * ⟪(v - w) t x, fderiv ℝ (w t) x ((v - w) t x)⟫_ℝ)))
    (D := fun t => (∑ i : Fin 3, ∫ x, φ x ^ 2 * ‖partialDeriv i ((v - w) t) x‖ ^ 2))
    hr.1 ((localCont du hc.continuous hk).mono hsub) ?_
    (ha.1.mono hsub) hp hp1 hp2 hm ?_
  · simp [hsw]
  intro t ht
  have ht' : t ∈ Ioo 0 T := ⟨hs.1.trans_lt ht.1, ht.2.trans_le hr.2⟩
  have ht'' := Ioo_subset_Icc_self ht'
  obtain ⟨ha', ha₀, hflux⟩ := ha.2.2 t ht'
  refine ⟨ha', ha₀, _, localDer du hc.continuous hk ht', ?_⟩
  have hdf : ContDiff ℝ ∞ ((v - w) t) := (sliceDiff hv ht'').sub (sliceDiff hw ht'')
  have hi := integralDiff hv hw ht''
  have hi' : Integrable (fun x => ‖(v - w) t x‖ ^ 2) := hi.1
  have he : (∫ x, ‖(v - w) t x‖ ^ 2) = (energy (v - w) t).toReal := hi.2
  have hdiv : ∀ x, (∑ i : Fin 3, partialDeriv i (v t) x i) = 0 := by
    obtain ⟨_, _, _, eq, _⟩ := id hv
    exact fun x => (eq t ht' x).1
  have h := balance (z := fun x => deriv (fun a => (v - w) a x) t)
    hν hdf (sliceDiff hv ht'') (sliceDiff hw ht'') (hq t ht').1
    hi' hc hk hg (diffDiv hv hw ht') hdiv (hq t ht').2
  rw [he] at h
  have hfm := hflux φ ⟨hc, hk, hg⟩
  linarith only [h, hfm, mul_le_mul_of_nonneg_left (hu t (Ioo_subset_Icc_self ht)) ha₀]

-- Use the supremum of E without assuming it is attained or that E is continuous.
lemma short_step (hν : 0 < ν) (hT : 0 < T) (hv : SmoothLeray ν T v) (hw : SmoothLeray ν T w)
    {q : ℝ → Space → ℝ} (hq : ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (q t) ∧ ∀ x : Space,
        deriv (fun a => (v - w) a x) t + fderiv ℝ ((v - w) t) x (v t x) +
          fderiv ℝ (w t) x ((v - w) t x) +
          (WithLp.toLp 2 fun i : Fin 3 => partialDeriv i (q t) x) =
          ν • ∑ i : Fin 3, partialDeriv i (partialDeriv i ((v - w) t)) x)
    {A : ℝ → ℝ} (ha : ContinuousOn A (Icc 0 T) ∧
      (∀ s ∈ Ico 0 T, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioc s T,
        r - s < δ → A r - A s ≤ ε * Real.sqrt (r - s)) ∧
      ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ A t ∧ 0 ≤ deriv A t ∧
        ∀ φ : Space → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
          (∀ i x, |partialDeriv i φ x| ≤ 1) →
          12 * ν * (energy (v - w) t).toReal +
            (∫ x, ∑ i : Fin 3, 2 * φ x * partialDeriv i φ x *
              (v t x i * ‖(v - w) t x‖ ^ 2 + 2 * q t x * ((v - w) t x) i)) ≤
          ν / 2 * (∑ i : Fin 3, ∫ x, φ x ^ 2 * ‖partialDeriv i ((v - w) t) x‖ ^ 2) + deriv A t * (energy (v - w) t).toReal)
    {s : ℝ} (hs : s ∈ Ico 0 T) (hsw : v s = w s)
    (hwgt : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ →
        ∃ r ∈ Ioc s T, r - s < δ ∧ ∃ (φ : Space → ℝ) (P : ℝ → ℝ),
          ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
          (∀ i x, |partialDeriv i φ x| ≤ 1) ∧
          ContinuousOn P (Icc s r) ∧
          (∀ t ∈ Icc s r, P t ∈ Icc (0 : ℝ) 1) ∧
          (∀ t ∈ Ioo s r, DifferentiableAt ℝ P t ∧
            deriv P t * (∫ x, φ x ^ 2 * ‖(v - w) t x‖ ^ 2) ≤
            P t * ((∫ x, φ x ^ 2 * (2 * ⟪(v - w) t x, fderiv ℝ (w t) x ((v - w) t x)⟫_ℝ)) +
              ν / 2 * (∑ i : Fin 3, ∫ x, φ x ^ 2 * ‖partialDeriv i ((v - w) t) x‖ ^ 2))) ∧
          ∀ t ∈ Icc s r, Real.sqrt (r - s) * (energy (v - w) t).toReal ≤
            C * (P r * (∫ x, φ x ^ 2 * ‖(v - w) r x‖ ^ 2))) :
    ∃ r ∈ Ioc s T, EqOn v w (Icc s r) := by
  obtain ⟨C, hC, obs⟩ := hwgt
  obtain ⟨δ, hδ, ha'⟩ := ha.2.1 s hs (1 / (2 * C)) (by positivity)
  obtain ⟨r, hr, hrd, φ, P, hc, hk, hg, hp, hp1, hp2, hobs⟩ := obs δ hδ
  let E := fun t => (energy (v - w) t).toReal
  let M := sSup (E '' Icc s r)
  have hsub : Icc s r ⊆ Icc 0 T := Icc_subset_Icc hs.1 hr.2
  have hne : (E '' Icc s r).Nonempty := (nonempty_Icc.mpr hr.1.le).image E
  have hm : 0 ≤ M := Real.sSup_nonneg (by
    rintro _ ⟨x, _, rfl⟩
    exact ENNReal.toReal_nonneg)
  have hu : ∀ t ∈ Icc s r, E t ≤ M := by
    obtain ⟨B, hB⟩ := diffBound hv hw hT
    have hb : BddAbove (E '' Icc s r) := by
      refine ⟨B, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact hB x (hsub hx)
    exact fun t ht => le_csSup hb (mem_image_of_mem E ht)
  have key := local_growth hν hv hw hq ha hc hk hg hs hr hsw hm hu hp hp1 hp2
  have hz : M = 0 := by
    apply squeeze_obs hC hr.1 hm (ha' r hr hrd)
    have hpos : 0 < Real.sqrt (r - s) := Real.sqrt_pos.mpr (sub_pos.mpr hr.1)
    apply (le_div_iff₀' hpos).mp
    refine csSup_le hne ?_
    rintro _ ⟨t, ht, rfl⟩
    exact (le_div_iff₀' hpos).mpr ((hobs t ht).trans (mul_le_mul_of_nonneg_left key hC.le))
  exact ⟨r, hr, fun t ht => eq_at_zero hv hw (hsub ht)
    (le_antisymm ((hu t ht).trans_eq hz) ENNReal.toReal_nonneg)⟩

-- Normalize the integrating factor at the left endpoint to keep it at most one.
lemma factor {s r : ℝ} {k : ℝ → ℝ} (hsr : s < r)
    (hk : ContinuousOn k (Icc s r)) (hn : ∀ t ∈ Icc s r, 0 ≤ k t) :
    let P := fun t => Real.exp (-(∫ a in s..t, k a))
    ContinuousOn P (Icc s r) ∧ (∀ t ∈ Icc s r, P t ∈ Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Ioo s r, HasDerivAt P (P t * -k t) t := by
  have hki := hk.integrableOn_compact (μ := volume) isCompact_Icc
  have hku : IntegrableOn k (uIcc s r) := by rwa [uIcc_of_le hsr.le]
  have hi := intervalIntegral.continuousOn_primitive_interval hku
  rw [uIcc_of_le hsr.le] at hi
  refine ⟨hi.neg.rexp, ?_, ?_⟩
  · intro t ht
    refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_)⟩
    exact intervalIntegral.integral_nonneg ht.1 fun a ha => hn a ⟨ha.1, ha.2.trans ht.2⟩
  intro t ht
  have hn' := Icc_mem_nhds ht.1 ht.2
  have hkt : ContinuousOn k (uIcc s t) := by
    rw [uIcc_of_le ht.1.le]
    exact hk.mono (Icc_subset_Icc le_rfl ht.2.le)
  have hkm : StronglyMeasurableAtFilter k (𝓝 t) volume :=
    ⟨Icc s r, hn', hki.aestronglyMeasurable⟩
  exact (intervalIntegral.integral_hasDerivAt_right
    (hkt.intervalIntegrable) hkm (hk.continuousAt hn')).neg.exp

lemma absorb_rate {s : ℝ} (h : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ →
        ∃ r ∈ Ioc s T, r - s < δ ∧ ∃ (φ : Space → ℝ) (k : ℝ → ℝ),
          ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
          (∀ i x, |partialDeriv i φ x| ≤ 1) ∧
          ContinuousOn k (Icc s r) ∧ (∀ t ∈ Icc s r, 0 ≤ k t) ∧
          (∀ t ∈ Ioo s r,
            0 ≤ k t * (∫ x, φ x ^ 2 * ‖(v - w) t x‖ ^ 2) +
              (∫ x, φ x ^ 2 * (2 * ⟪(v - w) t x, fderiv ℝ (w t) x ((v - w) t x)⟫_ℝ)) +
              ν / 2 * (∑ i : Fin 3, ∫ x, φ x ^ 2 * ‖partialDeriv i ((v - w) t) x‖ ^ 2)) ∧
          ∀ t ∈ Icc s r, Real.sqrt (r - s) * (energy (v - w) t).toReal ≤
            C * (Real.exp (-(∫ a in s..r, k a)) * (∫ x, φ x ^ 2 * ‖(v - w) r x‖ ^ 2))) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ →
        ∃ r ∈ Ioc s T, r - s < δ ∧ ∃ (φ : Space → ℝ) (P : ℝ → ℝ),
          ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
          (∀ i x, |partialDeriv i φ x| ≤ 1) ∧
          ContinuousOn P (Icc s r) ∧
          (∀ t ∈ Icc s r, P t ∈ Icc (0 : ℝ) 1) ∧
          (∀ t ∈ Ioo s r, DifferentiableAt ℝ P t ∧
            deriv P t * (∫ x, φ x ^ 2 * ‖(v - w) t x‖ ^ 2) ≤
            P t * ((∫ x, φ x ^ 2 * (2 * ⟪(v - w) t x, fderiv ℝ (w t) x ((v - w) t x)⟫_ℝ)) +
              ν / 2 * (∑ i : Fin 3, ∫ x, φ x ^ 2 * ‖partialDeriv i ((v - w) t) x‖ ^ 2))) ∧
          ∀ t ∈ Icc s r, Real.sqrt (r - s) * (energy (v - w) t).toReal ≤
            C * (P r * (∫ x, φ x ^ 2 * ‖(v - w) r x‖ ^ 2)) := by
  obtain ⟨C, hC, H⟩ := h
  refine ⟨C, hC, fun δ hδ => ?_⟩
  obtain ⟨r, hr, hδ', φ, k, hc, hk, hg, hkc, hn, hgain, hobs⟩ := H δ hδ
  obtain ⟨hpc, hpb, hpd⟩ := factor hr.1 hkc hn
  refine ⟨r, hr, hδ', φ, _, hc, hk, hg, hpc, hpb, ?_, hobs⟩
  intro t ht
  refine ⟨(hpd t ht).differentiableAt, ?_⟩
  rw [(hpd t ht).deriv]
  linarith only [mul_nonneg (hpb t (Ioo_subset_Icc_self ht)).1 (hgain t ht)]

theorem main : H1 → H2 → type_of% @OMA.S_mo_403930.main := by
  intro hf hg ν T hν hT v w hv hw h
  obtain ⟨q, hq⟩ := diffEq hv hw
  obtain ⟨A, ha⟩ := hf ν T hν hT v w hv hw q hq
  exact extendEq hv hw h fun s hs hsw =>
    short_step hν hT hv hw hq ha hs hsw (absorb_rate (hg ν T hν hT v w hv hw s hs))

end OMA.R_mo_403930_R1
