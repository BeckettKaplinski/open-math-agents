import OMAStatements.S_arxiv_2503_04255_c2

open OMA.S_arxiv_2503_04255_c2 MeasureTheory Filter
open scoped Topology ENNReal

namespace OMA.P_arxiv_2503_04255_c2

noncomputable abbrev L2R := Lp ℝ 2 (volume : Measure ℝ)

lemma tc_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S T : Submodule ℝ E} (h : S ≤ T) (hT : IsClosed (T : Set E)) :
    S.topologicalClosure ≤ T :=
  closure_minimal (show (S : Set E) ⊆ T from h) hT

/-! ### Section 1: Basic `toLp2`, inner product, scaling, and shift helpers -/

lemma toLp2_eq {f : ℝ → ℝ} (hf : MemLp f 2 (volume : Measure ℝ)) :
    toLp2 f = hf.toLp f := by
  classical
  unfold toLp2; exact dif_pos hf

lemma toLp2_coeFn {f : ℝ → ℝ} (hf : MemLp f 2 (volume : Measure ℝ)) :
    (toLp2 f : ℝ → ℝ) =ᵐ[volume] f := by
  rw [toLp2_eq hf]; exact hf.coeFn_toLp

lemma toLp2_congr_ae {f g : ℝ → ℝ} (hf : MemLp f 2 (volume : Measure ℝ))
    (hfg : f =ᵐ[volume] g) : toLp2 f = toLp2 g := by
  have hg : MemLp g 2 (volume : Measure ℝ) := hf.ae_eq hfg
  rw [toLp2_eq hf, toLp2_eq hg]
  exact MemLp.toLp_congr hf hg hfg

lemma toLp2_zero : toLp2 (fun _ : ℝ => (0 : ℝ)) = 0 := by
  have hz : MemLp (fun _ : ℝ => (0 : ℝ)) 2 (volume : Measure ℝ) := MemLp.zero
  exact Lp.ext (by
    filter_upwards [toLp2_coeFn hz, Lp.coeFn_zero ℝ 2 volume] with x h1 h2
    rw [h1, h2]; rfl)

lemma toLp2_add {f g : ℝ → ℝ} (hf : MemLp f 2 (volume : Measure ℝ))
    (hg : MemLp g 2 (volume : Measure ℝ)) :
    toLp2 (fun x => f x + g x) = toLp2 f + toLp2 g :=
  Lp.ext (by
    filter_upwards [toLp2_coeFn (hf.add hg), Lp.coeFn_add (toLp2 f) (toLp2 g),
      toLp2_coeFn hf, toLp2_coeFn hg] with x h1 h2 h3 h4
    change (toLp2 (f + g) : ℝ → ℝ) x = _
    rw [h1, h2, Pi.add_apply, Pi.add_apply, h3, h4])

lemma toLp2_smul (c : ℝ) {f : ℝ → ℝ} (hf : MemLp f 2 (volume : Measure ℝ)) :
    toLp2 (fun x => c * f x) = c • toLp2 f := by
  rw [toLp2_eq (hf.const_mul c), toLp2_eq hf]
  exact MemLp.toLp_const_smul c hf

lemma toLp2_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) 2 (volume : Measure ℝ)) :
    toLp2 (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, toLp2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hz : MemLp (fun _ : ℝ => (0 : ℝ)) 2 (volume : Measure ℝ) := MemLp.zero
    rw [toLp2_eq hz]
    exact Lp.ext (by filter_upwards [hz.coeFn_toLp, Lp.coeFn_zero ℝ 2 volume] with x hx1 hx2; rw [hx1, hx2]; rfl)
  | insert a s ha ih =>
    have hfa : MemLp (f a) 2 volume := hf a (Finset.mem_insert_self a s)
    have hfs : MemLp (fun x => ∑ i ∈ s, f i x) 2 volume :=
      memLp_finsetSum s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hcon : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hcon, toLp2_add hfa hfs, Finset.sum_insert ha, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma toLp2_of_Lp (f : L2R) : toLp2 (f : ℝ → ℝ) = f := by
  have hf : MemLp (f : ℝ → ℝ) 2 volume := Lp.memLp f
  rw [toLp2_eq hf]
  exact Lp.ext (hf.coeFn_toLp)

lemma integrable_mul_of_memLp {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume : Measure ℝ)) (hg : MemLp g 2 (volume : Measure ℝ)) :
    Integrable (fun x : ℝ => f x * g x) volume :=
  hf.integrable_mul hg

lemma inner_eq_integral_mul (f g : L2R) :
    @inner ℝ _ _ f g = ∫ x : ℝ, f x * g x := by
  rw [L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp [mul_comm])

lemma inner_toLp2 {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume : Measure ℝ)) (hg : MemLp g 2 (volume : Measure ℝ)) :
    @inner ℝ _ _ (toLp2 f) (toLp2 g) = ∫ x : ℝ, f x * g x := by
  rw [inner_eq_integral_mul]
  refine integral_congr_ae ?_
  filter_upwards [toLp2_coeFn hf, toLp2_coeFn hg] with x hfx hgx
  rw [hfx, hgx]

lemma norm_sq_eq_integral_sq (f : L2R) : ‖f‖ ^ 2 = ∫ x : ℝ, f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

lemma norm_toLp2_sq {f : ℝ → ℝ} (hf : MemLp f 2 (volume : Measure ℝ)) :
    ‖toLp2 f‖ ^ 2 = ∫ x : ℝ, f x ^ 2 := by
  rw [norm_sq_eq_integral_sq]
  refine integral_congr_ae ?_
  filter_upwards [toLp2_coeFn hf] with x hx
  rw [hx]

lemma abs_integral_mul_le_norm (f g : L2R) :
    |∫ x : ℝ, f x * g x| ≤ ‖f‖ * ‖g‖ := by
  rw [← inner_eq_integral_mul]
  exact abs_real_inner_le_norm f g

lemma memLp_shift {f : ℝ → ℝ} (hf : MemLp f 2 (volume : Measure ℝ)) (c : ℝ) :
    MemLp (fun x : ℝ => f (x - c)) 2 (volume : Measure ℝ) := by
  have h := hf.comp_measurePreserving (measurePreserving_add_right volume (-c))
  exact h.ae_eq (Eventually.of_forall fun x => by simp [sub_eq_add_neg])

lemma memLp_scale {f : ℝ → ℝ} (hf : MemLp f 2 (volume : Measure ℝ)) {a : ℝ} (ha : a ≠ 0) :
    MemLp (fun x : ℝ => f (a * x)) 2 (volume : Measure ℝ) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ => f (a * x)) volume :=
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul volume ha)
  refine ⟨hmeas, ?_⟩
  have hsq : ∫⁻ x : ℝ, ‖f (a * x)‖ₑ ^ (2 : ℝ) ∂volume =
      ENNReal.ofReal (|a⁻¹|) * ∫⁻ x : ℝ, ‖f x‖ₑ ^ (2 : ℝ) ∂volume := by
    have hmap := Real.map_volume_mul_left ha
    have hm : AEMeasurable (fun y : ℝ => ‖f y‖ₑ ^ (2 : ℝ)) (Measure.map (a * ·) volume) := by
      rw [hmap]
      exact (hf.aestronglyMeasurable.enorm.pow_const (2 : ℝ)).smul_measure _
    have h1 := lintegral_map' hm (measurable_const_mul a).aemeasurable
    rw [hmap, lintegral_smul_measure] at h1
    simpa [smul_eq_mul] using h1.symm
  have hfin : ∫⁻ x : ℝ, ‖f x‖ₑ ^ (2 : ℝ) ∂volume < ⊤ := by
    have := hf.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at this
    simp only [ENNReal.toReal_ofNat, one_div] at this
    by_contra htop
    push Not at htop
    rw [eq_top_iff.mpr htop, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)] at this
    exact lt_irrefl ⊤ this
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [hsq]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin).ne

lemma norm_scale_sq {f : ℝ → ℝ} (hf : MemLp f 2 (volume : Measure ℝ)) {a : ℝ} (ha : a ≠ 0) :
    ‖toLp2 (fun x : ℝ => f (a * x))‖ ^ 2 = |a|⁻¹ * ‖toLp2 f‖ ^ 2 := by
  rw [norm_toLp2_sq (memLp_scale hf ha), norm_toLp2_sq hf]
  have hsm := Measure.integral_comp_smul volume (fun y : ℝ => f y ^ 2) a
  simpa [smul_eq_mul, Module.finrank_self, pow_one, abs_inv] using hsm

lemma norm_shift_eq {f : ℝ → ℝ} (hf : MemLp f 2 (volume : Measure ℝ)) (c : ℝ) :
    ‖toLp2 (fun x : ℝ => f (x - c))‖ = ‖toLp2 f‖ := by
  have hsq : ‖toLp2 (fun x : ℝ => f (x - c))‖ ^ 2 = ‖toLp2 f‖ ^ 2 := by
    rw [norm_toLp2_sq (memLp_shift hf c), norm_toLp2_sq hf]
    simpa [sub_eq_add_neg] using integral_add_right_eq_self (fun y : ℝ => f y ^ 2) (-c)
  nlinarith [norm_nonneg (toLp2 (fun x : ℝ => f (x - c))), norm_nonneg (toLp2 f)]

lemma dilate_memLp {f : ℝ → ℝ} (hf : MemLp f 2 (volume : Measure ℝ)) (j k : ℤ) :
    MemLp (dilate j k f) 2 (volume : Measure ℝ) := by
  have h2j : (2 : ℝ) ^ j ≠ 0 := (zpow_pos (by norm_num : (0 : ℝ) < 2) j).ne'
  have h1 : MemLp (fun x : ℝ => f (x - (k : ℝ))) 2 volume := memLp_shift hf k
  have h2 : MemLp (fun x : ℝ => f ((2 : ℝ) ^ j * x - (k : ℝ))) 2 volume :=
    memLp_scale h1 h2j
  exact h2.const_mul _

lemma integral_dilate_mul_same {f g : ℝ → ℝ}
    (_hf : MemLp f 2 volume) (_hg : MemLp g 2 volume) (j k k' : ℤ) :
    ∫ x : ℝ, dilate j k f x * dilate j k' g x =
      ∫ x : ℝ, dilate 0 k f x * dilate 0 k' g x := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos (by norm_num : (0 : ℝ) < 2) j
  have hpow : (2 : ℝ) ^ ((j : ℝ) / 2) * (2 : ℝ) ^ ((j : ℝ) / 2) = (2 : ℝ) ^ j := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_halves, Real.rpow_intCast]
  have hsm := Measure.integral_comp_smul volume
    (fun y : ℝ => f (y - (k : ℝ)) * g (y - (k' : ℝ))) ((2 : ℝ) ^ j)
  simp only [smul_eq_mul, Module.finrank_self, pow_one, abs_inv, abs_of_pos h2pos] at hsm
  have hL : (∫ x : ℝ, dilate j k f x * dilate j k' g x) =
      (2 : ℝ) ^ j * ∫ x : ℝ, f ((2 : ℝ) ^ j * x - (k : ℝ)) * g ((2 : ℝ) ^ j * x - (k' : ℝ)) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      simp only [dilate]
      calc (2 : ℝ) ^ ((j : ℝ) / 2) * f ((2 : ℝ) ^ j * x - k) *
              ((2 : ℝ) ^ ((j : ℝ) / 2) * g ((2 : ℝ) ^ j * x - k'))
          = ((2 : ℝ) ^ ((j : ℝ) / 2) * (2 : ℝ) ^ ((j : ℝ) / 2)) *
              (f ((2 : ℝ) ^ j * x - k) * g ((2 : ℝ) ^ j * x - k')) := by ring
        _ = _ := by rw [hpow])
  rw [hL, hsm, ← mul_assoc, mul_inv_cancel₀ h2pos.ne', one_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp [dilate])

lemma dilate_eq_shift_scale (j k : ℤ) (f : ℝ → ℝ) (x : ℝ) :
    dilate j k f x = (2 : ℝ) ^ ((j : ℝ) / 2) * f ((2 : ℝ) ^ j * x - (k : ℝ)) := rfl

/-- Bounded linear dilation operator `f ↦ (x ↦ f (a * x))` on `L²(ℝ)`. -/
noncomputable def scaleCLM (a : ℝ) (ha : a ≠ 0) : L2R →L[ℝ] L2R :=
  LinearMap.mkContinuous
    { toFun := fun f => toLp2 (fun x => f (a * x))
      map_add' := fun f g => by
        have hfg : (fun x : ℝ => (f + g : L2R) (a * x)) =ᵐ[volume]
            (fun x : ℝ => f (a * x) + g (a * x)) := by
          have h := (Measure.quasiMeasurePreserving_smul volume ha).ae (Lp.coeFn_add f g)
          filter_upwards [h] with x hx; exact hx
        rw [toLp2_congr_ae (memLp_scale (Lp.memLp (f + g)) ha) hfg,
            toLp2_add (memLp_scale (Lp.memLp f) ha) (memLp_scale (Lp.memLp g) ha)]
      map_smul' := fun c f => by
        have hcf : (fun x : ℝ => (c • f : L2R) (a * x)) =ᵐ[volume]
            (fun x : ℝ => c * f (a * x)) := by
          have h := (Measure.quasiMeasurePreserving_smul volume ha).ae (Lp.coeFn_smul c f)
          filter_upwards [h] with x hx; exact hx
        simp only [RingHom.id_apply]
        rw [toLp2_congr_ae (memLp_scale (Lp.memLp (c • f)) ha) hcf,
            toLp2_smul c (memLp_scale (Lp.memLp f) ha)] }
    (Real.sqrt (|a|⁻¹))
    (fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hsq := norm_scale_sq (Lp.memLp f) ha
      rw [toLp2_of_Lp] at hsq
      have hr : (Real.sqrt (|a|⁻¹) * ‖f‖) ^ 2 = |a|⁻¹ * ‖f‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith [norm_nonneg (toLp2 (fun x : ℝ => f (a * x))),
                 mul_nonneg (Real.sqrt_nonneg (|a|⁻¹)) (norm_nonneg f)])

lemma scaleCLM_toLp2 {a : ℝ} (ha : a ≠ 0) {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    scaleCLM a ha (toLp2 f) = toLp2 (fun x => f (a * x)) := by
  change toLp2 (fun x => (toLp2 f : ℝ → ℝ) (a * x)) = toLp2 (fun x => f (a * x))
  exact toLp2_congr_ae (memLp_scale (Lp.memLp (toLp2 f)) ha)
    ((Measure.quasiMeasurePreserving_smul volume ha).ae (toLp2_coeFn hf))

lemma scaleCLM_inv_comp {a : ℝ} (ha : a ≠ 0) (f : L2R) :
    scaleCLM a⁻¹ (inv_ne_zero ha) (scaleCLM a ha f) = f := by
  have h1 : (fun x : ℝ => (scaleCLM a ha f : ℝ → ℝ) (a⁻¹ * x)) =ᵐ[volume]
      (fun x : ℝ => f (a * (a⁻¹ * x))) :=
    (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero ha)).ae
      (toLp2_coeFn (memLp_scale (Lp.memLp f) ha))
  change toLp2 (fun x => (scaleCLM a ha f : ℝ → ℝ) (a⁻¹ * x)) = f
  rw [toLp2_congr_ae (memLp_scale (Lp.memLp _) (inv_ne_zero ha)) h1]
  have h2 : (fun x : ℝ => f (a * (a⁻¹ * x))) = fun x : ℝ => f x := by
    funext x; rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  rw [h2, toLp2_of_Lp]

/-- Bounded linear shift operator `f ↦ (x ↦ f (x - c))` on `L²(ℝ)`. -/
noncomputable def shiftCLM (c : ℝ) : L2R →L[ℝ] L2R :=
  LinearMap.mkContinuous
    { toFun := fun f => toLp2 (fun x => f (x - c))
      map_add' := fun f g => by
        have hfg : (fun x : ℝ => (f + g : L2R) (x - c)) =ᵐ[volume]
            (fun x : ℝ => f (x - c) + g (x - c)) := by
          have h := (measurePreserving_add_right volume (-c)).quasiMeasurePreserving.ae (Lp.coeFn_add f g)
          filter_upwards [h] with x hx; simpa [sub_eq_add_neg] using hx
        rw [toLp2_congr_ae (memLp_shift (Lp.memLp (f + g)) c) hfg,
            toLp2_add (memLp_shift (Lp.memLp f) c) (memLp_shift (Lp.memLp g) c)]
      map_smul' := fun r f => by
        have hrf : (fun x : ℝ => (r • f : L2R) (x - c)) =ᵐ[volume]
            (fun x : ℝ => r * f (x - c)) := by
          have h := (measurePreserving_add_right volume (-c)).quasiMeasurePreserving.ae (Lp.coeFn_smul r f)
          filter_upwards [h] with x hx; simpa [sub_eq_add_neg] using hx
        simp only [RingHom.id_apply]
        rw [toLp2_congr_ae (memLp_shift (Lp.memLp (r • f)) c) hrf,
            toLp2_smul r (memLp_shift (Lp.memLp f) c)] }
    1
    (fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      rw [norm_shift_eq (Lp.memLp f) c, toLp2_of_Lp])

lemma shiftCLM_toLp2 (c : ℝ) {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    shiftCLM c (toLp2 f) = toLp2 (fun x => f (x - c)) := by
  change toLp2 (fun x => (toLp2 f : ℝ → ℝ) (x - c)) = toLp2 (fun x => f (x - c))
  have h := (measurePreserving_add_right volume (-c)).quasiMeasurePreserving.ae (toLp2_coeFn hf)
  exact toLp2_congr_ae (memLp_shift (Lp.memLp (toLp2 f)) c)
    (by filter_upwards [h] with x hx; simpa [sub_eq_add_neg] using hx)

lemma shiftCLM_neg_comp (c : ℝ) (f : L2R) : shiftCLM (-c) (shiftCLM c f) = f := by
  have h := (measurePreserving_add_right volume c).quasiMeasurePreserving.ae
    (toLp2_coeFn (memLp_shift (Lp.memLp f) c))
  change toLp2 (fun x => (toLp2 (fun y => f (y - c)) : ℝ → ℝ) (x - (-c))) = f
  rw [toLp2_congr_ae (g := (f : ℝ → ℝ)) (memLp_shift (Lp.memLp _) (-c))
    (by filter_upwards [h] with x hx
        have hxc : x - -c = x + c := by ring
        rw [hxc, hx, add_sub_cancel_right])]
  exact toLp2_of_Lp f

/-! ### Section 2: Parts (0), (1), (2) — Hadamard, Continuity, Remark 3.3 -/

lemma part0 (f g r u : Fin 2 → L2R) :
    starPair (separable (fun i => f i) (fun i => g i))
        (separable (fun i => r i) (fun i => u i)) =
      (starPair (fun i => f i) (fun i => r i)).hadamard
        (starPair (fun i => g i) (fun i => u i)) := by
  ext i j
  simp only [starPair, separable, Matrix.hadamard_apply]
  have h := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun x : ℝ => f i x * r j x) (fun y : ℝ => g i y * u j y)
  have hprod : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
  rw [hprod]
  simpa only [show ∀ z : ℝ × ℝ, f i z.1 * g i z.2 * (r j z.1 * u j z.2) =
    (f i z.1 * r j z.1) * (g i z.2 * u j z.2) by intro z; ring] using h

lemma part1 (f g : Fin 2 → L2R) (j : Fin 2) :
    ∑ i : Fin 2, |starPair (fun a => f a) (fun b => g b) i j| ≤
      4 * Real.sqrt (∑ i : Fin 2, ‖f i‖ ^ 2) * Real.sqrt (∑ i : Fin 2, ‖g i‖ ^ 2) := by
  have hf_le : ∀ i : Fin 2, ‖f i‖ ≤ Real.sqrt (∑ a : Fin 2, ‖f a‖ ^ 2) := by
    intro i
    have h1 : ‖f i‖ ^ 2 ≤ ∑ a : Fin 2, ‖f a‖ ^ 2 :=
      Finset.single_le_sum (f := fun a : Fin 2 => ‖f a‖ ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ i)
    exact Real.le_sqrt_of_sq_le h1
  have hg_le : ‖g j‖ ≤ Real.sqrt (∑ a : Fin 2, ‖g a‖ ^ 2) := by
    have h1 : ‖g j‖ ^ 2 ≤ ∑ a : Fin 2, ‖g a‖ ^ 2 :=
      Finset.single_le_sum (f := fun a : Fin 2 => ‖g a‖ ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ j)
    exact Real.le_sqrt_of_sq_le h1
  have hstep : ∑ i : Fin 2, |starPair (fun a => f a) (fun b => g b) i j| ≤
      (∑ i : Fin 2, ‖f i‖) * ‖g j‖ := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => abs_integral_mul_le_norm (f i) (g j)
  have hf_sum : ∑ i : Fin 2, ‖f i‖ ≤ 2 * Real.sqrt (∑ a : Fin 2, ‖f a‖ ^ 2) := by
    rw [Fin.sum_univ_two]
    linarith [hf_le 0, hf_le 1]
  have hnn : 0 ≤ Real.sqrt (∑ a : Fin 2, ‖f a‖ ^ 2) := Real.sqrt_nonneg _
  calc ∑ i : Fin 2, |starPair (fun a => f a) (fun b => g b) i j|
      ≤ (∑ i : Fin 2, ‖f i‖) * ‖g j‖ := hstep
    _ ≤ (2 * Real.sqrt (∑ a : Fin 2, ‖f a‖ ^ 2)) * Real.sqrt (∑ a : Fin 2, ‖g a‖ ^ 2) :=
        mul_le_mul hf_sum hg_le (norm_nonneg _) (by positivity)
    _ ≤ 4 * Real.sqrt (∑ a : Fin 2, ‖f a‖ ^ 2) * Real.sqrt (∑ a : Fin 2, ‖g a‖ ^ 2) := by
        nlinarith [Real.sqrt_nonneg (∑ a : Fin 2, ‖g a‖ ^ 2)]

lemma part2 (m : ℕ) (f g : Fin m → L2R) (A : Matrix (Fin m) (Fin m) ℝ) :
    starPairM (fun i => f i) (fun j => g j) =
      Matrix.transpose (starPairM (fun i => g i) (fun j => f j)) ∧
    starPairM (fun i => f i) (matApply A (fun j => g j)) =
      starPairM (fun i => f i) (fun j => g j) * Matrix.transpose A := by
  constructor
  · ext i j
    simp only [starPairM, Matrix.transpose_apply]
    exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  · ext i j
    simp only [starPairM, matApply, Matrix.mul_apply, Matrix.transpose_apply]
    have h1 : (fun x : ℝ => f i x * ∑ k : Fin m, A j k * g k x) =
        fun x : ℝ => ∑ k : Fin m, A j k * (f i x * g k x) := by
      funext x; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [h1, integral_finsetSum _ fun k _ => (integrable_mul_of_memLp (Lp.memLp (f i)) (Lp.memLp (g k))).const_mul _]
    exact Finset.sum_congr rfl fun k _ => by rw [integral_const_mul]; ring

/-! ### Section 3: Part (3) — Proposition 3.4 (General `m ≥ 2` and VMRA) -/

lemma mraV_mono_le {φ ψ : ℝ → ℝ} (hMRA : IsScalarMRA φ ψ) {j₁ j₂ : ℤ} (h : j₁ ≤ j₂) :
    mraV φ j₁ ≤ mraV φ j₂ := by
  have hd : ∃ d : ℕ, j₂ = j₁ + d := ⟨(j₂ - j₁).toNat, by omega⟩
  rcases hd with ⟨d, rfl⟩
  induction d with
  | zero => simp
  | succ d ih =>
    exact (ih (by omega)).trans (by
      have := hMRA.mra_mono (j₁ + d)
      simpa [add_assoc] using this)

lemma mraV_scale {φ ψ : ℝ → ℝ} (hMRA : IsScalarMRA φ ψ) (s j : ℤ) :
    ∀ h : L2R, h ∈ mraV φ j ↔ scaleCLM ((2 : ℝ) ^ s) (zpow_pos (by norm_num) s).ne' h ∈ mraV φ (j + s) := by
  have h2s : (2 : ℝ) ^ s ≠ 0 := (zpow_pos (by norm_num : (0 : ℝ) < 2) s).ne'
  have hdir : ∀ (a t : ℤ), ∀ h ∈ mraV φ t,
      scaleCLM ((2 : ℝ) ^ a) (zpow_pos (by norm_num) a).ne' h ∈ mraV φ (t + a) := by
    intro a t h hh
    have h2a : (2 : ℝ) ^ a ≠ 0 := (zpow_pos (by norm_num : (0 : ℝ) < 2) a).ne'
    let S := (mraV φ (t + a)).comap (scaleCLM ((2 : ℝ) ^ a) h2a).toLinearMap
    have hS_closed : IsClosed (S : Set L2R) :=
      (Submodule.isClosed_topologicalClosure _).preimage (scaleCLM ((2 : ℝ) ^ a) h2a).continuous
    have hsub : Submodule.span ℝ (Set.range fun k : ℤ => toLp2 (dilate t k φ)) ≤ S := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      show scaleCLM ((2 : ℝ) ^ a) h2a (toLp2 (dilate t k φ)) ∈ mraV φ (t + a)
      rw [scaleCLM_toLp2 h2a (dilate_memLp hMRA.memLp_phi t k)]
      have heq : (fun x : ℝ => dilate t k φ ((2 : ℝ) ^ a * x)) =
          fun x : ℝ => (2 : ℝ) ^ (-(a : ℝ) / 2) * dilate (t + a) k φ x := by
        funext x; simp only [dilate]
        have h1 : (2 : ℝ) ^ (t : ℤ) * ((2 : ℝ) ^ a * x) = (2 : ℝ) ^ (t + a) * x := by
          rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        have h2 : (2 : ℝ) ^ (-(a : ℝ) / 2) * (2 : ℝ) ^ (((t + a : ℤ) : ℝ) / 2) =
            (2 : ℝ) ^ ((t : ℝ) / 2) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; push_cast; ring
        rw [h1, ← mul_assoc, h2]
      rw [heq, toLp2_smul _ (dilate_memLp hMRA.memLp_phi (t + a) k)]
      exact (mraV φ (t + a)).smul_mem _ (Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨k, rfl⟩))
    exact tc_le hsub hS_closed hh
  intro h
  constructor
  · exact hdir s j h
  · intro hh
    have hback := hdir (-s) (j + s) _ hh
    have hinv : scaleCLM ((2 : ℝ) ^ (-s)) (zpow_pos (by norm_num) (-s)).ne'
        (scaleCLM ((2 : ℝ) ^ s) h2s h) = h := by
      have hz : (2 : ℝ) ^ (-s) = ((2 : ℝ) ^ s)⁻¹ := zpow_neg (2 : ℝ) s
      simp only [hz]
      exact scaleCLM_inv_comp h2s h
    rw [hinv] at hback
    rwa [add_neg_cancel_right] at hback

lemma mraV_shift {φ ψ : ℝ → ℝ} (hMRA : IsScalarMRA φ ψ) (j k : ℤ) :
    ∀ h : L2R, h ∈ mraV φ j ↔ shiftCLM ((k : ℝ) * (2 : ℝ) ^ (-j)) h ∈ mraV φ j := by
  have hdir : ∀ (r : ℤ), ∀ h ∈ mraV φ j, shiftCLM ((r : ℝ) * (2 : ℝ) ^ (-j)) h ∈ mraV φ j := by
    intro r h hh
    let S := (mraV φ j).comap (shiftCLM ((r : ℝ) * (2 : ℝ) ^ (-j))).toLinearMap
    have hS_closed : IsClosed (S : Set L2R) :=
      (Submodule.isClosed_topologicalClosure _).preimage (shiftCLM _).continuous
    have hsub : Submodule.span ℝ (Set.range fun l : ℤ => toLp2 (dilate j l φ)) ≤ S := by
      rw [Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      show shiftCLM ((r : ℝ) * (2 : ℝ) ^ (-j)) (toLp2 (dilate j l φ)) ∈ mraV φ j
      rw [shiftCLM_toLp2 _ (dilate_memLp hMRA.memLp_phi j l)]
      have heq : (fun x : ℝ => dilate j l φ (x - (r : ℝ) * (2 : ℝ) ^ (-j))) =
          dilate j (l + r) φ := by
        funext x; simp only [dilate]; congr 2
        have h1 : (2 : ℝ) ^ j * (2 : ℝ) ^ (-j) = 1 := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
        push_cast
        calc (2 : ℝ) ^ j * (x - (r : ℝ) * (2 : ℝ) ^ (-j)) - (l : ℝ)
            = (2 : ℝ) ^ j * x - (r : ℝ) * ((2 : ℝ) ^ j * (2 : ℝ) ^ (-j)) - (l : ℝ) := by ring
          _ = (2 : ℝ) ^ j * x - ((l : ℝ) + (r : ℝ)) := by rw [h1]; ring
      rw [heq]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨l + r, rfl⟩)
    exact tc_le hsub hS_closed hh
  intro h
  constructor
  · exact hdir k h
  · intro hh
    have hback := hdir (-k) _ hh
    have hneg : ((-k : ℤ) : ℝ) * (2 : ℝ) ^ (-j) = -((k : ℝ) * (2 : ℝ) ^ (-j)) := by push_cast; ring
    rw [hneg, shiftCLM_neg_comp] at hback
    exact hback

lemma mraV_add_eq_sup {φ ψ : ℝ → ℝ} (hMRA : IsScalarMRA φ ψ) (j : ℤ) (d : ℕ) :
    mraV φ (j + d) =
      (mraV φ j ⊔ ⨆ i : Fin d, mraW ψ (j + (i.val : ℤ))).topologicalClosure := by
  induction d with
  | zero =>
    simp only [Nat.cast_zero, add_zero, iSup_of_empty, sup_bot_eq]
    exact le_antisymm (Submodule.le_topologicalClosure _)
      (tc_le le_rfl (Submodule.isClosed_topologicalClosure _))
  | succ d ih =>
    have hsp := hMRA.mra_split (j + d)
    have hstep : mraV φ (j + ((d + 1 : ℕ) : ℤ)) = (mraV φ (j + d) ⊔ mraW ψ (j + d)).topologicalClosure := by
      rw [show j + ((d + 1 : ℕ) : ℤ) = j + d + 1 by push_cast; ring]
      exact hsp.symm
    rw [hstep, ih]
    apply le_antisymm
    · exact tc_le (sup_le
        (tc_le (sup_le
          (le_trans le_sup_left (Submodule.le_topologicalClosure _))
          (iSup_le fun i => le_trans (le_trans
            (le_iSup (fun t : Fin (d + 1) => mraW ψ (j + (t.val : ℤ))) ⟨i.val, by omega⟩)
            le_sup_right) (Submodule.le_topologicalClosure _)))
          (Submodule.isClosed_topologicalClosure _))
        (le_trans (le_trans (le_iSup (fun t : Fin (d + 1) => mraW ψ (j + (t.val : ℤ)))
          ⟨d, by omega⟩) le_sup_right) (Submodule.le_topologicalClosure _)))
        (Submodule.isClosed_topologicalClosure _)
    · refine tc_le (sup_le ?_ (iSup_le fun i => ?_))
        (Submodule.isClosed_topologicalClosure _)
      · exact le_trans (le_trans le_sup_left (Submodule.le_topologicalClosure _))
          (le_trans le_sup_left (Submodule.le_topologicalClosure _))
      · by_cases hi : i.val < d
        · have h1 : mraW ψ (j + (i.val : ℤ)) ≤
              (mraV φ j ⊔ ⨆ t : Fin d, mraW ψ (j + (t.val : ℤ))).topologicalClosure :=
            le_trans (le_trans (le_iSup (fun t : Fin d => mraW ψ (j + (t.val : ℤ))) ⟨i.val, hi⟩)
              le_sup_right) (Submodule.le_topologicalClosure _)
          exact le_trans h1 (le_trans le_sup_left (Submodule.le_topologicalClosure _))
        · have heq : i.val = d := by omega
          rw [heq]
          exact le_trans le_sup_right (Submodule.le_topologicalClosure _)

lemma vmraV_eq_pi {m : ℕ} (hm : 2 ≤ m) {φ ψ : ℝ → ℝ} (hMRA : IsScalarMRA φ ψ) (j : ℤ) :
    vmraV m φ ψ j =
      Submodule.pi Set.univ (fun _ : Fin m => mraV φ ((m : ℤ) * j + ((m - 1 : ℕ) : ℤ))) := by
  let t0 : ℤ := (m : ℤ) * j
  let target : Submodule ℝ (Fin m → L2R) :=
    Submodule.pi Set.univ (fun _ : Fin m => mraV φ (t0 + ((m - 1 : ℕ) : ℤ)))
  have hgen_mem : ∀ (i : Fin m) (k : ℤ),
      toLp2 (fun x => (2 : ℝ) ^ (((m : ℝ) * (j : ℝ)) / 2) *
        vecPhi m φ ψ k i ((2 : ℝ) ^ ((m : ℤ) * j) * x)) ∈ mraV φ (t0 + ((m - 1 : ℕ) : ℤ)) := by
    intro i k
    by_cases hi : i.val = 0
    · have heq : (fun x : ℝ => (2 : ℝ) ^ (((m : ℝ) * (j : ℝ)) / 2) *
          vecPhi m φ ψ k i ((2 : ℝ) ^ ((m : ℤ) * j) * x)) = dilate t0 k φ := by
        funext x; simp only [vecPhi, if_pos hi, dilate, t0, zpow_zero, one_mul,
          Int.cast_zero, zero_div, Real.rpow_zero, Int.cast_mul, Int.cast_natCast]
      rw [heq]
      have h0 : toLp2 (dilate t0 k φ) ∈ mraV φ t0 :=
        Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)
      exact mraV_mono_le hMRA (by omega : t0 ≤ t0 + ((m - 1 : ℕ) : ℤ)) h0
    · have heq : (fun x : ℝ => (2 : ℝ) ^ (((m : ℝ) * (j : ℝ)) / 2) *
          vecPhi m φ ψ k i ((2 : ℝ) ^ ((m : ℤ) * j) * x)) =
            dilate (t0 + ((i.val - 1 : ℕ) : ℤ)) k ψ := by
        funext x; simp only [vecPhi, if_neg hi, dilate, t0]
        have h1 : (2 : ℝ) ^ ((i.val - 1 : ℕ) : ℤ) * ((2 : ℝ) ^ ((m : ℤ) * j) * x) =
            (2 : ℝ) ^ ((m : ℤ) * j + ((i.val - 1 : ℕ) : ℤ)) * x := by
          rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_comm]
        have h2 : (2 : ℝ) ^ (((m : ℝ) * (j : ℝ)) / 2) *
            (2 : ℝ) ^ ((((i.val - 1 : ℕ) : ℤ) : ℝ) / 2) =
            (2 : ℝ) ^ ((((m : ℤ) * j + ((i.val - 1 : ℕ) : ℤ) : ℤ) : ℝ) / 2) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; push_cast; ring
        rw [h1, ← mul_assoc, h2]
      rw [heq]
      have hw : toLp2 (dilate (t0 + ((i.val - 1 : ℕ) : ℤ)) k ψ) ∈
          mraW ψ (t0 + ((i.val - 1 : ℕ) : ℤ)) :=
        Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)
      have hle : mraW ψ (t0 + ((i.val - 1 : ℕ) : ℤ)) ≤ mraV φ (t0 + ((m - 1 : ℕ) : ℤ)) := by
        have hsup := mraV_add_eq_sup hMRA t0 (m - 1)
        rw [hsup]
        exact le_trans (le_trans (le_iSup (fun s : Fin (m - 1) => mraW ψ (t0 + (s.val : ℤ)))
          ⟨i.val - 1, by omega⟩) le_sup_right) (Submodule.le_topologicalClosure _)
      exact hle hw
  have htarget_closed : IsClosed (target : Set (Fin m → L2R)) := by
    change IsClosed (Set.pi Set.univ fun _ : Fin m => (mraV φ (t0 + ((m - 1 : ℕ) : ℤ)) : Set L2R))
    exact isClosed_set_pi fun _ _ => Submodule.isClosed_topologicalClosure _
  apply le_antisymm
  · refine tc_le ?_ htarget_closed
    rw [Submodule.span_le]
    rintro h ⟨C, k, hh⟩ r _
    rw [hh r]
    have hsum : (fun x : ℝ => (2 : ℝ) ^ (((m : ℝ) * (j : ℝ)) / 2) *
        matApply C (vecPhi m φ ψ k) r ((2 : ℝ) ^ ((m : ℤ) * j) * x)) =
        fun x : ℝ => ∑ i : Fin m, C r i * ((2 : ℝ) ^ (((m : ℝ) * (j : ℝ)) / 2) *
          vecPhi m φ ψ k i ((2 : ℝ) ^ ((m : ℤ) * j) * x)) := by
      funext x; simp only [matApply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hmem_i : ∀ i : Fin m, MemLp (fun x : ℝ =>
        (2 : ℝ) ^ (((m : ℝ) * (j : ℝ)) / 2) *
          vecPhi m φ ψ k i ((2 : ℝ) ^ ((m : ℤ) * j) * x)) 2 volume := by
      intro i
      by_cases hi : i.val = 0
      · exact (dilate_memLp hMRA.memLp_phi t0 k).ae_eq (Eventually.of_forall fun x => by
          simp only [vecPhi, if_pos hi, dilate, t0, zpow_zero, one_mul,
            Int.cast_zero, zero_div, Real.rpow_zero, Int.cast_mul, Int.cast_natCast])
      · exact (dilate_memLp hMRA.memLp_psi (t0 + ((i.val - 1 : ℕ) : ℤ)) k).ae_eq
          (Eventually.of_forall fun x => by
            simp only [vecPhi, if_neg hi, dilate, t0]
            have h1 : (2 : ℝ) ^ ((i.val - 1 : ℕ) : ℤ) * ((2 : ℝ) ^ ((m : ℤ) * j) * x) =
                (2 : ℝ) ^ ((m : ℤ) * j + ((i.val - 1 : ℕ) : ℤ)) * x := by
              rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_comm]
            have h2 : (2 : ℝ) ^ (((m : ℝ) * (j : ℝ)) / 2) *
                (2 : ℝ) ^ ((((i.val - 1 : ℕ) : ℤ) : ℝ) / 2) =
                (2 : ℝ) ^ ((((m : ℤ) * j + ((i.val - 1 : ℕ) : ℤ) : ℤ) : ℝ) / 2) := by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; push_cast; ring
            rw [h1, ← mul_assoc, h2])
    rw [hsum, toLp2_sum Finset.univ fun i _ => (hmem_i i).const_mul (C r i)]
    refine (mraV φ (t0 + ((m - 1 : ℕ) : ℤ))).sum_mem fun i _ => ?_
    rw [toLp2_smul (C r i) (hmem_i i)]
    exact (mraV φ (t0 + ((m - 1 : ℕ) : ℤ))).smul_mem _ (hgen_mem i k)
  · intro f hf
    have hdecomp : f = ∑ r : Fin m, Pi.single r (f r) := by
      funext r; simp [Finset.sum_apply, Pi.single_apply]
    rw [hdecomp]
    refine (vmraV m φ ψ j).sum_mem fun r _ => ?_
    have hcoord : ∀ (r : Fin m) (u : L2R), u ∈ mraV φ (t0 + ((m - 1 : ℕ) : ℤ)) →
        (Pi.single r u : Fin m → L2R) ∈ vmraV m φ ψ j := by
      intro r u hu
      have hsingle_mem : ∀ (i : Fin m) (k : ℤ),
          (Pi.single r (toLp2 (fun x => (2 : ℝ) ^ (((m : ℝ) * (j : ℝ)) / 2) *
            vecPhi m φ ψ k i ((2 : ℝ) ^ ((m : ℤ) * j) * x))) : Fin m → L2R) ∈ vmraV m φ ψ j := by
        intro i k
        refine Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
        refine ⟨fun a b => if a = r ∧ b = i then 1 else 0, k, fun c => ?_⟩
        by_cases hcr : c = r
        · subst hcr
          simp only [Pi.single_eq_same, matApply]
          have : (fun x : ℝ => (2 : ℝ) ^ (((m : ℝ) * (j : ℝ)) / 2) *
              ∑ l : Fin m, (if c = c ∧ l = i then (1 : ℝ) else 0) * vecPhi m φ ψ k l ((2 : ℝ) ^ ((m : ℤ) * j) * x)) =
              fun x : ℝ => (2 : ℝ) ^ (((m : ℝ) * (j : ℝ)) / 2) * vecPhi m φ ψ k i ((2 : ℝ) ^ ((m : ℤ) * j) * x) := by
            funext x; congr 1
            simp only [true_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          exact congrArg toLp2 (by
            funext x; congr 1
            simp only [true_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true])
        · simp only [Pi.single_eq_of_ne hcr, matApply]
          have : (fun x : ℝ => (2 : ℝ) ^ (((m : ℝ) * (j : ℝ)) / 2) *
              ∑ l : Fin m, (if c = r ∧ l = i then (1 : ℝ) else 0) * vecPhi m φ ψ k l ((2 : ℝ) ^ ((m : ℤ) * j) * x)) =
              fun _ => 0 := by
            funext x; simp [hcr]
          have h0 : toLp2 (fun _ : ℝ => (0 : ℝ)) = 0 := toLp2_zero
          rw [this, h0]
      let S : Submodule ℝ L2R := (vmraV m φ ψ j).comap (LinearMap.single ℝ (fun _ : Fin m => L2R) r)
      have hS_closed : IsClosed (S : Set L2R) :=
        (Submodule.isClosed_topologicalClosure _).preimage
          (continuous_pi fun c => by
            by_cases hcr : c = r
            · subst hcr; change Continuous (fun a : L2R => (Pi.single c a : Fin m → L2R) c)
              simp_rw [Pi.single_eq_same]; exact continuous_id
            · change Continuous (fun a : L2R => (Pi.single r a : Fin m → L2R) c)
              simp_rw [Pi.single_eq_of_ne hcr]; exact continuous_const)
      have hle0 : mraV φ t0 ≤ S := by
        refine tc_le ?_ hS_closed
        rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
        have h := hsingle_mem ⟨0, by omega⟩ k
        have heq : (fun x : ℝ => (2 : ℝ) ^ (((m : ℝ) * (j : ℝ)) / 2) *
            vecPhi m φ ψ k ⟨0, by omega⟩ ((2 : ℝ) ^ ((m : ℤ) * j) * x)) = dilate t0 k φ := by
          funext x; simp only [vecPhi, ite_true, dilate, t0, zpow_zero, one_mul,
            Int.cast_zero, zero_div, Real.rpow_zero, Int.cast_mul, Int.cast_natCast]
        simpa [S, heq] using h
      have hleW : ∀ i : Fin (m - 1), mraW ψ (t0 + (i.val : ℤ)) ≤ S := by
        intro i
        refine tc_le ?_ hS_closed
        rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
        have h := hsingle_mem ⟨i.val + 1, by omega⟩ k
        have heq : (fun x : ℝ => (2 : ℝ) ^ (((m : ℝ) * (j : ℝ)) / 2) *
            vecPhi m φ ψ k ⟨i.val + 1, by omega⟩ ((2 : ℝ) ^ ((m : ℤ) * j) * x)) =
            dilate (t0 + (i.val : ℤ)) k ψ := by
          funext x; simp only [vecPhi, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, dilate, t0]
          have h1 : (2 : ℝ) ^ (i.val : ℤ) * ((2 : ℝ) ^ ((m : ℤ) * j) * x) =
              (2 : ℝ) ^ ((m : ℤ) * j + (i.val : ℤ)) * x := by
            rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_comm]
          have h2 : (2 : ℝ) ^ (((m : ℝ) * (j : ℝ)) / 2) * (2 : ℝ) ^ ((((i.val : ℕ) : ℤ) : ℝ) / 2) =
              (2 : ℝ) ^ ((((m : ℤ) * j + (i.val : ℤ) : ℤ) : ℝ) / 2) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; push_cast; ring
          rw [h1, ← mul_assoc, h2]
        simpa [S, heq] using h
      rw [mraV_add_eq_sup hMRA t0 (m - 1)] at hu
      exact tc_le (sup_le hle0 (iSup_le hleW)) hS_closed hu
    exact hcoord r (f r) (hf r (Set.mem_univ r))

lemma vmraW0_eq_pi {m : ℕ} (_hm : 2 ≤ m) {φ ψ : ℝ → ℝ} (hMRA : IsScalarMRA φ ψ) :
    vmraW0 m ψ =
      Submodule.pi Set.univ (fun _ : Fin m =>
        (⨆ i : Fin m, mraW ψ ((m - 1 + i.val : ℕ) : ℤ)).topologicalClosure) := by
  let Wsc : Submodule ℝ L2R := (⨆ i : Fin m, mraW ψ ((m - 1 + i.val : ℕ) : ℤ)).topologicalClosure
  let target : Submodule ℝ (Fin m → L2R) := Submodule.pi Set.univ (fun _ : Fin m => Wsc)
  have htarget_closed : IsClosed (target : Set (Fin m → L2R)) := by
    change IsClosed (Set.pi Set.univ fun _ : Fin m => (Wsc : Set L2R))
    exact isClosed_set_pi fun _ _ => Submodule.isClosed_topologicalClosure _
  apply le_antisymm
  · refine tc_le ?_ htarget_closed
    rw [Submodule.span_le]
    rintro h ⟨C, k, hh⟩ r _
    rw [hh r]
    have hmem_i : ∀ i : Fin m, MemLp (vecPsi m ψ 0 k i) 2 volume := fun i =>
      dilate_memLp hMRA.memLp_psi _ k
    change toLp2 (fun x => ∑ i : Fin m, C r i * vecPsi m ψ 0 k i x) ∈ Wsc
    rw [toLp2_sum Finset.univ fun i _ => (hmem_i i).const_mul (C r i)]
    refine Wsc.sum_mem fun i _ => ?_
    rw [toLp2_smul (C r i) (hmem_i i)]
    refine Wsc.smul_mem _ (Submodule.le_topologicalClosure _ ?_)
    have hw : toLp2 (vecPsi m ψ 0 k i) ∈ mraW ψ ((m - 1 + i.val : ℕ) : ℤ) := by
      unfold vecPsi; simp only [zero_mul, zero_add]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)
    exact le_iSup (fun s : Fin m => mraW ψ ((m - 1 + s.val : ℕ) : ℤ)) i hw
  · intro f hf
    have hdecomp : f = ∑ r : Fin m, Pi.single r (f r) := by
      funext r; simp [Finset.sum_apply, Pi.single_apply]
    rw [hdecomp]
    refine (vmraW0 m ψ).sum_mem fun r _ => ?_
    let S : Submodule ℝ L2R := (vmraW0 m ψ).comap (LinearMap.single ℝ (fun _ : Fin m => L2R) r)
    have hS_closed : IsClosed (S : Set L2R) :=
      (Submodule.isClosed_topologicalClosure _).preimage
        (continuous_pi fun c => by
          by_cases hcr : c = r
          · subst hcr; change Continuous (fun a : L2R => (Pi.single c a : Fin m → L2R) c)
            simp_rw [Pi.single_eq_same]; exact continuous_id
          · change Continuous (fun a : L2R => (Pi.single r a : Fin m → L2R) c)
            simp_rw [Pi.single_eq_of_ne hcr]; exact continuous_const)
    have hleW : ∀ i : Fin m, mraW ψ ((m - 1 + i.val : ℕ) : ℤ) ≤ S := by
      intro i
      refine tc_le ?_ hS_closed
      rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
      refine Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
      refine ⟨Matrix.of fun a b => if a = r ∧ b = i then (1 : ℝ) else 0, k, fun c => ?_⟩
      by_cases hcr : c = r
      · subst hcr
        refine congrArg toLp2 ?_ |>.symm |> fun h => by
          simpa only [LinearMap.single_apply, Pi.single_eq_same] using h
        funext x
        simp only [matApply, Matrix.of_apply, true_and, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, vecPsi, zero_mul, zero_add]
      · have hzero : matApply (Matrix.of fun a b => if a = r ∧ b = i then (1 : ℝ) else 0) (vecPsi m ψ 0 k) c =
            fun _ => 0 := by
          funext x; simp only [matApply, Matrix.of_apply, hcr, false_and, ite_false, zero_mul, Finset.sum_const_zero]
        rw [LinearMap.single_apply, Pi.single_eq_of_ne hcr, hzero, toLp2_zero]
    exact tc_le (iSup_le hleW) hS_closed (hf r (Set.mem_univ r))

lemma mraV_orth_mraW {φ ψ : ℝ → ℝ} (hMRA : IsScalarMRA φ ψ) {d t : ℕ} (hdt : d ≤ t) :
    ∀ u ∈ mraV φ (d : ℤ), ∀ v ∈ mraW ψ (t : ℤ), ∫ x : ℝ, u x * v x = 0 := by
  intro u hu v hv
  have h1 : ∀ k k' : ℤ, ∫ x : ℝ, dilate (d : ℤ) k φ x * dilate (t : ℤ) k' ψ x = 0 := by
    intro k k'
    have hmem : toLp2 (dilate (d : ℤ) k φ) ∈ mraV φ (d : ℤ) :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)
    have h0 : mraV φ (d : ℤ) = (mraV φ 0 ⊔ ⨆ i : Fin d, mraW ψ (i.val : ℤ)).topologicalClosure := by
      have hh := mraV_add_eq_sup hMRA 0 d
      rw [zero_add] at hh
      simp_rw [zero_add] at hh
      exact hh
    let T : Submodule ℝ L2R := (innerSL ℝ (toLp2 (dilate (t : ℤ) k' ψ))).ker
    have hT_closed : IsClosed (T : Set L2R) := isClosed_eq (innerSL ℝ _).continuous continuous_const
    have hle0 : mraV φ 0 ≤ T := by
      refine tc_le ?_ hT_closed
      rw [Submodule.span_le]; rintro _ ⟨l, rfl⟩
      show @inner ℝ _ _ (toLp2 (dilate (t : ℤ) k' ψ)) (toLp2 (dilate 0 l φ)) = 0
      rw [real_inner_comm, inner_toLp2 (dilate_memLp hMRA.memLp_phi 0 l) (dilate_memLp hMRA.memLp_psi t k')]
      exact hMRA.ortho_phi_psi l t k'
    have hleW : ∀ i : Fin d, mraW ψ (i.val : ℤ) ≤ T := by
      intro i
      refine tc_le ?_ hT_closed
      rw [Submodule.span_le]; rintro _ ⟨l, rfl⟩
      show @inner ℝ _ _ (toLp2 (dilate (t : ℤ) k' ψ)) (toLp2 (dilate (i.val : ℤ) l ψ)) = 0
      rw [real_inner_comm, inner_toLp2 (dilate_memLp hMRA.memLp_psi i.val l) (dilate_memLp hMRA.memLp_psi t k'),
          hMRA.ortho_psi i.val l t k', if_neg (by omega : ¬ (i.val = t ∧ l = k'))]
    rw [h0] at hmem
    have hker : toLp2 (dilate (d : ℤ) k φ) ∈ T :=
      tc_le (sup_le hle0 (iSup_le hleW)) hT_closed hmem
    have hinn : @inner ℝ _ _ (toLp2 (dilate (t : ℤ) k' ψ)) (toLp2 (dilate (d : ℤ) k φ)) = 0 := hker
    rw [real_inner_comm, inner_toLp2 (dilate_memLp hMRA.memLp_phi d k) (dilate_memLp hMRA.memLp_psi t k')] at hinn
    exact hinn
  have h2 : ∀ k' : ℤ, ∀ w ∈ mraV φ (d : ℤ), @inner ℝ _ _ w (toLp2 (dilate (t : ℤ) k' ψ)) = 0 := by
    intro k' w hw
    let T : Submodule ℝ L2R := (innerSL ℝ (toLp2 (dilate (t : ℤ) k' ψ))).ker
    have hT_closed : IsClosed (T : Set L2R) := isClosed_eq (innerSL ℝ _).continuous continuous_const
    have hsub : Submodule.span ℝ (Set.range fun k : ℤ => toLp2 (dilate (d : ℤ) k φ)) ≤ T := by
      rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
      show @inner ℝ _ _ (toLp2 (dilate (t : ℤ) k' ψ)) (toLp2 (dilate (d : ℤ) k φ)) = 0
      rw [real_inner_comm, inner_toLp2 (dilate_memLp hMRA.memLp_phi d k) (dilate_memLp hMRA.memLp_psi t k')]
      exact h1 k k'
    have := closure_minimal hsub hT_closed hw
    rwa [real_inner_comm]
  let U : Submodule ℝ L2R := (innerSL ℝ u).ker
  have hU_closed : IsClosed (U : Set L2R) := isClosed_eq (innerSL ℝ _).continuous continuous_const
  have hsubU : Submodule.span ℝ (Set.range fun k' : ℤ => toLp2 (dilate (t : ℤ) k' ψ)) ≤ U := by
    rw [Submodule.span_le]; rintro _ ⟨k', rfl⟩
    exact h2 k' u hu
  have hres : @inner ℝ _ _ u v = 0 := closure_minimal hsubU hU_closed hv
  rwa [inner_eq_integral_mul] at hres

def eIdx (m : ℕ) (hm : 2 ≤ m) : (ℤ ⊕ (ℕ × ℤ)) × Fin m ≃ ℤ ⊕ (ℕ × ℤ) :=
  { toFun := fun ⟨s, i⟩ =>
      match s with
      | .inl k => if i.val = 0 then .inl k else .inr (i.val - 1, k)
      | .inr (q, k) => .inr (q * m + (m - 1) + i.val, k)
    invFun := fun t =>
      match t with
      | .inl k => (.inl k, ⟨0, by omega⟩)
      | .inr (j, k) =>
        if h : j < m - 1 then
          (.inl k, ⟨j + 1, by omega⟩)
        else
          (.inr ((j - (m - 1)) / m, k), ⟨(j - (m - 1)) % m, Nat.mod_lt _ (by omega)⟩)
    left_inv := by
      rintro ⟨s, i⟩
      rcases s with k | ⟨q, k⟩
      · by_cases hi : i.val = 0
        · simp only [if_pos hi]; exact Prod.ext rfl (Fin.ext hi.symm)
        · simp only [if_neg hi, dif_pos (by omega : i.val - 1 < m - 1)]
          exact Prod.ext rfl (Fin.ext (by dsimp; omega))
      · have hnot : ¬ (q * m + (m - 1) + i.val < m - 1) := by omega
        simp only [dif_neg hnot]
        have hsub : q * m + (m - 1) + i.val - (m - 1) = q * m + i.val := by omega
        rw [hsub]
        have hdiv : (q * m + i.val) / m = q := by
          rw [mul_comm q m, Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt i.isLt, add_zero]
        have hmod : (q * m + i.val) % m = i.val := by
          rw [mul_comm q m, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
        exact Prod.ext (congrArg Sum.inr (Prod.ext hdiv rfl)) (Fin.ext (by dsimp; exact hmod))
    right_inv := by
      rintro (k | ⟨j, k⟩)
      · simp
      · by_cases hj : j < m - 1
        · simp [hj]
        · simp only [dif_neg hj]
          have hdm := Nat.div_add_mod (j - (m - 1)) m
          exact congrArg Sum.inr (Prod.ext (by dsimp; rw [mul_comm] at hdm; omega) rfl) }

lemma vmra_split_eq {m : ℕ} (hm : 2 ≤ m) {φ ψ : ℝ → ℝ} (hMRA : IsScalarMRA φ ψ) :
    (vmraV m φ ψ 0 ⊔ vmraW0 m ψ).topologicalClosure = vmraV m φ ψ 1 := by
  rw [vmraV_eq_pi hm hMRA 0, vmraW0_eq_pi hm hMRA, vmraV_eq_pi hm hMRA 1]
  simp only [mul_zero, zero_add, mul_one]
  let V0 : Submodule ℝ L2R := mraV φ ((m - 1 : ℕ) : ℤ)
  let W0 : Submodule ℝ L2R := (⨆ i : Fin m, mraW ψ ((m - 1 + i.val : ℕ) : ℤ)).topologicalClosure
  let V1 : Submodule ℝ L2R := mraV φ ((m : ℤ) + ((m - 1 : ℕ) : ℤ))
  have hsc : (V0 ⊔ W0).topologicalClosure = V1 := by
    have h1 : V1 = (V0 ⊔ ⨆ i : Fin m, mraW ψ (((m - 1 : ℕ) : ℤ) + (i.val : ℤ))).topologicalClosure := by
      have h := mraV_add_eq_sup hMRA ((m - 1 : ℕ) : ℤ) m
      rw [show ((m - 1 : ℕ) : ℤ) + (m : ℤ) = (m : ℤ) + ((m - 1 : ℕ) : ℤ) by ring] at h
      exact h
    rw [h1]
    apply le_antisymm
    · refine tc_le (sup_le ?_ ?_) (Submodule.isClosed_topologicalClosure _)
      · intro u hu; exact Submodule.le_topologicalClosure _ (Submodule.mem_sup_left hu)
      · refine tc_le (iSup_le fun i u hu => ?_) (Submodule.isClosed_topologicalClosure _)
        have hcast : ((m - 1 + i.val : ℕ) : ℤ) = ((m - 1 : ℕ) : ℤ) + (i.val : ℤ) := by push_cast; rfl
        rw [hcast] at hu
        exact Submodule.le_topologicalClosure _ (Submodule.mem_sup_right
          (le_iSup (fun s : Fin m => mraW ψ (((m - 1 : ℕ) : ℤ) + (s.val : ℤ))) i hu))
    · refine tc_le (sup_le ?_ (iSup_le fun i u hu => ?_)) (Submodule.isClosed_topologicalClosure _)
      · intro u hu; exact Submodule.le_topologicalClosure _ (Submodule.mem_sup_left hu)
      · have hcast : ((m - 1 : ℕ) : ℤ) + (i.val : ℤ) = ((m - 1 + i.val : ℕ) : ℤ) := by push_cast; rfl
        rw [hcast] at hu
        have hu' : u ∈ W0 := Submodule.le_topologicalClosure _
          (le_iSup (fun s : Fin m => mraW ψ ((m - 1 + s.val : ℕ) : ℤ)) i hu)
        exact Submodule.le_topologicalClosure _ (Submodule.mem_sup_right hu')
  apply le_antisymm
  · have hV0_le : V0 ≤ V1 := fun u hu => hsc ▸ Submodule.le_topologicalClosure _ (Submodule.mem_sup_left hu)
    have hW0_le : W0 ≤ V1 := fun u hu => hsc ▸ Submodule.le_topologicalClosure _ (Submodule.mem_sup_right hu)
    have hclosed_pi : IsClosed ((Submodule.pi Set.univ fun _ : Fin m => V1) : Set (Fin m → L2R)) :=
      isClosed_set_pi fun _ _ => Submodule.isClosed_topologicalClosure _
    have hsub_sup : Submodule.pi Set.univ (fun _ : Fin m => V0) ⊔
        Submodule.pi Set.univ (fun _ : Fin m => W0) ≤ Submodule.pi Set.univ (fun _ : Fin m => V1) :=
      sup_le (fun f hf r _ => hV0_le (hf r (Set.mem_univ r)))
        (fun f hf r _ => hW0_le (hf r (Set.mem_univ r)))
    exact tc_le hsub_sup hclosed_pi
  · intro f hf
    have hdecomp : f = ∑ r : Fin m, Pi.single r (f r) := by
      funext r; simp [Finset.sum_apply, Pi.single_apply]
    rw [hdecomp]
    refine Submodule.sum_mem _ fun r _ => ?_
    let T := (Submodule.pi Set.univ (fun _ : Fin m => V0) ⊔
        Submodule.pi Set.univ (fun _ : Fin m => W0)).topologicalClosure
    let S : Submodule ℝ L2R := T.comap (LinearMap.single ℝ (fun _ : Fin m => L2R) r)
    have hS_closed : IsClosed (S : Set L2R) :=
      (Submodule.isClosed_topologicalClosure _).preimage
        (continuous_pi fun c => by
          by_cases hcr : c = r
          · subst hcr; change Continuous (fun a : L2R => (Pi.single c a : Fin m → L2R) c)
            simp_rw [Pi.single_eq_same]; exact continuous_id
          · change Continuous (fun a : L2R => (Pi.single r a : Fin m → L2R) c)
            simp_rw [Pi.single_eq_of_ne hcr]; exact continuous_const)
    have hle : V1 ≤ S := by
      rw [← hsc]
      refine tc_le (sup_le ?_ ?_) hS_closed
      · intro u hu
        refine Submodule.le_topologicalClosure _ (Submodule.mem_sup_left ?_)
        intro c _; by_cases hcr : c = r
        · subst hcr; simpa using hu
        · simp [Pi.single_eq_of_ne hcr]
      · intro u hu
        refine Submodule.le_topologicalClosure _ (Submodule.mem_sup_right ?_)
        intro c _; by_cases hcr : c = r
        · subst hcr; simpa using hu
        · simp [Pi.single_eq_of_ne hcr]
    exact hle (hf r (Set.mem_univ r))

lemma part3 (m : ℕ) (hm : 2 ≤ m) (φ ψ : ℝ → ℝ) (hMRA : IsScalarMRA φ ψ) :
    (∀ k : ℤ, ∀ i : Fin m, MemLp (vecPhi m φ ψ k i) 2 (volume : Measure ℝ)) ∧
    (∀ (q : ℕ) (k : ℤ) (i : Fin m), MemLp (vecPsi m ψ q k i) 2 (volume : Measure ℝ)) ∧
    (∀ k k' : ℤ, starPairM (vecPhi m φ ψ k) (vecPhi m φ ψ k') =
      if k = k' then 1 else 0) ∧
    (∀ (k : ℤ) (q : ℕ) (k' : ℤ), starPairM (vecPhi m φ ψ k) (vecPsi m ψ q k') = 0) ∧
    (∀ (q : ℕ) (k : ℤ) (q' : ℕ) (k' : ℤ),
      starPairM (vecPsi m ψ q k) (vecPsi m ψ q' k') =
        if q = q' ∧ k = k' then 1 else 0) ∧
    (∀ f : Fin m → L2R,
      let C : ℤ → Matrix (Fin m) (Fin m) ℝ := fun k => starPairM (fun r => f r) (vecPhi m φ ψ k)
      let D : ℕ × ℤ → Matrix (Fin m) (Fin m) ℝ :=
        fun p => starPairM (fun r => f r) (vecPsi m ψ p.1 p.2)
      (∀ r : Fin m, HasSum (fun s : ℤ ⊕ (ℕ × ℤ) =>
        match s with
        | .inl k => toLp2 (matApply (C k) (vecPhi m φ ψ k) r)
        | .inr p => toLp2 (matApply (D p) (vecPsi m ψ p.1 p.2) r)) (f r)) ∧
      (∀ (C' : ℤ → Matrix (Fin m) (Fin m) ℝ) (D' : ℕ × ℤ → Matrix (Fin m) (Fin m) ℝ),
        (∀ r : Fin m, HasSum (fun s : ℤ ⊕ (ℕ × ℤ) =>
          match s with
          | .inl k => toLp2 (matApply (C' k) (vecPhi m φ ψ k) r)
          | .inr p => toLp2 (matApply (D' p) (vecPsi m ψ p.1 p.2) r)) (f r)) →
        C' = C ∧ D' = D)) ∧
    (∀ j : ℤ, vmraV m φ ψ j ≤ vmraV m φ ψ (j + 1)) ∧
    (∀ f : Fin m → L2R, (∀ j : ℤ, f ∈ vmraV m φ ψ j) → f = 0) ∧
    ((⨆ j : ℤ, vmraV m φ ψ j).topologicalClosure = ⊤) ∧
    (∀ (j : ℤ) (f : Fin m → L2R),
      f ∈ vmraV m φ ψ j ↔
        (fun r => toLp2 (fun x => f r ((2 : ℝ) ^ m * x))) ∈ vmraV m φ ψ (j + 1)) ∧
    (∀ (j k : ℤ) (f : Fin m → L2R),
      f ∈ vmraV m φ ψ j ↔
        (fun r => toLp2 (fun x => f r (x - (k : ℝ) * (2 : ℝ) ^ (-(m : ℤ) * j)))) ∈
          vmraV m φ ψ j) ∧
    (∀ f ∈ vmraV m φ ψ 0, ∀ g ∈ vmraW0 m ψ,
      starPairM (fun r => f r) (fun r => g r) = 0) ∧
    ((vmraV m φ ψ 0 ⊔ vmraW0 m ψ).topologicalClosure = vmraV m φ ψ 1) := by
  have hPhi_mem : ∀ k : ℤ, ∀ i : Fin m, MemLp (vecPhi m φ ψ k i) 2 volume := by
    intro k i; unfold vecPhi; split_ifs
    · exact dilate_memLp hMRA.memLp_phi 0 k
    · exact dilate_memLp hMRA.memLp_psi _ k
  have hPsi_mem : ∀ (q : ℕ) (k : ℤ) (i : Fin m), MemLp (vecPsi m ψ q k i) 2 volume :=
    fun q k i => dilate_memLp hMRA.memLp_psi _ k
  have hPP : ∀ k k' : ℤ, starPairM (vecPhi m φ ψ k) (vecPhi m φ ψ k') =
      if k = k' then 1 else 0 := by
    intro k k'; ext i j
    simp only [starPairM, vecPhi]
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · have hij : i = j := Fin.ext (hi.trans hj.symm)
      subst hij
      simp only [if_pos hi, hMRA.ortho_phi k k']
      split_ifs <;> simp
    · simp only [if_pos hi, if_neg hj, hMRA.ortho_phi_psi k (j.val - 1) k']
      have hne : i ≠ j := fun h => hj (h ▸ hi)
      split_ifs <;> simp [hne]
    · simp only [if_neg hi, if_pos hj]
      have hcomm : (∫ x : ℝ, dilate ((i.val - 1 : ℕ) : ℤ) k ψ x * dilate 0 k' φ x) =
          ∫ x : ℝ, dilate 0 k' φ x * dilate ((i.val - 1 : ℕ) : ℤ) k ψ x :=
        integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
      rw [hcomm, hMRA.ortho_phi_psi k' (i.val - 1) k]
      have hne : i ≠ j := fun h => hi (h ▸ hj)
      split_ifs <;> simp [hne]
    · simp only [if_neg hi, if_neg hj, hMRA.ortho_psi (i.val - 1) k (j.val - 1) k']
      have hiff : (i.val - 1 = j.val - 1) ↔ i = j := by
        constructor
        · intro h; exact Fin.ext (by omega)
        · intro h; rw [h]
      by_cases hkk : k = k' <;> by_cases hij : i = j
      · simp [hkk, hij, Matrix.one_apply]
      · simp [hkk, hij, hiff]
      · simp [hkk]
      · simp [hkk]
  have hPPs : ∀ (k : ℤ) (q : ℕ) (k' : ℤ), starPairM (vecPhi m φ ψ k) (vecPsi m ψ q k') = 0 := by
    intro k q k'; ext i j
    simp only [starPairM, vecPhi, vecPsi, Matrix.zero_apply]
    split_ifs with hi
    · exact hMRA.ortho_phi_psi k (q * m + (m - 1) + j.val) k'
    · rw [hMRA.ortho_psi (i.val - 1) k (q * m + (m - 1) + j.val) k']
      exact if_neg (by omega)
  have hPsPs : ∀ (q : ℕ) (k : ℤ) (q' : ℕ) (k' : ℤ),
      starPairM (vecPsi m ψ q k) (vecPsi m ψ q' k') =
        if q = q' ∧ k = k' then 1 else 0 := by
    intro q k q' k'; ext i j
    simp only [starPairM, vecPsi, hMRA.ortho_psi]
    have hiff : q * m + (m - 1) + i.val = q' * m + (m - 1) + j.val ↔ q = q' ∧ i = j := by
      constructor
      · intro h
        have hq : q = q' := by nlinarith [i.isLt, j.isLt]
        exact ⟨hq, Fin.ext (by subst hq; omega)⟩
      · rintro ⟨rfl, rfl⟩; rfl
    have hcond : (q * m + (m - 1) + i.val = q' * m + (m - 1) + j.val ∧ k = k') ↔
        ((q = q' ∧ k = k') ∧ i = j) := by
      rw [hiff]; tauto
    rw [if_congr hcond rfl rfl]
    by_cases hqk : q = q' ∧ k = k' <;> by_cases hij : i = j <;> simp [hqk, hij, Matrix.one_apply]
  have hexp : ∀ f : Fin m → L2R,
      let C : ℤ → Matrix (Fin m) (Fin m) ℝ := fun k => starPairM (fun r => f r) (vecPhi m φ ψ k)
      let D : ℕ × ℤ → Matrix (Fin m) (Fin m) ℝ :=
        fun p => starPairM (fun r => f r) (vecPsi m ψ p.1 p.2)
      (∀ r : Fin m, HasSum (fun s : ℤ ⊕ (ℕ × ℤ) =>
        match s with
        | .inl k => toLp2 (matApply (C k) (vecPhi m φ ψ k) r)
        | .inr p => toLp2 (matApply (D p) (vecPsi m ψ p.1 p.2) r)) (f r)) ∧
      (∀ (C' : ℤ → Matrix (Fin m) (Fin m) ℝ) (D' : ℕ × ℤ → Matrix (Fin m) (Fin m) ℝ),
        (∀ r : Fin m, HasSum (fun s : ℤ ⊕ (ℕ × ℤ) =>
          match s with
          | .inl k => toLp2 (matApply (C' k) (vecPhi m φ ψ k) r)
          | .inr p => toLp2 (matApply (D' p) (vecPsi m ψ p.1 p.2) r)) (f r)) →
        C' = C ∧ D' = D) := by
    intro f C D
    constructor
    · intro r
      let term : ℤ ⊕ (ℕ × ℤ) → L2R := fun t =>
        match t with
        | .inl k => (∫ x : ℝ, f r x * dilate 0 k φ x) • toLp2 (dilate 0 k φ)
        | .inr (j, k) => (∫ x : ℝ, f r x * dilate j k ψ x) • toLp2 (dilate j k ψ)
      have hcomp : HasSum (fun p : (ℤ ⊕ (ℕ × ℤ)) × Fin m => term (eIdx m hm p)) (f r) :=
        (Equiv.hasSum_iff (f := term) (eIdx m hm)).mpr (hMRA.complete (f r))
      have hsig : HasSum (fun s : ℤ ⊕ (ℕ × ℤ) => ∑ i : Fin m, term (eIdx m hm (s, i))) (f r) := by
        have hs : HasSum (fun x : (s : ℤ ⊕ (ℕ × ℤ)) × Fin m => term (eIdx m hm (x.1, x.2))) (f r) :=
          (Equiv.hasSum_iff (Equiv.sigmaEquivProd (ℤ ⊕ (ℕ × ℤ)) (Fin m))).mpr hcomp
        exact hs.sigma (fun s => by simpa [tsum_fintype] using hasSum_fintype (fun i : Fin m => term (eIdx m hm (s, i))))
      refine hsig.congr_fun fun s => ?_
      rcases s with k | ⟨q, k⟩
      · show toLp2 (fun x => ∑ i : Fin m, C k r i * vecPhi m φ ψ k i x) = _
        rw [toLp2_sum Finset.univ fun i _ => (hPhi_mem k i).const_mul _]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [toLp2_smul _ (hPhi_mem k i)]
        by_cases hi : i.val = 0 <;> simp [eIdx, term, vecPhi, C, starPairM, hi]
      · show toLp2 (fun x => ∑ i : Fin m, D (q, k) r i * vecPsi m ψ q k i x) = _
        rw [toLp2_sum Finset.univ fun i _ => (hPsi_mem q k i).const_mul _]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [toLp2_smul _ (hPsi_mem q k i)]
        simp [eIdx, term, vecPsi, D, starPairM]
    · intro C' D' hCD
      have hsum_mat : ∀ (M : Matrix (Fin m) (Fin m) ℝ) (g : Fin m → ℝ → ℝ) (hg : ∀ i, MemLp (g i) 2 volume)
          (r : Fin m) (u : ℝ → ℝ) (hu : MemLp u 2 volume),
          @inner ℝ _ _ (toLp2 u) (toLp2 (matApply M g r)) =
            ∑ i : Fin m, M r i * ∫ x : ℝ, u x * g i x := by
        intro M g hg r u hu
        change @inner ℝ _ _ (toLp2 u) (toLp2 (fun x => ∑ i : Fin m, M r i * g i x)) = _
        rw [toLp2_sum Finset.univ fun i _ => (hg i).const_mul _, inner_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [toLp2_smul _ (hg i), inner_smul_right, inner_toLp2 hu (hg i)]
      constructor
      · funext k; ext r j
        have hmap := (hCD r).map (innerSL ℝ (toLp2 (vecPhi m φ ψ k j))) (innerSL ℝ _).continuous
        have heq_ite : (fun s : ℤ ⊕ (ℕ × ℤ) =>
            innerSL ℝ (toLp2 (vecPhi m φ ψ k j))
              (match s with
               | .inl l => toLp2 (matApply (C' l) (vecPhi m φ ψ l) r)
               | .inr p => toLp2 (matApply (D' p) (vecPsi m ψ p.1 p.2) r))) =
            fun s : ℤ ⊕ (ℕ × ℤ) => if s = .inl k then C' k r j else 0 := by
          funext s; rcases s with l | ⟨q, l⟩
          · change @inner ℝ _ _ (toLp2 (vecPhi m φ ψ k j)) (toLp2 (matApply (C' l) (vecPhi m φ ψ l) r)) = _
            rw [hsum_mat (C' l) _ (hPhi_mem l) r _ (hPhi_mem k j)]
            have h0 : ∀ i : Fin m, (∫ x : ℝ, vecPhi m φ ψ k j x * vecPhi m φ ψ l i x) =
                (if k = l then (1 : Matrix (Fin m) (Fin m) ℝ) else 0) j i :=
              fun i => by simpa [starPairM] using congrFun (congrFun (hPP k l) j) i
            simp_rw [h0]
            by_cases hkl : k = l
            · subst hkl; simp [Matrix.one_apply]
            · simp [hkl, Ne.symm hkl]
          · change @inner ℝ _ _ (toLp2 (vecPhi m φ ψ k j)) (toLp2 (matApply (D' (q, l)) (vecPsi m ψ q l) r)) = _
            rw [hsum_mat (D' (q, l)) _ (hPsi_mem q l) r _ (hPhi_mem k j)]
            have h0 : ∀ i : Fin m, (∫ x : ℝ, vecPhi m φ ψ k j x * vecPsi m ψ q l i x) = 0 :=
              fun i => by simpa [starPairM] using congrFun (congrFun (hPPs k q l) j) i
            simp [h0]
        change HasSum (fun s : ℤ ⊕ (ℕ × ℤ) => innerSL ℝ (toLp2 (vecPhi m φ ψ k j))
          (match s with
           | .inl l => toLp2 (matApply (C' l) (vecPhi m φ ψ l) r)
           | .inr p => toLp2 (matApply (D' p) (vecPsi m ψ p.1 p.2) r))) _ at hmap
        rw [heq_ite] at hmap
        have hval := (hasSum_ite_eq (.inl k : ℤ ⊕ (ℕ × ℤ)) (C' k r j)).unique hmap
        have hrf : innerSL ℝ (toLp2 (vecPhi m φ ψ k j)) (f r) = C k r j := by
          change @inner ℝ _ _ (toLp2 (vecPhi m φ ψ k j)) (f r) = ∫ x, f r x * vecPhi m φ ψ k j x
          rw [real_inner_comm, inner_eq_integral_mul]
          exact integral_congr_ae (by filter_upwards [toLp2_coeFn (hPhi_mem k j)] with x hx; rw [hx])
        exact hval.trans hrf
      · funext ⟨q, k⟩; ext r j
        have hmap := (hCD r).map (innerSL ℝ (toLp2 (vecPsi m ψ q k j))) (innerSL ℝ _).continuous
        have heq_ite : (fun s : ℤ ⊕ (ℕ × ℤ) =>
            innerSL ℝ (toLp2 (vecPsi m ψ q k j))
              (match s with
               | .inl l => toLp2 (matApply (C' l) (vecPhi m φ ψ l) r)
               | .inr p => toLp2 (matApply (D' p) (vecPsi m ψ p.1 p.2) r))) =
            fun s : ℤ ⊕ (ℕ × ℤ) => if s = .inr (q, k) then D' (q, k) r j else 0 := by
          funext s; rcases s with l | ⟨q', l⟩
          · change @inner ℝ _ _ (toLp2 (vecPsi m ψ q k j)) (toLp2 (matApply (C' l) (vecPhi m φ ψ l) r)) = _
            rw [hsum_mat (C' l) _ (hPhi_mem l) r _ (hPsi_mem q k j)]
            have h0 : ∀ i : Fin m, (∫ x : ℝ, vecPsi m ψ q k j x * vecPhi m φ ψ l i x) = 0 := by
              intro i
              have hc : (∫ x : ℝ, vecPsi m ψ q k j x * vecPhi m φ ψ l i x) =
                  ∫ x : ℝ, vecPhi m φ ψ l i x * vecPsi m ψ q k j x :=
                integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
              rw [hc]
              simpa [starPairM] using congrFun (congrFun (hPPs l q k) i) j
            simp [h0]
          · change @inner ℝ _ _ (toLp2 (vecPsi m ψ q k j)) (toLp2 (matApply (D' (q', l)) (vecPsi m ψ q' l) r)) = _
            rw [hsum_mat (D' (q', l)) _ (hPsi_mem q' l) r _ (hPsi_mem q k j)]
            have h0 : ∀ i : Fin m, (∫ x : ℝ, vecPsi m ψ q k j x * vecPsi m ψ q' l i x) =
                (if q = q' ∧ k = l then (1 : Matrix (Fin m) (Fin m) ℝ) else 0) j i :=
              fun i => by simpa [starPairM] using congrFun (congrFun (hPsPs q k q' l) j) i
            simp_rw [h0]
            by_cases hqk : q = q' ∧ k = l
            · rcases hqk with ⟨rfl, rfl⟩; simp [Matrix.one_apply]
            · simp only [if_neg hqk, Matrix.zero_apply, mul_zero, Finset.sum_const_zero]
              rw [if_neg (fun h => by cases h; exact hqk ⟨rfl, rfl⟩)]
        change HasSum (fun s : ℤ ⊕ (ℕ × ℤ) => innerSL ℝ (toLp2 (vecPsi m ψ q k j))
          (match s with
           | .inl l => toLp2 (matApply (C' l) (vecPhi m φ ψ l) r)
           | .inr p => toLp2 (matApply (D' p) (vecPsi m ψ p.1 p.2) r))) _ at hmap
        rw [heq_ite] at hmap
        have hval := (hasSum_ite_eq (.inr (q, k) : ℤ ⊕ (ℕ × ℤ)) (D' (q, k) r j)).unique hmap
        have hrf : innerSL ℝ (toLp2 (vecPsi m ψ q k j)) (f r) = D (q, k) r j := by
          change @inner ℝ _ _ (toLp2 (vecPsi m ψ q k j)) (f r) = ∫ x, f r x * vecPsi m ψ q k j x
          rw [real_inner_comm, inner_eq_integral_mul]
          exact integral_congr_ae (by filter_upwards [toLp2_coeFn (hPsi_mem q k j)] with x hx; rw [hx])
        exact hval.trans hrf
  refine ⟨hPhi_mem, hPsi_mem, hPP, hPPs, hPsPs, hexp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- vmraV mono
    intro j f hf
    rw [vmraV_eq_pi hm hMRA j] at hf
    rw [vmraV_eq_pi hm hMRA (j + 1)]
    intro r _
    exact mraV_mono_le hMRA (by nlinarith) (hf r (Set.mem_univ r))
  · -- vmraV iInf
    intro f hf
    funext r
    refine hMRA.mra_iInf (f r) fun t => ?_
    have hj : ∃ j : ℤ, (m : ℤ) * j + ((m - 1 : ℕ) : ℤ) ≤ t :=
      ⟨-|t| - 1, by
        have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
        have := neg_abs_le t; have := abs_nonneg t
        rw [hm1]; nlinarith⟩
    rcases hj with ⟨j, hj⟩
    have hf' := hf j
    rw [vmraV_eq_pi hm hMRA j] at hf'
    exact mraV_mono_le hMRA hj (hf' r (Set.mem_univ r))
  · -- vmraV dense
    rw [eq_top_iff]; intro f _
    have hcoord : ∀ r : Fin m, (Pi.single r (f r) : Fin m → L2R) ∈ (⨆ j : ℤ, vmraV m φ ψ j).topologicalClosure := by
      intro r
      let S : Submodule ℝ L2R := (⨆ j : ℤ, vmraV m φ ψ j).topologicalClosure.comap
        (LinearMap.single ℝ (fun _ : Fin m => L2R) r)
      have hS_closed : IsClosed (S : Set L2R) :=
        (Submodule.isClosed_topologicalClosure _).preimage
          (continuous_pi fun c => by
            by_cases hcr : c = r
            · subst hcr; change Continuous (fun a : L2R => (Pi.single c a : Fin m → L2R) c)
              simp_rw [Pi.single_eq_same]; exact continuous_id
            · change Continuous (fun a : L2R => (Pi.single r a : Fin m → L2R) c)
              simp_rw [Pi.single_eq_of_ne hcr]; exact continuous_const)
      have hle : (⨆ t : ℤ, mraV φ t).topologicalClosure ≤ S := by
        refine tc_le (iSup_le fun t u hu => ?_) hS_closed
        let j : ℤ := |t| + 1
        have htj : t ≤ (m : ℤ) * j + ((m - 1 : ℕ) : ℤ) := by
          have : t ≤ |t| := le_abs_self t
          have : 0 ≤ |t| := abs_nonneg t
          nlinarith
        have hu' : u ∈ mraV φ ((m : ℤ) * j + ((m - 1 : ℕ) : ℤ)) := mraV_mono_le hMRA htj hu
        have hmemj : (Pi.single r u : Fin m → L2R) ∈ vmraV m φ ψ j := by
          rw [vmraV_eq_pi hm hMRA j]; intro c _
          by_cases hcr : c = r
          · subst hcr; simpa using hu'
          · simp [Pi.single_eq_of_ne hcr]
        exact Submodule.le_topologicalClosure _ (le_iSup (fun j : ℤ => vmraV m φ ψ j) j hmemj)
      rw [hMRA.mra_dense] at hle
      exact hle (Submodule.mem_top)
    have hdecomp : f = ∑ r : Fin m, Pi.single r (f r) := by
      funext r; simp [Finset.sum_apply, Pi.single_apply]
    rw [hdecomp]
    exact Submodule.sum_mem _ fun r _ => hcoord r
  · -- vmraV scaling
    intro j f
    rw [vmraV_eq_pi hm hMRA j, vmraV_eq_pi hm hMRA (j + 1)]
    have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ (m : ℤ) := (zpow_natCast (2 : ℝ) m).symm
    constructor
    · intro hf r _
      have h1 := (mraV_scale hMRA (m : ℤ) ((m : ℤ) * j + ((m - 1 : ℕ) : ℤ)) (f r)).mp (hf r (Set.mem_univ r))
      have hidx : (m : ℤ) * j + ((m - 1 : ℕ) : ℤ) + (m : ℤ) = (m : ℤ) * (j + 1) + ((m - 1 : ℕ) : ℤ) := by ring
      rw [hidx] at h1
      have hval : scaleCLM ((2 : ℝ) ^ (m : ℤ)) (zpow_pos (by norm_num) (m : ℤ)).ne' (f r) =
          toLp2 (fun x => f r ((2 : ℝ) ^ m * x)) := by
        change toLp2 (fun x => f r ((2 : ℝ) ^ (m : ℤ) * x)) = toLp2 (fun x => f r ((2 : ℝ) ^ m * x))
        rw [← hpow]
      rw [hval] at h1
      exact h1
    · intro hf r _
      have h1 : toLp2 (fun x => f r ((2 : ℝ) ^ m * x)) ∈ mraV φ ((m : ℤ) * j + ((m - 1 : ℕ) : ℤ) + (m : ℤ)) := by
        rw [show (m : ℤ) * j + ((m - 1 : ℕ) : ℤ) + (m : ℤ) = (m : ℤ) * (j + 1) + ((m - 1 : ℕ) : ℤ) by ring]
        exact hf r (Set.mem_univ r)
      have hval : scaleCLM ((2 : ℝ) ^ (m : ℤ)) (zpow_pos (by norm_num) (m : ℤ)).ne' (f r) =
          toLp2 (fun x => f r ((2 : ℝ) ^ m * x)) := by
        change toLp2 (fun x => f r ((2 : ℝ) ^ (m : ℤ) * x)) = toLp2 (fun x => f r ((2 : ℝ) ^ m * x))
        rw [← hpow]
      rw [← hval] at h1
      exact (mraV_scale hMRA (m : ℤ) ((m : ℤ) * j + ((m - 1 : ℕ) : ℤ)) (f r)).mpr h1
  · -- vmraV shift
    intro j k f
    rw [vmraV_eq_pi hm hMRA j]
    have hsh : ((k : ℝ) * (2 : ℝ) ^ (-(m : ℤ) * j)) =
        (((k * (2 : ℤ) ^ (m - 1) : ℤ) : ℝ)) * (2 : ℝ) ^ (-((m : ℤ) * j + ((m - 1 : ℕ) : ℤ))) := by
      push_cast
      rw [show -((m : ℤ) * j + ((m - 1 : ℕ) : ℤ)) = (-(m : ℤ) * j) + (-((m - 1 : ℕ) : ℤ)) by ring,
          zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg, zpow_natCast]
      have hne : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
      field_simp
    constructor
    · intro hf r _
      have h1 := (mraV_shift hMRA ((m : ℤ) * j + ((m - 1 : ℕ) : ℤ)) (k * (2 : ℤ) ^ (m - 1)) (f r)).mp
        (hf r (Set.mem_univ r))
      rw [← hsh] at h1
      exact h1
    · intro hf r _
      have h1 := hf r (Set.mem_univ r)
      rw [hsh] at h1
      exact (mraV_shift hMRA ((m : ℤ) * j + ((m - 1 : ℕ) : ℤ)) (k * (2 : ℤ) ^ (m - 1)) (f r)).mpr h1
  · -- vmraW0 ⊥ vmraV 0
    intro f hf g hg
    rw [vmraV_eq_pi hm hMRA 0] at hf
    rw [vmraW0_eq_pi hm hMRA] at hg
    ext r c
    simp only [starPairM, Matrix.zero_apply]
    have hfr : f r ∈ mraV φ ((m - 1 : ℕ) : ℤ) := by simpa using hf r (Set.mem_univ r)
    have hgc : g c ∈ (⨆ i : Fin m, mraW ψ ((m - 1 + i.val : ℕ) : ℤ)).topologicalClosure :=
      hg c (Set.mem_univ c)
    let U : Submodule ℝ L2R := (innerSL ℝ (f r)).ker
    have hU_closed : IsClosed (U : Set L2R) := isClosed_eq (innerSL ℝ _).continuous continuous_const
    have hle : (⨆ i : Fin m, mraW ψ ((m - 1 + i.val : ℕ) : ℤ)).topologicalClosure ≤ U := by
      refine tc_le (iSup_le fun i v hv => ?_) hU_closed
      show @inner ℝ _ _ (f r) v = 0
      rw [inner_eq_integral_mul]
      exact mraV_orth_mraW hMRA (by omega : m - 1 ≤ m - 1 + i.val) (f r) hfr v hv
    have hinn : @inner ℝ _ _ (f r) (g c) = 0 := hle hgc
    rwa [inner_eq_integral_mul] at hinn
  · exact vmra_split_eq hm hMRA

/-! ### Section 4: Part (4) — Unconditional Haar MRA -/

lemma haarPhi_eq_indicator : haarPhi = Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ => (1 : ℝ)) := by
  funext x; simp [haarPhi, Set.indicator_apply, Set.mem_Ico]

lemma haarPsi_eq_indicator :
    haarPsi = fun x => Set.indicator (Set.Ico (0 : ℝ) (1 / 2)) (fun _ => (1 : ℝ)) x -
      Set.indicator (Set.Ico (1 / 2 : ℝ) 1) (fun _ => (1 : ℝ)) x := by
  funext x
  simp only [haarPsi, Set.indicator_apply, Set.mem_Ico]
  split_ifs with h1 h2 h3 <;> linarith

lemma haarPhi_memLp : MemLp haarPhi 2 (volume : Measure ℝ) := by
  rw [haarPhi_eq_indicator]
  exact memLp_indicator_const 2 measurableSet_Ico 1 (Or.inr (by simp))

lemma haarPsi_memLp : MemLp haarPsi 2 (volume : Measure ℝ) := by
  rw [haarPsi_eq_indicator]
  exact (memLp_indicator_const 2 measurableSet_Ico 1 (Or.inr (by simp))).sub
    (memLp_indicator_const 2 measurableSet_Ico 1 (Or.inr (by simp)))

lemma haarPhi_dilate_eq (j k : ℤ) (x : ℝ) :
    dilate j k haarPhi x =
      Set.indicator (Set.Ico ((k : ℝ) * (2 : ℝ) ^ (-j)) (((k : ℝ) + 1) * (2 : ℝ) ^ (-j)))
        (fun _ => (2 : ℝ) ^ ((j : ℝ) / 2)) x := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos (by norm_num : (0 : ℝ) < 2) j
  have hinv : (2 : ℝ) ^ (-j) = ((2 : ℝ) ^ j)⁻¹ := zpow_neg 2 j
  simp only [dilate, haarPhi, Set.indicator_apply, Set.mem_Ico, hinv]
  have hiff : (0 ≤ (2 : ℝ) ^ j * x - (k : ℝ) ∧ (2 : ℝ) ^ j * x - (k : ℝ) < 1) ↔
      ((k : ℝ) * ((2 : ℝ) ^ j)⁻¹ ≤ x ∧ x < ((k : ℝ) + 1) * ((2 : ℝ) ^ j)⁻¹) := by
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [mul_inv_le_iff₀ hpos]; linarith, by rw [lt_mul_inv_iff₀ hpos]; linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith [(mul_inv_le_iff₀ hpos).mp h1], by linarith [(lt_mul_inv_iff₀ hpos).mp h2]⟩
  simp only [hiff]; split_ifs <;> ring

lemma haarPsi_dilate_eq (j k : ℤ) (x : ℝ) :
    dilate j k haarPsi x =
      Set.indicator (Set.Ico ((k : ℝ) * (2 : ℝ) ^ (-j)) (((k : ℝ) + 1 / 2) * (2 : ℝ) ^ (-j)))
        (fun _ => (2 : ℝ) ^ ((j : ℝ) / 2)) x -
      Set.indicator (Set.Ico (((k : ℝ) + 1 / 2) * (2 : ℝ) ^ (-j)) (((k : ℝ) + 1) * (2 : ℝ) ^ (-j)))
        (fun _ => (2 : ℝ) ^ ((j : ℝ) / 2)) x := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos (by norm_num : (0 : ℝ) < 2) j
  have hinv : (2 : ℝ) ^ (-j) = ((2 : ℝ) ^ j)⁻¹ := zpow_neg 2 j
  simp only [dilate, haarPsi, Set.indicator_apply, Set.mem_Ico, hinv]
  have h1 : (0 ≤ (2 : ℝ) ^ j * x - (k : ℝ) ∧ (2 : ℝ) ^ j * x - (k : ℝ) < 1 / 2) ↔
      ((k : ℝ) * ((2 : ℝ) ^ j)⁻¹ ≤ x ∧ x < ((k : ℝ) + 1 / 2) * ((2 : ℝ) ^ j)⁻¹) := by
    constructor
    · rintro ⟨a, b⟩; exact ⟨by rw [mul_inv_le_iff₀ hpos]; linarith, by rw [lt_mul_inv_iff₀ hpos]; linarith⟩
    · rintro ⟨a, b⟩; exact ⟨by linarith [(mul_inv_le_iff₀ hpos).mp a], by linarith [(lt_mul_inv_iff₀ hpos).mp b]⟩
  have h2 : (1 / 2 ≤ (2 : ℝ) ^ j * x - (k : ℝ) ∧ (2 : ℝ) ^ j * x - (k : ℝ) < 1) ↔
      (((k : ℝ) + 1 / 2) * ((2 : ℝ) ^ j)⁻¹ ≤ x ∧ x < ((k : ℝ) + 1) * ((2 : ℝ) ^ j)⁻¹) := by
    constructor
    · rintro ⟨a, b⟩; exact ⟨by rw [mul_inv_le_iff₀ hpos]; linarith, by rw [lt_mul_inv_iff₀ hpos]; linarith⟩
    · rintro ⟨a, b⟩; exact ⟨by linarith [(mul_inv_le_iff₀ hpos).mp a], by linarith [(lt_mul_inv_iff₀ hpos).mp b]⟩
  simp only [h1, h2]
  split_ifs with a b c <;> try ring
  · linarith [show ((k : ℝ) + 1 / 2) * ((2 : ℝ) ^ j)⁻¹ ≤ x from b.1,
              show x < ((k : ℝ) + 1 / 2) * ((2 : ℝ) ^ j)⁻¹ from a.2]

lemma haar_refine_phi (j k : ℤ) (x : ℝ) :
    dilate j k haarPhi x =
      (Real.sqrt 2)⁻¹ * (dilate (j + 1) (2 * k) haarPhi x + dilate (j + 1) (2 * k + 1) haarPhi x) := by
  have hpow : (Real.sqrt 2)⁻¹ * (2 : ℝ) ^ (((j + 1 : ℤ) : ℝ) / 2) = (2 : ℝ) ^ ((j : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; push_cast; ring
  have h2j : (2 : ℝ) ^ (j + 1) * x = 2 * ((2 : ℝ) ^ j * x) := by
    rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
  simp only [dilate, h2j, ← mul_add, ← mul_assoc, hpow, haarPhi]
  push_cast
  congr 1
  set t : ℝ := (2 : ℝ) ^ j * x - (k : ℝ)
  have ht1 : 2 * (2 : ℝ) ^ j * x - 2 * (k : ℝ) = 2 * t := by simp only [t]; ring
  have ht2 : 2 * (2 : ℝ) ^ j * x - (2 * (k : ℝ) + 1) = 2 * t - 1 := by simp only [t]; ring
  rw [ht1, ht2]
  by_cases h0 : t < 0
  · rw [if_neg (by intro h; linarith), if_neg (by intro h; linarith), if_neg (by intro h; linarith)]; ring
  · by_cases h1 : t < 1 / 2
    · rw [if_pos ⟨by linarith, by linarith⟩, if_pos ⟨by linarith, by linarith⟩, if_neg (by intro h; linarith)]; ring
    · by_cases h2 : t < 1
      · rw [if_pos ⟨by linarith, by linarith⟩, if_neg (by intro h; linarith), if_pos ⟨by linarith, by linarith⟩]; ring
      · rw [if_neg (by intro h; linarith), if_neg (by intro h; linarith), if_neg (by intro h; linarith)]; ring

lemma haar_refine_psi (j k : ℤ) (x : ℝ) :
    dilate j k haarPsi x =
      (Real.sqrt 2)⁻¹ * (dilate (j + 1) (2 * k) haarPhi x - dilate (j + 1) (2 * k + 1) haarPhi x) := by
  have hpow : (Real.sqrt 2)⁻¹ * (2 : ℝ) ^ (((j + 1 : ℤ) : ℝ) / 2) = (2 : ℝ) ^ ((j : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; push_cast; ring
  have h2j : (2 : ℝ) ^ (j + 1) * x = 2 * ((2 : ℝ) ^ j * x) := by
    rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
  simp only [dilate, h2j, ← mul_sub, ← mul_assoc, hpow, haarPhi, haarPsi]
  push_cast
  congr 1
  set t : ℝ := (2 : ℝ) ^ j * x - (k : ℝ)
  have ht1 : 2 * (2 : ℝ) ^ j * x - 2 * (k : ℝ) = 2 * t := by simp only [t]; ring
  have ht2 : 2 * (2 : ℝ) ^ j * x - (2 * (k : ℝ) + 1) = 2 * t - 1 := by simp only [t]; ring
  rw [ht1, ht2]
  by_cases h0 : t < 0
  · rw [if_neg (by intro h; linarith), if_neg (by intro h; linarith), if_neg (by intro h; linarith), if_neg (by intro h; linarith)]; ring
  · by_cases h1 : t < 1 / 2
    · rw [if_pos ⟨by linarith, by linarith⟩, if_pos ⟨by linarith, by linarith⟩, if_neg (by intro h; linarith)]; ring
    · by_cases h2 : t < 1
      · rw [if_neg (by intro h; linarith), if_pos ⟨by linarith, by linarith⟩, if_neg (by intro h; linarith), if_pos ⟨by linarith, by linarith⟩]; ring
      · rw [if_neg (by intro h; linarith), if_neg (by intro h; linarith), if_neg (by intro h; linarith), if_neg (by intro h; linarith)]; ring

lemma haar_split_even (j k : ℤ) (x : ℝ) :
    dilate (j + 1) (2 * k) haarPhi x =
      (Real.sqrt 2 / 2) * (dilate j k haarPhi x + dilate j k haarPsi x) := by
  have h1 := haar_refine_phi j k x
  have h2 := haar_refine_psi j k x
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp [hs] at h1 h2 ⊢
  nlinarith

lemma haar_split_odd (j k : ℤ) (x : ℝ) :
    dilate (j + 1) (2 * k + 1) haarPhi x =
      (Real.sqrt 2 / 2) * (dilate j k haarPhi x - dilate j k haarPsi x) := by
  have h1 := haar_refine_phi j k x
  have h2 := haar_refine_psi j k x
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp [hs] at h1 h2 ⊢
  nlinarith

lemma integral_indicator_Ico_const (a b c : ℝ) (hab : a ≤ b) :
    ∫ x : ℝ, Set.indicator (Set.Ico a b) (fun _ => c) x = c * (b - a) := by
  rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul,
      Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), mul_comm]

lemma haar_dyadic_const_ortho {d t : ℤ} (hdt : d ≤ t) (k k' : ℤ) :
    ∫ x : ℝ, dilate d k haarPhi x * dilate t k' haarPsi x = 0 := by
  have hle : (2 : ℝ) ^ (-t) ≤ (2 : ℝ) ^ (-d) := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  let r : ℕ := (t - d).toNat
  have hr : (2 : ℝ) ^ (t - d) = ((2 ^ r : ℕ) : ℝ) := by
    rw [show t - d = (r : ℤ) by omega, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
  let m : ℤ := k' / (2 ^ r : ℤ)
  have h2r_pos : (0 : ℤ) < (2 ^ r : ℤ) := by positivity
  have hm_lo : m * (2 ^ r : ℤ) ≤ k' := by
    have := Int.emod_nonneg k' h2r_pos.ne'
    have := Int.mul_ediv_add_emod k' (2 ^ r : ℤ)
    linarith
  have hm_hi : k' + 1 ≤ (m + 1) * (2 ^ r : ℤ) := by
    have := Int.emod_lt_of_pos k' h2r_pos
    have := Int.mul_ediv_add_emod k' (2 ^ r : ℤ)
    linarith
  have hsub : Set.Ico ((k' : ℝ) * (2 : ℝ) ^ (-t)) (((k' : ℝ) + 1) * (2 : ℝ) ^ (-t)) ⊆
      Set.Ico ((m : ℝ) * (2 : ℝ) ^ (-d)) (((m : ℝ) + 1) * (2 : ℝ) ^ (-d)) := by
    intro x ⟨hx1, hx2⟩
    have hpow : (2 : ℝ) ^ (-d) = ((2 ^ r : ℤ) : ℝ) * (2 : ℝ) ^ (-t) := by
      have : ((2 ^ r : ℤ) : ℝ) = (2 : ℝ) ^ (t - d) := by rw [hr]; push_cast; rfl
      rw [this, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
    have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ (-t) := zpow_pos (by norm_num) _
    rw [hpow]
    have h1 : (m : ℝ) * ((2 ^ r : ℤ) : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hm_lo
    have h2 : (k' : ℝ) + 1 ≤ ((m : ℝ) + 1) * ((2 ^ r : ℤ) : ℝ) := by exact_mod_cast hm_hi
    exact ⟨by nlinarith, by nlinarith⟩
  have hpt : (fun x : ℝ => dilate d k haarPhi x * dilate t k' haarPsi x) =
      fun x : ℝ => (if k = m then (2 : ℝ) ^ ((d : ℝ) / 2) else 0) * dilate t k' haarPsi x := by
    funext x
    by_cases hmem : x ∈ Set.Ico ((k' : ℝ) * (2 : ℝ) ^ (-t)) (((k' : ℝ) + 1) * (2 : ℝ) ^ (-t))
    · have hxm := hsub hmem
      have hxphi : dilate d k haarPhi x = if k = m then (2 : ℝ) ^ ((d : ℝ) / 2) else 0 := by
        rw [haarPhi_dilate_eq]
        have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ (-d) := zpow_pos (by norm_num) _
        by_cases hkm : k = m
        · subst hkm; rw [if_pos rfl, Set.indicator_of_mem hxm]
        · simp only [if_neg hkm]
          refine Set.indicator_of_notMem ?_ _
          intro hxk
          have : (k : ℝ) < (m : ℝ) + 1 ∧ (m : ℝ) < (k : ℝ) + 1 := ⟨by nlinarith [hxk.1, hxm.2], by nlinarith [hxm.1, hxk.2]⟩
          have : k < m + 1 ∧ m < k + 1 := ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
          omega
      rw [hxphi]
    · have hxpsi : dilate t k' haarPsi x = 0 := by
        rw [haarPsi_dilate_eq]
        have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ (-t) := zpow_pos (by norm_num) _
        have hnot1 : x ∉ Set.Ico ((k' : ℝ) * (2 : ℝ) ^ (-t)) (((k' : ℝ) + 1 / 2) * (2 : ℝ) ^ (-t)) :=
          fun h => hmem ⟨h.1, lt_of_lt_of_le h.2 (by nlinarith)⟩
        have hnot2 : x ∉ Set.Ico (((k' : ℝ) + 1 / 2) * (2 : ℝ) ^ (-t)) (((k' : ℝ) + 1) * (2 : ℝ) ^ (-t)) :=
          fun h => hmem ⟨le_trans (by nlinarith) h.1, h.2⟩
        rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2, sub_self]
      simp [hxpsi]
  rw [hpt, integral_const_mul]
  have hzero : ∫ x : ℝ, dilate t k' haarPsi x = 0 := by
    simp_rw [haarPsi_dilate_eq]
    have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ (-t) := zpow_pos (by norm_num) _
    rw [integral_sub
      ((integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (by simp)))
      ((integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (by simp))),
      integral_indicator_Ico_const _ _ _ (by nlinarith),
      integral_indicator_Ico_const _ _ _ (by nlinarith)]
    ring
  rw [hzero, mul_zero]

lemma haar_ortho_phi (k k' : ℤ) :
    ∫ x : ℝ, dilate 0 k haarPhi x * dilate 0 k' haarPhi x = if k = k' then 1 else 0 := by
  simp_rw [haarPhi_dilate_eq, neg_zero, zpow_zero, mul_one, Int.cast_zero, zero_div, Real.rpow_zero]
  by_cases hkk : k = k'
  · subst hkk
    rw [if_pos rfl]
    have hpt : (fun x : ℝ => Set.indicator (Set.Ico (k : ℝ) ((k : ℝ) + 1)) (fun _ => (1 : ℝ)) x *
        Set.indicator (Set.Ico (k : ℝ) ((k : ℝ) + 1)) (fun _ => (1 : ℝ)) x) =
        Set.indicator (Set.Ico (k : ℝ) ((k : ℝ) + 1)) (fun _ => (1 : ℝ)) := by
      funext x; simp only [Set.indicator_apply]; split_ifs <;> norm_num
    rw [hpt, integral_indicator_Ico_const _ _ _ (by linarith)]; ring
  · rw [if_neg hkk]
    have hpt : (fun x : ℝ => Set.indicator (Set.Ico (k : ℝ) ((k : ℝ) + 1)) (fun _ => (1 : ℝ)) x *
        Set.indicator (Set.Ico (k' : ℝ) ((k' : ℝ) + 1)) (fun _ => (1 : ℝ)) x) = fun _ => 0 := by
      funext x; simp only [Set.indicator_apply, Set.mem_Ico]
      split_ifs with h1 h2
      · exfalso
        have : k < k' + 1 ∧ k' < k + 1 := ⟨by exact_mod_cast (by linarith [h1.1, h2.2] : (k : ℝ) < k' + 1),
          by exact_mod_cast (by linarith [h2.1, h1.2] : (k' : ℝ) < k + 1)⟩
        omega
      · ring
      · ring
      · ring
    simp [hpt]

lemma haar_ortho_psi (j : ℕ) (k : ℤ) (j' : ℕ) (k' : ℤ) :
    ∫ x : ℝ, dilate j k haarPsi x * dilate j' k' haarPsi x =
      if j = j' ∧ k = k' then 1 else 0 := by
  rcases lt_trichotomy j j' with hlt | rfl | hgt
  · rw [if_neg (by omega : ¬ (j = j' ∧ k = k'))]
    have hpt : (fun x : ℝ => dilate j k haarPsi x * dilate j' k' haarPsi x) =
        fun x : ℝ => (Real.sqrt 2)⁻¹ * (dilate (j + 1) (2 * k) haarPhi x * dilate j' k' haarPsi x) -
          (Real.sqrt 2)⁻¹ * (dilate (j + 1) (2 * k + 1) haarPhi x * dilate j' k' haarPsi x) := by
      funext x; rw [haar_refine_psi j k x]; ring
    rw [hpt, integral_sub
      ((integrable_mul_of_memLp (dilate_memLp haarPhi_memLp _ _) (dilate_memLp haarPsi_memLp _ _)).const_mul _)
      ((integrable_mul_of_memLp (dilate_memLp haarPhi_memLp _ _) (dilate_memLp haarPsi_memLp _ _)).const_mul _),
      integral_const_mul, integral_const_mul,
      haar_dyadic_const_ortho (by omega : (j : ℤ) + 1 ≤ (j' : ℤ)) (2 * k) k',
      haar_dyadic_const_ortho (by omega : (j : ℤ) + 1 ≤ (j' : ℤ)) (2 * k + 1) k']
    ring
  · rw [integral_dilate_mul_same haarPsi_memLp haarPsi_memLp j k k']
    simp_rw [haarPsi_dilate_eq, neg_zero, zpow_zero, mul_one, Int.cast_zero, zero_div, Real.rpow_zero]
    by_cases hkk : k = k'
    · subst hkk
      simp only [true_and, ite_true]
      have hpt : (fun x : ℝ =>
          (Set.indicator (Set.Ico (k : ℝ) ((k : ℝ) + 1 / 2)) (fun _ => (1 : ℝ)) x -
            Set.indicator (Set.Ico ((k : ℝ) + 1 / 2) ((k : ℝ) + 1)) (fun _ => (1 : ℝ)) x) *
          (Set.indicator (Set.Ico (k : ℝ) ((k : ℝ) + 1 / 2)) (fun _ => (1 : ℝ)) x -
            Set.indicator (Set.Ico ((k : ℝ) + 1 / 2) ((k : ℝ) + 1)) (fun _ => (1 : ℝ)) x)) =
          Set.indicator (Set.Ico (k : ℝ) ((k : ℝ) + 1)) (fun _ => (1 : ℝ)) := by
        funext x; simp only [Set.indicator_apply, Set.mem_Ico]
        by_cases h0 : x < (k : ℝ)
        · rw [if_neg (by intro h; linarith), if_neg (by intro h; linarith), if_neg (by intro h; linarith)]; ring
        · by_cases h1 : x < (k : ℝ) + 1 / 2
          · rw [if_pos ⟨by linarith, by linarith⟩, if_neg (by intro h; linarith), if_pos ⟨by linarith, by linarith⟩]; ring
          · by_cases h2 : x < (k : ℝ) + 1
            · rw [if_neg (by intro h; linarith), if_pos ⟨by linarith, by linarith⟩, if_pos ⟨by linarith, by linarith⟩]; ring
            · rw [if_neg (by intro h; linarith), if_neg (by intro h; linarith), if_neg (by intro h; linarith)]; ring
      rw [hpt, integral_indicator_Ico_const _ _ _ (by linarith)]; ring
    · simp only [hkk, and_false, ite_false]
      have hpt : (fun x : ℝ =>
          (Set.indicator (Set.Ico (k : ℝ) ((k : ℝ) + 1 / 2)) (fun _ => (1 : ℝ)) x -
            Set.indicator (Set.Ico ((k : ℝ) + 1 / 2) ((k : ℝ) + 1)) (fun _ => (1 : ℝ)) x) *
          (Set.indicator (Set.Ico (k' : ℝ) ((k' : ℝ) + 1 / 2)) (fun _ => (1 : ℝ)) x -
            Set.indicator (Set.Ico ((k' : ℝ) + 1 / 2) ((k' : ℝ) + 1)) (fun _ => (1 : ℝ)) x)) =
          fun _ => 0 := by
        funext x
        have hdisj : ¬ (x ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1) ∧ x ∈ Set.Ico (k' : ℝ) ((k' : ℝ) + 1)) := by
          rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
          have : k < k' + 1 ∧ k' < k + 1 :=
            ⟨by exact_mod_cast (by linarith : (k : ℝ) < k' + 1),
             by exact_mod_cast (by linarith : (k' : ℝ) < k + 1)⟩
          exact hkk (by omega)
        by_cases hx : x ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1)
        · have hx' : x ∉ Set.Ico (k' : ℝ) ((k' : ℝ) + 1) := fun h => hdisj ⟨hx, h⟩
          have h1 : x ∉ Set.Ico (k' : ℝ) ((k' : ℝ) + 1 / 2) := fun h => hx' ⟨h.1, by linarith [h.2]⟩
          have h2 : x ∉ Set.Ico ((k' : ℝ) + 1 / 2) ((k' : ℝ) + 1) := fun h => hx' ⟨by linarith [h.1], h.2⟩
          rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, sub_self, mul_zero]
        · have h1 : x ∉ Set.Ico (k : ℝ) ((k : ℝ) + 1 / 2) := fun h => hx ⟨h.1, by linarith [h.2]⟩
          have h2 : x ∉ Set.Ico ((k : ℝ) + 1 / 2) ((k : ℝ) + 1) := fun h => hx ⟨by linarith [h.1], h.2⟩
          rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, sub_self, zero_mul]
      rw [hpt, integral_zero]
  · rw [if_neg (by omega : ¬ (j = j' ∧ k = k'))]
    have hcomm : (∫ x : ℝ, dilate j k haarPsi x * dilate j' k' haarPsi x) =
        ∫ x : ℝ, dilate j' k' haarPsi x * dilate j k haarPsi x :=
      integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
    rw [hcomm]
    have hpt : (fun x : ℝ => dilate j' k' haarPsi x * dilate j k haarPsi x) =
        fun x : ℝ => (Real.sqrt 2)⁻¹ * (dilate (j' + 1) (2 * k') haarPhi x * dilate j k haarPsi x) -
          (Real.sqrt 2)⁻¹ * (dilate (j' + 1) (2 * k' + 1) haarPhi x * dilate j k haarPsi x) := by
      funext x; rw [haar_refine_psi j' k' x]; ring
    rw [hpt, integral_sub
      ((integrable_mul_of_memLp (dilate_memLp haarPhi_memLp _ _) (dilate_memLp haarPsi_memLp _ _)).const_mul _)
      ((integrable_mul_of_memLp (dilate_memLp haarPhi_memLp _ _) (dilate_memLp haarPsi_memLp _ _)).const_mul _),
      integral_const_mul, integral_const_mul,
      haar_dyadic_const_ortho (by omega : (j' : ℤ) + 1 ≤ (j : ℤ)) (2 * k') k,
      haar_dyadic_const_ortho (by omega : (j' : ℤ) + 1 ≤ (j : ℤ)) (2 * k' + 1) k]
    ring

lemma haar_mra_mono (j : ℤ) : mraV haarPhi j ≤ mraV haarPhi (j + 1) := by
  refine tc_le ?_ (Submodule.isClosed_topologicalClosure _)
  rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
  have heq : dilate j k haarPhi = fun x =>
      (Real.sqrt 2)⁻¹ * (dilate (j + 1) (2 * k) haarPhi x + dilate (j + 1) (2 * k + 1) haarPhi x) :=
    funext (haar_refine_phi j k)
  have hsmul : toLp2 (fun x => (Real.sqrt 2)⁻¹ * (dilate (j + 1) (2 * k) haarPhi x + dilate (j + 1) (2 * k + 1) haarPhi x)) =
      (Real.sqrt 2)⁻¹ • (toLp2 (dilate (j + 1) (2 * k) haarPhi) + toLp2 (dilate (j + 1) (2 * k + 1) haarPhi)) := by
    rw [toLp2_smul (f := fun x => dilate (j + 1) (2 * k) haarPhi x + dilate (j + 1) (2 * k + 1) haarPhi x) _
          ((dilate_memLp haarPhi_memLp (j + 1) (2 * k)).add (dilate_memLp haarPhi_memLp (j + 1) (2 * k + 1))),
        toLp2_add (dilate_memLp haarPhi_memLp (j + 1) (2 * k))
          (dilate_memLp haarPhi_memLp (j + 1) (2 * k + 1))]
  dsimp only
  rw [heq, hsmul]
  exact (mraV haarPhi (j + 1)).smul_mem _ ((mraV haarPhi (j + 1)).add_mem
    (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨2 * k, rfl⟩))
    (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨2 * k + 1, rfl⟩)))

lemma haar_mra_split (j : ℤ) :
    (mraV haarPhi j ⊔ mraW haarPsi j).topologicalClosure = mraV haarPhi (j + 1) := by
  apply le_antisymm
  · refine tc_le (sup_le (haar_mra_mono j) ?_)
      (Submodule.isClosed_topologicalClosure _)
    refine tc_le ?_ (Submodule.isClosed_topologicalClosure _)
    rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
    have heq : dilate j k haarPsi = fun x =>
        (Real.sqrt 2)⁻¹ * (dilate (j + 1) (2 * k) haarPhi x + (-1 : ℝ) * dilate (j + 1) (2 * k + 1) haarPhi x) := by
      funext x; rw [haar_refine_psi j k x]; ring
    have hsmul : toLp2 (fun x =>
        (Real.sqrt 2)⁻¹ * (dilate (j + 1) (2 * k) haarPhi x + (-1 : ℝ) * dilate (j + 1) (2 * k + 1) haarPhi x)) =
        (Real.sqrt 2)⁻¹ • (toLp2 (dilate (j + 1) (2 * k) haarPhi) +
          (-1 : ℝ) • toLp2 (dilate (j + 1) (2 * k + 1) haarPhi)) := by
      rw [toLp2_smul (f := fun x => dilate (j + 1) (2 * k) haarPhi x + (-1 : ℝ) * dilate (j + 1) (2 * k + 1) haarPhi x) _
            ((dilate_memLp haarPhi_memLp (j + 1) (2 * k)).add
              ((dilate_memLp haarPhi_memLp (j + 1) (2 * k + 1)).const_mul (-1))),
          toLp2_add (dilate_memLp haarPhi_memLp (j + 1) (2 * k))
            ((dilate_memLp haarPhi_memLp (j + 1) (2 * k + 1)).const_mul (-1)),
          toLp2_smul (-1) (dilate_memLp haarPhi_memLp (j + 1) (2 * k + 1))]
    dsimp only
    rw [heq, hsmul]
    exact (mraV haarPhi (j + 1)).smul_mem _ ((mraV haarPhi (j + 1)).add_mem
      (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨2 * k, rfl⟩))
      ((mraV haarPhi (j + 1)).smul_mem _
        (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨2 * k + 1, rfl⟩))))
  · refine tc_le ?_ (Submodule.isClosed_topologicalClosure _)
    rw [Submodule.span_le]; rintro _ ⟨l, rfl⟩
    let k : ℤ := l / 2
    by_cases heven : l % 2 = 0
    · have hl : l = 2 * k := by omega
      rw [hl]
      have heq : dilate (j + 1) (2 * k) haarPhi = fun x =>
          (Real.sqrt 2 / 2) * (dilate j k haarPhi x + dilate j k haarPsi x) :=
        funext (haar_split_even j k)
      have hsmul : toLp2 (fun x => (Real.sqrt 2 / 2) * (dilate j k haarPhi x + dilate j k haarPsi x)) =
          (Real.sqrt 2 / 2) • (toLp2 (dilate j k haarPhi) + toLp2 (dilate j k haarPsi)) := by
        rw [toLp2_smul (f := fun x => dilate j k haarPhi x + dilate j k haarPsi x) _
              ((dilate_memLp haarPhi_memLp j k).add (dilate_memLp haarPsi_memLp j k)),
            toLp2_add (dilate_memLp haarPhi_memLp j k) (dilate_memLp haarPsi_memLp j k)]
      dsimp only
      rw [heq, hsmul]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _
        (Submodule.le_topologicalClosure _ (Submodule.mem_sup_left
          (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩))))
        (Submodule.le_topologicalClosure _ (Submodule.mem_sup_right
          (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)))))
    · have hl : l = 2 * k + 1 := by omega
      rw [hl]
      have heq : dilate (j + 1) (2 * k + 1) haarPhi = fun x =>
          (Real.sqrt 2 / 2) * (dilate j k haarPhi x + (-1 : ℝ) * dilate j k haarPsi x) := by
        funext x; rw [haar_split_odd j k x]; ring
      have hsmul : toLp2 (fun x => (Real.sqrt 2 / 2) * (dilate j k haarPhi x + (-1 : ℝ) * dilate j k haarPsi x)) =
          (Real.sqrt 2 / 2) • (toLp2 (dilate j k haarPhi) + (-1 : ℝ) • toLp2 (dilate j k haarPsi)) := by
        rw [toLp2_smul (f := fun x => dilate j k haarPhi x + (-1 : ℝ) * dilate j k haarPsi x) _
              ((dilate_memLp haarPhi_memLp j k).add ((dilate_memLp haarPsi_memLp j k).const_mul (-1))),
            toLp2_add (dilate_memLp haarPhi_memLp j k) ((dilate_memLp haarPsi_memLp j k).const_mul (-1)),
            toLp2_smul (-1) (dilate_memLp haarPsi_memLp j k)]
      dsimp only
      rw [heq, hsmul]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _
        (Submodule.le_topologicalClosure _ (Submodule.mem_sup_left
          (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩))))
        (Submodule.smul_mem _ _ (Submodule.le_topologicalClosure _ (Submodule.mem_sup_right
          (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩))))))

lemma haar_setIntegral_sq_eq_zero_of_const_sub {a b : ℝ} (hab : a < b)
    (S : Submodule ℝ L2R)
    (hgen : ∀ u ∈ S, ∃ c : ℝ, (u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ico a b)] fun _ => c)
    (f : L2R) (hf : f ∈ S.topologicalClosure) :
    ∃ c : ℝ, (f : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ico a b)] fun _ => c := by
  have hvol_pos : 0 < b - a := sub_pos.mpr hab
  have hvol_eq : volume (Set.Ico a b) = ENNReal.ofReal (b - a) := Real.volume_Ico
  have hclosed : IsClosed {u : L2R | ∃ c : ℝ, (u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ico a b)] fun _ => c} := by
    rw [← isSeqClosed_iff_isClosed]
    intro u f hu hlim
    choose c hc using hu
    have hdiff : ∀ n m : ℕ, |c n - c m| * Real.sqrt (b - a) ≤ ‖u n - u m‖ := by
      intro n m
      have hsq : (c n - c m) ^ 2 * (b - a) ≤ ‖u n - u m‖ ^ 2 := by
        rw [norm_sq_eq_integral_sq]
        have h1 : ∫ x in Set.Ico a b, (u n - u m : L2R) x ^ 2 = (c n - c m) ^ 2 * (b - a) := by
          have hae : (fun x : ℝ => (u n - u m : L2R) x ^ 2) =ᵐ[volume.restrict (Set.Ico a b)]
              fun _ => (c n - c m) ^ 2 := by
            filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub (u n) (u m)), hc n, hc m] with x hs h1 h2
            rw [hs, Pi.sub_apply, h1, h2]
          rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, Measure.real, hvol_eq,
              ENNReal.toReal_ofReal hvol_pos.le, mul_comm]
        rw [← h1]
        exact setIntegral_le_integral (Lp.memLp (u n - u m)).integrable_sq
          (Eventually.of_forall fun _ => sq_nonneg _)
      have hr : (|c n - c m| * Real.sqrt (b - a)) ^ 2 = (c n - c m) ^ 2 * (b - a) := by
        rw [mul_pow, sq_abs, Real.sq_sqrt hvol_pos.le]
      nlinarith [mul_nonneg (abs_nonneg (c n - c m)) (Real.sqrt_nonneg (b - a)), norm_nonneg (u n - u m)]
    have hcauchy : CauchySeq c := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hspos : 0 < Real.sqrt (b - a) := Real.sqrt_pos.mpr hvol_pos
      rcases Metric.cauchySeq_iff.mp hlim.cauchySeq (ε * Real.sqrt (b - a)) (by positivity) with ⟨N, hN⟩
      refine ⟨N, fun n hn m hm => ?_⟩
      rw [Real.dist_eq]
      have h1 := hdiff n m
      have h2 : ‖u n - u m‖ < ε * Real.sqrt (b - a) := by simpa [dist_eq_norm] using hN n hn m hm
      nlinarith
    rcases cauchySeq_tendsto_of_complete hcauchy with ⟨c0, hc0⟩
    refine ⟨c0, ?_⟩
    have havg : Tendsto (fun n : ℕ => ∫ x in Set.Ico a b, (u n - f : L2R) x ^ 2) atTop (nhds 0) := by
      refine squeeze_zero (fun _ => setIntegral_nonneg measurableSet_Ico fun _ _ => sq_nonneg _)
        (fun n =>
          calc ∫ x in Set.Ico a b, (u n - f : L2R) x ^ 2
              ≤ ∫ x : ℝ, (u n - f : L2R) x ^ 2 :=
                setIntegral_le_integral (Lp.memLp (u n - f)).integrable_sq
                  (Eventually.of_forall fun _ => sq_nonneg _)
            _ = ‖u n - f‖ ^ 2 := (norm_sq_eq_integral_sq (u n - f)).symm) ?_
      have hnorm : Tendsto (fun n => ‖u n - f‖) atTop (nhds 0) := by
        simpa [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hlim
      simpa using hnorm.pow 2
    have hconst_int : ∀ n : ℕ, ∫ x in Set.Ico a b, (f x - c n) ^ 2 =
        ∫ x in Set.Ico a b, (u n - f : L2R) x ^ 2 := by
      intro n
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub (u n) f), hc n] with x hs h1
      rw [hs, Pi.sub_apply, h1]; ring
    have hlim_c0 : ∫ x in Set.Ico a b, (f x - c0) ^ 2 = 0 := by
      have htri : ∀ n : ℕ, ∫ x in Set.Ico a b, (f x - c0) ^ 2 ≤
          2 * (∫ x in Set.Ico a b, (f x - c n) ^ 2) + 2 * ((c n - c0) ^ 2 * (b - a)) := by
        intro n
        have hint1' : IntegrableOn (fun x : ℝ => (f x - c n) ^ 2) (Set.Ico a b) := by
          have hae : (fun x : ℝ => (u n - f : L2R) x ^ 2) =ᵐ[volume.restrict (Set.Ico a b)]
              fun x : ℝ => (f x - c n) ^ 2 := by
            filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub (u n) f), hc n] with x hs h1
            rw [hs, Pi.sub_apply, h1]; ring
          exact (Lp.memLp (u n - f)).integrable_sq.integrableOn.congr hae
        have hint2 : IntegrableOn (fun _ : ℝ => (c n - c0) ^ 2) (Set.Ico a b) :=
          integrableOn_const (by simp)
        have hconst_i : ∫ x in Set.Ico a b, (c n - c0) ^ 2 = (c n - c0) ^ 2 * (b - a) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, hvol_eq,
              ENNReal.toReal_ofReal hvol_pos.le, mul_comm]
        calc ∫ x in Set.Ico a b, (f x - c0) ^ 2
            ≤ ∫ x in Set.Ico a b, (2 * (f x - c n) ^ 2 + 2 * (c n - c0) ^ 2) :=
              integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
                ((hint1'.const_mul 2).add (hint2.const_mul 2)) (Eventually.of_forall fun x => by
                  nlinarith [sq_nonneg ((f x - c n) - (c n - c0))])
          _ = 2 * (∫ x in Set.Ico a b, (f x - c n) ^ 2) + 2 * ((c n - c0) ^ 2 * (b - a)) := by
              rw [integral_add (hint1'.const_mul 2) (hint2.const_mul 2),
                  integral_const_mul, integral_const_mul, hconst_i]
      have hrhs : Tendsto (fun n : ℕ =>
          2 * (∫ x in Set.Ico a b, (u n - f : L2R) x ^ 2) + 2 * ((c n - c0) ^ 2 * (b - a))) atTop (nhds 0) := by
        have h1 := (havg.const_mul 2).add (((hc0.sub_const c0).pow 2 |>.mul_const (b - a)).const_mul 2)
        have h0 : 2 * (0 : ℝ) + 2 * ((c0 - c0) ^ 2 * (b - a)) = 0 := by ring
        rw [h0] at h1
        exact h1
      exact le_antisymm
        (ge_of_tendsto hrhs (Eventually.of_forall fun n =>
          le_trans (htri n) (le_of_eq (congrArg (fun t => 2 * t + 2 * ((c n - c0) ^ 2 * (b - a))) (hconst_int n)))))
        (setIntegral_nonneg measurableSet_Ico fun _ _ => sq_nonneg _)
    have hint_lhs : IntegrableOn (fun x : ℝ => (f x - c0) ^ 2) (Set.Ico a b) := by
      refine ((Lp.memLp f).integrable_sq.integrableOn.const_mul 2 |>.add
        (integrableOn_const (C := 2 * c0 ^ 2) (by simp))).mono'
        ((Lp.aestronglyMeasurable f).restrict.sub aestronglyMeasurable_const |>.pow 2)
        (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; simp only [Pi.add_apply]; nlinarith [sq_nonneg (f x + c0)])
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint_lhs).mp hlim_c0
    filter_upwards [hae0] with x hx
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
  exact closure_minimal (fun u hu => hgen u hu) hclosed hf

lemma haar_mra_iInf (f : L2R) (hf : ∀ j : ℤ, f ∈ mraV haarPhi j) : f = 0 := by
  have hzero_pos : ∀ R : ℝ, 0 < R → ∫ x in Set.Ico 0 R, f x ^ 2 = 0 := by
    intro R hR
    refine le_antisymm ?_ (setIntegral_nonneg measurableSet_Ico fun _ _ => sq_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    have hlim : Tendsto (fun n : ℕ => R * ((2 : ℝ) ^ (-(n : ℤ)) * ‖f‖ ^ 2)) atTop (nhds 0) := by
      have hp : Tendsto (fun n : ℕ => ((1 / 2 : ℝ)) ^ n) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have heq : (fun n : ℕ => R * ((2 : ℝ) ^ (-(n : ℤ)) * ‖f‖ ^ 2)) =
          fun n : ℕ => (R * ‖f‖ ^ 2) * (1 / 2 : ℝ) ^ n := by
        funext n; rw [zpow_neg, zpow_natCast, one_div_pow]; ring
      rw [heq]; simpa using hp.const_mul (R * ‖f‖ ^ 2)
    have hRlim : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have hev : ∀ᶠ n : ℕ in atTop, R ≤ (2 : ℝ) ^ n ∧ R * ((2 : ℝ) ^ (-(n : ℤ)) * ‖f‖ ^ 2) < ε :=
      (hRlim.eventually_ge_atTop R).and (hlim.eventually (gt_mem_nhds hε))
    rcases hev.exists with ⟨n, hRn, hεn⟩
    let j : ℤ := -(n : ℤ)
    have h2j : (2 : ℝ) ^ (-j) = (2 : ℝ) ^ n := by simp [j, zpow_natCast]
    have hconst : ∃ c : ℝ, (f : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ico 0 ((2 : ℝ) ^ (-j)))] fun _ => c := by
      refine haar_setIntegral_sq_eq_zero_of_const_sub (zpow_pos (by norm_num) (-j)) _ ?_ f (hf j)
      intro u hu
      have hspan : ∀ w ∈ Submodule.span ℝ (Set.range fun k : ℤ => toLp2 (dilate j k haarPhi)),
          ∃ c : ℝ, (w : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ico 0 ((2 : ℝ) ^ (-j)))] fun _ => c := by
        intro w hw
        refine Submodule.span_induction ?_ ⟨0, ae_restrict_of_ae (Lp.coeFn_zero ℝ 2 volume)⟩
          (fun x y _ _ ⟨cx, hcx⟩ ⟨cy, hcy⟩ => ⟨cx + cy, by
            filter_upwards [ae_restrict_of_ae (Lp.coeFn_add x y), hcx, hcy] with z h1 h2 h3; rw [h1, Pi.add_apply, h2, h3]⟩)
          (fun r x _ ⟨cx, hcx⟩ => ⟨r * cx, by
            filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul r x), hcx] with z h1 h2; rw [h1, Pi.smul_apply, smul_eq_mul, h2]⟩) hw
        rintro _ ⟨k, rfl⟩
        by_cases hk : k = 0
        · subst hk; refine ⟨(2 : ℝ) ^ ((j : ℝ) / 2), ?_⟩
          filter_upwards [ae_restrict_of_ae (toLp2_coeFn (dilate_memLp haarPhi_memLp j 0)),
            ae_restrict_mem measurableSet_Ico] with z hz hm
          rw [hz, haarPhi_dilate_eq]
          have hm' : z ∈ Set.Ico (((0 : ℤ) : ℝ) * (2 : ℝ) ^ (-j)) ((((0 : ℤ) : ℝ) + 1) * (2 : ℝ) ^ (-j)) := by
            simpa using hm
          rw [Set.indicator_of_mem hm']
        · refine ⟨0, ?_⟩
          filter_upwards [ae_restrict_of_ae (toLp2_coeFn (dilate_memLp haarPhi_memLp j k)),
            ae_restrict_mem measurableSet_Ico] with z hz hm
          rw [hz, haarPhi_dilate_eq]
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-j) := zpow_pos (by norm_num) _
          have hnot : z ∉ Set.Ico ((k : ℝ) * (2 : ℝ) ^ (-j)) (((k : ℝ) + 1) * (2 : ℝ) ^ (-j)) := by
            intro hzm
            have : (k : ℝ) < 1 ∧ (0 : ℝ) < (k : ℝ) + 1 := ⟨by nlinarith [hzm.1, hm.2], by nlinarith [hm.1, hzm.2]⟩
            have : k < 1 ∧ 0 < k + 1 := ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
            exact hk (by omega)
          rw [Set.indicator_of_notMem hnot]
      exact hspan u hu
    rcases hconst with ⟨c, hc⟩
    have hc_sq : c ^ 2 * (2 : ℝ) ^ n ≤ ‖f‖ ^ 2 := by
      rw [norm_sq_eq_integral_sq]
      have h1 : ∫ x in Set.Ico 0 ((2 : ℝ) ^ (-j)), f x ^ 2 = c ^ 2 * (2 : ℝ) ^ n := by
        have hae : (fun x : ℝ => f x ^ 2) =ᵐ[volume.restrict (Set.Ico 0 ((2 : ℝ) ^ (-j)))] fun _ => c ^ 2 := by
          filter_upwards [hc] with x hx; rw [hx]
        rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico,
            sub_zero, h2j, ENNReal.toReal_ofReal (by positivity), mul_comm]
      rw [← h1]
      exact setIntegral_le_integral (Lp.memLp f).integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)
    have hsub : Set.Ico 0 R ⊆ Set.Ico 0 ((2 : ℝ) ^ (-j)) :=
      Set.Ico_subset_Ico_right (h2j.symm ▸ hRn)
    have hIR : ∫ x in Set.Ico 0 R, f x ^ 2 = c ^ 2 * R := by
      have hae : (fun x : ℝ => f x ^ 2) =ᵐ[volume.restrict (Set.Ico 0 R)] fun _ => c ^ 2 := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hc] with x hx; rw [hx]
      rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico,
          sub_zero, ENNReal.toReal_ofReal hR.le, mul_comm]
    rw [hIR]
    have hinv : (2 : ℝ) ^ (-(n : ℤ)) = ((2 : ℝ) ^ n)⁻¹ := by rw [zpow_neg, zpow_natCast]
    have hc_le : c ^ 2 ≤ (2 : ℝ) ^ (-(n : ℤ)) * ‖f‖ ^ 2 := by
      rw [hinv]; rw [show ((2 : ℝ) ^ n)⁻¹ * ‖f‖ ^ 2 = ‖f‖ ^ 2 / (2 : ℝ) ^ n by ring]
      exact (le_div_iff₀ (by positivity)).mpr hc_sq
    nlinarith
  have hzero_neg : ∀ R : ℝ, 0 < R → ∫ x in Set.Ico (-R) 0, f x ^ 2 = 0 := by
    intro R hR
    refine le_antisymm ?_ (setIntegral_nonneg measurableSet_Ico fun _ _ => sq_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    have hlim : Tendsto (fun n : ℕ => R * ((2 : ℝ) ^ (-(n : ℤ)) * ‖f‖ ^ 2)) atTop (nhds 0) := by
      have hp : Tendsto (fun n : ℕ => ((1 / 2 : ℝ)) ^ n) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have heq : (fun n : ℕ => R * ((2 : ℝ) ^ (-(n : ℤ)) * ‖f‖ ^ 2)) =
          fun n : ℕ => (R * ‖f‖ ^ 2) * (1 / 2 : ℝ) ^ n := by
        funext n; rw [zpow_neg, zpow_natCast, one_div_pow]; ring
      rw [heq]; simpa using hp.const_mul (R * ‖f‖ ^ 2)
    have hRlim : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    rcases ((hRlim.eventually_ge_atTop R).and (hlim.eventually (gt_mem_nhds hε))).exists with ⟨n, hRn, hεn⟩
    let j : ℤ := -(n : ℤ)
    have h2j : (2 : ℝ) ^ (-j) = (2 : ℝ) ^ n := by simp [j, zpow_natCast]
    have hconst : ∃ c : ℝ, (f : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ico (-(2 : ℝ) ^ (-j)) 0)] fun _ => c := by
      refine haar_setIntegral_sq_eq_zero_of_const_sub
        (by linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-j)]) _ ?_ f (hf j)
      intro u hu
      refine Submodule.span_induction ?_ ⟨0, ae_restrict_of_ae (Lp.coeFn_zero ℝ 2 volume)⟩
        (fun x y _ _ ⟨cx, hcx⟩ ⟨cy, hcy⟩ => ⟨cx + cy, by
          filter_upwards [ae_restrict_of_ae (Lp.coeFn_add x y), hcx, hcy] with z h1 h2 h3; rw [h1, Pi.add_apply, h2, h3]⟩)
        (fun r x _ ⟨cx, hcx⟩ => ⟨r * cx, by
          filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul r x), hcx] with z h1 h2; rw [h1, Pi.smul_apply, smul_eq_mul, h2]⟩) hu
      rintro _ ⟨k, rfl⟩
      by_cases hk : k = -1
      · subst hk; refine ⟨(2 : ℝ) ^ ((j : ℝ) / 2), ?_⟩
        filter_upwards [ae_restrict_of_ae (toLp2_coeFn (dilate_memLp haarPhi_memLp j (-1))),
          ae_restrict_mem measurableSet_Ico] with z hz hm
        rw [hz, haarPhi_dilate_eq]
        have hm' : z ∈ Set.Ico (((-1 : ℤ) : ℝ) * (2 : ℝ) ^ (-j)) ((((-1 : ℤ) : ℝ) + 1) * (2 : ℝ) ^ (-j)) := by
          simpa using hm
        rw [Set.indicator_of_mem hm']
      · refine ⟨0, ?_⟩
        filter_upwards [ae_restrict_of_ae (toLp2_coeFn (dilate_memLp haarPhi_memLp j k)),
          ae_restrict_mem measurableSet_Ico] with z hz hm
        rw [hz, haarPhi_dilate_eq]
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-j) := zpow_pos (by norm_num) _
        have hnot : z ∉ Set.Ico ((k : ℝ) * (2 : ℝ) ^ (-j)) (((k : ℝ) + 1) * (2 : ℝ) ^ (-j)) := by
          intro hzm
          have : (k : ℝ) < 0 ∧ (-1 : ℝ) < (k : ℝ) + 1 := ⟨by nlinarith [hzm.1, hm.2], by nlinarith [hm.1, hzm.2]⟩
          have : k < 0 ∧ -1 < k + 1 := ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
          exact hk (by omega)
        rw [Set.indicator_of_notMem hnot]
    rcases hconst with ⟨c, hc⟩
    have hc_sq : c ^ 2 * (2 : ℝ) ^ n ≤ ‖f‖ ^ 2 := by
      rw [norm_sq_eq_integral_sq]
      have h1 : ∫ x in Set.Ico (-(2 : ℝ) ^ (-j)) 0, f x ^ 2 = c ^ 2 * (2 : ℝ) ^ n := by
        have hae : (fun x : ℝ => f x ^ 2) =ᵐ[volume.restrict (Set.Ico (-(2 : ℝ) ^ (-j)) 0)] fun _ => c ^ 2 := by
          filter_upwards [hc] with x hx; rw [hx]
        rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico,
            zero_sub, neg_neg, h2j, ENNReal.toReal_ofReal (by positivity), mul_comm]
      rw [← h1]
      exact setIntegral_le_integral (Lp.memLp f).integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)
    have hsub : Set.Ico (-R) 0 ⊆ Set.Ico (-(2 : ℝ) ^ (-j)) 0 :=
      Set.Ico_subset_Ico_left (by linarith [h2j])
    have hIR : ∫ x in Set.Ico (-R) 0, f x ^ 2 = c ^ 2 * R := by
      have hae : (fun x : ℝ => f x ^ 2) =ᵐ[volume.restrict (Set.Ico (-R) 0)] fun _ => c ^ 2 := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hc] with x hx; rw [hx]
      rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico,
          zero_sub, neg_neg, ENNReal.toReal_ofReal hR.le, mul_comm]
    rw [hIR]
    have hinv : (2 : ℝ) ^ (-(n : ℤ)) = ((2 : ℝ) ^ n)⁻¹ := by rw [zpow_neg, zpow_natCast]
    have hc_le : c ^ 2 ≤ (2 : ℝ) ^ (-(n : ℤ)) * ‖f‖ ^ 2 := by
      rw [hinv, show ((2 : ℝ) ^ n)⁻¹ * ‖f‖ ^ 2 = ‖f‖ ^ 2 / (2 : ℝ) ^ n by ring]
      exact (le_div_iff₀ (by positivity)).mpr hc_sq
    nlinarith
  have hae_pos : ∀ n : ℕ, ∀ᵐ x ∂volume, x ∈ Set.Ico (0 : ℝ) (n + 1) → f x = 0 := by
    intro n
    have h0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      (Lp.memLp f).integrable_sq.integrableOn).mp (hzero_pos (n + 1) (by positivity))
    change ∀ᵐ x ∂(volume.restrict (Set.Ico (0 : ℝ) (n + 1))), f x ^ 2 = 0 at h0
    rw [ae_restrict_iff' measurableSet_Ico] at h0
    filter_upwards [h0] with x hx hm; exact sq_eq_zero_iff.mp (hx hm)
  have hae_neg : ∀ n : ℕ, ∀ᵐ x ∂volume, x ∈ Set.Ico (-(n + 1 : ℝ)) 0 → f x = 0 := by
    intro n
    have h0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      (Lp.memLp f).integrable_sq.integrableOn).mp (hzero_neg (n + 1) (by positivity))
    change ∀ᵐ x ∂(volume.restrict (Set.Ico (-(n + 1 : ℝ)) 0)), f x ^ 2 = 0 at h0
    rw [ae_restrict_iff' measurableSet_Ico] at h0
    filter_upwards [h0] with x hx hm; exact sq_eq_zero_iff.mp (hx hm)
  have hae_all : (f : ℝ → ℝ) =ᵐ[volume] 0 := by
    filter_upwards [ae_all_iff.mpr hae_pos, ae_all_iff.mpr hae_neg] with x hp hn
    by_cases hx : 0 ≤ x
    · rcases exists_nat_gt x with ⟨n, hn_gt⟩
      exact hp n ⟨hx, by linarith⟩
    · rcases exists_nat_gt (-x) with ⟨n, hn_gt⟩
      exact hn n ⟨by linarith, lt_of_not_ge hx⟩
  exact Lp.ext (hae_all.trans (Lp.coeFn_zero ℝ 2 volume).symm)

lemma haar_mra_dense : (⨆ j : ℤ, mraV haarPhi j).topologicalClosure = ⊤ := by
  rw [eq_top_iff]; intro f _
  change f ∈ closure (↑(⨆ j : ℤ, mraV haarPhi j) : Set L2R)
  rw [Metric.mem_closure_iff]
  intro ε hε
  -- Step 1: Truncate f to [-R, R) for some positive integer R
  have htail_lim : Tendsto (fun R : ℕ => ∫ x : ℝ, (f x - Set.indicator (Set.Ico (-(R : ℝ)) (R : ℝ)) f x) ^ 2)
      atTop (nhds 0) := by
    have := tendsto_integral_of_dominated_convergence
      (F := fun (R : ℕ) (x : ℝ) => (f x - Set.indicator (Set.Ico (-(R : ℝ)) (R : ℝ)) f x) ^ 2)
      (f := fun _ : ℝ => (0 : ℝ))
      (fun x : ℝ => f x ^ 2)
      (fun R => ((Lp.aestronglyMeasurable f).sub ((Lp.aestronglyMeasurable f).indicator measurableSet_Ico)).pow 2)
      (Lp.memLp f).integrable_sq
      (fun R => Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        by_cases hx : x ∈ Set.Ico (-(R : ℝ)) (R : ℝ)
        · simp [Set.indicator_of_mem hx, sq_nonneg]
        · simp [Set.indicator_of_notMem hx])
      (Eventually.of_forall fun x => tendsto_atTop_of_eventually_const
        (i₀ := ⌈|x|⌉₊ + 1) fun R hR => by
          have habs : |x| < (R : ℝ) := lt_of_le_of_lt (Nat.le_ceil |x|)
            (by exact_mod_cast (by omega : ⌈|x|⌉₊ < R))
          have hmem : x ∈ Set.Ico (-(R : ℝ)) (R : ℝ) :=
            ⟨by linarith [(abs_lt.mp habs).1], (abs_lt.mp habs).2⟩
          simp [Set.indicator_of_mem hmem])
    simpa using this
  rcases (htail_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (ε / 3) ^ 2))).exists with ⟨R0, hR0⟩
  let R : ℕ := R0 + 1
  have hR_pos : (0 : ℝ) < R := by positivity
  have hR_tail : ∫ x : ℝ, (f x - Set.indicator (Set.Ico (-(R : ℝ)) (R : ℝ)) f x) ^ 2 < (ε / 3) ^ 2 := by
    refine lt_of_le_of_lt (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) ?_ ?_) hR0
    · refine ((Lp.memLp f).integrable_sq).mono'
        (((Lp.aestronglyMeasurable f).sub ((Lp.aestronglyMeasurable f).indicator measurableSet_Ico)).pow 2)
        (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          by_cases hx : x ∈ Set.Ico (-(R0 : ℝ)) (R0 : ℝ)
          · simp [Set.indicator_of_mem hx, sq_nonneg]
          · simp [Set.indicator_of_notMem hx])
    · refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ Set.Ico (-(R0 : ℝ)) (R0 : ℝ)
      · have hx' : x ∈ Set.Ico (-(R : ℝ)) (R : ℝ) := ⟨by push_cast [R]; linarith [hx.1], by push_cast [R]; linarith [hx.2]⟩
        simp [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
      · simp only [Set.indicator_of_notMem hx, sub_zero]
        by_cases hx' : x ∈ Set.Ico (-(R : ℝ)) (R : ℝ)
        · simp [Set.indicator_of_mem hx', sq_nonneg]
        · simp [Set.indicator_of_notMem hx']
  -- Step 2: Approximate f|_{[-R, R]} in L²([-R, R]) by a continuous function g on Icc (-R) R
  let K : Set ℝ := Set.Icc (-(R : ℝ)) (R : ℝ)
  have : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let μK : Measure K := volume.comap Subtype.val
  have : IsFiniteMeasure μK := by
    constructor
    rw [Measure.comap_apply _ Subtype.val_injective (fun s hs => measurableSet_Icc.subtype_image hs) _ MeasurableSet.univ,
        Set.image_univ, Subtype.range_coe, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hmp : MeasurePreserving (Subtype.val : K → ℝ) μK (volume.restrict K) :=
    ⟨measurable_subtype_coe, map_comap_subtype_coe measurableSet_Icc volume⟩
  let fK : Lp ℝ 2 μK :=
    (((Lp.memLp f).restrict K).comp_measurePreserving hmp).toLp _
  have hdenseK := ContinuousMap.toLp_denseRange (α := K) (E := ℝ) (p := 2) (μ := μK) (𝕜 := ℝ) (by norm_num)
  rcases Metric.denseRange_iff.mp hdenseK fK (ε / 3) (by positivity) with ⟨g, hg⟩
  -- Step 3: Uniform continuity of g gives a dyadic step function s ∈ mraV haarPhi j within ε / 3
  have huc : UniformContinuous g := CompactSpace.uniformContinuous_of_continuous g.continuous
  let δ : ℝ := (ε / 3) / Real.sqrt (2 * (R : ℝ))
  have hδ : 0 < δ := by positivity
  rcases Metric.uniformContinuous_iff.mp huc δ hδ with ⟨η, hη, hη_bound⟩
  have hpow0 : Tendsto (fun j : ℕ => ((1 / 2 : ℝ)) ^ j) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rcases (hpow0.eventually (gt_mem_nhds hη)).exists with ⟨j, hj⟩
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hstep_lt : (2 : ℝ) ^ (-(j : ℤ)) < η := by
    simpa [zpow_neg, zpow_natCast, one_div_pow] using hj
  let lo : ℤ := -((R * 2 ^ j : ℕ) : ℤ)
  let hi : ℤ := ((R * 2 ^ j : ℕ) : ℤ)
  let pt : ℤ → K := fun k =>
    ⟨max (-(R : ℝ)) (min (R : ℝ) ((k : ℝ) * (2 : ℝ) ^ (-(j : ℤ)))),
     ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩
  let sFun : ℝ → ℝ := fun x =>
    ∑ k ∈ Finset.Ico lo hi, (g (pt k) * (2 : ℝ) ^ (-((j : ℝ) / 2))) * dilate (j : ℤ) k haarPhi x
  have hs_memLp : MemLp sFun 2 volume :=
    memLp_finsetSum _ fun k _ => (dilate_memLp haarPhi_memLp j k).const_mul _
  have hs_in_V : toLp2 sFun ∈ ⨆ t : ℤ, mraV haarPhi t := by
    refine le_iSup (fun t : ℤ => mraV haarPhi t) (j : ℤ) ?_
    rw [toLp2_sum _ fun k _ => (dilate_memLp haarPhi_memLp j k).const_mul _]
    refine (mraV haarPhi j).sum_mem fun k _ => ?_
    rw [toLp2_smul _ (dilate_memLp haarPhi_memLp j k)]
    exact (mraV haarPhi j).smul_mem _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩))
  -- Compare sFun with g on Ico (-R) R
  have hs_eq : ∀ x ∈ Set.Ico (-(R : ℝ)) (R : ℝ), ∃ k ∈ Finset.Ico lo hi,
      sFun x = g (pt k) ∧ (k : ℝ) * (2 : ℝ) ^ (-(j : ℤ)) ≤ x ∧
      x < ((k : ℝ) + 1) * (2 : ℝ) ^ (-(j : ℤ)) := by
    intro x ⟨hx1, hx2⟩
    let k : ℤ := ⌊x * (2 : ℝ) ^ j⌋
    have h2inv : (2 : ℝ) ^ (-(j : ℤ)) = ((2 : ℝ) ^ j)⁻¹ := by rw [zpow_neg, zpow_natCast]
    have hlo : (k : ℝ) * (2 : ℝ) ^ (-(j : ℤ)) ≤ x := by
      rw [h2inv, mul_inv_le_iff₀ h2j_pos]; exact Int.floor_le _
    have hhi : x < ((k : ℝ) + 1) * (2 : ℝ) ^ (-(j : ℤ)) := by
      rw [h2inv, lt_mul_inv_iff₀ h2j_pos]; exact Int.lt_floor_add_one _
    have hk_lo : lo ≤ k := by
      have : lo = ⌊-(R : ℝ) * (2 : ℝ) ^ j⌋ := by
        symm; exact Int.floor_eq_iff.mpr ⟨by push_cast [lo]; ring_nf; rfl, by push_cast [lo]; ring_nf; linarith⟩
      rw [this]; exact Int.floor_mono (by nlinarith)
    have hk_hi : k < hi := by
      have : (k : ℝ) < (hi : ℝ) := by
        have hhi_eq : (hi : ℝ) = (R : ℝ) * (2 : ℝ) ^ j := by push_cast [hi]; rfl
        rw [hhi_eq]; exact lt_of_le_of_lt (Int.floor_le _) (by nlinarith)
      exact_mod_cast this
    refine ⟨k, Finset.mem_Ico.mpr ⟨hk_lo, hk_hi⟩, ?_, hlo, hhi⟩
    have hval : sFun x = (g (pt k) * (2 : ℝ) ^ (-((j : ℝ) / 2))) * dilate (j : ℤ) k haarPhi x := by
      refine Finset.sum_eq_single k (fun l _ hlk => ?_) (fun hnot => absurd (Finset.mem_Ico.mpr ⟨hk_lo, hk_hi⟩) hnot)
      rw [haarPhi_dilate_eq]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℤ)) := zpow_pos (by norm_num) _
      have hnot : x ∉ Set.Ico ((l : ℝ) * (2 : ℝ) ^ (-(j : ℤ))) (((l : ℝ) + 1) * (2 : ℝ) ^ (-(j : ℤ))) := by
        intro hl
        have : (l : ℝ) < (k : ℝ) + 1 ∧ (k : ℝ) < (l : ℝ) + 1 := ⟨by nlinarith [hl.1, hhi], by nlinarith [hlo, hl.2]⟩
        have : l < k + 1 ∧ k < l + 1 := ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
        exact hlk (by omega)
      rw [Set.indicator_of_notMem hnot, mul_zero]
    have hmem_k : x ∈ Set.Ico ((k : ℝ) * (2 : ℝ) ^ (-(j : ℤ))) (((k : ℝ) + 1) * (2 : ℝ) ^ (-(j : ℤ))) := ⟨hlo, hhi⟩
    rw [hval, haarPhi_dilate_eq, Set.indicator_of_mem hmem_k, mul_assoc,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show -((j : ℝ) / 2) + (((j : ℤ) : ℝ) / 2) = 0 by push_cast; ring,
        Real.rpow_zero, mul_one]
  -- Assemble triangle inequality: ‖f - s‖ ≤ ‖f - f_R‖ + ‖f_R - g_R‖ + ‖g_R - s‖ < ε
  let fR : ℝ → ℝ := Set.indicator (Set.Ico (-(R : ℝ)) (R : ℝ)) f
  let gR : ℝ → ℝ := fun x => if hx : x ∈ Set.Ico (-(R : ℝ)) (R : ℝ) then g ⟨x, ⟨hx.1, hx.2.le⟩⟩ else 0
  have hfR_mem : MemLp fR 2 volume := (Lp.memLp f).indicator measurableSet_Ico
  have hgR_mem : MemLp gR 2 volume := by
    have : Nonempty K := ⟨⟨0, by constructor <;> linarith⟩⟩
    have hbd : ∃ M : ℝ, ∀ y : K, |g y| ≤ M := by
      rcases isCompact_univ.exists_isMaxOn Set.univ_nonempty g.continuous.abs.continuousOn with ⟨y0, _, hy0⟩
      exact ⟨|g y0|, fun y => hy0 (Set.mem_univ y)⟩
    rcases hbd with ⟨M, hM⟩
    refine (memLp_indicator_const (s := Set.Ico (-(R : ℝ)) (R : ℝ)) 2 measurableSet_Ico M (Or.inr (by simp))).mono' ?_ ?_
    · have hgR_eq : gR = Set.indicator (Set.Ico (-(R : ℝ)) (R : ℝ))
          (fun x : ℝ => g ⟨max (-(R : ℝ)) (min (R : ℝ) x),
            ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩) := by
        funext x
        by_cases hx : x ∈ Set.Ico (-(R : ℝ)) (R : ℝ)
        · simp only [gR, dif_pos hx, Set.indicator_of_mem hx]
          congr 1; exact Subtype.ext (by dsimp; rw [min_eq_right hx.2.le, max_eq_right hx.1])
        · simp only [gR, dif_neg hx, Set.indicator_of_notMem hx]
      rw [hgR_eq]
      exact (g.continuous.comp (Continuous.subtype_mk (by fun_prop) _)).aestronglyMeasurable.indicator measurableSet_Ico
    · refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ Set.Ico (-(R : ℝ)) (R : ℝ)
      · simp only [gR, dif_pos hx, Set.indicator_of_mem hx, Real.norm_eq_abs]; exact hM _
      · rw [Set.indicator_of_notMem hx, show gR x = 0 from dif_neg hx, norm_zero]
  have hd1 : ‖f - toLp2 fR‖ < ε / 3 := by
    have hsq : ‖f - toLp2 fR‖ ^ 2 < (ε / 3) ^ 2 := by
      rw [norm_sq_eq_integral_sq]
      rw [integral_congr_ae (by filter_upwards [Lp.coeFn_sub f (toLp2 fR), toLp2_coeFn hfR_mem] with x h1 h2; rw [h1, Pi.sub_apply, h2])]
      exact hR_tail
    nlinarith [norm_nonneg (f - toLp2 fR)]
  have hd2 : ‖toLp2 fR - toLp2 gR‖ < ε / 3 := by
    have hg_norm : ‖fK - ContinuousMap.toLp (p := 2) (μ := μK) (𝕜 := ℝ) g‖ < ε / 3 := by
      simpa [dist_eq_norm] using hg
    have hnsK : ∀ u : Lp ℝ 2 μK, ‖u‖ ^ 2 = ∫ y : K, u y ^ 2 ∂μK := by
      intro u
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun y => by simp [sq])
    have heq_sq : ‖toLp2 fR - toLp2 gR‖ ^ 2 = ‖fK - ContinuousMap.toLp (p := 2) (μ := μK) (𝕜 := ℝ) g‖ ^ 2 := by
      rw [norm_sq_eq_integral_sq, hnsK]
      have hL : (∫ x : ℝ, (toLp2 fR - toLp2 gR : L2R) x ^ 2) =
          ∫ x in Set.Ico (-(R : ℝ)) (R : ℝ), (f x - gR x) ^ 2 := by
        have hae : (fun x : ℝ => (toLp2 fR - toLp2 gR : L2R) x ^ 2) =ᵐ[volume]
            Set.indicator (Set.Ico (-(R : ℝ)) (R : ℝ)) (fun x => (f x - gR x) ^ 2) := by
          filter_upwards [Lp.coeFn_sub (toLp2 fR) (toLp2 gR), toLp2_coeFn hfR_mem, toLp2_coeFn hgR_mem] with x h1 h2 h3
          rw [h1, Pi.sub_apply, h2, h3]
          by_cases hx : x ∈ Set.Ico (-(R : ℝ)) (R : ℝ)
          · simp [fR, Set.indicator_of_mem hx]
          · have hf0 : fR x = 0 := Set.indicator_of_notMem hx _
            have hg0 : gR x = 0 := dif_neg hx
            rw [Set.indicator_of_notMem hx, hf0, hg0]; ring
        rw [integral_congr_ae hae, integral_indicator measurableSet_Ico]
      let clamp : ℝ → K := fun x =>
        ⟨max (-(R : ℝ)) (min (R : ℝ) x), ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩
      have hR : (∫ y : K, (fK - ContinuousMap.toLp (p := 2) (μ := μK) (𝕜 := ℝ) g : Lp ℝ 2 μK) y ^ 2 ∂μK) =
          ∫ x in Set.Icc (-(R : ℝ)) (R : ℝ), (f x - g (clamp x)) ^ 2 := by
        have hae : (fun y : K => (fK - ContinuousMap.toLp (p := 2) (μ := μK) (𝕜 := ℝ) g : Lp ℝ 2 μK) y ^ 2) =ᵐ[μK]
            fun y : K => (f y.1 - g (clamp y.1)) ^ 2 := by
          filter_upwards [Lp.coeFn_sub fK (ContinuousMap.toLp (p := 2) (μ := μK) (𝕜 := ℝ) g),
            MemLp.coeFn_toLp (((Lp.memLp f).restrict K).comp_measurePreserving hmp),
            ContinuousMap.coeFn_toLp (p := 2) (μ := μK) (𝕜 := ℝ) g] with y h1 h2 h3
          have hcl : clamp y.1 = y := Subtype.ext (by dsimp [clamp]; rw [min_eq_right y.2.2, max_eq_right y.2.1])
          rw [h1, Pi.sub_apply, h2, h3, hcl]; rfl
        rw [integral_congr_ae hae]
        exact integral_subtype_comap measurableSet_Icc (fun x : ℝ => (f x - g (clamp x)) ^ 2)
      rw [hL, hR, setIntegral_congr_set Ico_ae_eq_Icc.symm]
      refine setIntegral_congr_fun measurableSet_Ico fun x hx => ?_
      have hcl : clamp x = ⟨x, ⟨hx.1, hx.2.le⟩⟩ :=
        Subtype.ext (by dsimp [clamp]; rw [min_eq_right hx.2.le, max_eq_right hx.1])
      rw [hcl]; simp only [gR, dif_pos hx]
    nlinarith [norm_nonneg (toLp2 fR - toLp2 gR), norm_nonneg (fK - ContinuousMap.toLp (p := 2) (μ := μK) (𝕜 := ℝ) g)]
  have hd3 : ‖toLp2 gR - toLp2 sFun‖ ≤ ε / 3 := by
    have hsq : ‖toLp2 gR - toLp2 sFun‖ ^ 2 ≤ (ε / 3) ^ 2 := by
      rw [norm_sq_eq_integral_sq]
      have hvol : ∫ x in Set.Ico (-(R : ℝ)) (R : ℝ), δ ^ 2 = (ε / 3) ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico,
            show (R : ℝ) - -(R : ℝ) = 2 * R by ring,
            ENNReal.toReal_ofReal (by positivity), show 2 * (R : ℝ) * δ ^ 2 = (ε / 3) ^ 2 by
              simp only [δ, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * R)]
              field_simp]
      rw [← hvol]
      have hs_out : ∀ x ∉ Set.Ico (-(R : ℝ)) (R : ℝ), sFun x = 0 := by
        intro x hx
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_Ico] at hk
        rw [haarPhi_dilate_eq]
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℤ)) := zpow_pos (by norm_num) _
        have h2inv : (2 : ℝ) ^ (-(j : ℤ)) = ((2 : ℝ) ^ j)⁻¹ := by rw [zpow_neg, zpow_natCast]
        have hnot : x ∉ Set.Ico ((k : ℝ) * (2 : ℝ) ^ (-(j : ℤ))) (((k : ℝ) + 1) * (2 : ℝ) ^ (-(j : ℤ))) := by
          intro hxk; apply hx; refine ⟨?_, ?_⟩
          · have : (-(R : ℝ)) ≤ (k : ℝ) * (2 : ℝ) ^ (-(j : ℤ)) := by
              rw [h2inv, le_mul_inv_iff₀ h2j_pos]
              have : (lo : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
              push_cast [lo] at this; linarith
            linarith [hxk.1]
          · have : ((k : ℝ) + 1) * (2 : ℝ) ^ (-(j : ℤ)) ≤ (R : ℝ) := by
              rw [h2inv, mul_inv_le_iff₀ h2j_pos]
              have : (k : ℝ) + 1 ≤ (hi : ℝ) := by exact_mod_cast hk.2
              push_cast [hi] at this; linarith
            linarith [hxk.2]
        rw [Set.indicator_of_notMem hnot, mul_zero]
      have hae : (fun x : ℝ => (toLp2 gR - toLp2 sFun : L2R) x ^ 2) =ᵐ[volume]
          Set.indicator (Set.Ico (-(R : ℝ)) (R : ℝ)) (fun x => (gR x - sFun x) ^ 2) := by
        filter_upwards [Lp.coeFn_sub (toLp2 gR) (toLp2 sFun), toLp2_coeFn hgR_mem, toLp2_coeFn hs_memLp] with x h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]
        by_cases hx : x ∈ Set.Ico (-(R : ℝ)) (R : ℝ)
        · simp [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx, hs_out x hx, sub_zero]
          have hgx : gR x = 0 := dif_neg hx
          rw [hgx]; ring
      rw [integral_congr_ae hae, integral_indicator measurableSet_Ico]
      refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Ico ?_
      · have := ((hgR_mem.sub hs_memLp).integrable_sq).integrableOn (s := Set.Ico (-(R : ℝ)) (R : ℝ))
        exact this
      · intro x hx
        rcases hs_eq x hx with ⟨k, hk, hsk, hklo, hkhi⟩
        rw [hsk]; simp only [gR, dif_pos hx]
        have hdist : dist (⟨x, ⟨hx.1, hx.2.le⟩⟩ : K) (pt k) < η := by
          change |x - max (-(R : ℝ)) (min (R : ℝ) ((k : ℝ) * (2 : ℝ) ^ (-(j : ℤ))))| < η
          have h2inv : (2 : ℝ) ^ (-(j : ℤ)) = ((2 : ℝ) ^ j)⁻¹ := by rw [zpow_neg, zpow_natCast]
          have hkl_ge : -(R : ℝ) ≤ (k : ℝ) * (2 : ℝ) ^ (-(j : ℤ)) := by
            rw [Finset.mem_Ico] at hk; rw [h2inv, le_mul_inv_iff₀ h2j_pos]
            have : (lo : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
            push_cast [lo] at this; linarith
          have hkl_le : (k : ℝ) * (2 : ℝ) ^ (-(j : ℤ)) ≤ (R : ℝ) := by
            linarith [hklo, hx.2]
          rw [min_eq_right hkl_le, max_eq_right hkl_ge, abs_of_nonneg (sub_nonneg.mpr hklo)]
          linarith [hkhi, hstep_lt]
        have hg_lt : |g ⟨x, ⟨hx.1, hx.2.le⟩⟩ - g (pt k)| < δ := by
          simpa [Real.dist_eq] using hη_bound hdist
        nlinarith [sq_abs (g ⟨x, ⟨hx.1, hx.2.le⟩⟩ - g (pt k)), abs_nonneg (g ⟨x, ⟨hx.1, hx.2.le⟩⟩ - g (pt k))]
    nlinarith [norm_nonneg (toLp2 gR - toLp2 sFun)]
  refine ⟨toLp2 sFun, hs_in_V, ?_⟩
  rw [dist_eq_norm]
  calc ‖f - toLp2 sFun‖
      = ‖(f - toLp2 fR) + (toLp2 fR - toLp2 gR) + (toLp2 gR - toLp2 sFun)‖ := by congr 1; abel
    _ ≤ ‖f - toLp2 fR‖ + ‖toLp2 fR - toLp2 gR‖ + ‖toLp2 gR - toLp2 sFun‖ := by
        linarith [norm_add_le (f - toLp2 fR) (toLp2 fR - toLp2 gR),
                  norm_add_le ((f - toLp2 fR) + (toLp2 fR - toLp2 gR)) (toLp2 gR - toLp2 sFun)]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

lemma haar_isScalarMRA : IsScalarMRA haarPhi haarPsi := by
  have hortho_phi : ∀ k k' : ℤ, ∫ x : ℝ, dilate 0 k haarPhi x * dilate 0 k' haarPhi x =
      if k = k' then 1 else 0 := haar_ortho_phi
  have hortho_pp : ∀ (k : ℤ) (j : ℕ) (k' : ℤ),
      ∫ x : ℝ, dilate 0 k haarPhi x * dilate j k' haarPsi x = 0 :=
    fun k j k' => haar_dyadic_const_ortho (by omega) k k'
  have hortho_psi : ∀ (j : ℕ) (k : ℤ) (j' : ℕ) (k' : ℤ),
      ∫ x : ℝ, dilate j k haarPsi x * dilate j' k' haarPsi x =
        if j = j' ∧ k = k' then 1 else 0 := haar_ortho_psi
  refine ⟨haarPhi_memLp, haarPsi_memLp, hortho_phi, hortho_pp, hortho_psi,
    haar_mra_mono, haar_mra_iInf, haar_mra_dense, haar_mra_split, ?_⟩
  let v : ℤ ⊕ (ℕ × ℤ) → L2R := fun s =>
    match s with
    | .inl k => toLp2 (dilate 0 k haarPhi)
    | .inr (j, k) => toLp2 (dilate j k haarPsi)
  have hon : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    rintro (k | ⟨j, k⟩) (k' | ⟨j', k'⟩)
    · simpa [v, inner_toLp2 (dilate_memLp haarPhi_memLp 0 k) (dilate_memLp haarPhi_memLp 0 k')]
        using hortho_phi k k'
    · simpa [v, inner_toLp2 (dilate_memLp haarPhi_memLp 0 k) (dilate_memLp haarPsi_memLp j' k')]
        using hortho_pp k j' k'
    · rw [show @inner ℝ _ _ (v (.inr (j, k))) (v (.inl k')) =
            @inner ℝ _ _ (v (.inl k')) (v (.inr (j, k))) from real_inner_comm _ _]
      simpa [v, inner_toLp2 (dilate_memLp haarPhi_memLp 0 k') (dilate_memLp haarPsi_memLp j k)]
        using hortho_pp k' j k
    · simpa [v, inner_toLp2 (dilate_memLp haarPsi_memLp j k) (dilate_memLp haarPsi_memLp j' k')]
        using hortho_psi j k j' k'
  have hspan_top : ⊤ ≤ (Submodule.span ℝ (Set.range v)).topologicalClosure := by
    rw [← haar_mra_dense]
    refine tc_le (iSup_le fun j => ?_)
      (Submodule.isClosed_topologicalClosure _)
    by_cases hj : j ≤ 0
    · have h0 : mraV haarPhi j ≤ mraV haarPhi 0 := by
        have hd : ∃ d : ℕ, (0 : ℤ) = j + d := ⟨(-j).toNat, by omega⟩
        rcases hd with ⟨d, hd⟩
        induction d generalizing j with
        | zero => simp at hd; rw [hd]
        | succ d ih =>
          exact (haar_mra_mono j).trans (ih (j + 1) (by omega) (by omega))
      refine h0.trans (tc_le ?_ (Submodule.isClosed_topologicalClosure _))
      rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨.inl k, rfl⟩)
    · have hj_eq : j = (j.toNat : ℤ) := by omega
      rw [hj_eq]
      have hind : ∀ n : ℕ, mraV haarPhi (n : ℤ) ≤ (Submodule.span ℝ (Set.range v)).topologicalClosure := by
        intro n
        induction n with
        | zero =>
          refine tc_le ?_ (Submodule.isClosed_topologicalClosure _)
          rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
          exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨.inl k, rfl⟩)
        | succ n ih =>
          rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; rfl, ← haar_mra_split (n : ℤ)]
          refine tc_le (sup_le ih ?_) (Submodule.isClosed_topologicalClosure _)
          refine tc_le ?_ (Submodule.isClosed_topologicalClosure _)
          rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
          exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨.inr (n, k), rfl⟩)
      exact hind j.toNat
  let b : HilbertBasis (ℤ ⊕ (ℕ × ℤ)) ℝ L2R := HilbertBasis.mk hon hspan_top
  intro f
  have h := b.hasSum_repr f
  refine h.congr_fun fun s => ?_
  have hb : b s = v s := by simp [b, HilbertBasis.coe_mk]
  rw [hb, b.repr_apply_apply, hb]
  rcases s with k | ⟨j, k⟩
  · refine congrArg (· • toLp2 (dilate 0 k haarPhi)) ?_
    simp only [v]; rw [real_inner_comm, inner_eq_integral_mul]
    exact integral_congr_ae (by filter_upwards [toLp2_coeFn (dilate_memLp haarPhi_memLp 0 k)] with x hx; rw [hx])
  · refine congrArg (· • toLp2 (dilate j k haarPsi)) ?_
    simp only [v]; rw [real_inner_comm, inner_eq_integral_mul]
    exact integral_congr_ae (by filter_upwards [toLp2_coeFn (dilate_memLp haarPsi_memLp j k)] with x hx; rw [hx])

/-! ### Section 5: Part (5) — Corollary 5.2 (2D matrix orthonormality via Hadamard) -/

lemma starPairM_pair2D (u v u' v' : Fin 2 → ℝ → ℝ) (b b' : Bool) (i j : Fin 2) :
    starPairM (pair2D u v b) (pair2D u' v' b') i j =
      starPairM u u' i j *
        starPairM v v' (if b then 1 - i else i) (if b' then 1 - j else j) := by
  simp only [starPairM, pair2D]
  have hprod : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
  rw [hprod]
  have h := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun x : ℝ => u i x * u' j x)
    (fun y : ℝ => v (if b then 1 - i else i) y * v' (if b' then 1 - j else j) y)
  simpa only [show ∀ z : ℝ × ℝ,
    u i z.1 * v (if b then 1 - i else i) z.2 * (u' j z.1 * v' (if b' then 1 - j else j) z.2) =
    (u i z.1 * u' j z.1) * (v (if b then 1 - i else i) z.2 * v' (if b' then 1 - j else j) z.2)
    by intro z; ring] using h

lemma pair2D_ortho_diag {u v u' v' : Fin 2 → ℝ → ℝ} {p q : Prop} [Decidable p] [Decidable q]
    (hu : starPairM u u' = if p then 1 else 0)
    (hv : starPairM v v' = if q then 1 else 0) (b b' : Bool) :
    starPairM (pair2D u v b) (pair2D u' v' b') = if p ∧ q ∧ b = b' then 1 else 0 := by
  ext i j
  rw [starPairM_pair2D, hu, hv]
  by_cases hp : p <;> by_cases hq : q <;> cases b <;> cases b' <;>
    fin_cases i <;> fin_cases j <;> simp [hp, hq, Matrix.one_apply]

lemma pair2D_ortho_zero_left {u v u' v' : Fin 2 → ℝ → ℝ}
    (hu : starPairM u u' = 0) (b b' : Bool) :
    starPairM (pair2D u v b) (pair2D u' v' b') = 0 := by
  ext i j; rw [starPairM_pair2D, hu]; simp

lemma pair2D_ortho_zero_right {u v u' v' : Fin 2 → ℝ → ℝ}
    (hv : starPairM v v' = 0) (b b' : Bool) :
    starPairM (pair2D u v b) (pair2D u' v' b') = 0 := by
  ext i j; rw [starPairM_pair2D, hv]; simp

lemma part5 (φ0 : ℤ → Fin 2 → ℝ → ℝ) (ψ1 : ℕ → ℤ → Fin 2 → ℝ → ℝ)
    (_hφ : ∀ k i, MemLp (φ0 k i) 2 (volume : Measure ℝ))
    (_hψ : ∀ j k i, MemLp (ψ1 j k i) 2 (volume : Measure ℝ))
    (hPP : ∀ k k', starPairM (φ0 k) (φ0 k') = if k = k' then 1 else 0)
    (hPPs : ∀ k j k', starPairM (φ0 k) (ψ1 j k') = 0)
    (hPsPs : ∀ j k j' k', starPairM (ψ1 j k) (ψ1 j' k') = if j = j' ∧ k = k' then 1 else 0) :
    (∀ (k k' : ℤ × ℤ) (b b' : Bool),
      starPairM (pair2D (φ0 k.1) (φ0 k.2) b) (pair2D (φ0 k'.1) (φ0 k'.2) b') =
        if k = k' ∧ b = b' then 1 else 0) ∧
    (∀ (k : ℤ × ℤ) (b : Bool) (j' : ℕ) (k' : ℤ × ℤ) (b' : Bool),
      starPairM (pair2D (φ0 k.1) (φ0 k.2) b) (pair2D (φ0 k'.1) (ψ1 j' k'.2) b') = 0 ∧
      starPairM (pair2D (φ0 k.1) (φ0 k.2) b) (pair2D (ψ1 j' k'.1) (φ0 k'.2) b') = 0 ∧
      starPairM (pair2D (φ0 k.1) (φ0 k.2) b) (pair2D (ψ1 j' k'.1) (ψ1 j' k'.2) b') = 0) ∧
    (∀ (j j' : ℕ) (k k' : ℤ × ℤ) (b b' : Bool),
      starPairM (pair2D (φ0 k.1) (ψ1 j k.2) b) (pair2D (φ0 k'.1) (ψ1 j' k'.2) b') =
        (if j = j' ∧ k = k' ∧ b = b' then 1 else 0) ∧
      starPairM (pair2D (ψ1 j k.1) (φ0 k.2) b) (pair2D (ψ1 j' k'.1) (φ0 k'.2) b') =
        (if j = j' ∧ k = k' ∧ b = b' then 1 else 0) ∧
      starPairM (pair2D (ψ1 j k.1) (ψ1 j k.2) b) (pair2D (ψ1 j' k'.1) (ψ1 j' k'.2) b') =
        (if j = j' ∧ k = k' ∧ b = b' then 1 else 0) ∧
      starPairM (pair2D (φ0 k.1) (ψ1 j k.2) b) (pair2D (ψ1 j' k'.1) (φ0 k'.2) b') = 0 ∧
      starPairM (pair2D (φ0 k.1) (ψ1 j k.2) b) (pair2D (ψ1 j' k'.1) (ψ1 j' k'.2) b') = 0 ∧
      starPairM (pair2D (ψ1 j k.1) (φ0 k.2) b) (pair2D (ψ1 j' k'.1) (ψ1 j' k'.2) b') = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k k' b b'
    rw [pair2D_ortho_diag (hPP k.1 k'.1) (hPP k.2 k'.2) b b']
    congr 1; exact propext ⟨fun ⟨h1, h2, h3⟩ => ⟨Prod.ext h1 h2, h3⟩,
      fun ⟨h1, h2⟩ => ⟨congrArg Prod.fst h1, congrArg Prod.snd h1, h2⟩⟩
  · intro k b j' k' b'
    exact ⟨pair2D_ortho_zero_right (hPPs k.2 j' k'.2) b b',
           pair2D_ortho_zero_left (hPPs k.1 j' k'.1) b b',
           pair2D_ortho_zero_left (hPPs k.1 j' k'.1) b b'⟩
  · intro j j' k k' b b'
    refine ⟨?_, ?_, ?_,
      pair2D_ortho_zero_left (hPPs k.1 j' k'.1) b b',
      pair2D_ortho_zero_left (hPPs k.1 j' k'.1) b b',
      pair2D_ortho_zero_right (hPPs k.2 j' k'.2) b b'⟩
    · rw [pair2D_ortho_diag (hPP k.1 k'.1) (hPsPs j k.2 j' k'.2) b b']
      congr 1; exact propext ⟨fun ⟨h1, ⟨hj, h2⟩, hb⟩ => ⟨hj, Prod.ext h1 h2, hb⟩,
        fun ⟨hj, hk, hb⟩ => ⟨congrArg Prod.fst hk, ⟨hj, congrArg Prod.snd hk⟩, hb⟩⟩
    · rw [pair2D_ortho_diag (hPsPs j k.1 j' k'.1) (hPP k.2 k'.2) b b']
      congr 1; exact propext ⟨fun ⟨⟨hj, h1⟩, h2, hb⟩ => ⟨hj, Prod.ext h1 h2, hb⟩,
        fun ⟨hj, hk, hb⟩ => ⟨⟨hj, congrArg Prod.fst hk⟩, congrArg Prod.snd hk, hb⟩⟩
    · rw [pair2D_ortho_diag (hPsPs j k.1 j' k'.1) (hPsPs j k.2 j' k'.2) b b']
      congr 1; exact propext ⟨fun ⟨⟨hj, h1⟩, ⟨_, h2⟩, hb⟩ => ⟨hj, Prod.ext h1 h2, hb⟩,
        fun ⟨hj, hk, hb⟩ => ⟨⟨hj, congrArg Prod.fst hk⟩, ⟨hj, congrArg Prod.snd hk⟩, hb⟩⟩

end OMA.P_arxiv_2503_04255_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_04255_c2.main :=
  ⟨OMA.P_arxiv_2503_04255_c2.part0,
   OMA.P_arxiv_2503_04255_c2.part1,
   OMA.P_arxiv_2503_04255_c2.part2,
   OMA.P_arxiv_2503_04255_c2.part3,
   OMA.P_arxiv_2503_04255_c2.haar_isScalarMRA,
   OMA.P_arxiv_2503_04255_c2.part5⟩
