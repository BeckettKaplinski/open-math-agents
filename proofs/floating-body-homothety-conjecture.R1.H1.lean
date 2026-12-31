import OMAReductions.R_floating_body_homothety_conjecture_R1

-- Credit: @Qwert-ly
-- Credit: @para1lel
-- Credit: @cenyejinxi
-- Source: https://arxiv.org/abs/2612.31613 (Section 1: the homothety conjecture of Schütt and Werner,
-- for centrally symmetric bodies, as stated on https://lefttosolve.com/p/floating-body-homothety-conjecture)

open MeasureTheory Set Filter Topology
open OMA.S_floating_body_homothety_conjecture (floatingBody)

noncomputable section

namespace PlanarFloat

abbrev E := EuclideanSpace ℝ (Fin 2)

private lemma cont0 : Continuous (fun x : E => x 0) :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0

private lemma cont1 : Continuous (fun x : E => x 1) :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1

private lemma dot (x y : E) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply]

private lemma coords {x y : E} (h : x 0 = y 0) (k : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h
  · exact k

private lemma dual (T : E ≃ₗ[ℝ] E) {u : E} (hu : u ≠ 0) :
    ∃ v : E, v ≠ 0 ∧ ∀ x, inner ℝ x v = inner ℝ (T x) u := by
  refine ⟨LinearMap.adjoint T.toLinearMap u, ?_, fun x =>
    LinearMap.adjoint_inner_right T.toLinearMap x u⟩
  intro h
  have e := LinearMap.adjoint_inner_right T.toLinearMap (T.symm u) u
  change inner ℝ (T.symm u) (LinearMap.adjoint T.toLinearMap u) = inner ℝ (T (T.symm u)) u at e
  rw [h, inner_zero_right, T.apply_symm_apply] at e
  exact hu (inner_self_eq_zero.mp e.symm)

theorem linear_image (T : E ≃ₗ[ℝ] E) (K : Set E) (t : ENNReal) :
    floatingBody (T '' K) (ENNReal.ofReal |T.toLinearMap.det| * t) =
      T '' floatingBody K t := by
  have hn : T.toLinearMap.det ≠ 0 := by
    simpa [LinearEquiv.coe_det] using Units.ne_zero (LinearEquiv.det T)
  have hc : ENNReal.ofReal |T.toLinearMap.det| ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (abs_pos.mpr hn)).ne'
  have cap (u v : E) (h : ∀ x, inner ℝ x v = inner ℝ (T x) u) (a : ℝ) :
      volume (T '' K ∩ {y | a ≤ inner ℝ y u}) ≤ ENNReal.ofReal |T.toLinearMap.det| * t ↔
        volume (K ∩ {y | a ≤ inner ℝ y v}) ≤ t := by
    have e : T '' K ∩ {y | a ≤ inner ℝ y u} =
        T.toLinearMap '' (K ∩ {y | a ≤ inner ℝ y v}) := by
      ext y
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hy⟩
        exact ⟨x, ⟨hx, (show a ≤ inner ℝ (T x) u from hy).trans_eq (h x).symm⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hy⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, (show a ≤ inner ℝ x v from hy).trans_eq (h x)⟩
    rw [e, Measure.addHaar_image_linearMap, ENNReal.mul_le_mul_iff_right hc ENNReal.ofReal_ne_top]
  ext y
  obtain ⟨x, rfl⟩ := T.surjective y
  rw [T.injective.mem_set_image]
  constructor
  · intro hx v hv a ha
    obtain ⟨u, hu, he⟩ := dual T.symm hv
    have h (z : E) : inner ℝ z v = inner ℝ (T z) u := by rw [he, T.symm_apply_apply]
    rw [h]
    exact hx u hu a ((cap u v h a).2 ha)
  · intro hx u hu a ha
    obtain ⟨v, hv, h⟩ := dual T hu
    rw [← h]
    exact hx v hv a ((cap u v h a).1 ha)

variable {K : Set E} {t : ENNReal} {l : ℝ} {p c u : E}

-- Cap area is continuous at every nonzero normal. A boundary point has an
-- active cap by compactness of the normal sphere.
private def cut (K : Set E) (c u : E) := K ∩ {x | 0 ≤ inner ℝ (x - c) u}

private lemma cut_eq (K : Set E) (c u : E) :
    cut K c u = K ∩ {x | inner ℝ c u ≤ inner ℝ x u} := by
  simp only [cut, inner_sub_left, sub_nonneg]

private lemma cut_closed (hK : IsCompact K) (c u : E) : IsClosed (cut K c u) :=
  hK.isClosed.inter (isClosed_le continuous_const (by fun_prop))

private lemma line_null (c : E) (hu : u ≠ 0) :
    volume {x | inner ℝ (x - c) u = 0} = 0 := by
  let H := LinearMap.ker (innerSL ℝ u).toLinearMap
  have hn : H ≠ ⊤ := by
    intro h
    have hm : u ∈ H := by rw [h]; trivial
    exact hu (inner_self_eq_zero.mp (show inner ℝ u u = 0 from hm))
  have he : {x | inner ℝ (x - c) u = 0} = (fun x => -c + x) ⁻¹' (H : Set E) := by
    ext x
    change inner ℝ (x - c) u = 0 ↔ inner ℝ u (-c + x) = 0
    rw [sub_eq_add_neg, add_comm x, real_inner_comm]
  rw [he, measure_preimage_add, Measure.addHaar_submodule volume H hn]

private lemma cut_cont (hK : IsCompact K) (c : E) (hu : u ≠ 0) :
    ContinuousAt (fun z : E × E => volume (cut K z.1 z.2)) (c, u) := by
  let F (z : E × E) := (cut K z.1 z.2).indicator (1 : E → ℝ)
  have hf : ContinuousAt (fun z => ∫ x, F z x) (c, u) := by
    change Tendsto (fun z => ∫ x, F z x) (𝓝 (c, u)) (𝓝 (∫ x, F (c,u) x))
    apply tendsto_integral_filter_of_dominated_convergence (F := F) (f := F (c,u))
      (K.indicator (1 : E → ℝ))
    · exact Eventually.of_forall fun z =>
        (stronglyMeasurable_const.indicator (cut_closed hK z.1 z.2).measurableSet).aestronglyMeasurable
    · refine Eventually.of_forall fun z => ae_of_all _ fun x => ?_
      by_cases hx : x ∈ K
      · by_cases hz : x ∈ cut K z.1 z.2 <;> simp [F, hx, hz]
      · simp [F, indicator, cut, hx]
    · exact (integrableOn_const (C := (1 : ℝ)) hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
    · filter_upwards [show ∀ᵐ x ∂volume, inner ℝ (x - c) u ≠ 0 from
        ae_iff.mpr (by simpa using line_null c hu)] with x hx
      have h : Continuous (fun z : E × E => inner ℝ (x - z.1) z.2) := by fun_prop
      apply tendsto_const_nhds.congr'
      rcases hx.lt_or_gt with hn | hn
      · filter_upwards [(h.continuousAt (x := (c,u))).eventually (gt_mem_nhds hn)] with z hz
        change inner ℝ (x - z.1) z.2 < 0 at hz
        have h1 : x ∉ cut K c u := by
          intro hc
          exact hn.not_ge hc.2
        have h2 : x ∉ cut K z.1 z.2 := by
          intro hc
          exact hz.not_ge hc.2
        change (cut K c u).indicator (1 : E → ℝ) x =
          (cut K z.1 z.2).indicator (1 : E → ℝ) x
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
      · filter_upwards [(h.continuousAt (x := (c,u))).eventually (lt_mem_nhds hn)] with z hz
        change 0 < inner ℝ (x - z.1) z.2 at hz
        have h1 : x ∈ cut K c u ↔ x ∈ K := by
          simp [cut, hn.le]
        have h2 : x ∈ cut K z.1 z.2 ↔ x ∈ K := by
          simp [cut, hz.le]
        change (cut K c u).indicator (1 : E → ℝ) x =
          (cut K z.1 z.2).indicator (1 : E → ℝ) x
        by_cases hK : x ∈ K
        · rw [Set.indicator_of_mem (h1.mpr hK), Set.indicator_of_mem (h2.mpr hK)]
        · rw [Set.indicator_of_notMem (fun h => hK (h1.mp h)),
            Set.indicator_of_notMem (fun h => hK (h2.mp h))]
  have he (z : E × E) : volume (cut K z.1 z.2) = ENNReal.ofReal (∫ x, F z x) := by
    unfold F
    rw [integral_indicator_one (cut_closed hK z.1 z.2).measurableSet, measureReal_def,
      ENNReal.ofReal_toReal (ne_of_lt (lt_of_le_of_lt (measure_mono (show cut K z.1 z.2 ⊆ K from inter_subset_left))
        hK.measure_lt_top))]
  rw [show (fun z : E × E => volume (cut K z.1 z.2)) =
    (fun z => ENNReal.ofReal (∫ x, F z x)) from funext he]
  exact ENNReal.continuous_ofReal.continuousAt.comp hf

private lemma lower (hK : IsCompact K) (hc : c ∈ floatingBody K t)
    (hu : u ≠ 0) : t ≤ volume (cut K c u) := by
  by_contra! h
  have he := (cut_cont hK c hu).eventually (gt_mem_nhds h)
  have ht : Tendsto (fun r : ℝ => (c - r • u, u)) (𝓝[>] 0) (𝓝 (c, u)) := by
    have hh : Continuous (fun r : ℝ => (c - r • u, u)) := by fun_prop
    simpa using (hh.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨r, hr, hr'⟩ := ((show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin).and (ht.eventually he)).exists
  change volume (cut K (c - r • u) u) < t at hr'
  rw [cut_eq] at hr'
  have hi := hc u hu _ hr'.le
  rw [inner_sub_left, real_inner_smul_left] at hi
  exact (sub_lt_self _ (mul_pos (show 0 < r from hr) (real_inner_self_pos.mpr hu))).not_ge hi

private lemma active (hK : IsCompact K) (hp : p ∈ frontier K) (hl : 0 < l)
    (hf : floatingBody K t = (fun y => l • y) '' K) :
    ∃ u : E, u ≠ 0 ∧ volume (cut K (l • p) u) ≤ t := by
  by_contra! hn
  have he : ∀ᶠ x in 𝓝 p, ∀ v ∈ Metric.sphere (0 : E) 1,
      t < volume (cut K (l • x) v) := by
    apply (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually
    intro v hv
    have hv' : v ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hv]; norm_num)
    have h : Continuous (fun z : E × E => (l • z.1, z.2)) := by fun_prop
    exact ((cut_cont hK (l • p) hv').comp
      (f := fun z : E × E => (l • z.1, z.2))
      (h.continuousAt (x := (p,v)))).eventually
      (lt_mem_nhds (hn v hv'))
  apply hp.2
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [he] with x hx
  have hi : l • x ∈ floatingBody K t := by
    intro v hv a ha
    by_contra! h
    have hvp := norm_pos_iff.mpr hv
    apply (hx (‖v‖⁻¹ • v) (mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hv))).not_ge
    refine (measure_mono ?_).trans ha
    rintro y ⟨hy, hle⟩
    refine ⟨hy, h.le.trans ?_⟩
    change 0 ≤ inner ℝ (y - l • x) (‖v‖⁻¹ • v) at hle
    rw [real_inner_smul_right, inner_sub_left] at hle
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hle (inv_pos.mpr hvp))
  rw [hf] at hi
  exact (smul_right_injective E hl.ne').mem_set_image.mp hi

private lemma nearPos {P : ℝ → Prop} (h : ∀ᶠ r in 𝓝 0, P r) : ∃ r, 0 < r ∧ P r :=
  ((show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin).and
    (h.filter_mono nhdsWithin_le_nhds)).exists

private lemma along {X : Type*} [TopologicalSpace X] (f : ℝ → X) (hf : Continuous f)
    {s : Set X} (hs : IsOpen s) (h : f 0 ∈ s) : ∃ r, 0 < r ∧ f r ∈ s :=
  nearPos ((hf.continuousAt (x := 0)).eventually (hs.mem_nhds h))

private lemma ray (hK : IsCompact K) (hc : c ∈ interior K) {v : E} (hv : v ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ c + r • v ∈ frontier K := by
  let f := fun r : ℝ => c + r • v
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨a, ha, ha'⟩ := along f hf isOpen_interior (by simpa [f] using hc)
  let g := fun x : E => inner ℝ (x - c) v / inner ℝ v v
  have hg : Continuous g := by unfold g; fun_prop
  have hi (r : ℝ) : g (f r) = r := by
    unfold g f
    rw [add_sub_cancel_left, real_inner_smul_left, mul_div_cancel_right₀ _
      (real_inner_self_pos.mpr hv).ne']
  have ht : IsCompact (f ⁻¹' K) :=
    (hK.image hg).of_isClosed_subset (hK.isClosed.preimage hf)
      (fun r hr => ⟨f r, hr, hi r⟩)
  obtain ⟨r, hr, hm⟩ := ht.exists_isMaxOn
    ⟨a, by simpa using interior_subset ha'⟩ continuousOn_id
  refine ⟨r, ha.trans_le (hm (by simpa using interior_subset ha')),
    subset_closure (show f r ∈ K from hr), ?_⟩
  intro h
  obtain ⟨b, hb, hb'⟩ := along (fun b => f (r + b)) (by fun_prop)
    isOpen_interior (by simpa [f] using h)
  exact (lt_add_of_pos_right r hb).not_ge
    (hm (by simpa using interior_subset hb'))

private lemma inside (hv : Convex ℝ K) (hc : c ∈ interior K) {v : E}
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : c + b • v ∈ K) :
    c + a • v ∈ interior K := by
  have h := ha.trans_lt hab
  have h' := hv.combo_interior_self_mem_interior hc hb
    (sub_pos.mpr ((div_lt_one h).mpr hab)) (div_nonneg ha h.le) (sub_add_cancel _ _)
  rwa [show (1 - a / b) • c + (a / b) • (c + b • v) = c + a • v by
    rw [smul_add, smul_smul, div_mul_cancel₀ _ h.ne']; module] at h'

private def flip (c x : E) := c + (c - x)

open scoped Pointwise in
private lemma flip_vol (c : E) (S : Set E) : volume (flip c '' S) = volume S := by
  have e : flip c '' S = (fun x => -(c + c) + x) ⁻¹' ((-1 : ℝ) • S) := by
    ext x
    change (∃ y ∈ S, c + (c - y) = x) ↔ ∃ y ∈ S, (-1 : ℝ) • y = -(c + c) + x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, by module⟩
    · rintro ⟨y, hy, he⟩
      refine ⟨y, hy, ?_⟩
      rw [neg_one_smul] at he
      rw [sub_eq_add_neg, he]
      abel
  rw [e, measure_preimage_add, Measure.addHaar_smul]
  simp

-- The reflected gain and the unpaired open set are disjoint subsets of the loss.
private lemma gain (hK : IsCompact K) {w : E} (hw : w ≠ 0)
    (hp : ∀ x ∈ K, inner ℝ (x - c) u < 0 → 0 ≤ inner ℝ (x - c) w → flip c x ∈ K)
    (hq : ∃ x ∈ interior K, 0 < inner ℝ (x - c) u ∧ inner ℝ (x - c) w < 0 ∧
      flip c x ∉ K) : volume (cut K c w) < volume (cut K c u) := by
  let A := cut K c u
  let B := cut K c w
  let D := (B \ A) \ {x | inner ℝ (x - c) w = 0}
  let S := ((interior K ∩ {x | 0 < inner ℝ (x - c) u}) ∩
    {x | inner ℝ (x - c) w < 0}) ∩ (flip c ⁻¹' K)ᶜ
  have hs : IsOpen S :=
    ((isOpen_interior.inter (isOpen_lt continuous_const (by fun_prop))).inter
      (isOpen_lt (by fun_prop) continuous_const)).inter
        (hK.isClosed.preimage (by unfold flip; fun_prop)).isOpen_compl
  obtain ⟨x, hx, hx₁, hx₂, hx₃⟩ := hq
  have hpos := hs.measure_pos volume ⟨x, ⟨⟨hx, hx₁⟩, hx₂⟩, hx₃⟩
  have hd : Disjoint (flip c '' D) S := by
    rw [Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ h
    exact h.2 (show flip c (flip c y) ∈ K by
      rw [show flip c (flip c y) = y by unfold flip; abel]
      exact hy.1.1.1)
  have hi : flip c '' D ∪ S ⊆ A \ B := by
    rintro z (⟨y, ⟨⟨⟨hy, hyw⟩, hyu⟩, hy0⟩, rfl⟩ | h)
    · have hn : inner ℝ (y - c) u < 0 := lt_of_not_ge fun h => hyu ⟨hy, h⟩
      have hh : 0 < inner ℝ (y - c) w := lt_of_le_of_ne hyw (Ne.symm hy0)
      have e : flip c y - c = -(y - c) := by unfold flip; abel
      refine ⟨⟨hp y hy hn hyw, ?_⟩, fun h => ?_⟩
      · change 0 ≤ inner ℝ (flip c y - c) u
        rw [e, inner_neg_left]
        linarith
      · have hh' : 0 ≤ inner ℝ (flip c y - c) w := h.2
        rw [e, inner_neg_left] at hh'
        linarith
    · refine ⟨?_, ?_⟩
      · refine ⟨interior_subset h.1.1.1, ?_⟩
        simp only [Set.mem_ofPred_eq]
        have hpos : 0 < inner ℝ (z - c) u := by simpa using h.1.1.2
        exact hpos.le
      · intro hb
        have hw0 : 0 ≤ inner ℝ (z - c) w := by simpa using hb.2
        have hneg : inner ℝ (z - c) w < 0 := by simpa using h.1.2
        exact not_le_of_gt hneg hw0
  have eq : volume D = volume (B \ A) := by
    exact measure_sdiff_null (line_null c hw)
  have fin {s : Set E} (h : s ⊆ K) : volume s ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono h) hK.measure_lt_top).ne
  have hb : volume (B \ A) < volume (A \ B) := by
    have hm := measure_mono (μ := volume) hi
    rw [measure_union hd hs.measurableSet, flip_vol, eq] at hm
    exact (ENNReal.lt_add_right (fin (s := B \ A) (fun _ h => h.1.1)) hpos.ne').trans_le hm
  change volume B < volume A
  rw [← measure_sdiff_add_inter B (cut_closed hK c u).measurableSet,
    ← measure_sdiff_add_inter A (cut_closed hK c w).measurableSet, inter_comm B]
  exact ENNReal.add_lt_add_right (fin (s := A ∩ B) (fun _ h => h.1.1)) hb

private def turn (u : E) : E := !₂[u 1, -u 0]

private lemma turn_dot (u : E) : inner ℝ (turn u) u = 0 := by
  rw [dot]
  change u 1 * u 0 + -u 0 * u 1 = 0
  ring

private lemma turn_ne (hu : u ≠ 0) : turn u ≠ 0 := by
  intro h
  apply hu
  have he : -u 0 = 0 := congrArg (fun x : E => x 1) h
  exact coords (neg_eq_zero.mp he) (congrArg (fun x : E => x 0) h)

private lemma perp {x : E} (hu : u ≠ 0) (hx : inner ℝ x u = 0) :
    ∃ r : ℝ, x = r • turn u := by
  rw [dot] at hx
  by_cases h : u 1 = 0
  · have h0 : u 0 ≠ 0 := fun h' => hu (coords h' h)
    rw [h, mul_zero, add_zero] at hx
    refine ⟨-(x 1 / u 0), coords ?_ ?_⟩
    · change x 0 = -(x 1 / u 0) * u 1
      rw [h, mul_zero, (mul_eq_zero.mp hx).resolve_right h0]
    · change x 1 = -(x 1 / u 0) * -u 0
      rw [neg_mul_neg, div_mul_cancel₀ _ h0]
  · refine ⟨x 0 / u 1, coords (div_mul_cancel₀ _ h).symm ?_⟩
    change x 1 = x 0 / u 1 * -u 0
    field_simp
    linarith

-- If the reflection of x is missing, tilt away from x. At tilt zero the
-- candidate gains reflect strictly inside K, uniformly by compactness.
private lemma midpoint (hK : IsCompact K) (hv : Convex ℝ K) (hc : c ∈ interior K)
    (hf : c ∈ floatingBody K t) (hu : u ≠ 0) (hcut : volume (cut K c u) ≤ t)
    {x : E} (hx : x ∈ K) (hx' : inner ℝ (x - c) u = 0) : flip c x ∈ K := by
  by_contra h
  let v := x - c
  have he : x = c + v := by unfold v; abel
  have hn : v ≠ 0 := by
    intro e
    rw [e, add_zero] at he
    exact h (by simp [flip, he, interior_subset hc])
  have hvp := real_inner_self_pos.mpr hn
  have hvu : inner ℝ v u = 0 := hx'
  have hy (y : E) (hy : y ∈ K) (h₁ : inner ℝ (y - c) u = 0)
      (h₂ : inner ℝ (y - c) v ≤ 0) : flip c y ∈ interior K := by
    obtain ⟨a, ha⟩ := perp hu h₁
    obtain ⟨b, hb⟩ := perp hu hvu
    have hb' : b ≠ 0 := fun h0 => hn (by rw [hb, h0, zero_smul])
    let r := -(a / b)
    have er : y - c = -(r • v) := by
      rw [ha, hb, smul_smul]
      simp [r, neg_mul, div_mul_cancel₀ _ hb']
    rw [er, inner_neg_left, real_inner_smul_left] at h₂
    have hr := nonneg_of_mul_nonneg_left (neg_nonpos.mp h₂) hvp
    have hr' : r < 1 := by
      by_contra! hge
      apply h
      have e : flip c x = r⁻¹ • y + (1 - r⁻¹) • c := by
        have hy' : y = c - r • v := by rw [← sub_add_cancel y c, er]; abel
        unfold flip
        rw [he, hy', smul_sub, smul_smul, inv_mul_cancel₀ (by linarith : r ≠ 0)]
        module
      rw [e]
      exact hv hy (interior_subset hc) (inv_nonneg.mpr hr)
        (sub_nonneg.mpr (inv_le_one_of_one_le₀ hge)) (by ring)
    rw [show flip c y = c + r • v by unfold flip; rw [← neg_sub y c, er, neg_neg]]
    exact inside hv hc hr hr' (by rwa [one_smul, ← he])
  let w := fun r : ℝ => u - r • v
  have ew : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ y ∈ K, inner ℝ (y - c) u ≤ 0 →
      inner ℝ (y - c) v ≤ 0 → 0 ≤ inner ℝ (y - c) (w r) → flip c y ∈ interior K := by
    apply hK.eventually_forall_of_forall_eventually
    intro y hmem
    have h₁ : Continuous (fun z : ℝ × E => inner ℝ (z.2 - c) u) := by fun_prop
    have h₂ : Continuous (fun z : ℝ × E => inner ℝ (z.2 - c) v) := by fun_prop
    have h₃ : Continuous (fun z : ℝ × E => inner ℝ (z.2 - c) (w z.1)) := by
      unfold w; fun_prop
    rcases lt_trichotomy (inner ℝ (y - c) u) 0 with hneg | hz | hpos
    · have hh : inner ℝ (y - c) (w 0) < 0 := by simpa [w] using hneg
      filter_upwards [(h₃.continuousAt (x := (0,y))).eventually (gt_mem_nhds hh)] with z hz'
      exact fun _ _ hle => False.elim (not_le_of_gt hz' hle)
    · by_cases hk : inner ℝ (y - c) v ≤ 0
      · have hh : Continuous (fun z : ℝ × E => flip c z.2) := by unfold flip; fun_prop
        filter_upwards [(hh.continuousAt (x := (0,y))).eventually
          (isOpen_interior.mem_nhds (hy y hmem hz hk))] with z hz'
        exact fun _ _ _ => hz'
      · filter_upwards [(h₂.continuousAt (x := (0,y))).eventually
          (lt_mem_nhds (lt_of_not_ge hk))] with z hz'
        exact fun _ hle => False.elim (not_le_of_gt hz' hle)
    · filter_upwards [(h₁.continuousAt (x := (0,y))).eventually (lt_mem_nhds hpos)] with z hz'
      exact fun hle => False.elim (not_le_of_gt hz' hle)
  obtain ⟨r, hr, hr'⟩ := nearPos ew
  have hwu : inner ℝ u (w r) = inner ℝ u u := by
    unfold w
    rw [inner_sub_right, real_inner_smul_right, real_inner_comm v u, hvu, mul_zero, sub_zero]
  have hw : w r ≠ 0 := by
    intro e
    rw [e, inner_zero_right] at hwu
    exact (real_inner_self_pos.mpr hu).ne hwu
  apply (lower hK hf hw).not_gt
  refine lt_of_lt_of_le (gain (u := u) (c := c) hK hw ?_ ?_) hcut
  · intro y hym hlt hle
    refine interior_subset (hr' y hym hlt.le ?_ hle)
    unfold w at hle
    rw [inner_sub_right, real_inner_smul_right] at hle
    exact (not_lt.mp fun hpos => by linarith [mul_pos hr hpos])
  · let S := (flip c ⁻¹' K)ᶜ ∩ {y | inner ℝ (y - c) (w r) < 0}
    have ho : IsOpen S := (hK.isClosed.preimage (by unfold flip; fun_prop)).isOpen_compl.inter
      (isOpen_lt (by fun_prop) continuous_const)
    have hxs : x ∈ S := by
      refine ⟨h, ?_⟩
      change inner ℝ v (u - r • v) < 0
      rw [inner_sub_right, real_inner_smul_right, hvu]
      exact sub_neg.mpr (mul_pos hr hvp)
    obtain ⟨a, ha, ha'⟩ := along (fun a : ℝ => c + (1-a) • v) (by fun_prop)
      (ho.inter (isOpen_lt
        (continuous_const : Continuous (fun _ : E => (0 : ℝ)))
        (show Continuous (fun y : E => inner ℝ (y - c) v) by fun_prop)))
      (by
        have hpt : c + (1 - (0 : ℝ)) • v = x := by simpa using he.symm
        rw [hpt]
        refine ⟨hxs, ?_⟩
        simp only [Set.mem_ofPred_eq]
        rw [show x - c = v by rw [he]; abel]
        exact hvp)
    have ham : 0 < 1-a := by
      have hh : 0 < inner ℝ (c + (1-a) • v - c) v := ha'.2
      rw [add_sub_cancel_left, real_inner_smul_left] at hh
      exact pos_of_mul_pos_left hh hvp.le
    have hm := inside hv hc ham.le (sub_lt_self 1 ha)
      (show c + (1 : ℝ) • v ∈ K by rwa [one_smul, ← he])
    obtain ⟨b, hb, hb'⟩ := along (fun b : ℝ => c + (1-a) • v + b • u)
      (by fun_prop) (isOpen_interior.inter ho) (by simpa using And.intro hm ha'.1)
    refine ⟨_, hb'.1, ?_, hb'.2.2, hb'.2.1⟩
    rw [show c + (1-a) • v + b • u - c = (1-a) • v + b • u by abel,
      inner_add_left, real_inner_smul_left, hvu, real_inner_smul_left, mul_zero, zero_add]
    exact mul_pos hb (real_inner_self_pos.mpr hu)

-- Two contacts would make the chord invariant under a nonzero translation.
private lemma strict_line (hK : IsCompact K) (hv : Convex ℝ K) (h0 : (0 : E) ∈ interior K)
    (hl : 0 < l) (hl' : l < 1) (hf : floatingBody K t = (fun y => l • y) '' K)
    (hp : p ∈ K) (hu : u ≠ 0) (ha : volume (cut K (l • p) u) ≤ t)
    (y : E) (hy : y ∈ K) (hy' : inner ℝ p u ≤ inner ℝ y u) : y = p := by
  have hi (z : E) (hz : z ∈ K) : l • z ∈ interior K := by
    simpa using inside hv h0 hl.le hl' (v := z) (by simpa using hz)
  have hj (z : E) (hz : z ∈ K) : l • z ∈ floatingBody K t := by
    rw [hf]
    exact ⟨z,hz,rfl⟩
  have eq : inner ℝ (l • y) u = inner ℝ (l • p) u := by
    apply le_antisymm
    · exact hj y hy u hu _ (by rwa [← cut_eq])
    · simp only [real_inner_smul_left]
      exact mul_le_mul_of_nonneg_left hy' hl.le
  have hb : volume (cut K (l • y) u) ≤ t := by rwa [cut_eq, eq, ← cut_eq]
  let d := l • y - l • p
  let S := K ∩ {z | inner ℝ z u = inner ℝ (l • p) u}
  have hs : IsCompact S := hK.inter_right (isClosed_eq (by fun_prop) continuous_const)
  obtain ⟨z, hz, hm⟩ := hs.exists_isMaxOn ⟨l • p, interior_subset (hi p hp), rfl⟩
    (show Continuous (fun x => inner ℝ x d) by fun_prop).continuousOn
  have hz' : inner ℝ (z - l • p) u = 0 := by rw [inner_sub_left, hz.2, sub_self]
  have h₁ := midpoint hK hv (hi p hp) (hj p hp) hu ha hz.1 hz'
  have h₂ : inner ℝ (flip (l • p) z - l • y) u = 0 := by
    unfold flip
    rw [inner_sub_left, inner_add_left, inner_sub_left, eq, hz.2]
    ring
  have h₃ := midpoint hK hv (hi y hy) (hj y hy) hu hb h₁ h₂
  rw [show flip (l • y) (flip (l • p) z) = z + (2 : ℝ) • d by unfold flip d; module] at h₃
  have hm' : inner ℝ (z + (2 : ℝ) • d) d ≤ inner ℝ z d := hm (show z + (2 : ℝ) • d ∈ S from
    ⟨h₃, by
      change inner ℝ (z + (2 : ℝ) • d) u = _
      unfold d
      rw [inner_add_left, real_inner_smul_left, inner_sub_left, eq, hz.2]
      ring⟩)
  rw [inner_add_left, real_inner_smul_left] at hm'
  by_contra hn
  have hd : d ≠ 0 := by
    intro h
    apply hn
    exact (smul_right_injective E hl.ne') (sub_eq_zero.mp h)
  linarith [real_inner_self_pos.mpr hd]

private def pt (x y : ℝ) : E := !₂[x,y]

@[simp] private lemma px (x y : ℝ) : pt x y 0 = x := rfl
@[simp] private lemma py (x y : ℝ) : pt x y 1 = y := rfl

private lemma cpt : Continuous (fun z : ℝ × ℝ => pt z.1 z.2) := by
  change Continuous (fun z : ℝ × ℝ => WithLp.toLp 2 (![z.1,z.2] : Fin 2 → ℝ))
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    (show Continuous (fun z : ℝ × ℝ => (![z.1,z.2] : Fin 2 → ℝ)) from ?_)
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

private def quad (K : Set E) := {x ∈ frontier K | 0 ≤ x 0 ∧ 0 ≤ x 1}

private def foldP (x : E) := pt |x 0| |x 1|

-- Scale the normal so that its quarter turn is exactly half the chord vector.
private def chord (K : Set E) (l : ℝ) (p n : E) : Prop :=
  p ∈ quad K ∧ 0 ≤ n 0 ∧ 0 ≤ n 1 ∧
  l • p + turn n ∈ frontier K ∧ l • p - turn n ∈ frontier K ∧
  ∀ z ∈ K, inner ℝ z n ≤ inner ℝ p n

-- From here on we need only the geometric data below.
private structure Body (K : Set E) (l : ℝ) : Prop where
  compact : IsCompact K
  conv : Convex ℝ K
  origin : (0 : E) ∈ interior K
  pos : 0 < l
  small : l < 1
  sx : ∀ p ∈ K, pt (-p 0) (p 1) ∈ K
  sy : ∀ p ∈ K, pt (p 0) (-p 1) ∈ K
  support : ∀ p ∈ quad K, ∃ n : E, (0 < p 0 → 0 < n 0) ∧ (0 < p 1 → 0 < n 1) ∧
    (∀ y ∈ K, inner ℝ p n ≤ inner ℝ y n → y = p) ∧
    (0 < p 0 → 0 < p 1 → chord K l p n)

private lemma closed_mem (hK : IsCompact K) (hp : p ∈ frontier K) : p ∈ K :=
  hK.isClosed.closure_subset hp.1

private lemma makeBody (hK : IsCompact K) (hv : Convex ℝ K) (h0 : (0 : E) ∈ interior K)
    (hl : 0 < l) (hl' : l < 1) (hf : floatingBody K t = (fun y => l • y) '' K)
    (sx : ∀ p ∈ K, pt (-p 0) (p 1) ∈ K) (sy : ∀ p ∈ K, pt (p 0) (-p 1) ∈ K) :
    Body K l := by
  refine ⟨hK, hv, h0, hl, hl', sx, sy, ?_⟩
  rintro p ⟨hp,hx,hy⟩
  have hpk := closed_mem hK hp
  obtain ⟨u, hu, ha⟩ := active hK hp hl hf
  have hs := strict_line hK hv h0 hl hl' hf hpk hu ha
  have hs' (y : E) (hy : y ∈ K) : inner ℝ y u ≤ inner ℝ p u := by
    by_contra! h
    exact h.ne (congrArg (fun z => inner ℝ z u) (hs y hy h.le).symm)
  have hux : 0 < p 0 → 0 < u 0 := by
    intro h
    by_contra! hn
    have eq := hs _ (sx p hpk) (by
      simp only [dot, px, py]
      linarith [mul_nonpos_of_nonneg_of_nonpos h.le hn])
    have h' : -p 0 = p 0 := congrArg (fun z : E => z 0) eq
    linarith
  have huy : 0 < p 1 → 0 < u 1 := by
    intro h
    by_contra! hn
    have eq := hs _ (sy p hpk) (by
      simp only [dot, px, py]
      linarith [mul_nonpos_of_nonneg_of_nonpos h.le hn])
    have h' : -p 1 = p 1 := congrArg (fun z : E => z 1) eq
    linarith
  have hc : l • p ∈ interior K := by
    simpa using inside hv h0 hl.le hl' (v := p) (by simpa using hpk)
  obtain ⟨a,ha',ha₁⟩ := ray hK hc (turn_ne hu)
  obtain ⟨b,hb',hb₁⟩ := ray hK hc (neg_ne_zero.mpr (turn_ne hu))
  rw [smul_neg, ← sub_eq_add_neg] at hb₁
  have hj : l • p ∈ floatingBody K t := by rw [hf]; exact ⟨p,hpk,rfl⟩
  have hb₂ := midpoint hK hv hc hj hu ha (closed_mem hK hb₁) (by
    rw [show l • p - b • turn u - l • p = -(b • turn u) by abel, inner_neg_left, real_inner_smul_left, turn_dot, mul_zero, neg_zero])
  have ha₂ := midpoint hK hv hc hj hu ha (closed_mem hK ha₁) (by
    rw [add_sub_cancel_left, real_inner_smul_left, turn_dot, mul_zero])
  unfold flip at ha₂ hb₂
  rw [sub_sub_cancel] at hb₂
  rw [show l • p - (l • p + a • turn u) = a • (-turn u) by module] at ha₂
  have eq : a = b := by
    rcases lt_trichotomy a b with h | h | h
    · exact (ha₁.2 (inside hv hc ha'.le h hb₂)).elim
    · exact h
    · rw [sub_eq_add_neg, ← smul_neg] at hb₁
      exact (hb₁.2 (inside hv hc hb'.le h ha₂)).elim
  subst b
  refine ⟨a • u, fun h => mul_pos ha' (hux h), fun h => mul_pos ha' (huy h), ?_, ?_⟩
  · intro y hym h
    rw [real_inner_smul_right, real_inner_smul_right] at h
    exact hs y hym ((mul_le_mul_iff_right₀ ha').mp h)
  · intro hx' hy'
    have e : turn (a • u) = a • turn u :=
      coords rfl (show -(a * u 0) = a * -u 0 by ring)
    refine ⟨⟨hp,hx,hy⟩, (mul_pos ha' (hux hx')).le, (mul_pos ha' (huy hy')).le,
      by rwa [e], by rwa [e], ?_⟩
    intro z hz
    rw [real_inner_smul_right, real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (hs' z hz) ha'.le

variable {q n : E}

private lemma Body.abs_mem (H : Body K l) {x : E} (hx : x ∈ K) : foldP x ∈ K := by
  unfold foldP
  rcases le_total 0 (x 0) with h | h <;> rcases le_total 0 (x 1) with k | k
  · rw [abs_of_nonneg h, abs_of_nonneg k, show pt (x 0) (x 1) = x from coords rfl rfl]
    exact hx
  · rw [abs_of_nonneg h, abs_of_nonpos k]; exact H.sy _ hx
  · rw [abs_of_nonpos h, abs_of_nonneg k]; exact H.sx _ hx
  · rw [abs_of_nonpos h, abs_of_nonpos k]; exact H.sx _ (H.sy _ hx)

private lemma Body.fold (H : Body K l) {x : E} (hx : x ∈ frontier K) :
    foldP x ∈ quad K := by
  refine ⟨⟨subset_closure (H.abs_mem (closed_mem H.compact hx)), ?_⟩, abs_nonneg _, abs_nonneg _⟩
  intro hi
  have refl (f : E → E) (hf : Continuous f) (hf' : ∀ y ∈ K, f y ∈ K)
      ⦃z : E⦄ (hz : f z ∈ interior K) (he : ∀ y, f (f y) = y) : z ∈ interior K := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [(hf.continuousAt (x := z)).eventually (isOpen_interior.mem_nhds hz)] with y hy
    simpa only [he] using hf' _ (interior_subset hy)
  have sx := refl (fun y => pt (-y 0) (y 1)) (cpt.comp (by fun_prop :
    Continuous (fun y : E => (-y 0,y 1)))) H.sx
  have sy := refl (fun y => pt (y 0) (-y 1)) (cpt.comp (by fun_prop :
    Continuous (fun y : E => (y 0,-y 1)))) H.sy
  apply hx.2
  unfold foldP at hi
  rcases le_total 0 (x 0) with h | h <;> rcases le_total 0 (x 1) with k | k
  · rwa [abs_of_nonneg h, abs_of_nonneg k, show pt (x 0) (x 1) = x from coords rfl rfl] at hi
  · rw [abs_of_nonneg h, abs_of_nonpos k] at hi
    exact sy (z := x) hi fun y => coords rfl (neg_neg _)
  · rw [abs_of_nonpos h, abs_of_nonneg k] at hi
    exact sx (z := x) hi fun y => coords (neg_neg _) rfl
  · rw [abs_of_nonpos h, abs_of_nonpos k] at hi
    exact sy (z := x) (sx (z := pt (x 0) (-x 1)) hi fun y => coords (neg_neg _) rfl)
      fun y => coords rfl (neg_neg _)

private lemma Body.mem (H : Body K l) (hp : p ∈ quad K) : p ∈ K := closed_mem H.compact hp.1

private lemma Body.dom (H : Body K l) (hp : p ∈ quad K) (hq : q ∈ K)
    (hx : p 0 ≤ q 0) (hy : p 1 ≤ q 1) : q = p := by
  obtain ⟨v,h₁,h₂,hs,_⟩ := H.support p hp
  let x := if v 0 < 0 then -q 0 else q 0
  let y := if v 1 < 0 then -q 1 else q 1
  have hm : pt x y ∈ K := by
    unfold x y
    split <;> split
    · exact H.sx _ (H.sy _ hq)
    · exact H.sx _ hq
    · exact H.sy _ hq
    · rwa [show pt (q 0) (q 1) = q from coords rfl rfl]
  have h (a b d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hd : 0 < a → 0 < d) :
      a*d ≤ (if d < 0 then -b else b)*d := by
    split
    next h =>
      have : a = 0 := by
        by_contra! hn
        exact (hd (lt_of_le_of_ne ha (Ne.symm hn))).not_gt h
      rw [this, zero_mul]
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (ha.trans hab)) h.le
    next h => exact mul_le_mul_of_nonneg_right hab (le_of_not_gt h)
  have he := hs _ hm (by rw [dot,dot]; exact add_le_add (h _ _ _ hp.2.1 hx h₁) (h _ _ _ hp.2.2 hy h₂))
  have eq : foldP (pt x y) = q := by
    apply coords <;> simp only [foldP,px,py,x,y] <;> split <;>
      simp [abs_of_nonneg (hp.2.1.trans hx), abs_of_nonneg (hp.2.2.trans hy)]
  rw [he] at eq
  exact eq.symm.trans (coords (abs_of_nonneg hp.2.1) (abs_of_nonneg hp.2.2))

private lemma Body.order (H : Body K l) (hp : p ∈ quad K) (hq : q ∈ quad K)
    (hx : p 0 < q 0) : q 1 < p 1 := by
  by_contra! hn
  exact hx.ne (congrArg (fun z : E => z 0) (H.dom hp (H.mem hq) hx.le hn).symm)

private lemma Body.same (H : Body K l) (hp : p ∈ quad K) (hq : q ∈ quad K)
    (hx : p 0 = q 0) : p = q := by
  rcases le_total (p 1) (q 1) with h | h
  · exact (H.dom hp (H.mem hq) hx.le h).symm
  · exact H.dom hq (H.mem hp) hx.ge h

private def left (l : ℝ) (p n : E) := foldP (l • p - turn n)
private def right (l : ℝ) (p n : E) := foldP (l • p + turn n)

private lemma lx : left l p n 0 = |l*p 0 - n 1| := rfl
private lemma ly : left l p n 1 = |l*p 1 + n 0| := by
  change |l*p 1 - -n 0| = _
  rw [sub_neg_eq_add]
private lemma rx : right l p n 0 = |l*p 0 + n 1| := rfl
private lemma ry : right l p n 1 = |l*p 1 - n 0| := by
  change |l*p 1 + -n 0| = _
  rw [sub_eq_add_neg]

private lemma Body.ends (H : Body K l) (h : chord K l p n) :
    left l p n ∈ quad K ∧ right l p n ∈ quad K :=
  ⟨H.fold h.2.2.2.2.1, H.fold h.2.2.2.1⟩

private lemma Body.chord_cases (H : Body K l) (h : chord K l p n) :
    (0 < p 0 ∧ 0 < p 1 ∧ 0 < n 0 ∧ 0 < n 1 ∧ left l p n 0 < right l p n 0) ∨
    (0 < left l p n 0 ∧ 0 < right l p n 1 ∧ left l p n = right l p n) := by
  obtain ⟨ha,hb⟩ := H.ends h
  have hx := h.1.2.1
  have hy := h.1.2.2
  have hd := h.2.2.1
  have he := h.2.1
  have hl := H.pos
  have hne : n ≠ 0 := by
    intro e
    have hm := h.2.2.2.1
    rw [e, show turn 0 = 0 from coords rfl (neg_zero), add_zero] at hm
    apply hm.2
    simpa using inside H.conv H.origin hl.le H.small (v := p) (by simpa using H.mem h.1)
  have hle : left l p n 0 ≤ right l p n 0 := by
    rw [lx,rx,abs_of_nonneg (by positivity : 0 ≤ l*p 0+n 1),abs_le]
    constructor <;> linarith [mul_nonneg hl.le hx]
  rcases hle.eq_or_lt with eq | lt
  · right
    have eq' := H.same ha hb eq
    refine ⟨?_, ?_, eq'⟩
    · rw [eq, rx]
      by_contra! hn
      have hz := le_antisymm hn (abs_nonneg _)
      have hz' := abs_eq_zero.mp hz
      have hd0 : n 1 = 0 := by linarith [mul_nonneg hl.le hx]
      have hx0 : p 0 = 0 := (mul_eq_zero.mp (by linarith : l * p 0 = 0)).resolve_left hl.ne'
      have hy' : 0 < p 1 := lt_of_le_of_ne hy fun e =>
        h.1.1.2 ((coords hx0 e.symm : p = 0).symm ▸ H.origin)
      have he' : 0 < n 0 := lt_of_le_of_ne he fun e => hne (coords e.symm hd0)
      have ey : left l p n 1 = right l p n 1 := congrArg (fun z : E => z 1) eq'
      rw [ly,ry,abs_of_pos (by positivity : 0 < l*p 1+n 0)] at ey
      exact (abs_lt.mpr ⟨by linarith [mul_pos hl hy'], by linarith⟩ : |l*p 1-n 0| <
        l*p 1+n 0).ne ey.symm
    · rw [← eq', ly, abs_of_nonneg (by positivity : 0 ≤ l*p 1+n 0)]
      by_contra! hn
      have he0 : n 0 = 0 := by linarith [mul_nonneg hl.le hy]
      have hy0 : p 1 = 0 :=
        (mul_eq_zero.mp (by linarith [mul_nonneg hl.le hy] : l * p 1 = 0)).resolve_left hl.ne'
      have hx' : 0 < p 0 := lt_of_le_of_ne hx fun e =>
        h.1.1.2 ((coords e.symm hy0 : p = 0).symm ▸ H.origin)
      have hd' : 0 < n 1 := lt_of_le_of_ne hd fun e => hne (coords he0 e.symm)
      rw [lx,rx,abs_of_pos (by positivity : 0 < l*p 0+n 1)] at eq
      exact (abs_lt.mpr ⟨by linarith [mul_pos hl hx'], by linarith⟩ : |l*p 0-n 1| <
        l*p 0+n 1).ne eq
  · left
    have ht := H.order ha hb lt
    refine ⟨?_, ?_, ?_, ?_, lt⟩
    · exact hx.lt_of_ne fun e => by simp [lx,rx,← e] at lt
    · exact hy.lt_of_ne fun e => by simp [ly,ry,← e] at ht
    · exact he.lt_of_ne fun e => by simp [ly,ry,← e] at ht
    · exact hd.lt_of_ne fun e => by simp [lx,rx,← e] at lt

private lemma Body.qcompact (H : Body K l) : IsCompact (quad K) :=
  H.compact.of_isClosed_subset (isClosed_frontier.inter
    ((isClosed_le (continuous_const : Continuous (fun _ : E => (0 : ℝ))) cont0).inter
      (isClosed_le (continuous_const : Continuous (fun _ : E => (0 : ℝ))) cont1)))
    fun _ h => H.mem h

private lemma turn_cont : Continuous turn :=
  cpt.comp (show Continuous (fun z : E => (z 1,-z 0)) by fun_prop)

private lemma Body.cc (H : Body K l) :
    IsCompact {z : E × E | chord K l z.1 z.2} := by
  let f := fun z : E × E => (z.1, turn (l • z.1 - z.2))
  have hf : Continuous f := continuous_fst.prodMk (turn_cont.comp (by fun_prop :
    Continuous (fun z : E × E => l • z.1 - z.2)))
  apply ((H.compact.prod H.compact).image hf).of_isClosed_subset
  · have hs : IsClosed {z : E × E | ∀ y ∈ K, inner ℝ y z.2 ≤ inner ℝ z.1 z.2} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun y => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)
    have ha : Continuous (fun z : E × E => l • z.1) :=
      Continuous.const_smul continuous_fst l
    have hb : Continuous (fun z : E × E => turn z.2) :=
      turn_cont.comp continuous_snd
    have h₁ : Continuous (fun z : E × E => l • z.1 + turn z.2) :=
      Continuous.congr (Continuous.add ha hb) (by intro z; rfl)
    have h₂ : Continuous (fun z : E × E => l • z.1 - turn z.2) :=
      Continuous.congr (Continuous.sub ha hb) (by intro z; rfl)
    exact (H.qcompact.isClosed.preimage continuous_fst).inter
      ((isClosed_le continuous_const (by fun_prop : Continuous (fun z : E × E => z.2 0))).inter
      ((isClosed_le continuous_const (by fun_prop : Continuous (fun z : E × E => z.2 1))).inter
      ((isClosed_frontier.preimage h₁).inter ((isClosed_frontier.preimage h₂).inter hs))))
  · rintro ⟨p,n⟩ h
    change chord K l p n at h
    refine ⟨(p,l • p + turn n), ⟨H.mem h.1,closed_mem H.compact h.2.2.2.1⟩, ?_⟩
    change (p,turn (l • p - (l • p + turn n))) = (p,n)
    rw [show l • p - (l • p + turn n) = -turn n by abel,
      show turn (-turn n) = n from coords (neg_neg _) (neg_neg _)]

private def F (k : ℝ) (p : E) := k * p 0 ^ 2 + p 1 ^ 2
private def slope (p n : E) := p 1 * n 0 / (p 0 * n 1)

private lemma Body.get (H : Body K l) (hp : p ∈ quad K) (hx : 0 < p 0) (hy : 0 < p 1) :
    ∃ n : E, chord K l p n ∧ 0 < n 0 ∧ 0 < n 1 := by
  obtain ⟨n,ha,hb,_,hc⟩ := H.support p hp
  exact ⟨n,hc hx hy,ha hx,hb hy⟩

private lemma Body.sample (H : Body K l) : ∃ p ∈ quad K, 0 < p 0 ∧ 0 < p 1 := by
  obtain ⟨r,hr,hr'⟩ := ray H.compact H.origin
    (show pt 1 1 ≠ 0 from fun e => one_ne_zero (congrArg (fun z : E => z 0) e))
  rw [zero_add] at hr'
  have hx : 0 < (r • pt 1 1) 0 := by change 0 < r*1; simpa using hr
  have hy : 0 < (r • pt 1 1) 1 := by change 0 < r*1; simpa using hr
  exact ⟨_,⟨hr',hx.le,hy.le⟩,hx,hy⟩

private lemma Body.between (H : Body K l) (hp : p ∈ quad K) (hq : q ∈ quad K)
    {x : ℝ} (ha : p 0 < x) (hb : x < q 0) : ∃ z ∈ quad K, z 0 = x := by
  let a := (x - p 0) / (q 0 - p 0)
  have hd := sub_pos.mpr (ha.trans hb)
  have hu : 0 ≤ a := div_nonneg (by linarith) hd.le
  have hv : 0 ≤ 1-a := sub_nonneg.mpr ((div_le_one hd).mpr (by linarith))
  let z := (1-a) • p + a • q
  have hz : z ∈ K := H.conv (H.mem hp) (H.mem hq) hv hu (sub_add_cancel _ _)
  have hx : z 0 = x := by
    change (1-a)*p 0 + a*q 0 = x
    have he : a * (q 0 - p 0) = x - p 0 := div_mul_cancel₀ _ hd.ne'
    linarith
  have hy : 0 ≤ z 1 := add_nonneg (mul_nonneg hv hp.2.2) (mul_nonneg hu hq.2.2)
  have hc : IsCompact (K ∩ {z | z 0 = x}) :=
    H.compact.inter_right (isClosed_eq (by fun_prop) continuous_const)
  obtain ⟨w, hw, hm⟩ := hc.exists_isMaxOn ⟨z,hz,hx⟩
    (show Continuous (fun z : E => z 1) by fun_prop).continuousOn
  refine ⟨w, ⟨⟨subset_closure hw.1,?_⟩, show 0 ≤ w 0 by rw [hw.2]; exact hp.2.1.trans ha.le,
    hy.trans (hm (show z ∈ K ∩ {z | z 0 = x} from ⟨hz,hx⟩))⟩, hw.2⟩
  intro hi
  obtain ⟨r,hr,hr'⟩ := along (fun r : ℝ => w + r • pt 0 1) (by fun_prop)
    isOpen_interior (by simpa using hi)
  have h : (w + r • pt 0 1) 1 ≤ w 1 :=
    hm (show w + r • pt 0 1 ∈ K ∩ {z | z 0 = x} from
      ⟨interior_subset hr', by change w 0 + r*0 = x; rw [mul_zero, add_zero, hw.2]⟩)
  change w 1 + r*1 ≤ w 1 at h
  linarith

-- A strict upper bound k on the ratios makes a minimum of F k impossible
-- away from the left endpoint. Compare the support there to a nearby point.
private lemma Body.monoAux (H : Body K l) (hp : p ∈ quad K) (hq : q ∈ quad K)
    (hx : p 0 < q 0) {k : ℝ} (_hk : 0 < k)
    (hb : ∀ z n, chord K l z n → p 0 < z 0 → z 0 ≤ q 0 → 0 < z 1 → slope z n < k)
    (hy : 0 < q 1) : F k p ≤ F k q := by
  let S := quad K ∩ {z | p 0 ≤ z 0 ∧ z 0 ≤ q 0}
  have hc : IsCompact S := by
    refine H.qcompact.inter_right ?_
    show IsClosed {z : E | p 0 ≤ z 0 ∧ z 0 ≤ q 0}
    exact (isClosed_le (continuous_const : Continuous (fun _ : E => p 0)) cont0).inter
      (isClosed_le cont0 (continuous_const : Continuous (fun _ : E => q 0)))
  obtain ⟨z, hz, hm⟩ := hc.exists_isMinOn ⟨p,hp,le_rfl,hx.le⟩
    (show Continuous (F k) by unfold F; fun_prop).continuousOn
  suffices F k p ≤ F k z from this.trans (hm (show q ∈ S from ⟨hq,hx.le,le_rfl⟩))
  rcases hz.2.1.eq_or_lt with h | h
  · rw [H.same hp hz.1 h]
  have hzy : 0 < z 1 := by
    rcases hz.2.2.eq_or_lt with he | he
    · rwa [H.same hz.1 hq he]
    exact hy.trans (H.order hz.1 hq he)
  have hzx := hp.2.1.trans_lt h
  obtain ⟨n,hn,hnx,hny⟩ := H.get hz.1 hzx hzy
  have ht := (div_lt_iff₀ (mul_pos hzx hny)).mp (hb z n hn h hz.2.2 hzy)
  change z 1 * n 0 < k * (z 0 * n 1) at ht
  let G := fun r : ℝ => k * (z 0 + (z 0 - r)) * n 1 -
    n 0 * (2*z 1 + r*(n 0/n 1))
  have hg : Continuous G := by unfold G; fun_prop
  have hg0 : 0 < G 0 := by unfold G; linarith
  obtain ⟨r,hr,hr',hr''⟩ := nearPos ((gt_mem_nhds (sub_pos.mpr h)).and
    ((hg.continuousAt (x := 0)).eventually (lt_mem_nhds hg0)))
  have hra : p 0 < z 0 - r := by linarith
  have hrb : z 0 - r < z 0 := sub_lt_self _ hr
  obtain ⟨w,hw,hwx⟩ := H.between hp hz.1 hra hrb
  have hmw : F k z ≤ F k w := hm (show w ∈ S from ⟨hw, by rw [hwx]; exact hra.le,
    by rw [hwx]; exact hrb.le.trans hz.2.2⟩)
  have hs := hn.2.2.2.2.2 w (H.mem hw)
  rw [dot,dot,hwx] at hs
  have hv : w 1 - z 1 ≤ r * (n 0/n 1) := by
    rw [← mul_div_assoc, le_div_iff₀ hny]
    linarith
  have ht' : (w 1 + z 1) * n 0 < k * (z 0 + w 0) * n 1 := by
    rw [hwx]
    unfold G at hr''
    linarith [mul_le_mul_of_nonneg_left hv hnx.le]
  have hv' : (w 1 - z 1) * n 1 ≤ r * n 0 := by linarith
  have hfin := mul_le_mul_of_nonneg_left hv' (add_nonneg hw.2.2 hzy.le)
  have hfin' := mul_lt_mul_of_pos_left ht' hr
  rw [hwx] at hfin'
  unfold F at hmw
  rw [hwx] at hmw
  linarith only [hfin, hfin', mul_le_mul_of_nonneg_right hmw hny.le]

private lemma Body.mono (H : Body K l) (hp : p ∈ quad K) (hq : q ∈ quad K)
    (hx : p 0 ≤ q 0) {k : ℝ} (hk : 0 < k)
    (hb : ∀ z n, chord K l z n → p 0 < z 0 → z 0 ≤ q 0 → 0 < z 1 → slope z n ≤ k) :
    F k p ≤ F k q := by
  by_contra! hn
  have ht : ∀ᶠ r : ℝ in 𝓝 0, F (k+r) q < F (k+r) p :=
    (isOpen_lt (by unfold F; fun_prop : Continuous (fun r => F (k+r) q))
      (by unfold F; fun_prop : Continuous (fun r => F (k+r) p))).mem_nhds (by simpa using hn)
  obtain ⟨r,hr,hr'⟩ := nearPos ht
  let S := quad K ∩ {z | z 0 ≤ q 0 ∧ F (k+r) p ≤ F (k+r) z}
  have hc : IsCompact S := by
    refine H.qcompact.inter_right ?_
    show IsClosed {z : E | z 0 ≤ q 0 ∧ F (k+r) p ≤ F (k+r) z}
    have hF : Continuous (F (k+r)) := by unfold F; fun_prop
    exact (isClosed_le cont0 (continuous_const : Continuous (fun _ : E => q 0))).inter
      (isClosed_le (continuous_const : Continuous (fun _ : E => F (k+r) p)) hF)
  obtain ⟨z,hz,hm⟩ := hc.exists_isMaxOn ⟨p,hp,hx,le_rfl⟩
    (show Continuous (fun z : E => z 0) by fun_prop).continuousOn
  have hzq : z 0 < q 0 := hz.2.1.lt_of_ne fun e =>
    hr'.not_ge (H.same hz.1 hq e ▸ hz.2.2)
  obtain ⟨x,h₁,h₂⟩ := exists_between hzq
  obtain ⟨w,hw,hw'⟩ := H.between hz.1 hq h₁ h₂
  rw [← hw'] at h₁ h₂
  have hw₁ := h₁.trans_le (hm (show w ∈ S from
    ⟨hw,h₂.le,H.monoAux hp hw ((show p 0 ≤ z 0 from hm (show p ∈ S from
      ⟨hp,hx,le_rfl⟩)).trans_lt h₁) (add_pos hk hr)
      (fun a b hab ha ha' hy => (hb a b hab ha (ha'.trans h₂.le) hy).trans_lt
        (lt_add_of_pos_right k hr)) (hq.2.2.trans_lt (H.order hw hq h₂))⟩))
  exact lt_irrefl _ hw₁

private lemma fdiff (l k : ℝ) (p n : E) :
    F k (right l p n) - F k (left l p n) = 4*l*(k*(p 0*n 1)-p 1*n 0) := by
  simp only [F, lx, ly, rx, ry, sq_abs]
  ring

-- The gap between the two values of F on a chord gives the secant identity.
-- Near either axis both folded endpoints are away from the axes. Thus the
-- maximum over an interior compact set controls all the remaining slopes.
private lemma Body.peak (H : Body K l) :
    ∃ k : ℝ, 0 < k ∧ (∀ p ∈ quad K, ∀ q ∈ quad K, p 0 ≤ q 0 → F k p ≤ F k q) ∧
      ∃ p ∈ quad K, ∃ q ∈ quad K, p 0 < q 0 ∧ F k p = F k q := by
  obtain ⟨a,ha,hax,hay⟩ := H.sample
  obtain ⟨b,hb,_,_⟩ := H.get ha hax hay
  let m := fun x : E => min (x 0) (x 1)
  let d := fun z : E × E => max (m z.1) (min (left l z.1 z.2 0) (right l z.1 z.2 1))
  have hd : Continuous d := by
    simp only [d,m,lx,ry]
    fun_prop
  obtain ⟨z,hz,hm⟩ := H.cc.exists_isMinOn ⟨(a,b),hb⟩ hd.continuousOn
  let δ := min (d z) (m a)
  have hd0 : 0 < δ := by
    refine lt_min ?_ (lt_min hax hay)
    rcases H.chord_cases hz with ⟨hx,hy,_⟩ | ⟨hx,hy,_⟩
    · exact lt_max_of_lt_left (lt_min hx hy)
    · exact lt_max_of_lt_right (lt_min hx hy)
  let S := {z : E × E | chord K l z.1 z.2} ∩ {z | δ ≤ m z.1}
  have hc : IsCompact S := H.cc.inter_right (isClosed_le continuous_const
    (show Continuous (fun z : E × E => m z.1) by unfold m; fun_prop))
  have aux (w : E × E) (hw : w ∈ S) : 0 < w.1 0 ∧ 0 < w.1 1 ∧
      0 < w.2 0 ∧ 0 < w.2 1 ∧ left l w.1 w.2 0 < right l w.1 w.2 0 := by
    rcases H.chord_cases hw.1 with h | ⟨_,_,e⟩
    · exact h
    have hx := hd0.trans_le (le_min_iff.mp hw.2).1
    have hy := hd0.trans_le (le_min_iff.mp hw.2).2
    have hl := H.pos
    have he := congrArg (F 1) e
    have hi := congrArg (F 2) e
    have ec (k : ℝ) (h : F k (left l w.1 w.2) = F k (right l w.1 w.2)) :
        k*(w.1 0*w.2 1)-w.1 1*w.2 0 = 0 := by
      have hd' := fdiff l k w.1 w.2
      rw [h,sub_self] at hd'
      exact (mul_eq_zero.mp hd'.symm).resolve_left (by positivity)
    have ex := ec 1 he
    have ey := ec 2 hi
    have en : w.2 = 0 := coords
      ((mul_eq_zero.mp (by linarith : w.1 1*w.2 0 = 0)).resolve_left hy.ne')
      ((mul_eq_zero.mp (by linarith : w.1 0*w.2 1 = 0)).resolve_left hx.ne')
    have hfr := hw.1.2.2.2.1
    rw [en,show turn 0 = 0 from coords rfl (neg_zero), add_zero] at hfr
    have hin : l • w.1 ∈ interior K := by
      have hb : (0 : E) + (1 : ℝ) • w.1 ∈ K := by simpa using H.mem hw.1.1
      simpa using inside H.conv H.origin hl.le H.small hb
    exact (hfr.2 hin).elim
  have hs : ContinuousOn (fun z : E × E => slope z.1 z.2) S := by
    unfold slope
    exact ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun w hw => (mul_pos (aux w hw).1 (aux w hw).2.2.2.1).ne')
  obtain ⟨w,hw,hmax⟩ := hc.exists_isMaxOn
    ⟨(a,b), hb, by
      simp only [Set.mem_ofPred_eq]
      exact min_le_right _ _⟩ hs
  obtain ⟨hx,hy,he,hd',ht⟩ := aux w hw
  let k := slope w.1 w.2
  have hk : 0 < k := div_pos (mul_pos hy he) (mul_pos hx hd')
  have good (p n : E) (hp : chord K l p n) (hp' : δ ≤ m p) : slope p n ≤ k :=
    hmax (show (p,n) ∈ S from ⟨hp,hp'⟩)
  have bound (p n : E) (hp : chord K l p n) (hx' : 0 < p 0) (hy' : 0 < p 1) :
      slope p n ≤ k := by
    by_cases hg : δ ≤ m p
    · exact good p n hp hg
    have hi : δ ≤ max (m p) (min (left l p n 0) (right l p n 1)) :=
      (min_le_left (d z) (m a)).trans (hm (show (p,n) ∈ {z : E × E | chord K l z.1 z.2} from hp))
    have hi' : δ ≤ min (left l p n 0) (right l p n 1) :=
      (le_max_iff.mp hi).resolve_left hg
    obtain ⟨hl,hr⟩ := H.ends hp
    have hle : left l p n 0 ≤ right l p n 0 := by
      rcases H.chord_cases hp with h | h
      · exact h.2.2.2.2.le
      · rw [h.2.2]
    have hmono := H.mono hl hr hle hk (by
      intro a b hc' h₁ h₂ _
      apply good a b hc'
      refine le_min ((le_min_iff.mp hi').1.trans h₁.le) ((le_min_iff.mp hi').2.trans ?_)
      rcases h₂.eq_or_lt with h | h
      · rw [H.same hc'.1 hr h]
      exact (H.order hc'.1 hr h).le)
    rcases hp.2.2.1.eq_or_lt with h | h
    · unfold slope
      rw [← h,mul_zero,div_zero]
      exact hk.le
    apply (div_le_iff₀ (mul_pos hx' h)).mpr
    have hdiff := sub_nonneg.mpr hmono
    rw [fdiff] at hdiff
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hdiff (mul_pos (by norm_num) H.pos))
  refine ⟨k,hk,?_,_,(H.ends hw.1).1,_,(H.ends hw.1).2,ht,?_⟩
  · intro p hp q hq hpq
    exact H.mono hp hq hpq hk fun a b hab h₁ _ h₂ => bound a b hab (hp.2.1.trans_lt h₁) h₂
  · apply Eq.symm
    apply sub_eq_zero.mp
    rw [fdiff,show k * (w.1 0 * w.2 1) = w.1 1 * w.2 0 from
      div_mul_cancel₀ _ (mul_pos hx hd').ne',sub_self,mul_zero]

open Real

-- In coordinates scaled by k, an interval of equality is a circular arc.
private def arc (k r a : ℝ) := pt (r*cos a/k) (r*sin a)
private def angle (k : ℝ) (p : E) := arccos (k*p 0 / √(F (k^2) p))
private def MonoF (K : Set E) (k : ℝ) :=
  ∀ p ∈ quad K, ∀ q ∈ quad K, p 0 ≤ q 0 → F (k^2) p ≤ F (k^2) q

variable {k r a b : ℝ}

private lemma circ (hx : 0 ≤ a) (hy : 0 ≤ b) (hr : 0 < r)
    (he : a^2 + b^2 = r^2) :
    arccos (a/r) ∈ Icc 0 (π/2) ∧ r*cos (arccos (a/r)) = a ∧
    r*sin (arccos (a/r)) = b := by
  have ha := div_nonneg hx hr.le
  have ht : a / r ≤ 1 := (div_le_one hr).mpr (by nlinarith [sq_nonneg b])
  refine ⟨⟨arccos_nonneg _,arccos_le_pi_div_two.mpr ha⟩, ?_, ?_⟩
  · rw [cos_arccos (by linarith) ht, mul_div_cancel₀ _ hr.ne']
  · rw [sin_arccos, show 1 - (a/r)^2 = (b/r)^2 by field_simp; nlinarith,
      Real.sqrt_sq (div_nonneg hy hr.le),mul_div_cancel₀ _ hr.ne']

private lemma Body.polar (H : Body K l) (hk : 0 < k) (hp : p ∈ quad K) :
    0 < √(F (k^2) p) ∧ angle k p ∈ Icc 0 (π/2) ∧ arc k (√(F (k^2) p)) (angle k p) = p := by
  have hx := hp.2.1
  have hy := hp.2.2
  have hf : 0 < F (k^2) p := by
    unfold F
    rcases hx.eq_or_lt with he | he
    · have h : 0 < p 1 := hy.lt_of_ne fun e => hp.1.2
        ((coords he.symm e.symm : p = 0).symm ▸ H.origin)
      positivity
    positivity
  have hr := Real.sqrt_pos.mpr hf
  obtain ⟨h₁,h₂,h₃⟩ := circ (mul_nonneg hk.le hx) hy hr
    (by rw [Real.sq_sqrt hf.le]; unfold F; ring)
  exact ⟨hr,h₁,coords (show √(F (k^2) p) * cos (angle k p) / k = p 0 by
    unfold angle; rw [h₂,mul_div_cancel_left₀ _ hk.ne']) h₃⟩

private lemma arc_cont (k r : ℝ) : Continuous (arc k r) :=
  cpt.comp (show Continuous (fun a => (r*cos a/k,r*sin a)) by fun_prop)

private lemma arc_pos (hk : 0 < k) (hr : 0 < r) (ha : a ∈ Icc 0 (π/2)) :
    0 ≤ arc k r a 0 ∧ 0 ≤ arc k r a 1 :=
  ⟨div_nonneg (mul_nonneg hr.le (cos_nonneg_of_mem_Icc
    ⟨by linarith [ha.1,pi_pos],ha.2⟩)) hk.le,
    mul_nonneg hr.le (sin_nonneg_of_nonneg_of_le_pi ha.1 (by linarith [ha.2,pi_pos]))⟩

private lemma arc_F (hk : 0 < k) (r a : ℝ) : F (k^2) (arc k r a) = r^2 := by
  simp only [F, arc,px,py]
  field_simp
  linear_combination (r^2) * (sin_sq_add_cos_sq a)

private lemma arc_lt (hk : 0 < k) (hr : 0 < r) (ha : 0 ≤ a) (hb : b ≤ π/2) (hab : a < b) :
    arc k r b 0 < arc k r a 0 :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (strictAntiOn_cos
    ⟨ha,by linarith [pi_pos]⟩ ⟨by linarith,by linarith [pi_pos]⟩ hab) hr) hk

private lemma angle_arc (hk : 0 < k) (hr : 0 < r) (ha : a ∈ Icc 0 (π/2)) :
    angle k (arc k r a) = a := by
  rw [angle,arc_F hk,Real.sqrt_sq hr.le]
  change arccos (k * (r*cos a/k) / r) = _
  rw [mul_div_cancel₀ _ hk.ne',mul_div_cancel_left₀ _ hr.ne',
    arccos_cos ha.1 (by linarith [ha.2,pi_pos])]

private lemma Body.fill (H : Body K l) (hk : 0 < k) (hm : MonoF K k)
    (hr : 0 < r) (ha : 0 ≤ a) (hb : b ≤ π/2)
    (hu : arc k r a ∈ quad K) (hv : arc k r b ∈ quad K) :
    ∀ x ∈ Icc a b, arc k r x ∈ quad K := by
  rintro x ⟨h₁,h₂⟩
  rcases h₁.eq_or_lt with e | h₁
  · rwa [← e]
  rcases h₂.eq_or_lt with e | h₂
  · rwa [e]
  have hl := arc_lt hk hr ha (h₂.le.trans hb) h₁
  have hh := arc_lt hk hr (ha.trans h₁.le) hb h₂
  obtain ⟨z,hz,he⟩ := H.between hv hu hh hl
  have eq := le_antisymm (hm z hz _ hu (he.le.trans hl.le))
    (((arc_F hk r a).trans (arc_F hk r b).symm).le.trans
      (hm _ hv z hz (hh.le.trans he.ge)))
  rw [arc_F hk,← arc_F hk r x] at eq
  unfold F at eq
  rw [he] at eq
  have h : z = arc k r x := coords he (by
    nlinarith [hz.2.2,(arc_pos hk hr ⟨ha.trans h₁.le,h₂.le.trans hb⟩).2])
  rwa [← h]

private def normal (k d x : ℝ) := pt (d*cos x) (d*sin x/k)

private lemma tangent (H : Body K l) (hk : 0 < k) (hr : 0 < r)
    (ha : 0 ≤ a) (hb : b ≤ π/2) (h : ∀ x ∈ Icc a b, arc k r x ∈ quad K)
    {x : ℝ} (hx : x ∈ Ioo a b) (hn : chord K l (arc k r x) n) :
    ∃ d : ℝ, 0 < d ∧ n = normal k d x := by
  have hcos : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [hx.1,pi_pos],hx.2.trans_le hb⟩
  have hl : IsLocalMax (fun y => (r*cos y/k)*n 0 + (r*sin y)*n 1) x := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    have hle := hn.2.2.2.2.2 _ (H.mem (h y (Ioo_subset_Icc_self hy)))
    rw [dot,dot] at hle
    exact hle
  have he := hl.hasDerivAt_eq_zero
    (((((Real.hasDerivAt_cos x).const_mul r).div_const k).mul_const (n 0)).add
      (((Real.hasDerivAt_sin x).const_mul r).mul_const (n 1)))
  have hn' : n 1 = (n 0 / cos x)*sin x/k := by
    change r * -sin x / k * n 0 + r * cos x * n 1 = 0 at he
    apply mul_left_cancel₀ (mul_pos hr hcos).ne'
    rw [show r*cos x*(n 0/cos x*sin x/k) = -(r * -sin x / k * n 0) by
      field_simp]
    linarith only [he]
  have hp : 0 < n 0 := hn.2.1.lt_of_ne fun e => by
    have eq : n = 0 := coords e.symm (by simp [hn',← e])
    have hf := hn.2.2.2.1
    rw [eq,show turn 0 = 0 from coords rfl (neg_zero), add_zero] at hf
    have hin : l • arc k r x ∈ interior K := by
      have hb : (0 : E) + (1 : ℝ) • arc k r x ∈ K := by simpa using H.mem hn.1
      simpa using inside H.conv H.origin H.pos.le H.small hb
    exact hf.2 hin
  exact ⟨_,div_pos hp hcos,coords (div_mul_cancel₀ _ hcos.ne').symm hn'⟩

private lemma uniqueD (H : Body K l) {x d e : ℝ} (_hd : 0 < d) (he : 0 < e)
    (h : chord K l p (normal k d x)) (h' : chord K l p (normal k e x)) : d ≤ e := by
  by_contra! ht
  have hi : l • p ∈ interior K := by
    simpa using inside H.conv H.origin H.pos.le H.small (v := p) (by simpa using H.mem h.1)
  have eq (z : ℝ) : turn (normal k z x) = z • pt (sin x/k) (-cos x) :=
    coords (show z*sin x/k = z*(sin x/k) by ring) (show -(z*cos x) = z*(-cos x) by ring)
  have hf := h'.2.2.2.1
  have hg := h.2.2.2.1
  rw [eq] at hf hg
  exact hf.2 (inside H.conv hi he.le ht (closed_mem H.compact hg))

private lemma endsF (hk : 0 < k) (l r d x : ℝ) :
    F (k^2) (left l (arc k r x) (normal k d x)) = (l*r)^2 + d^2 ∧
    F (k^2) (right l (arc k r x) (normal k d x)) = (l*r)^2 + d^2 := by
  simp only [F,lx,ly,rx,ry,sq_abs,arc,normal,px,py]
  constructor <;> field_simp <;>
    linear_combination ((l*r)^2+d^2) * (sin_sq_add_cos_sq x)

-- Nearby chords have overlapping folded projection intervals. Monotonicity
-- forces their endpoint radii to agree, hence their lengths agree as well.
private lemma spread (H : Body K l) (hk : 0 < k) (hm : MonoF K k) (hr : 0 < r)
    (ha : 0 ≤ a) (hb : b ≤ π/2) (hab : a < b)
    (h : ∀ x ∈ Icc a b, arc k r x ∈ quad K) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ Icc a b, chord K l (arc k r x) (normal k d x) := by
  have chooseD (x : ℝ) (hx : x ∈ Ioo a b) :
      ∃ d : ℝ, 0 < d ∧ chord K l (arc k r x) (normal k d x) := by
    have hcos : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [hx.1,pi_pos],hx.2.trans_le hb⟩
    have hsin : 0 < sin x := sin_pos_of_pos_of_lt_pi (ha.trans_lt hx.1) (by linarith [hx.2,pi_pos])
    obtain ⟨n,hn,_,_⟩ := H.get (h x (Ioo_subset_Icc_self hx))
      (div_pos (mul_pos hr hcos) hk) (mul_pos hr hsin)
    obtain ⟨d,hd,rfl⟩ := tangent H hk hr ha hb h hx hn
    exact ⟨d,hd,hn⟩
  obtain ⟨t,ht⟩ := Set.nonempty_Ioo.mpr hab
  obtain ⟨d,hd,ht'⟩ := chooseD t ht
  let A := {x | chord K l (arc k r x) (normal k d x)}
  have hc : IsClosed A :=
    H.cc.isClosed.preimage ((arc_cont k r).prodMk (cpt.comp (by fun_prop :
      Continuous (fun x => (d*cos x,d*sin x/k)))))
  have ho : IsOpen (Ioo a b ∩ A) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hx,hx'⟩
    change chord K l (arc k r x) (normal k d x) at hx'
    let p := arc k r x
    let n := normal k d x
    have hsin : 0 < sin x := sin_pos_of_pos_of_lt_pi (ha.trans_lt hx.1) (by linarith [hx.2,pi_pos])
    have hcos : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [hx.1,pi_pos],hx.2.trans_le hb⟩
    have hlt : left l p n 0 < right l p n 0 := by
      have h₁ := mul_pos H.pos (show 0 < p 0 from div_pos (mul_pos hr hcos) hk)
      have h₂ : 0 < n 1 := div_pos (mul_pos hd hsin) hk
      rw [lx,rx,abs_of_pos (add_pos h₁ h₂),abs_lt]
      constructor <;> linarith
    have he : ∀ᶠ y in 𝓝 x, ∀ z ∈ {z : E × E | chord K l z.1 z.2},
        z.1 = arc k r y → left l z.1 z.2 0 < right l p n 0 ∧
          left l p n 0 < right l z.1 z.2 0 := by
      apply H.cc.eventually_forall_of_forall_eventually
      rintro ⟨q,m⟩ hq
      by_cases eq : q = arc k r x
      · subst q
        obtain ⟨e,he,rfl⟩ := tangent H hk hr ha hb h hx hq
        have eq := le_antisymm (uniqueD H he hd hq hx') (uniqueD H hd he hx' hq)
        subst e
        have h₁ : Continuous (fun z : ℝ × E × E => left l z.2.1 z.2.2 0) := by
          simp only [lx]; fun_prop
        have h₂ : Continuous (fun z : ℝ × E × E => right l z.2.1 z.2.2 0) := by
          simp only [rx]; fun_prop
        filter_upwards [(h₁.continuousAt (x := (x,p,n))).eventually (gt_mem_nhds hlt),
          (h₂.continuousAt (x := (x,p,n))).eventually (lt_mem_nhds hlt)] with z h₁' h₂'
        exact fun _ => ⟨h₁',h₂'⟩
      · have ho' : IsOpen {z : ℝ × E × E | z.2.1 ≠ arc k r z.1} :=
          isOpen_ne_fun (by fun_prop) ((arc_cont k r).comp continuous_fst)
        filter_upwards [ho'.mem_nhds (show (x,q,m) ∈ {z : ℝ × E × E | z.2.1 ≠ arc k r z.1} from eq)] with z hz
        exact fun he => False.elim (hz he)
    filter_upwards [Ioo_mem_nhds hx.1 hx.2,he] with y hy hy'
    obtain ⟨e,he,hye⟩ := chooseD y hy
    obtain ⟨h₁,h₂⟩ := hy' (arc k r y,normal k e y) hye rfl
    obtain ⟨h₃,h₄⟩ := H.ends hx'
    obtain ⟨h₅,h₆⟩ := H.ends hye
    have hu := hm _ h₅ _ h₄ h₁.le
    have hv := hm _ h₃ _ h₆ h₂.le
    rw [(endsF hk l r e y).1,(endsF hk l r d x).2] at hu
    rw [(endsF hk l r d x).1,(endsF hk l r e y).2] at hv
    have eq : e = d := by nlinarith
    exact ⟨hy,by change chord K l (arc k r y) (normal k d y); rwa [← eq]⟩
  have hi : Ioo a b ⊆ Ioo a b ∩ A :=
    isPreconnected_Ioo.subset_left_of_subset_union ho hc.isOpen_compl
      (Set.disjoint_left.mpr fun _ h₁ h₂ => h₂ h₁.2)
      (by
        intro x hx
        by_cases e : x ∈ A
        · exact Or.inl ⟨hx,e⟩
        · exact Or.inr e) ⟨t,ht,ht,ht'⟩
  have hh := closure_minimal (hi.trans inter_subset_right) hc
  rw [closure_Ioo hab.ne] at hh
  exact ⟨d,hd,fun _ hx => hh hx⟩

private lemma shift (H : Body K l) (hk : 0 < k) (hm : MonoF K k) (hr : 0 < r)
    (ha : 0 ≤ a) (hb : b ≤ π/2) (hab : a < b)
    (h : ∀ x ∈ Icc a b, arc k r x ∈ quad K) :
    ∃ s α : ℝ, 0 < s ∧ 0 < α ∧ α < π/2 ∧ ∀ x ∈ Icc a b,
      foldP (arc k s (x-α)) ∈ quad K ∧ foldP (arc k s (x+α)) ∈ quad K := by
  obtain ⟨d,hd,hc⟩ := spread H hk hm hr ha hb hab h
  let s := √((l*r)^2+d^2)
  have hp := mul_pos H.pos hr
  have hs : 0 < s := by unfold s; positivity
  have he : (l*r)^2+d^2 = s^2 := (Real.sq_sqrt (by positivity : 0 ≤ (l*r)^2+d^2)).symm
  let α := arccos (l*r/s)
  obtain ⟨_,hx,hy⟩ := circ hp.le hd.le hs he
  change s*cos α = l*r at hx
  change s*sin α = d at hy
  refine ⟨s,α,hs,arccos_pos.mpr ((div_lt_one hs).mpr (by nlinarith)),
    arccos_lt_pi_div_two.mpr (div_pos hp hs),?_⟩
  intro x hx'
  have e₁ : arc k s (x-α) = l • arc k r x + turn (normal k d x) := by
    apply coords
    · change s*cos (x-α)/k = l*(r*cos x/k)+d*sin x/k
      rw [cos_sub,← hy]
      linear_combination (cos x/k)*hx
    · change s*sin (x-α) = l*(r*sin x)+ -(d*cos x)
      rw [sin_sub,← hy]
      linear_combination (sin x)*hx
  have e₂ : arc k s (x+α) = l • arc k r x - turn (normal k d x) := by
    apply coords
    · change s*cos (x+α)/k = l*(r*cos x/k)-d*sin x/k
      rw [cos_add,← hy]
      linear_combination (cos x/k)*hx
    · change s*sin (x+α) = l*(r*sin x)- -(d*cos x)
      rw [sin_add,← hy]
      linear_combination (sin x)*hx
  rw [e₁,e₂]
  exact ⟨(H.ends (hc x hx')).2,(H.ends (hc x hx')).1⟩

private lemma pick (hab : a ≤ b) (x : ℝ) :
    ∃ y ∈ Icc a b, |y-x| = max 0 (max (a-x) (x-b)) := by
  rcases le_total x a with h | h
  · refine ⟨a,⟨le_rfl,hab⟩,?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr h),max_eq_left (by linarith : x-b ≤ a-x),
      max_eq_right (sub_nonneg.mpr h)]
  rcases le_total x b with h' | h'
  · refine ⟨x,⟨h,h'⟩,?_⟩
    rw [sub_self,abs_zero,max_eq_left (max_le (sub_nonpos.mpr h) (sub_nonpos.mpr h'))]
  · refine ⟨b,⟨hab,le_rfl⟩,?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr h'),max_eq_right (by linarith : a-x ≤ x-b),
      max_eq_right (sub_nonneg.mpr h'),neg_sub]

private lemma widen (M α : ℝ) (ha : 0 ≤ a) (hb : b ≤ M) (hab : a < b)
    (h : b-a < M) (h₁ : 0 < α) (h₂ : α < M) :
    ∃ x ∈ Icc a b, ∃ y ∈ Icc a b, b-a < M - |y-(M-α)| - |x-α| := by
  obtain ⟨x,hx,hx'⟩ := pick hab.le α
  obtain ⟨y,hy,hy'⟩ := pick hab.le (M-α)
  refine ⟨x,hx,y,hy,?_⟩
  rw [hx',hy']
  simp only [lt_sub_iff_add_lt, ← max_add_add_left, ← max_add_add_right, max_lt_iff]
  refine ⟨?_,?_⟩ <;> repeat' first | apply And.intro | linarith

private lemma folded (hk : 0 < k) (hr : 0 < r) (ha : a ∈ Icc 0 (π/2)) :
    foldP (arc k r a) = arc k r a :=
  coords (abs_of_nonneg (arc_pos hk hr ha).1) (abs_of_nonneg (arc_pos hk hr ha).2)

private lemma folded₁ (hk : 0 < k) (hr : 0 < r) (ha : |a| ≤ π/2) :
    foldP (arc k r a) = arc k r |a| := by
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h] at ha ⊢
    exact folded hk hr ⟨h,ha⟩
  · have he : foldP (arc k r a) = foldP (arc k r (-a)) := by
      simp [foldP,arc,cos_neg,sin_neg]
    rw [he,abs_of_nonpos h]
    exact folded hk hr ⟨neg_nonneg.mpr h,by rwa [abs_of_nonpos h] at ha⟩

private lemma folded₂ (hk : 0 < k) (hr : 0 < r) (ha : 0 ≤ a) (hb : a ≤ π) :
    foldP (arc k r a) = arc k r (π/2 - |a-π/2|) := by
  rcases le_total a (π/2) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),show π/2 - -(a-π/2) = a by ring]
    exact folded hk hr ⟨ha,h⟩
  · have he : foldP (arc k r a) = foldP (arc k r (π-a)) := by
      simp [foldP,arc,cos_pi_sub,sin_pi_sub,neg_div]
    rw [he,abs_of_nonneg (sub_nonneg.mpr h),show π/2 - (a-π/2) = π-a by ring]
    exact folded hk hr ⟨by linarith,by linarith⟩

-- Maximize angular width among pairs at the same radius. The two shifted
-- copies, folded back into the quadrant, would otherwise have greater span.
private lemma Body.all_arc (H : Body K l) :
    ∃ k r : ℝ, 0 < k ∧ 0 < r ∧ ∀ x ∈ Icc 0 (π/2), arc k r x ∈ quad K := by
  obtain ⟨c,hc,hm,p,hp,q,hq,ht,he⟩ := H.peak
  let k := √c
  have hk : 0 < k := Real.sqrt_pos.mpr hc
  have ek : c = k^2 := (Real.sq_sqrt hc.le).symm
  rw [ek] at hm he
  let S := (quad K ×ˢ quad K) ∩ {z | F (k^2) z.1 = F (k^2) z.2}
  have hs : IsCompact S := (H.qcompact.prod H.qcompact).inter_right
    (isClosed_eq (by unfold F; fun_prop) (by unfold F; fun_prop))
  have hcont : ContinuousOn (angle k) (quad K) := by
    unfold angle
    exact Real.continuous_arccos.comp_continuousOn
      (ContinuousOn.div (by fun_prop) (by unfold F; fun_prop)
        (fun x hx => (H.polar hk hx).1.ne'))
  obtain ⟨⟨u,v⟩,huv,hmax⟩ := hs.exists_isMaxOn ⟨(q,p),⟨hq,hp⟩,he.symm⟩
    (show ContinuousOn (fun z : E × E => angle k z.2 - angle k z.1) S from
      (hcont.comp continuous_snd.continuousOn (fun _ h => h.1.2)).sub
        (hcont.comp continuous_fst.continuousOn (fun _ h => h.1.1)))
  rw [isMaxOn_iff] at hmax
  have bound (x y : E) (hx : x ∈ quad K) (hy : y ∈ quad K) (e : F (k^2) x = F (k^2) y) :
      angle k y - angle k x ≤ angle k v - angle k u := by
    have hmem : (x,y) ∈ S := by
      refine ⟨⟨hx,hy⟩, ?_⟩
      simpa using e
    exact hmax (x,y) hmem
  have hlt : angle k q < angle k p := by
    obtain ⟨hr,ha,ha'⟩ := H.polar hk hp
    obtain ⟨_,hb,hb'⟩ := H.polar hk hq
    rw [← he] at hb'
    by_contra! h
    rcases h.eq_or_lt with e | e
    · rw [e,hb'] at ha'
      exact ht.ne (congrArg (fun z : E => z 0) ha'.symm)
    · have hi := arc_lt hk hr ha.1 hb.2 e
      rw [ha',hb'] at hi
      exact ht.not_gt hi
  let a := angle k u
  let b := angle k v
  let r := √(F (k^2) u)
  have hab : a < b := sub_pos.mp ((sub_pos.mpr hlt).trans_le (bound q p hq hp he.symm))
  obtain ⟨hr,ha,hu⟩ := H.polar hk (show u ∈ quad K from huv.1.1)
  obtain ⟨_,hb,hv⟩ := H.polar hk (show v ∈ quad K from huv.1.2)
  rw [← (show F (k^2) u = F (k^2) v from huv.2)] at hv
  have ha' : 0 ≤ a := ha.1
  have hb' : b ≤ π/2 := hb.2
  have hf : ∀ x ∈ Icc a b, arc k r x ∈ quad K :=
    H.fill hk hm hr ha' hb' (by change arc k (√(F (k^2) u)) (angle k u) ∈ quad K; rw [hu]; exact huv.1.1)
      (by change arc k (√(F (k^2) u)) (angle k v) ∈ quad K; rw [hv]; exact huv.1.2)
  suffices π/2 ≤ b-a by
    exact ⟨k,r,hk,hr,fun x hx => hf x ⟨by linarith [hx.1],by linarith [hx.2]⟩⟩
  by_contra! hn
  obtain ⟨s,α,hs',h₁,h₂,hshift⟩ := shift H hk hm hr ha' hb' hab hf
  obtain ⟨x,hx,y,hy,hwide⟩ := widen (π/2) α ha' hb' hab hn h₁ h₂
  have hx' : |x-α| ∈ Icc 0 (π/2) :=
    ⟨abs_nonneg _,abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩⟩
  have hy' : π/2-|y-(π/2-α)| ∈ Icc 0 (π/2) :=
    ⟨sub_nonneg.mpr (abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩),
      sub_le_self _ (abs_nonneg _)⟩
  have h₃ := (hshift x hx).1
  have h₄ := (hshift y hy).2
  rw [folded₁ hk hs' hx'.2] at h₃
  rw [folded₂ hk hs' (a := y+α) (by linarith [hy.1]) (by linarith [hy.2]),
    show y+α-π/2 = y-(π/2-α) by ring] at h₄
  have hl := bound _ _ h₃ h₄ ((arc_F hk s _).trans (arc_F hk s _).symm)
  rw [angle_arc hk hs' hy',angle_arc hk hs' hx'] at hl
  exact hwide.not_ge hl

private lemma Body.level (H : Body K l) (hk : 0 < k) (_hr : 0 < r)
    (h : ∀ x ∈ Icc 0 (π/2), arc k r x ∈ quad K) {x : E} (hx : x ∈ frontier K) :
    F (k^2) x = r^2 := by
  have hp := H.fold hx
  obtain ⟨_,ha,he⟩ := H.polar hk hp
  let s := √(F (k^2) (foldP x))
  let a := angle k (foldP x)
  have h₁ : arc k s a ∈ quad K := by
    unfold s a
    rwa [he]
  have h₂ := h a ha
  have hcos : 0 ≤ cos a := cos_nonneg_of_mem_Icc ⟨by unfold a; linarith [ha.1,pi_pos],ha.2⟩
  have hsin : 0 ≤ sin a := sin_nonneg_of_nonneg_of_le_pi ha.1 (by unfold a; linarith [ha.2,pi_pos])
  have eq : arc k s a = arc k r a := by
    rcases le_total s r with hle | hle
    · exact (H.dom h₁ (H.mem h₂)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hcos) hk.le)
        (mul_le_mul_of_nonneg_right hle hsin)).symm
    · exact H.dom h₂ (H.mem h₁)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hcos) hk.le)
        (mul_le_mul_of_nonneg_right hle hsin)
  have eq' : foldP x = arc k r a := he.symm.trans eq
  calc
    F (k^2) x = F (k^2) (foldP x) := by simp [F,foldP]
    _ = r^2 := by rw [eq',arc_F hk]

private lemma Body.describe (H : Body K l) (hk : 0 < k) (hr : 0 < r)
    (h : ∀ x ∈ Icc 0 (π/2), arc k r x ∈ quad K) (x : E) :
    x ∈ K ↔ F (k^2) x ≤ r^2 := by
  by_cases hz : x = 0
  · rw [hz]
    simp [F,interior_subset H.origin,sq_nonneg]
  obtain ⟨a,ha,ha'⟩ := ray H.compact H.origin hz
  rw [zero_add] at ha'
  have he := H.level hk hr h ha'
  have eq : a^2 * F (k^2) x = r^2 := by
    rw [← he]
    simp only [F,PiLp.smul_apply,smul_eq_mul]
    ring
  constructor
  · intro hx
    have h₁ : 1 ≤ a := by
      by_contra! hn
      exact ha'.2 (by simpa using inside H.conv H.origin ha.le hn (v := x) (by simpa using hx))
    rw [← eq]
    exact le_mul_of_one_le_left (by unfold F; positivity) (by nlinarith)
  · intro hx
    have h₁ : 1 ≤ a := by
      by_contra! hn
      have := mul_le_mul_of_nonneg_left hx (sq_nonneg a)
      nlinarith [mul_pos (show 0 < 1-a^2 by nlinarith) (sq_pos_of_pos hr)]
    rcases h₁.eq_or_lt with e | e
    · simpa [← e] using closed_mem H.compact ha'
    · have hi := inside H.conv H.origin (by norm_num : (0 : ℝ) ≤ 1) e
        (v := x) (by simpa using closed_mem H.compact ha')
      simpa using interior_subset hi

private lemma ball (z : E) : z ∈ Metric.closedBall (0 : E) 1 ↔ z 0 ^ 2 + z 1 ^ 2 ≤ 1 := by
  rw [mem_closedBall_zero_iff]
  have he := real_inner_self_eq_norm_sq z
  rw [dot] at he
  constructor <;> intro h <;> nlinarith [norm_nonneg z]

private lemma Body.ellipse (H : Body K l) :
    ∃ L : E →ₗ[ℝ] E, K = L '' Metric.closedBall 0 1 := by
  obtain ⟨k,r,hk,hr,h⟩ := H.all_arc
  let L : E →ₗ[ℝ] E := {
    toFun := fun z => pt (r*z 0/k) (r*z 1)
    map_add' := by
      intro x y
      apply coords <;> simp only [px,py,PiLp.add_apply] <;> ring
    map_smul' := by
      intro t x
      apply coords <;> simp only [px,py,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply] <;> ring }
  have test (z : E) : L z ∈ K ↔ z ∈ Metric.closedBall (0 : E) 1 := by
    have eq : F (k^2) (L z) = r^2 * (z 0^2 + z 1^2) := by
      change k^2*(r*z 0/k)^2+(r*z 1)^2 = _
      field_simp
    rw [H.describe hk hr h,eq,ball]
    simpa only [mul_one] using (mul_le_mul_iff_right₀ (sq_pos_of_pos hr)
      (b := z 0^2 + z 1^2) (c := 1))
  refine ⟨L,Set.ext fun x => ⟨fun hx => ?_,?_⟩⟩
  · let z := pt (k*x 0/r) (x 1/r)
    have e : L z = x := by
      apply coords
      · change r*(k*x 0/r)/k = x 0
        field_simp
      · change r*(x 1/r) = x 1
        field_simp
    exact ⟨z,(test z).mp (e.symm ▸ hx),e⟩
  · rintro ⟨z,hz,rfl⟩
    exact (test z).mpr hz

private lemma rotate (hu : ‖u‖ = 1) :
    ∃ T : E ≃ₗ[ℝ] E, ∀ y : E, T (y - (2 * inner ℝ y u) • u) = pt (-(T y) 0) (T y 1) := by
  let f := fun y : E => pt (inner ℝ y u) (inner ℝ y (turn u))
  have he : u 0*u 0 + u 1*u 1 = 1 := by
    rw [← dot,real_inner_self_eq_norm_sq,hu,one_pow]
  have hi : Function.Involutive f := by
    intro y
    apply coords
    · change inner ℝ (f y) u = y 0
      simp only [f,px,py,dot]
      change (y 0*u 0+y 1*u 1)*u 0+(y 0*u 1+y 1*(-u 0))*u 1 = y 0
      linear_combination (y 0)*he
    · change inner ℝ (f y) (turn u) = y 1
      simp only [f,px,py,dot]
      change (y 0*u 0+y 1*u 1)*u 1+(y 0*u 1+y 1*(-u 0))*(-u 0) = y 1
      linear_combination (y 1)*he
  let T : E ≃ₗ[ℝ] E := {
    toFun := f
    invFun := f
    left_inv := hi
    right_inv := hi
    map_add' := fun x y => coords (inner_add_left (𝕜 := ℝ) x y u)
      (inner_add_left (𝕜 := ℝ) x y (turn u))
    map_smul' := fun a y => coords (real_inner_smul_left y u a)
      (real_inner_smul_left y (turn u) a) }
  refine ⟨T,fun y => coords ?_ ?_⟩
  · change inner ℝ (y - (2 * inner ℝ y u) • u) u = -inner ℝ y u
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hu]
    ring
  · change inner ℝ (y - (2 * inner ℝ y u) • u) (turn u) = inner ℝ y (turn u)
    rw [inner_sub_left,real_inner_smul_left,real_inner_comm (turn u) u,turn_dot,mul_zero,sub_zero]

private lemma finish (hv : Convex ℝ K) (hc : IsCompact K) (hi : (interior K).Nonempty)
    (hs : ∀ y ∈ K, -y ∈ K) (hu : ‖u‖ = 1)
    (href : ∀ y ∈ K, y - (2 * inner ℝ y u) • u ∈ K)
    (hl : 0 < l) (hl' : l < 1) (hf : floatingBody K t = (fun y => l • y) '' K) :
    ∃ L : E →ₗ[ℝ] E, K = L '' Metric.closedBall 0 1 := by
  obtain ⟨T,hT⟩ := rotate hu
  obtain ⟨z,hz⟩ := hi
  have h₀ : (0 : E) ∈ interior K := by
    have h := hv.combo_interior_self_mem_interior hz (hs z (interior_subset hz))
      (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
    simpa using h
  have h₁ : (0 : E) ∈ interior (T '' K) := by
    let e := T.toContinuousLinearEquiv.toHomeomorph
    change (0 : E) ∈ interior (e '' K)
    rw [← e.image_interior]
    exact ⟨0,h₀,map_zero T⟩
  have h₂ : floatingBody (T '' K) (ENNReal.ofReal |T.toLinearMap.det| * t) =
      (fun y => l • y) '' (T '' K) := by
    rw [linear_image,hf,image_image,image_image]
    simp only [map_smul]
  have H : Body (T '' K) l := by
    apply makeBody (hc.image T.toLinearMap.continuous_of_finiteDimensional)
      (hv.linear_image T.toLinearMap) h₁ hl hl' h₂
    · rintro _ ⟨y,hy,rfl⟩
      exact ⟨_,href y hy,hT y⟩
    · rintro _ ⟨y,hy,rfl⟩
      refine ⟨_,hs _ (href y hy),?_⟩
      have hT' : ∀ y : E, (T : E →ₗ[ℝ] E) (y - (2 * inner ℝ y u) • u) =
          pt (-((T : E →ₗ[ℝ] E) y).ofLp 0) (((T : E →ₗ[ℝ] E) y).ofLp 1) := fun y => hT y
      rw [map_neg,hT']
      exact coords (neg_neg _) rfl
  obtain ⟨L,hL⟩ := H.ellipse
  refine ⟨T.symm.toLinearMap.comp L,?_⟩
  have he := congrArg (fun S : Set E => T.symm '' S) hL
  change K = (fun x => T.symm (L x)) '' Metric.closedBall 0 1
  simpa only [image_image, T.symm_apply_apply, Set.image_id'] using he

end PlanarFloat

end

theorem OMA.solution : OMA.R_floating_body_homothety_conjecture_R1.H1 := by
  rintro K hv hc hi hs _ ⟨u,hu,href⟩ ⟨t,_,_,l,hl,hl',hf⟩
  exact PlanarFloat.finish hv hc hi hs hu href hl hl' hf
