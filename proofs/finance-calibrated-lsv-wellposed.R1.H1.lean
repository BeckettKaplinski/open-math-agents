import OMAReductions.R_finance_calibrated_lsv_wellposed_R1
import Mathlib

-- Credit: @Qwert-ly
-- Preserves upstream credits: @Pampasgras (statement), @MonMothma1ABY (reduction)
-- Credit: @Pampasgras
-- Credit: @MonMothma1ABY
-- Source: https://arxiv.org/abs/2504.14343
-- (C. Reisinger, M. Tsianni, Section 1, equation (3).)
-- The definition of the Itô integral follows the statement by @asieke.

open OMA.S_finance_calibrated_lsv_wellposed MeasureTheory ProbabilityTheory
open Set Filter Topology
open scoped NNReal ENNReal

noncomputable section
open Classical
namespace LsvExpectation

variable {t : ℝ}

abbrev FieldFn := ℝ × ℝ → ℂ
def dx (u : FieldFn) (p : ℝ × ℝ) := fderiv ℝ u p (0, 1)
def dt (u : FieldFn) (p : ℝ × ℝ) := fderiv ℝ u p (1, 0)
def kx (u : FieldFn) (p : ℝ × ℝ) := (1/2 : ℝ) • (dx (dx u) p - dx u p)
def gen (u : FieldFn) (s x c : ℝ) := dt u (s,x) + c^2 • kx u (s,x)

lemma mdx (u : FieldFn) : Measurable (dx u) := measurable_fderiv_apply_const ℝ u _
lemma mdt (u : FieldFn) : Measurable (dt u) := measurable_fderiv_apply_const ℝ u _
lemma mkx (u : FieldFn) : Measurable (kx u) := by
  have h : Measurable ((1/2 : ℝ) • (dx (dx u) - dx u)) :=
    ((mdx (dx u)).sub (mdx u)).const_smul (1/2 : ℝ)
  have e : ((1/2 : ℝ) • (dx (dx u) - dx u)) = kx u := by
    funext p; simp [kx]
  rwa [e] at h

structure Test (t : ℝ) (u : FieldFn) (L : ℝ) : Prop where
  pos : 0 ≤ L
  smooth : ContDiffOn ℝ 2 u (Icc 0 t ×ˢ univ)
  val : ∀ s ∈ Icc 0 t, ∀ x, ‖u (s,x)‖ ≤ L
  bounds : ∀ s ∈ Ioo 0 t, ∀ x, ‖dt u (s,x)‖ ≤ L ∧ ‖dx u (s,x)‖ ≤ L ∧ ‖dx (dx u) (s,x)‖ ≤ L

variable {u : FieldFn} {L : ℝ}

lemma interiorCD (hu : ContDiffOn ℝ 2 u (Icc 0 t ×ˢ univ))
    {s : ℝ} (hs : s ∈ Ioo 0 t) (x : ℝ) : ContDiffAt ℝ 2 u (s,x) :=
  hu.contDiffAt (prod_mem_nhds (Icc_mem_nhds hs.1 hs.2) univ_mem)

lemma spaceCD {p : ℝ × ℝ} (h : ContDiffAt ℝ 2 u p) : ContDiffAt ℝ 1 (dx u) p :=
  (h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

lemma alongSpace {s x : ℝ} (h : DifferentiableAt ℝ u (s,x)) : HasDerivAt (fun y => u (s,y)) (dx u (s,x)) x :=
  h.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x s).prodMk (hasDerivAt_id' x))

lemma alongTime {s x : ℝ} (h : DifferentiableAt ℝ u (s,x)) : HasDerivAt (fun y => u (y,x)) (dt u (s,x)) s :=
  h.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))

lemma partials (hu : ContDiffOn ℝ 2 u (Icc 0 t ×ˢ univ)) {s : ℝ} (hs : s ∈ Ioo 0 t) (x : ℝ) :
    deriv (fun y => u (s,y)) x = dx u (s,x) ∧
    deriv (deriv (fun y => u (s,y))) x = dx (dx u) (s,x) ∧
    deriv (fun r => u (r,x)) s = dt u (s,x) := by
  have d := fun y => (interiorCD hu hs y).differentiableAt (by norm_num)
  have e : deriv (fun y => u (s,y)) = fun y => dx u (s,y) := funext fun y => (alongSpace (d y)).deriv
  rw [e]; exact ⟨rfl, (alongSpace ((spaceCD (interiorCD hu hs x)).differentiableAt (by norm_num))).deriv,
    (alongTime (d x)).deriv⟩

lemma Test.cx (h : Test t u L) {s : ℝ} (hs : s ∈ Icc 0 t) : Continuous fun x => u (s,x) :=
  h.smooth.continuousOn.comp_continuous (f := fun x => (s,x)) (by fun_prop) (fun _ => ⟨hs,trivial⟩)

lemma Test.ck (h : Test t u L) {s : ℝ} (hs : s ∈ Ioo 0 t) :
    Continuous (fun x => dt u (s,x)) ∧ Continuous (fun x => kx u (s,x)) := by
  have aux (x : ℝ) := interiorCD h.smooth hs x
  have step {f : FieldFn} (hf : ∀ x, ContDiffAt ℝ 1 f (s,x)) (v : ℝ × ℝ) :
      Continuous fun x => fderiv ℝ f (s,x) v := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    exact (((hf x).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).comp
      (f := fun y => (s,y)) (by fun_prop)
  have d := step (f := u) (fun x => (aux x).of_le (by norm_num))
  have hk : Continuous fun x => dx (dx u) (s,x) - dx u (s,x) :=
    (step (fun x => spaceCD (aux x)) (0,1)).sub (d (0,1))
  have hkx : Continuous (fun x => kx u (s,x)) := by
    have h := hk.const_smul (1/2 : ℝ)
    have e : ((1/2 : ℝ) • fun x => dx (dx u) (s,x) - dx u (s,x)) =
        (fun x => kx u (s,x)) := by
      funext x; simp [kx]
    rwa [e] at h
  exact ⟨d (1,0), hkx⟩

lemma Test.kb (h : Test t u L) {s : ℝ} (hs : s ∈ Ioo 0 t) (x : ℝ) : ‖kx u (s,x)‖ ≤ L := by
  rw [kx, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have b := h.bounds s hs x
  linarith [norm_sub_le (dx (dx u) (s,x)) (dx u (s,x)), b.2.1, b.2.2]

lemma Test.gb (h : Test t u L) {s : ℝ} (hs : s ∈ Ioo 0 t) (x c : ℝ) : ‖gen u s x c‖ ≤ L + c^2 * L := by
  refine (norm_add_le _ _).trans (add_le_add (h.bounds s hs x).1 ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (h.kb hs _) (sq_nonneg _)

abbrev N := gaussianReal 0 1

lemma intZ : Integrable (fun z : ℝ => z) N := (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl

lemma stein {f g : ℝ → ℂ} (d : ∀ z, HasDerivAt f (g z) z) (hf : Integrable f N) (hg : Integrable g N)
    (hz : Integrable (fun z => z • f z) N) :
    (∫ z, z • f z ∂N) = ∫ z, g z ∂N := by
  let p := gaussianPDFReal 0 1
  have dp : ∀ z, HasDerivAt p ((-z) * p z) z := by
    intro z; simp only [p, gaussianPDFReal_def, NNReal.coe_one, sub_zero, mul_one]
    convert (((((hasDerivAt_id' z).pow 2).neg.div_const 2).exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹) using 1
    · rfl
    · rfl
    · ext y; simp
    · simp only [Pi.neg_apply, Pi.pow_apply]
      ring
  have tr {a : ℝ → ℂ} (ha : Integrable a N) : Integrable (fun z => p z • a z) := by
    unfold N at ha; rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)] at ha
    simpa [p] using ha
  have eq : (fun z => (-z * p z) • f z) = fun z => -(p z • z • f z) := by
    ext1 z; rw [smul_smul, neg_mul, neg_smul, mul_comm]
  have hn := (tr hz).neg
  change Integrable (fun z => -(p z • z • f z)) at hn
  rw [← eq] at hn
  have ib := integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable
    (L := ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)) (fun z _ => dp z) (fun z _ => d z)
    (tr hg) hn (tr hf)
  change (∫ z, p z • g z) = - ∫ z, (-z * p z) • f z at ib
  rw [eq, integral_neg, neg_neg] at ib; unfold N
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, integral_gaussianReal_eq_integral_smul one_ne_zero]
  exact ib.symm

def loc (a x c r z : ℝ) := x - c^2 / 2 * (r-a) + c * √(r-a) * z
def velocity (a c r z : ℝ) := -(c^2 / 2) + c / (2 * √(r-a)) * z
def velD (u : FieldFn) (a x c r z : ℝ) := dt u (r,loc a x c r z) + velocity a c r z • dx u (r,loc a x c r z)

lemma dloc (h : Test t u L) {a r : ℝ} (hr : r ∈ Ioo 0 t) (ha : a < r) (x c z : ℝ) :
    HasDerivAt (fun s => u (s,loc a x c s z)) (velD u a x c r z) r := by
  have dr := (hasDerivAt_id' r).sub_const a
  have dv : HasDerivAt (fun s => loc a x c s z) (velocity a c r z) r := by
    have h1 : HasDerivAt (fun s => x - c^2 / 2 * (s - a)) (-(c^2 / 2)) r := by
      simpa using ((dr.const_mul (c^2 / 2)).const_sub x)
    have h2 : HasDerivAt (fun s => c * √(s - a) * z)
        (c * (1 / (2 * √(r - a))) * z) r := by
      simpa using (((dr.sqrt (sub_pos.mpr ha).ne').const_mul c).mul_const z)
    have hfun : ((fun s => x - c^2 / 2 * (s - a)) + fun s => c * √(s - a) * z) =
        (fun s => loc a x c s z) := by
      funext s; rfl
    have hder : -(c^2 / 2) + c * (1 / (2 * √(r - a))) * z = velocity a c r z := by
      simp only [velocity, div_eq_mul_inv, mul_inv_rev, one_mul]
    have hh := h1.add h2
    rw [hfun, hder] at hh
    exact hh
  have hf := ((interiorCD h.smooth hr (loc a x c r z)).differentiableAt (by norm_num)).hasFDerivAt
  have pair : ((1, velocity a c r z) : ℝ × ℝ) = (1,0) + velocity a c r z • ((0,1) : ℝ × ℝ) := by ext <;> simp
  have hd := hf.comp_hasDerivAt r ((hasDerivAt_id' r).prodMk dv)
  rw [pair, map_add, map_smul] at hd; exact hd

lemma velInt (h : Test t u L) {a r : ℝ} (hr : r ∈ Ioo 0 t) (ha : a < r) (x c : ℝ) :
    (∫ z, velD u a x c r z ∂N) = ∫ z, gen u r (loc a x c r z) c ∂N := by
  let p := fun z => (r,loc a x c r z)
  have mp : Measurable p := by unfold p loc; fun_prop
  have it : Integrable (fun z => dt u (p z)) N := Integrable.of_bound ((mdt u).comp mp).aestronglyMeasurable L
    (ae_of_all N fun z => (h.bounds r hr _).1)
  have ix : Integrable (fun z => dx u (p z)) N := Integrable.of_bound ((mdx u).comp mp).aestronglyMeasurable L
    (ae_of_all N fun z => (h.bounds r hr _).2.1)
  have ixx : Integrable (fun z => dx (dx u) (p z)) N := Integrable.of_bound ((mdx (dx u)).comp mp).aestronglyMeasurable L
    (ae_of_all N fun z => (h.bounds r hr _).2.2)
  have iz : Integrable (fun z : ℝ => z • dx u (p z)) N :=
    intZ.smul_bdd L ix.aestronglyMeasurable (ae_of_all _ fun z => (h.bounds r hr _).2.1)
  have st := stein (f := fun z => dx u (p z)) (g := fun z => (c * √(r-a)) • dx (dx u) (p z)) (fun z => by
      have d := alongSpace ((spaceCD (interiorCD h.smooth hr (p z).2)).differentiableAt (by norm_num))
      have dl : HasDerivAt (loc a x c r) (c * √(r-a)) z := by
        have hh := ((hasDerivAt_id' z).const_mul (c * √(r-a))).const_add (x - c^2/2 * (r-a))
        have hfun : (fun y => (x - c^2 / 2 * (r - a)) + (c * √(r - a)) * y) =
            loc a x c r := by
          funext y; simp [loc]
        rw [hfun] at hh
        simpa using hh
      exact d.scomp z dl) ix (ixx.fun_smul (c * √(r-a))) iz
  rw [integral_smul] at st
  have e : velD u a x c r = fun z =>
      (dt u (p z) + (-(c^2/2)) • dx u (p z)) + (c / (2 * √(r-a))) • z • dx u (p z) := by
    ext1 z; simp only [velD, velocity, add_smul, mul_smul, add_assoc, p]
  have a₁ : Integrable (fun z => (-(c^2/2)) • dx u (p z)) N := ix.fun_smul (-(c^2/2))
  have a₂ := iz.fun_smul (c / (2 * √(r-a)))
  rw [e, integral_add (it.fun_add a₁) a₂, integral_add it a₁, integral_smul, integral_smul, st, smul_smul]
  have en : c / (2 * √(r-a)) * (c * √(r-a)) = c^2 / 2 := by
    have := Real.sqrt_pos.2 (sub_pos.mpr ha)
    field_simp
  change _ = ∫ z, dt u (p z) + c^2 • (1/2 : ℝ) • (dx (dx u) (p z) - dx u (p z)) ∂N
  rw [en, integral_add it (((ixx.sub' ix).fun_smul (1/2 : ℝ)).fun_smul (c^2)), integral_smul,
    integral_smul, integral_sub ixx ix]
  module

lemma heat (h : Test t u L) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) (x c : ℝ) :
    (∫ z, u (b,loc a x c b z) ∂N) - u (a,x) = ∫ r in Ioc a b, (∫ z, gen u r (loc a x c r z) c ∂N) := by
  let H := fun r z => u (r,loc a x c r z)
  let D := fun r z => gen u r (loc a x c r z) c
  have mi : Measurable (Function.uncurry D) := by
    unfold D Function.uncurry gen loc
    have mp : Measurable (fun p : ℝ × ℝ => (p.1,loc a x c p.1 p.2)) := by unfold loc; fun_prop
    exact ((mdt u).comp mp).add (((mkx u).comp mp).const_smul (c^2))
  have inside : Icc a b ⊆ Icc 0 t := Icc_subset_Icc ha hb
  have mh (r) (hr : r ∈ Icc 0 t) : Measurable (H r) :=
    (h.cx hr).measurable.comp (show Measurable (loc a x c r) by unfold loc; fun_prop)
  have ch : ContinuousOn (fun r => ∫ z, H r z ∂N) (Icc a b) := by
    intro r hr
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => L)
      (mem_of_superset self_mem_nhdsWithin fun s hs => (mh s (inside hs)).aestronglyMeasurable)
      (mem_of_superset self_mem_nhdsWithin fun s hs =>
        ae_of_all _ fun z => h.val s (inside hs) _) (integrable_const _) ?_
    refine ae_of_all _ fun z => ?_
    exact (h.smooth.continuousOn.comp (f := fun s => (s,loc a x c s z)) (by unfold loc; fun_prop)
      (fun s hs => ⟨inside hs,trivial⟩)) r hr
  have ider : IntegrableOn (fun r => ∫ z, D r z ∂N) (Ioc a b) := by
    rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Ioc]
    refine Integrable.of_bound mi.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable (L + c^2 * L) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact norm_integral_le_of_norm_le_const (ae_of_all _ fun z =>
      h.gb ⟨ha.trans_lt hr.1, hr.2.trans_le hb⟩ _ c) |>.trans (by simp)
  have dh : ∀ r ∈ Ioo a b, HasDerivAt (fun s => ∫ z, H s z ∂N) (∫ z, D r z ∂N) r := by
    intro r hr
    have hr' : r ∈ Ioo 0 t := ⟨ha.trans_lt hr.1, hr.2.trans_le hb⟩
    let l := (a+r)/2
    have al : a < l := by unfold l; linarith [hr.1]
    have nh : Ioo l b ∈ 𝓝 r := Ioo_mem_nhds (by unfold l; linarith [hr.1]) hr.2
    let C := |c| / (2 * √(l-a))
    have bd : ∀ᵐ z ∂N, ∀ s ∈ Ioo l b, ‖velD u a x c s z‖ ≤ L + (|-(c^2/2)| + C * ‖z‖) * L := by
      refine ae_of_all _ fun z s hs => ?_
      have e := h.bounds s ⟨(ha.trans al.le).trans_lt hs.1, hs.2.trans_le hb⟩ (loc a x c s z)
      refine (norm_add_le _ _).trans (add_le_add e.1 ?_)
      rw [norm_smul]
      refine mul_le_mul ?_ e.2.1 (norm_nonneg _) (by unfold C; positivity)
      rw [Real.norm_eq_abs, velocity]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_div, abs_of_nonneg (by positivity : 0 ≤ 2 * √(s-a)), Real.norm_eq_abs]
      have := Real.sqrt_pos.2 (sub_pos.mpr al)
      unfold C
      gcongr
      exact hs.1.le
    rw [show (∫ z, D r z ∂N) = _ from (velInt h hr' hr.1 x c).symm]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := H) (F' := velD u a x c)
      nh ?_ (Integrable.of_bound (mh r (inside (Ioo_subset_Icc_self hr))).aestronglyMeasurable
        L (ae_of_all _ fun z => h.val _ (inside (Ioo_subset_Icc_self hr)) _)) ?_ bd
      ((integrable_const _).add (((integrable_const _).add (intZ.norm.const_mul C)).mul_const L)) ?_).2
    · filter_upwards [nh] with s hs
      exact (mh s ⟨(ha.trans al.le).trans hs.1.le, hs.2.le.trans hb⟩).aestronglyMeasurable
    · have mp : Measurable fun z => (r,loc a x c r z) := by unfold loc; fun_prop
      exact (((mdt u).comp mp).add ((show Measurable (velocity a c r) by unfold velocity; fun_prop).smul
        ((mdx u).comp mp))).aestronglyMeasurable
    · exact ae_of_all _ fun z s hs => dloc h ⟨(ha.trans al.le).trans_lt hs.1,
        hs.2.trans_le hb⟩ (al.trans hs.1) x c z
  have f := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab ch dh
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr ider)
  rw [intervalIntegral.integral_of_le hab] at f; simpa [H, D, loc] using f.symm

variable {Ω : Type} {M : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 M} {B W : ℝ≥0 → Ω → ℝ}

abbrev Proc (Ω : Type) := ℝ → Ω → ℝ
def energy (g : Proc Ω) (r : ℝ) (w : Ω) := ∫ s in Ioc 0 r, (g s w)^2

structure Piece (F : Filtration ℝ≥0 M) (W : ℝ≥0 → Ω → ℝ) (g j : Proc Ω) : Prop where
  mg : Measurable (Function.uncurry g)
  mj : Measurable (Function.uncurry j)
  zero : ∀ w, j 0 w = 0
  bd : ∀ w, ∃ C : ℝ, ∀ s, |g s w| ≤ C
  mesh : ∃ d : Finset ℝ, ∀ a b : ℝ, 0 ≤ a → a < b → (∀ r ∈ d, r ∉ Ioo a b) →
    ∃ c : Ω → ℝ, Measurable[F a.toNNReal] c ∧ ∀ r ∈ Ioc a b, ∀ w,
      g r w = c w ∧ j r w = j a w + c w * (W r.toNNReal w - W a.toNNReal w)

variable {g j : Proc Ω}

def runningSum (S : SimpleProcess F) (W : ℝ≥0 → Ω → ℝ) (s : ℝ) (w : Ω) :=
  ∑ i, S.coef i w * (W (min s.toNNReal (S.r i)) w - W (min s.toNNReal (S.l i)) w)

lemma elementary (S : SimpleProcess F) (mw : Measurable (Function.uncurry W)) :
    Piece F W S.val (runningSum S W) := by
  have mc (i) : Measurable (S.coef i) := (S.meas i).mono (F.le _) le_rfl
  constructor
  · change Measurable (fun p : ℝ × Ω =>
        ∑ i, (Set.Ioc (S.l i : ℝ) (S.r i)).indicator (fun _ => S.coef i p.2) p.1)
    apply Finset.measurable_fun_sum
    intro i _; exact ((mc i).comp measurable_snd).indicator (measurableSet_Ioc.preimage measurable_fst)
  · change Measurable (fun p : ℝ × Ω =>
        ∑ i, S.coef i p.2 * (W (min p.1.toNNReal (S.r i)) p.2 -
          W (min p.1.toNNReal (S.l i)) p.2))
    apply Finset.measurable_fun_sum
    intro i _; exact ((mc i).comp measurable_snd).mul
      ((mw.comp ((measurable_fst.real_toNNReal.min measurable_const).prodMk measurable_snd)).sub
        (mw.comp ((measurable_fst.real_toNNReal.min measurable_const).prodMk measurable_snd)))
  · simp [runningSum]
  · exact fun w => ⟨∑ i, |S.coef i w|, fun s =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
        rw [indicator_apply]; split <;> simp)⟩
  · refine ⟨Finset.univ.image (fun i => (S.l i : ℝ)) ∪ Finset.univ.image (fun i => (S.r i : ℝ)), ?_⟩
    intro a b ha hab gap
    have hl (i) : (S.l i : ℝ) ≤ a ∨ b ≤ (S.l i : ℝ) := by
      exact or_iff_not_imp_left.mpr fun e => le_of_not_gt fun h =>
        gap _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) ⟨lt_of_not_ge e,h⟩
    have hr (i) : (S.r i : ℝ) ≤ a ∨ b ≤ (S.r i : ℝ) := by
      exact or_iff_not_imp_left.mpr fun e => le_of_not_gt fun h =>
        gap _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) ⟨lt_of_not_ge e,h⟩
    refine ⟨S.val b, ?_, ?_⟩
    · apply Finset.measurable_fun_sum
      intro i _
      by_cases h : b ∈ Ioc (S.l i : ℝ) (S.r i : ℝ)
      · simp only [indicator_of_mem h]
        exact (S.meas i).mono (F.mono (by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ha]; exact (hl i).resolve_right (not_le.mpr h.1))) le_rfl
      · simp only [indicator_of_notMem h]
        exact measurable_const
    intro r h w
    have ar := h.1.le
    have cv {y : ℝ} (hy : 0 ≤ y) (v : ℝ≥0) : (v ≤ y.toNNReal ↔ (v : ℝ) ≤ y) ∧ (y.toNNReal ≤ v ↔ y ≤ (v : ℝ)) := by
      simp only [← NNReal.coe_le_coe, Real.coe_toNNReal _ hy, and_self]
    constructor
    · apply Finset.sum_congr rfl
      intro i _
      have e : r ∈ Ioc (S.l i : ℝ) (S.r i : ℝ) ↔ b ∈ Ioc (S.l i : ℝ) (S.r i : ℝ) := by
        refine ⟨fun z => ⟨z.1.trans_le h.2, (hr i).resolve_left ?_⟩,
          fun z => ⟨((hl i).resolve_right z.1.not_ge).trans_lt h.1, h.2.trans z.2⟩⟩
        exact fun q => h.1.not_ge (z.2.trans q)
      simp only [indicator_apply, e]
    · unfold runningSum SimpleProcess.val
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have cv' := cv (ha.trans ar)
      have ba := Real.toNNReal_mono ar
      rcases hl i with l|l
      · have l' := (cv ha _).1.mpr l
        rw [min_eq_right (l'.trans ba), min_eq_right l']
        rcases hr i with q|q
        · have q' := (cv ha _).1.mpr q
          rw [min_eq_right (q'.trans ba), min_eq_right q',
            indicator_of_notMem (show b ∉ Ioc (S.l i : ℝ) (S.r i : ℝ) from
              fun z => hab.not_ge (z.2.trans q)), zero_mul, add_zero]
        · have q' := (cv' _).2.mpr (h.2.trans q)
          rw [min_eq_left q', min_eq_left (ba.trans q'),
            indicator_of_mem (show b ∈ Ioc _ _ from ⟨l.trans_lt hab,q⟩)]
          ring
      · have l' := (cv' _).2.mpr (h.2.trans l)
        have q' := l'.trans (S.le i)
        rw [min_eq_left q', min_eq_left l', min_eq_left (ba.trans q'), min_eq_left (ba.trans l'),
          indicator_of_notMem (show b ∉ Ioc (S.l i : ℝ) (S.r i : ℝ) from fun z => l.not_gt z.1)]
        ring

lemma Piece.cutSub {f i : Proc Ω} (p : Piece F W g j) (q : Piece F W f i) {r : ℝ} (hr : 0 ≤ r) :
    Piece F W (fun s w => (Ioc 0 r).indicator (fun v => g v w) s - f s w) (fun s w => j (min s r) w - i s w) := by
  obtain ⟨d,hd⟩ := p.mesh
  obtain ⟨e,he⟩ := q.mesh
  refine ⟨(p.mg.indicator (measurableSet_Ioc.preimage measurable_fst)).sub q.mg,
    (p.mj.comp ((measurable_fst.min measurable_const).prodMk measurable_snd)).sub q.mj,
    by simp [min_eq_left hr, p.zero, q.zero], ?_, d ∪ e ∪ {r}, ?_⟩
  · intro w
    obtain ⟨C,hC⟩ := p.bd w
    obtain ⟨D,hD⟩ := q.bd w
    refine ⟨C+D, fun s => (abs_sub _ _).trans (add_le_add ?_ (hD s))⟩
    rw [indicator_apply]; split
    · exact hC s
    · rw [abs_zero]; exact (abs_nonneg _).trans (hC s)
  intro a b ha hab gap
  obtain ⟨c,mc,hc⟩ := hd a b ha hab (fun z hz => gap z (by simp [hz]))
  obtain ⟨v,mv,hv⟩ := he a b ha hab (fun z hz => gap z (by simp [hz]))
  by_cases ra : r ≤ a
  · refine ⟨fun w => -v w, mv.neg, fun s hs w => ?_⟩
    rw [indicator_of_notMem (show s ∉ Ioc 0 r from fun z => hs.1.not_ge (z.2.trans ra)), (hv s hs w).1,
      (hv s hs w).2, min_eq_right (ra.trans hs.1.le), min_eq_right ra]
    constructor <;> ring
  have br := le_of_not_gt fun lt => gap r (by simp) ⟨lt_of_not_ge ra,lt⟩
  refine ⟨fun w => c w - v w, mc.sub mv, fun s hs w => ?_⟩
  rw [indicator_of_mem (show s ∈ Ioc 0 r from ⟨ha.trans_lt hs.1,hs.2.trans br⟩),
    min_eq_left (hs.2.trans br), min_eq_left (hab.le.trans br), (hc s hs w).1,
    (hc s hs w).2, (hv s hs w).1, (hv s hs w).2]
  constructor <;> ring

lemma ei (p : Piece F W g j) (r : ℝ) (w : Ω) : IntegrableOn (fun s => g s w ^ 2) (Ioc 0 r) := by
  obtain ⟨C,hC⟩ := p.bd w
  refine Integrable.of_bound (p.mg.comp (measurable_id.prodMk measurable_const) |>.pow_const
    (2 : ℕ)).aestronglyMeasurable (C^2) (ae_of_all _ fun s => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (g s w))]
  exact sq_le_sq.mpr ((hC s).trans (le_abs_self C))

lemma adjacent {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hf : IntegrableOn f (Ioc 0 b)) :
    (∫ s in Ioc 0 b, f s) = (∫ s in Ioc 0 a, f s) + ∫ s in Ioc a b, f s := by
  rw [← intervalIntegral.integral_of_le (ha.trans hab), ← intervalIntegral.integral_of_le ha,
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mpr (hf.mono_set (Ioc_subset_Ioc le_rfl hab)))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hf.mono_set (Ioc_subset_Ioc ha le_rfl)))]

def Gap (W : ℝ≥0 → Ω → ℝ) (g j : Proc Ω) (a b : ℝ) (c : Ω → ℝ) := ∀ r ∈ Ioc a b, ∀ w, g r w = c w ∧
    j r w = j a w + c w * (W r.toNNReal w - W a.toNNReal w)

lemma advance (p : Piece F W g j) {a b : ℝ} {c : Ω → ℝ} (ha : 0 ≤ a)
    (h : Gap W g j a b c) {r : ℝ} (hr : r ∈ Ioc a b) (w : Ω) :
    energy g r w = energy g a w + c w ^ 2 * (r-a) := by
  unfold energy; rw [adjacent ha hr.1.le (ei p _ _)]
  congr 1
  rw [setIntegral_congr_fun measurableSet_Ioc (f := fun s => g s w ^ 2)
    (g := fun _ => c w ^ 2) (fun s hs => by
      dsimp only; rw [(h s ⟨hs.1,hs.2.trans hr.2⟩ w).1]),
    setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hr.1.le, mul_comm]

variable [IsProbabilityMeasure P]

-- At a gap the energy at its right endpoint is already known at its left.
-- Store a value of the compensated observable at the last accepted endpoint.
lemma stopped {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Piece F W g j) (ma : ∀ s, Measurable[F s] (W s)) (ht : 0 ≤ t)
    {R : ℝ} (hR : 0 ≤ R) (Z : ℝ → Ω → E) (hz : ∀ w, Z 0 w = 0)
    (step : ∀ a b, 0 ≤ a → a < b → b ≤ t → ∀ c, Measurable[F a.toNNReal] c →
      Gap W g j a b c → Measurable[F a.toNNReal] (energy g a) →
      Measurable[F a.toNNReal] (j a) →
      let A := {w | energy g b w ≤ R}
      MeasurableSet[F a.toNNReal] A → Integrable (A.indicator (Z a)) P →
      Integrable (A.indicator (Z b)) P ∧
      (∫ w, A.indicator (Z b) w ∂P) = ∫ w, A.indicator (Z a) w ∂P) :
    ∃ Y, Integrable Y P ∧ (∫ w, Y w ∂P) = 0 ∧ (∀ w, energy g t w ≤ R → Y w = Z t w) ∧
      ∀ w, ∃ s ∈ Icc 0 t, energy g s w ≤ R ∧ Y w = Z s w := by
  let Q := fun r : ℝ => Measurable[F r.toNNReal] (energy g r) ∧
    Measurable[F r.toNNReal] (j r) ∧ ∃ Y, Integrable Y P ∧ (∫ w, Y w ∂P) = 0 ∧
      (∀ w, energy g r w ≤ R → Y w = Z r w) ∧
      ∀ w, ∃ s ∈ Icc 0 r, energy g s w ≤ R ∧ Y w = Z s w
  have q0 : Q 0 := by
    have e : energy g 0 = fun _ => 0 := by ext; simp [energy]
    refine ⟨by rw [e]; exact measurable_const, by rw [show j 0 = _ from funext p.zero]; exact measurable_const,
      fun _ => 0, integrable_const _, by simp, fun w _ => (hz w).symm,
      fun w => ⟨0, ⟨le_rfl,le_rfl⟩, by rw [e]; exact hR, (hz w).symm⟩⟩
  obtain ⟨d,hd⟩ := p.mesh
  have run (D : Finset ℝ) (a b : ℝ) (ha : 0 ≤ a) (ab : a ≤ b) (bt : b ≤ t)
      (sub : ∀ r ∈ d, r ∈ Ioo a b → r ∈ D) (qa : Q a) : Q b := by
    induction D using Finset.induction_on generalizing a b with
    | @insert x D hx ih =>
      by_cases hm : x ∈ Ioo a b
      · have qx := ih a x ha hm.1.le (hm.2.le.trans bt) (fun r h hr =>
          (Finset.mem_insert.mp (sub r h ⟨hr.1,hr.2.trans hm.2⟩)).resolve_left hr.2.ne) qa
        exact ih x b (ha.trans hm.1.le) hm.2.le bt (fun r h hr =>
          (Finset.mem_insert.mp (sub r h ⟨hm.1.trans hr.1,hr.2⟩)).resolve_left hr.1.ne') qx
      exact ih a b ha ab bt (fun r h hr =>
        (Finset.mem_insert.mp (sub r h hr)).resolve_left (by rintro rfl; contradiction)) qa
    | empty =>
      rcases ab.eq_or_lt with rfl|lt
      · exact qa
      obtain ⟨c,mc,hc⟩ := hd a b ha lt fun r h hr => Finset.notMem_empty _ (sub r h hr)
      obtain ⟨me,mj,Y,iy,ey,ok,st⟩ := qa
      have mb : Measurable[F a.toNNReal] (energy g b) := by
        rw [show energy g b = _ from funext (advance p ha hc (show b ∈ Ioc a b from ⟨lt,le_rfl⟩))]
        exact me.add ((mc.pow_const 2).mul measurable_const)
      let A := {w | energy g b w ≤ R}
      have mA : MeasurableSet[F a.toNNReal] A := measurableSet_le mb measurable_const
      have e : A.indicator (Z a) = A.indicator Y := by
        ext1 w
        by_cases hw : w ∈ A
        case neg => simp [hw]
        simp only [indicator_of_mem hw]
        refine (ok w ?_).symm
        change energy g b w ≤ R at hw
        rw [advance p ha hc ⟨lt,le_rfl⟩ w] at hw
        exact le_trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr lt.le))) hw
      have ia := iy.indicator (F.le _ _ mA)
      obtain ⟨ib,eb⟩ := step a b ha lt bt c mc hc me mj mA (e.symm ▸ ia)
      rw [e] at eb
      have le := F.mono (Real.toNNReal_mono lt.le)
      refine ⟨mb.mono le le_rfl, ?_, fun w => Y w - A.indicator Y w + A.indicator (Z b) w,
        (iy.sub ia).add ib, ?_, ?_, ?_⟩
      · rw [show j b = _ from funext fun w => (hc b ⟨lt,le_rfl⟩ w).2]
        exact (mj.mono le le_rfl).add ((mc.mono le le_rfl).mul ((ma _).sub ((ma _).mono le le_rfl)))
      · change (∫ w, (Y - A.indicator Y) w + (A.indicator (Z b)) w ∂P) = 0
        rw [integral_add (iy.sub ia) ib, integral_sub' iy ia, eb, sub_add_cancel, ey]
      · intro w hw
        simp [indicator_of_mem (show w ∈ A from hw)]
      · intro w
        by_cases hw : w ∈ A
        · exact ⟨b, ⟨ha.trans lt.le,le_rfl⟩, hw, by simp [hw]⟩
        obtain ⟨r,hr,er,yr⟩ := st w
        exact ⟨r, ⟨hr.1,hr.2.trans lt.le⟩, er, by simp [hw,yr]⟩
  exact (run d 0 t le_rfl ht le_rfl (fun _ h _ => h) q0).2.2

structure Noise (P : Measure Ω) (F : Filtration ℝ≥0 M) (W : ℝ≥0 → Ω → ℝ) : Prop where
  ma : ∀ s, Measurable[F s] (W s)
  mw : Measurable (Function.uncurry W)
  law : IsPreBrownianReal W P
  ind : ∀ a b, a ≤ b → ∀ {E : Type} [MeasurableSpace E] (Y : Ω → E), Measurable[F a] Y → IndepFun Y (W b - W a) P

omit [IsProbabilityMeasure P] in
lemma noise (h : IsBrownianSetup P F B) : ∃ W, Noise P F W ∧ ∀ᵐ w ∂P, ∀ s, B s w = W s w := by
  let A := {w | ¬ Continuous (fun s => B s w)}
  have z : P A = 0 := ae_iff.mp h.brownian.cont
  let W := fun s => Aᶜ.indicator (B s)
  have eq : ∀ᵐ w ∂P, ∀ s, B s w = W s w := by
    filter_upwards [h.brownian.cont] with w hw s
    exact (indicator_of_mem (show w ∈ Aᶜ from not_not.mpr hw) _).symm
  have ma (s) : Measurable[F s] (W s) :=
    (h.adapted s).indicator (F.mono (bot_le : (0:ℝ≥0) ≤ s) _ (h.complete A z).compl)
  refine ⟨W, ⟨ma, measurable_uncurry_of_continuous_of_measurable ?_
    (fun s => (ma s).mono (F.le _) le_rfl), h.brownian.toIsPreBrownianReal.congr
      (fun s => eq.mono fun w hw => hw s), ?_⟩, eq⟩
  · intro w
    by_cases hw : w ∈ Aᶜ
    · simpa only [W, indicator_of_mem hw] using (not_not.mp hw : Continuous (fun s => B s w))
    simp only [W, indicator_of_notMem hw]
    exact continuous_const
  intro a b ab E m Y my
  have hi : IndepFun Y (B b - B a) P := indep_of_indep_of_le_left (h.indep a b ab).symm my.comap_le
  exact hi.congr EventuallyEq.rfl (eq.mono fun w hw => by simp [hw])

lemma transfer (n : Noise P F W) {a r : ℝ} (ha : 0 ≤ a) (ar : a ≤ r)
    {E H : Type} [MeasurableSpace E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {Y : Ω → E} (my : Measurable[F a.toNNReal] Y) (f : E × ℝ → H) (mf : Measurable f)
    (hi : Integrable (fun p : Ω × ℝ => f (Y p.1, √(r-a) * p.2)) (P.prod N)) :
    Integrable (fun w => f (Y w, W r.toNNReal w - W a.toNNReal w)) P ∧
    (∫ w, f (Y w, W r.toNNReal w - W a.toNNReal w) ∂P) = ∫ w, (∫ z, f (Y w, √(r-a) * z) ∂N) ∂P := by
  let D := W r.toNNReal - W a.toNNReal
  have md : Measurable D := ((n.ma _).mono (F.le _) le_rfl).sub ((n.ma _).mono (F.le _) le_rfl)
  have m := my.mono (F.le _) le_rfl
  have ms : Measurable (fun z : ℝ => √(r-a) * z) := by fun_prop
  have e : P.map D = N.map (fun z => √(r-a) * z) := by
    unfold D N; rw [(n.law.hasLaw_sub r.toNNReal a.toNNReal).map_eq, gaussianReal_map_const_mul,
      mul_zero, mul_one]
    congr 1
    apply NNReal.eq; simp [Real.coe_toNNReal _ ha, Real.coe_toNNReal _ (ha.trans ar), Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr ar), Real.sq_sqrt (sub_nonneg.mpr ar)]
  have eq := (n.ind _ _ (Real.toNNReal_mono ar) Y my).map_prod_eq_prod_map_map m.aemeasurable md.aemeasurable
  change P.map (fun w => (Y w,D w)) = (P.map Y).prod (P.map D) at eq
  rw [e, Measure.map_prod_map _ _ m ms] at eq
  have h := (integrable_map_measure mf.aestronglyMeasurable (m.prodMap ms).aemeasurable).mpr hi
  rw [← eq] at h
  refine ⟨(integrable_map_measure mf.aestronglyMeasurable (m.prodMk md).aemeasurable).mp h, ?_⟩
  refine (integral_map (m.prodMk md).aemeasurable mf.aestronglyMeasurable).symm.trans ?_
  rw [eq, integral_map (m.prodMap ms).aemeasurable mf.aestronglyMeasurable]; exact integral_prod _ hi

lemma epos (g : Proc Ω) (r : ℝ) (w : Ω) : 0 ≤ energy g r w := integral_nonneg fun _ => sq_nonneg _

lemma second (x c d : ℝ) (hd : 0 ≤ d) : Integrable (fun z => (x+c*(√d*z))^2) N ∧
    (∫ z, (x+c*(√d*z))^2 ∂N) = x^2 + c^2*d := by
  have zz : Integrable (fun z => z^2) N := (memLp_id_gaussianReal' 2 (by simp)).integrable_sq
  have m : (∫ z, z^2 ∂N) = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral ((show AEMeasurable (fun x : ℝ => x) N from measurable_id.aemeasurable)), integral_id_gaussianReal] at h
    simpa using h
  have e : (fun z => (x+c*(√d*z))^2) = fun z => (x^2 + (2*x*c*√d)*z) + (c^2*d)*z^2 := by
    ext1 z
    have e : c^2*z^2*(√d)^2 = c^2*z^2*d := by rw [Real.sq_sqrt hd]
    nlinarith only [e]
  rw [e]
  have h := (integrable_const (μ := N) (x^2)).fun_add (intZ.const_mul (2*x*c*√d))
  refine ⟨h.add (zz.const_mul _), ?_⟩
  rw [integral_add h (zz.const_mul (c^2*d)), integral_add (integrable_const _) (intZ.const_mul _),
    integral_const_mul, integral_const_mul, m, integral_id_gaussianReal]
  simp

lemma small (n : Noise P F W) (p : Piece F W g j) (ht : 0 ≤ t) {R : ℝ} (hR : 0 ≤ R) :
    ∃ Y, Integrable Y P ∧ (∀ w, 0 ≤ Y w) ∧ (∫ w, Y w ∂P) = R ∧ ∀ w, energy g t w ≤ R → j t w ^ 2 ≤ Y w := by
  let Z := fun s w => j s w ^ 2 - energy g s w
  suffices ∃ Y, Integrable Y P ∧ (∫ w, Y w ∂P) = 0 ∧ (∀ w, energy g t w ≤ R → Y w = Z t w) ∧
      ∀ w, ∃ s ∈ Icc 0 t, energy g s w ≤ R ∧ Y w = Z s w by
    obtain ⟨Y,i,e,h,k⟩ := this
    refine ⟨fun w => Y w + R, i.add (integrable_const _), ?_, ?_, ?_⟩
    · intro w
      obtain ⟨s,_,hs,hy⟩ := k w
      change 0 ≤ Y w + R
      rw [hy]; unfold Z
      linarith [sq_nonneg (j s w)]
    · rw [integral_add i (integrable_const _), e]; simp
    · intro w hw
      change j t w ^ 2 ≤ Y w + R
      rw [h w hw]; unfold Z; linarith
  apply stopped p n.ma ht hR Z (by simp [Z,energy,p.zero])
  intro a b ha ab bt c mc gap me mj A mA ia
  have adv := advance p ha gap (show b ∈ Ioc a b from ⟨ab,le_rfl⟩)
  have mb : Measurable[F a.toNNReal] (energy g b) := by
    rw [funext adv]; exact me.add ((mc.pow_const 2).mul measurable_const)
  have ie : Integrable (A.indicator (energy g b)) P := by
    refine Integrable.of_bound ((mb.indicator mA).mono (F.le _) le_rfl).aestronglyMeasurable R
      (ae_of_all _ fun w => ?_)
    by_cases hw : w ∈ A
    · rw [indicator_of_mem hw, Real.norm_eq_abs, abs_of_nonneg (epos _ _ _)]
      exact hw
    simpa [hw] using hR
  let Y := fun w => (A.indicator (j a) w, A.indicator c w)
  have my : Measurable[F a.toNNReal] Y := (mj.indicator mA).prodMk (mc.indicator mA)
  let f := fun q : (ℝ × ℝ) × ℝ => (q.1.1 + q.1.2 * q.2)^2
  let H := fun q : Ω × ℝ => f (Y q.1, √(b-a)*q.2)
  have e (w) : (∫ z, H (w,z) ∂N) = A.indicator (Z a) w + A.indicator (energy g b) w := by
    rw [show (∫ z, H (w,z) ∂N) = _ from (second (Y w).1 (Y w).2 (b-a) (sub_nonneg.mpr ab.le)).2]
    by_cases hw : w ∈ A <;> simp [Y,hw,Z,adv]; ring
  have hi : Integrable H (P.prod N) := by
    have m := my.mono (F.le _) le_rfl
    refine (integrable_prod_iff (by unfold H f; fun_prop : AEStronglyMeasurable H (P.prod N))).mpr
      ⟨ae_of_all _ fun w =>
        (second (Y w).1 (Y w).2 (b - a) (sub_nonneg.mpr ab.le)).1, (ia.add ie).congr ?_⟩
    refine ae_of_all _ fun w => ?_
    have hn (z) : 0 ≤ H (w,z) := sq_nonneg _
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (hn _), e]
  obtain ⟨i,h⟩ := transfer n ha ab.le my f (by unfold f; fun_prop) hi
  have eq : A.indicator (Z b) = fun w =>
      f (Y w, W b.toNNReal w - W a.toNNReal w) - A.indicator (energy g b) w := by
    ext1 w
    by_cases hw : w ∈ A <;> simp [hw, Y, Z, f, (gap b ⟨ab,le_rfl⟩ w).2]
  rw [eq]
  refine ⟨i.sub ie, ?_⟩
  rw [integral_sub i ie,h]
  change (∫ w, (∫ z, H (w,z) ∂N) ∂P) - _ = _
  simp_rw [e]
  rw [integral_add ia ie, add_sub_cancel_right]

def price (x : Ω → ℝ) (g j : Proc Ω) (s : ℝ) (w : Ω) := x w - energy g s w / 2 + j s w

lemma mgPrice (p : Piece F W g j) {x : Ω → ℝ} (mx : Measurable x) : Measurable (Function.uncurry (price x g j)) := by
  have m : Measurable (fun q : (ℝ × Ω) × ℝ =>
      (Ioc 0 q.1.1).indicator (fun s => g s q.1.2 ^ 2) q.2) :=
    ((p.mg.comp (measurable_snd.prodMk measurable_fst.snd)).pow_const 2).indicator
      ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd measurable_fst.fst))
  have me : Measurable (Function.uncurry (energy g)) := by
    have mm := (m.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
    simp_rw [integral_indicator measurableSet_Ioc] at mm
    exact mm
  exact ((mx.comp measurable_snd).sub (me.div_const _)).add p.mj

lemma mgGen {α : Type} [MeasurableSpace α] {r x c : α → ℝ}
    (mr : Measurable r) (mx : Measurable x) (mc : Measurable c) :
    Measurable fun z => gen u (r z) (x z) (c z) :=
  ((mdt u).comp (mr.prodMk mx)).add ((mc.pow_const 2).smul ((mkx u).comp (mr.prodMk mx)))

lemma aeInside {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ t) : ∀ᵐ s ∂volume.restrict (Ioc a b), s ∈ Ioo 0 t := by
  rw [← restrict_Ioo_eq_restrict_Ioc]
  exact (ae_restrict_mem measurableSet_Ioo).mono fun _ h => Ioo_subset_Ioo ha hb h

def residual (u : FieldFn) (x : Ω → ℝ) (g j : Proc Ω) (s : ℝ) (w : Ω) := u (s,price x g j s w) - u (0,x w) -
    ∫ r in Ioc 0 s, gen u r (price x g j r w) (g r w)

lemma ri (p : Piece F W g j) (h : Test t u L) {x : Ω → ℝ} (mx : Measurable x) {s : ℝ} (hs : s ≤ t) (w : Ω) :
    IntegrableOn (fun r => gen u r (price x g j r w) (g r w)) (Ioc 0 s) := by
  have m : Measurable (fun s : ℝ => (s,w)) := measurable_id.prodMk measurable_const
  refine ((integrable_const L).add ((ei p s w).mul_const L)).mono'
    (mgGen measurable_id ((mgPrice p mx).comp m) (p.mg.comp m)).aestronglyMeasurable ?_
  filter_upwards [aeInside le_rfl hs] with r hr using h.gb hr _ _

lemma radius (p : Piece F W g j) (h : Test t u L) {x : Ω → ℝ} (mx : Measurable x)
    {s : ℝ} (hs : s ∈ Icc 0 t) (w : Ω) :
    ‖residual u x g j s w‖ ≤ L + L + (t*L + energy g s w * L) := by
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (h.val _ hs _) (h.val _ ⟨le_rfl,hs.1.trans hs.2⟩ _))) ?_)
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae (ri p h mx hs.2 w).norm
      ((integrable_const L).add ((ei p s w).mul_const L)) ?_).trans ?_)
  · filter_upwards [aeInside le_rfl hs.2] with r hr using h.gb hr _ _
  · rw [integral_add' (integrable_const _) ((ei p s w).mul_const _),
      setIntegral_const, Real.volume_real_Ioc_of_le hs.1, sub_zero, smul_eq_mul,
      integral_mul_const]
    exact add_le_add (mul_le_mul_of_nonneg_right hs.2 h.pos) le_rfl

lemma block (n : Noise P F W) (h : Test t u L) {a b : ℝ} (ha : 0 ≤ a) (ab : a < b) (bt : b ≤ t)
    {y c : Ω → ℝ} (my : Measurable[F a.toNNReal] y) (mc : Measurable[F a.toNNReal] c)
    {A : Set Ω} (ma : MeasurableSet[F a.toNNReal] A)
    {C : ℝ} (cp : 0 ≤ C) (cb : ∀ w ∈ A, c w ^ 2 ≤ C)
    {v : Proc Ω} (mv : Measurable (Function.uncurry v))
    (hv : ∀ r ∈ Ioc a b, ∀ w, v r w = y w - c w ^ 2 / 2 * (r-a) + c w * (W r.toNNReal w - W a.toNNReal w)) :
    let H := fun w => A.indicator (fun w =>
      u (b,v b w) - u (a,y w) - ∫ r in Ioc a b, gen u r (v r w) (c w)) w
    Integrable H P ∧ (∫ w, H w ∂P) = 0 := by
  let Y := fun w => (A.indicator (fun _ => (1:ℝ)) w,y w,c w)
  have mY : Measurable[F a.toNNReal] Y := (measurable_const.indicator ma).prodMk (my.prodMk mc)
  have mA := F.le _ _ ma
  have Mx := my.mono (F.le _) le_rfl
  have Mc := mc.mono (F.le _) le_rfl
  let gate := fun (r : ℝ) (f : ℝ → ℝ → ℂ) (q : (ℝ × ℝ × ℝ) × ℝ) =>
    if q.1.1 = 0 then (0:ℂ) else f (q.1.2.1 - q.1.2.2 ^ 2 / 2 * (r-a) + q.1.2.2 * q.2) q.1.2.2
  have tr (r : ℝ) (hr : r ∈ Ioc a b) (f : ℝ → ℝ → ℂ) (mf : Measurable (Function.uncurry f)) (K : ℝ) (kp : 0 ≤ K)
      (fb : ∀ w ∈ A, ∀ z, ‖f z (c w)‖ ≤ K) :
      (∫ w, A.indicator (fun w => f (v r w) (c w)) w ∂P) =
       ∫ w, (∫ z, A.indicator (fun w => f (loc a (y w) (c w) r z) (c w)) w ∂N) ∂P := by
    have mg : Measurable (gate r f) := by
      have mp : Measurable fun q : (ℝ × ℝ × ℝ) × ℝ =>
          (q.1.2.1 - q.1.2.2 ^ 2 / 2 * (r-a) + q.1.2.2 * q.2, q.1.2.2) := by fun_prop
      exact Measurable.ite (measurableSet_eq_fun measurable_fst.fst measurable_const) measurable_const (mf.comp mp)
    have eq (w z) : gate r f (Y w, √(r-a)*z) = A.indicator (fun w => f (loc a (y w) (c w) r z) (c w)) w := by
      by_cases hw : w ∈ A <;> simp [gate,Y,hw,loc,mul_assoc]
    have mm := mY.mono (F.le _) le_rfl
    have hh := transfer n ha hr.1.le mY (gate r f) mg (Integrable.of_bound (mg.comp ((mm.comp measurable_fst).prodMk
        (measurable_const.mul measurable_snd))).aestronglyMeasurable K (ae_of_all _ fun q => by
          change ‖gate r f (Y q.1, √(r-a)*q.2)‖ ≤ K
          rw [eq]
          by_cases hw : q.1 ∈ A
          · rw [indicator_of_mem hw]; exact fb _ hw _
          simpa [hw] using kp))
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun w => ?_)) (hh.2.trans ?_)
    · by_cases hw : w ∈ A <;> simp [gate, Y, hw, hv r hr]
    · simp_rw [eq]
  let D := fun r w => A.indicator (fun w => gen u r (v r w) (c w)) w
  let G := fun r w z => A.indicator (fun w => gen u r (loc a (y w) (c w) r z) (c w)) w
  let K := L + C*L
  have lp := h.pos
  have kp : 0 ≤ K := by unfold K; positivity
  have bound (r) (hr : r ∈ Ioo 0 t) (w) (hw : w ∈ A) (x) : ‖gen u r x (c w)‖ ≤ K :=
    (h.gb hr _ _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (cb w hw) lp))
  have md : Measurable (Function.uncurry D) :=
    (mgGen measurable_fst mv (Mc.comp measurable_snd)).indicator (mA.preimage measurable_snd)
  have mg : Measurable (fun q : (ℝ × Ω) × ℝ => G q.1.1 q.1.2 q.2) :=
    (mgGen measurable_fst.fst (by unfold loc; fun_prop)
      (Mc.comp measurable_fst.snd)).indicator (mA.preimage measurable_fst.snd)
  have id : Integrable (Function.uncurry D) ((volume.restrict (Ioc a b)).prod P) := by
    refine Integrable.of_bound md.aestronglyMeasurable K ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := P)).ae (aeInside ha bt)] with q hq
    by_cases hw : q.2 ∈ A
    · simp only [Function.uncurry,D,indicator_of_mem hw]; exact bound _ hq _ hw _
    simpa [Function.uncurry,D,hw] using kp
  have ig : Integrable (Function.uncurry (fun r w => ∫ z, G r w z ∂N)) ((volume.restrict (Ioc a b)).prod P) := by
    refine Integrable.of_bound mg.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable K ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := P)).ae (aeInside ha bt)] with q hq
    refine (norm_integral_le_of_norm_le_const (C := K) (ae_of_all _ fun z => ?_)).trans (by simp)
    by_cases hw : q.2 ∈ A
    · simp only [G,indicator_of_mem hw]; exact bound _ hq _ hw _
    simpa [G,hw] using kp
  have bo : b ∈ Icc 0 t := ⟨ha.trans ab.le,bt⟩
  have ao : a ∈ Icc 0 t := ⟨ha,ab.le.trans bt⟩
  let U := A.indicator (fun w => u (b,v b w))
  let V := A.indicator (fun w => u (a,y w))
  have iu : Integrable U P := (Integrable.of_bound ((h.cx bo).measurable.comp
    (mv.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable L
      (ae_of_all _ fun _ => h.val _ bo _)).indicator mA
  have iv : Integrable V P := (Integrable.of_bound ((h.cx ao).measurable.comp Mx).aestronglyMeasurable
    L (ae_of_all _ fun _ => h.val _ ao _)).indicator mA
  have ij : Integrable (fun w => ∫ r in Ioc a b, D r w) P := id.integral_prod_right
  have e : (fun w => A.indicator (fun w =>
      u (b,v b w) - u (a,y w) - ∫ r in Ioc a b, gen u r (v r w) (c w)) w) =
      fun w => U w - V w - ∫ r in Ioc a b, D r w := by
    ext1 w
    by_cases hw : w ∈ A <;> simp [hw,U,V,D]
  dsimp only
  rw [e]
  refine ⟨(iu.sub iv).sub ij, ?_⟩
  change (∫ w, ((U - V) - (fun w => ∫ r in Ioc a b, D r w)) w ∂P) = 0
  rw [integral_sub' (iu.sub iv) ij, integral_sub' iu iv, sub_eq_zero, ← integral_integral_swap id]
  have eg : (∫ r in Ioc a b, (∫ w, D r w ∂P)) = ∫ r in Ioc a b, (∫ w, (∫ z, G r w z ∂N) ∂P) := by
    apply integral_congr_ae
    filter_upwards [aeInside ha bt, ae_restrict_mem measurableSet_Ioc] with r hr hr'
    exact tr r hr' (gen u r) (mgGen measurable_const measurable_fst measurable_snd) K kp (bound r hr)
  rw [eg, integral_integral_swap ig]
  have ub := tr b ⟨ab,le_rfl⟩ (fun x _ => u (b,x))
    ((h.cx bo).measurable.comp measurable_fst) L lp (fun _ _ => h.val b bo)
  change (∫ w, U w ∂P) = _ at ub
  let J := fun q : Ω × ℝ => A.indicator (fun w => u (b,loc a (y w) (c w) b q.2)) q.1
  have ij' : Integrable J (P.prod N) := by
    refine Integrable.of_bound ?_ L (ae_of_all _ fun q => ?_)
    · exact (((h.cx bo).measurable.comp
        (show Measurable (fun q : Ω × ℝ => loc a (y q.1) (c q.1) b q.2) by
          unfold loc; fun_prop)).indicator (mA.preimage measurable_fst)).aestronglyMeasurable
    by_cases hw : q.1 ∈ A
    · simp only [J,indicator_of_mem hw]; exact h.val b bo _
    simpa [J,hw] using lp
  rw [ub, ← integral_sub ij'.integral_prod_left iv]
  apply integral_congr_ae
  refine ae_of_all _ fun w => ?_
  by_cases hw : w ∈ A
  · simpa [V,G,J,hw] using heat h ha ab.le bt (y w) (c w)
  simp [V,G,J,hw]

lemma testStop (n : Noise P F W) (p : Piece F W g j) (h : Test t u L)
    {x : Ω → ℝ} (mx : Measurable[F 0] x) (ht : 0 ≤ t) {R : ℝ} (hR : 0 ≤ R) :
    ∃ Y, Integrable Y P ∧ (∫ w, Y w ∂P) = 0 ∧ (∀ w, energy g t w ≤ R → Y w = residual u x g j t w) ∧
      ∀ w, ‖Y w‖ ≤ L+L+(t*L + min R (energy g t w)*L) := by
  have Mx := mx.mono (F.le _) le_rfl
  have h0 : ∀ w, residual u x g j 0 w = 0 := by simp [residual,price,energy,p.zero]
  suffices hs : ∀ a b, 0 ≤ a → a < b → b ≤ t → ∀ c, Measurable[F a.toNNReal] c →
      Gap W g j a b c → Measurable[F a.toNNReal] (energy g a) →
      Measurable[F a.toNNReal] (j a) →
      let A := {w | energy g b w ≤ R}
      MeasurableSet[F a.toNNReal] A → Integrable (A.indicator (residual u x g j a)) P →
      Integrable (A.indicator (residual u x g j b)) P ∧
      (∫ w, A.indicator (residual u x g j b) w ∂P) = ∫ w, A.indicator (residual u x g j a) w ∂P by
    obtain ⟨Y,i,e,ok,st⟩ := stopped p n.ma ht hR _ h0 hs
    refine ⟨Y,i,e,ok,fun w => ?_⟩
    rcases le_total (energy g t w) R with l|l
    · rw [min_eq_right l,ok w l]; exact radius p h Mx ⟨ht,le_rfl⟩ w
    obtain ⟨s,hs,er,eq⟩ := st w
    rw [min_eq_left l,eq]; exact (radius p h Mx hs w).trans (add_le_add le_rfl (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right er h.pos)))
  intro a b ha ab bt c mc gap me mj A ma ia
  have my : Measurable[F a.toNNReal] (price x g j a) :=
    ((mx.mono (F.mono bot_le) le_rfl).sub (me.div_const _)).add mj
  have hv (r) (hr : r ∈ Ioc a b) (w) : price x g j r w =
      price x g j a w - c w ^ 2 / 2 * (r-a) + c w * (W r.toNNReal w - W a.toNNReal w) := by
    unfold price; rw [advance p ha gap hr,(gap r hr w).2]
    ring
  have cb (w) (hw : w ∈ A) : c w ^ 2 ≤ R / (b-a) := by
    change energy g b w ≤ R at hw
    rw [advance p ha gap ⟨ab,le_rfl⟩] at hw; exact (le_div_iff₀ (sub_pos.mpr ab)).mpr (by linarith [epos g a w])
  obtain ⟨i,e⟩ := block n h ha ab bt my mc ma (div_nonneg hR (sub_nonneg.mpr ab.le)) cb (mgPrice p Mx) hv
  let H := A.indicator fun w => u (b,price x g j b w) - u (a,price x g j a w) -
    ∫ r in Ioc a b, gen u r (price x g j r w) (c w)
  have eq : A.indicator (residual u x g j b) = fun w =>
      A.indicator (residual u x g j a) w + H w := by
    ext1 w
    by_cases hw : w ∈ A
    · simp only [H,indicator_of_mem hw,residual,adjacent ha ab.le (ri p h Mx bt w)]
      rw [setIntegral_congr_fun (s := Ioc a b) measurableSet_Ioc
        (f := fun r => gen u r (price x g j r w) (g r w))
        (g := fun r => gen u r (price x g j r w) (c w))
        (fun r hr => by dsimp only; rw [(gap r hr w).1])]
      abel
    simp [H,hw]
  rw [eq]; exact ⟨ia.add i, by rw [integral_add ia i,e,add_zero]⟩

-- A geometric error schedule gives pathwise domination as well as convergence.
def eps (n : ℕ) := (1/2 : ℝ)^n
def cap (n : ℕ) := (2:ℝ)^n
def tol (n : ℕ) := eps n / cap n
lemma ep (n) : 0 < eps n := by unfold eps; positivity
lemma cp (n) : 1 ≤ cap n := one_le_pow₀ (by norm_num)
lemma tp (n) : 0 < tol n := by unfold tol cap eps; positivity
lemma te (n) : tol n ≤ eps n := div_le_self (ep n).le (cp n)
lemma e1 (n) : eps n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

lemma series {α : Type} [MeasurableSpace α] {μ : Measure α} (f : ℕ → α → ℝ)
    (mf : ∀ i, AEStronglyMeasurable (f i) μ) (pos : ∀ i x, 0 ≤ f i x)
    {d : ℕ → ℝ} (sd : Summable d)
    (le : ∀ i, (∫⁻ x, ENNReal.ofReal (f i x) ∂μ) ≤ ENNReal.ofReal (d i)) :
    ∃ D : α → ℝ, Integrable D μ ∧ ∀ᵐ x ∂μ, (∀ i, f i x ≤ D x) ∧ Tendsto (fun i => f i x) atTop (𝓝 0) := by
  let S := fun x => ∑' i, ENNReal.ofReal (f i x)
  have ms := fun i => (mf i).aemeasurable.ennreal_ofReal
  have h : (∫⁻ x, S x ∂μ) ≠ ∞ := by
    unfold S; rw [lintegral_tsum ms]
    exact ((ENNReal.tsum_le_tsum le).trans_lt sd.tsum_ofReal_lt_top).ne
  refine ⟨fun x => (S x).toReal, integrable_toReal_of_lintegral_ne_top (AEMeasurable.tsum ms) h, ?_⟩
  filter_upwards [ae_lt_top' (AEMeasurable.tsum ms) h] with x hx
  constructor
  · intro i
    rw [← ENNReal.toReal_ofReal (pos i x)]; exact ENNReal.toReal_mono hx.ne (ENNReal.le_tsum i)
  · simpa only [ENNReal.toReal_ofReal (pos _ _)] using (ENNReal.summable_toReal hx.ne).tendsto_atTop_zero

def err (f g : Proc Ω) (w : Ω) := ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal ((f s w - g s w)^2)

def cut (g : Proc Ω) (r : ℝ) (s : ℝ) (w : Ω) := (Ioo 0 r).indicator (fun z => g z w) s

omit [IsProbabilityMeasure P] in
lemma approx (hw : ∀ᵐ w ∂P, ∀ s, B s w = W s w) {I : Ω → ℝ} (hi : IsItoIntegral P F B g I) :
    ∃ S : ℕ → SimpleProcess F, (∀ k, P {w | ENNReal.ofReal (tol k) ≤ err (S k).val g w} ≤ ENNReal.ofReal (tol k)) ∧
      ∀ᵐ w ∂P, (∀ᶠ k in atTop, err (S k).val g w ≤ ENNReal.ofReal (eps k)) ∧
        Tendsto (fun k => (S k).integ W w) atTop (𝓝 (I w)) := by
  choose S hs he using fun k => hi (ENNReal.ofReal (tol k)) (ENNReal.ofReal_pos.mpr (tp k))
  have bc (A : ℕ → Set Ω) (hA : ∀ k, P (A k) ≤ ENNReal.ofReal (tol k)) : ∀ᵐ w ∂P, ∀ᶠ k in atTop, w ∉ A k :=
    ae_eventually_notMem ((ENNReal.tsum_le_tsum (fun k => (hA k).trans
      (ENNReal.ofReal_le_ofReal (te k)))).trans_lt summable_geometric_two.tsum_ofReal_lt_top).ne
  refine ⟨S,hs,?_⟩
  filter_upwards [hw,bc _ hs,bc _ he] with w ew h1 h2
  refine ⟨h1.mono fun k hk => (lt_of_not_ge hk).le.trans (ENNReal.ofReal_le_ofReal (te k)), ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    summable_geometric_two.tendsto_atTop_zero
  filter_upwards [h2] with k hk
  have lt := (ENNReal.ofReal_lt_ofReal_iff (tp k)).mp (lt_of_not_ge hk)
  rw [Real.dist_eq]; simpa only [SimpleProcess.integ, ew, eps] using lt.le.trans (te k)

lemma diffEnergy {f v : Proc Ω} {r b : ℝ} (rt : r ≤ t) (w : Ω)
    (mf : Measurable fun z => f z w) (mg : Measurable fun z => g z w)
    (hf : err f (cut g t) w ≤ ENNReal.ofReal b)
    (hv : err v (cut g r) w ≤ ENNReal.ofReal b)
    (p : 0 ≤ b) (s : ℝ) (D : Proc Ω)
    (hd : D = fun z w => (Ioc 0 r).indicator (fun y => f y w) z - v z w)
    (ii : IntegrableOn (fun z => D z w ^ 2) (Ioc 0 s)) :
    energy D s w ≤ 4*b := by
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 4*b)).mp
  rw [energy, ofReal_integral_eq_lintegral_ofReal ii (ae_of_all _ fun _ => sq_nonneg _)]
  let A := fun z => ENNReal.ofReal ((f z w - cut g t z w)^2)
  let C := fun z => ENNReal.ofReal ((v z w - cut g r z w)^2)
  calc
    _ ≤ ∫⁻ z in Ioi (0:ℝ), (2:ℝ≥0∞)*A z + 2*C z := by
      refine (lintegral_mono_ae ?_).trans (lintegral_mono_set (s := Ioc 0 s) Ioc_subset_Ioi_self)
      filter_upwards [ae_restrict_of_ae (volume.ae_ne r)] with z hz
      have sq : (D z w)^2 ≤ 2*(f z w - cut g t z w)^2 + 2*(v z w - cut g r z w)^2 := by
        rw [hd]; dsimp only
        by_cases h : z ∈ Ioc 0 r
        · have zr := lt_of_le_of_ne h.2 hz
          simp only [cut,indicator_of_mem h,indicator_of_mem (show z ∈ Ioo 0 t from
            ⟨h.1,zr.trans_le rt⟩),indicator_of_mem (show z ∈ Ioo 0 r from ⟨h.1,zr⟩)]
          nlinarith [sq_nonneg (f z w + v z w - 2*g z w)]
        simp only [cut]
        rw [indicator_of_notMem h, indicator_of_notMem (fun hz => h (Ioo_subset_Ioc_self hz))]
        nlinarith [sq_nonneg (f z w - cut g t z w),sq_nonneg (v z w)]
      refine (ENNReal.ofReal_le_ofReal sq).trans ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      simp [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), A,C]
    _ ≤ 2 * ENNReal.ofReal b + 2 * ENNReal.ofReal b := by
      have mA : Measurable A := (((mf.sub (mg.indicator measurableSet_Ioo)).pow_const 2).ennreal_ofReal)
      have hmA : Measurable fun z : ℝ => (2 : ℝ≥0∞) * A z := measurable_const.mul mA
      rw [lintegral_add_left hmA]
      refine add_le_add ?_ ?_
      · rw [lintegral_const_mul' 2 A (by simp)]; exact mul_le_mul_right hf 2
      · rw [lintegral_const_mul' 2 C (by simp)]; exact mul_le_mul_right hv 2
    _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]; norm_num; ring

abbrev time (t : ℝ) := volume.restrict (Ioc (0:ℝ) t)

lemma errInt {f i : Proc Ω} (p : Piece F W f i) (mg : Measurable (Function.uncurry g))
    {w : Ω} (ig : Integrable (fun s => g s w ^ 2) (time t)) :
    Integrable (fun s => (f s w - g s w)^2) (time t) := by
  refine (((ei p t w).add ig).const_mul 2).mono'
    (((p.mg.sub mg).comp (measurable_id.prodMk measurable_const)).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun s => ?_)
  have hs : 0 ≤ (f s w - g s w) ^ 2 := sq_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg hs]
  simp only [Pi.add_apply]
  nlinarith only [sq_nonneg (f s w + g s w)]

lemma errLe {f : Proc Ω} {w : Ω} {b : ℝ} (hb : 0 ≤ b) (i : Integrable (fun s => (f s w - g s w)^2) (time t))
    (e : err f (cut g t) w ≤ ENNReal.ofReal b) :
    (∫ s, (f s w - g s w)^2 ∂time t) ≤ b := by
  apply (ENNReal.ofReal_le_ofReal_iff hb).mp
  rw [ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun _ => sq_nonneg _)]
  refine le_trans ?_ e
  unfold time err; rw [← restrict_Ioo_eq_restrict_Ioc]
  refine le_trans ?_ (lintegral_mono_set (s := Ioo 0 t) Ioo_subset_Ioi_self)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  simp [cut,hs]

lemma compare (n : Noise P F W) (hw : ∀ᵐ w ∂P, ∀ s, B s w = W s w)
    (mg : Measurable (Function.uncurry g)) (S : ℕ → SimpleProcess F)
    (hs : ∀ᵐ w ∂P, ∀ᶠ k in atTop, err (S k).val (cut g t) w ≤ ENNReal.ofReal (eps k))
    {r : ℝ} (hr : r ∈ Icc 0 t) {I : Ω → ℝ} (hi : IsItoIntegral P F B (cut g r) I) :
    ∀ᵐ w ∂P, Tendsto (fun k => runningSum (S k) W r w) atTop (𝓝 (I w)) := by
  obtain ⟨V,_,hv⟩ := approx hw hi
  let b := fun k => max r.toNNReal (Finset.univ.sup (V k).r)
  have d := fun k => (elementary (S k) n.mw).cutSub (elementary (V k) n.mw) hr.1
  choose Y iy py ey hy using fun k => small n (d k) (b k).coe_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (ep k).le)
  obtain ⟨_,_,ay⟩ := series Y (fun k => (iy k).aestronglyMeasurable) py
    (summable_geometric_two.mul_left 4) (fun k => by
      rw [← ofReal_integral_eq_lintegral_ofReal (iy k) (ae_of_all _ (py k)),ey]; exact le_rfl)
  filter_upwards [hs,hv,ay] with w sw vw yw
  have bound : ∀ᶠ k in atTop, (runningSum (S k) W r w - (V k).integ W w)^2 ≤ Y k w := by
    filter_upwards [sw,vw.1] with k sk vk
    have e := hy k w (diffEnergy hr.2 w ((elementary (S k) n.mw).mg.comp (measurable_id.prodMk measurable_const))
      (mg.comp (measurable_id.prodMk measurable_const)) sk vk (ep k).le _ _ rfl (ei (d k) _ _))
    -- The comparison horizon covers the prefix and all endpoints.
    have hbr : r ≤ (b k : ℝ) := (Real.le_coe_toNNReal r).trans (NNReal.coe_le_coe.mpr (le_max_left _ _))
    have eq : runningSum (V k) W (b k) w = (V k).integ W w := by
      unfold runningSum SimpleProcess.integ
      apply Finset.sum_congr rfl
      intro i _
      have le : (V k).r i ≤ b k := (Finset.le_sup (f := (V k).r) (Finset.mem_univ i)).trans (le_max_right _ _)
      rw [Real.toNNReal_coe, min_eq_right le, min_eq_right ((V k).le i |>.trans le)]
    simpa only [min_eq_right hbr,eq] using e
  have sq := squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) bound yw.2
  have dl := sq.sqrt
  simp only [Real.sqrt_sq_eq_abs,Real.sqrt_zero] at dl
  simpa using ((tendsto_zero_iff_abs_tendsto_zero _).mpr dl).add vw.2

omit [IsProbabilityMeasure P] in
lemma pathBound (S : ℕ → SimpleProcess F) (n : Noise P F W) (mg : Measurable (Function.uncurry g)) (w : Ω)
    (ig : Integrable (fun s => g s w ^ 2) (time t))
    (hs : ∀ᶠ k in atTop, err (S k).val (cut g t) w ≤ ENNReal.ofReal (eps k)) :
    ∃ D, Integrable D (time t) ∧ ∀ᵐ s ∂time t, (∀ k, (S k).val s w ^ 2 ≤ D s) ∧
        Tendsto (fun k => (S k).val s w) atTop (𝓝 (g s w)) := by
  let f := fun k s => ((S k).val s w - g s w)^2
  have i (k) : Integrable (f k) (time t) := errInt (elementary (S k) n.mw) mg ig
  have eq (k) := ofReal_integral_eq_lintegral_ofReal (i k) (ae_of_all _ fun _ => sq_nonneg _)
  have sd : Summable fun k => ∫ s, f k s ∂time t := by
    refine summable_geometric_two.of_norm_bounded_eventually_nat ?_
    filter_upwards [hs] with k hk
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ ∫ s, f k s ∂time t from
      integral_nonneg fun s => sq_nonneg _)]
    exact errLe (f := (S k).val) (g := g) (ep k).le (i k) hk
  obtain ⟨B,iB,hB⟩ := series f (fun k => (i k).aestronglyMeasurable)
    (fun _ _ => sq_nonneg _) sd (fun k => (eq k).symm.le)
  refine ⟨_,(iB.add ig).const_mul 2,?_⟩
  filter_upwards [hB] with s h
  constructor
  · intro k
    have a := h.1 k
    simp only [f,Pi.add_apply] at a ⊢
    nlinarith [sq_nonneg ((S k).val s w - 2*g s w)]
  have d := h.2.sqrt
  simp only [f,Real.sqrt_sq_eq_abs,Real.sqrt_zero] at d
  simpa using ((tendsto_zero_iff_abs_tendsto_zero _).mpr d).add (tendsto_const_nhds (x := g s w))

lemma charge (A : ℕ → Set Ω) (h : ∀ k, P (A k) ≤ ENNReal.ofReal (tol k)) :
    ∃ C, Integrable C P ∧ ∀ᵐ w ∂P, 0 ≤ C w ∧ ∀ k, w ∈ A k → cap k ≤ C w := by
  let f := fun k => (toMeasurable P (A k)).indicator (fun _ => cap k)
  have mi (k) : Integrable (f k) P := (integrable_const _).indicator (measurableSet_toMeasurable _ _)
  have fp (k w) : 0 ≤ f k w := indicator_nonneg (fun _ _ => zero_le_one.trans (cp k)) w
  have le (k) : (∫⁻ w, ENNReal.ofReal (f k w) ∂P) ≤ ENNReal.ofReal (eps k) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (mi k) (ae_of_all _ (fp k))]; unfold f
    rw [integral_indicator_const _ (measurableSet_toMeasurable _ _),smul_eq_mul,
      measureReal_def,measure_toMeasurable]
    apply ENNReal.ofReal_le_ofReal
    have c := zero_lt_one.trans_le (cp k)
    exact (le_div_iff₀ c).mp ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (h k)).trans
      (ENNReal.toReal_ofReal (tp k).le).le)
  obtain ⟨C,iC,hC⟩ := series f (fun k => (mi k).aestronglyMeasurable) fp summable_geometric_two le
  refine ⟨C,iC,?_⟩
  filter_upwards [hC] with w hw
  exact ⟨(fp 0 w).trans (hw.1 0), fun k hk => by
    simpa only [f,indicator_of_mem (subset_toMeasurable P (A k) hk)] using hw.1 k⟩

lemma ito (n : Noise P F W) (hw : ∀ᵐ w ∂P, ∀ s, B s w = W s w)
    (ht : 0 ≤ t) (h : Test t u L) {x : Ω → ℝ} (mx : Measurable[F 0] x)
    (mg : Measurable (Function.uncurry g)) (ig : Integrable
      (fun z : ℝ × Ω => g z.1 z.2 ^ 2) ((time t).prod P))
    {X : Proc Ω} (mX : Measurable (Function.uncurry X))
    (dyn : ∀ r ∈ Icc 0 t, ∃ I, IsItoIntegral P F B (cut g r) I ∧ ∀ᵐ w ∂P, X r w = x w - energy g r w / 2 + I w) :
    (∫ w, (u (t,X t w) - u (0,x w) - ∫ r in Ioc 0 t, gen u r (X r w) (g r w)) ∂P) = 0 := by
  obtain ⟨I,hi,_⟩ := dyn t ⟨ht,le_rfl⟩
  obtain ⟨S,bad,hs⟩ := approx hw hi
  have p := fun k => elementary (S k) n.mw
  let Y := fun k => price x (S k).val (runningSum (S k) W)
  have my (k) : Measurable (Function.uncurry (Y k)) := mgPrice (p k) (mx.mono (F.le _) le_rfl)
  have pb := pathBound S n mg (t := t)
  have ec (r : ℝ) (hr : r ∈ Icc 0 t) : ∀ᵐ w ∂P,
      Tendsto (fun k => energy (S k).val r w) atTop (𝓝 (energy g r w)) := by
    filter_upwards [hs,ig.prod_left_ae] with w sw iw
    obtain ⟨D,iD,hD⟩ := pb w iw sw.1
    have e := Ioc_subset_Ioc (le_refl (0:ℝ)) hr.2
    have hD' := ae_restrict_of_ae_restrict_of_subset e hD
    refine tendsto_integral_of_dominated_convergence D
      (fun k => (ei (p k) r w).aestronglyMeasurable) (IntegrableOn.mono_set iD e) ?_ ?_
    · intro k
      filter_upwards [hD'] with s ds
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact ds.1 k
    exact hD'.mono fun _ ds => ds.2.pow 2
  have yc (r : ℝ) (hr : r ∈ Icc 0 t) : ∀ᵐ w ∂P, Tendsto (fun k => Y k r w) atTop (𝓝 (X r w)) := by
    obtain ⟨J,hJ,hx⟩ := dyn r hr
    filter_upwards [hx,ec r hr,compare n hw mg S (hs.mono fun _ e => e.1) hr hJ] with w e d l
    rw [e]; exact (tendsto_const_nhds.sub (d.div_const 2)).add l
  have ya : ∀ᵐ w ∂P, ∀ᵐ r ∂time t, Tendsto (fun k => Y k r w) atTop (𝓝 (X r w)) := by
    apply (Measure.ae_ae_comm (p := fun r w => Tendsto (fun k => Y k r w) atTop (𝓝 (X r w)))
      (measurableSet_tendsto_fun my mX)).mp
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr using yc r ⟨hr.1.le,hr.2⟩
  choose Z iz ez ok bd using fun k =>
    testStop n (p k) h mx ht (zero_le_one.trans (cp k))
  obtain ⟨C,iC,hC⟩ := charge _ bad
  have ie : Integrable (energy g t) P := ig.integral_prod_right
  let D := fun w => L+L+(t*L + (C w + 2*(1+energy g t w))*L)
  have id : Integrable D P := (integrable_const _).add ((integrable_const _).add
    ((iC.add (((integrable_const _).add ie).const_mul _)).mul_const _))
  suffices lim : Tendsto (fun k => ∫ w, Z k w ∂P) atTop
      (𝓝 (∫ w, (u (t,X t w) - u (0,x w) - ∫ r in Ioc 0 t, gen u r (X r w) (g r w)) ∂P)) by
    simp_rw [ez] at lim
    exact tendsto_nhds_unique lim tendsto_const_nhds
  refine tendsto_integral_of_dominated_convergence D (fun k => (iz k).aestronglyMeasurable) id ?_ ?_
  · intro k
    filter_upwards [hC,ig.prod_left_ae] with w cw iw
    refine (bd k w).trans (add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ h.pos)))
    have en := epos g t w
    by_cases bk : ENNReal.ofReal (tol k) ≤ err (S k).val (cut g t) w
    · exact (min_le_left _ _).trans ((cw.2 k bk).trans (by linarith))
    have d : energy (S k).val t w ≤ 2*(1+energy g t w) := by
      let f := fun s => ((S k).val s w - g s w)^2
      have i : Integrable f (time t) := errInt (p k) mg iw
      have e := errLe (f := (S k).val) (g := g) zero_le_one i ((lt_of_not_ge bk).le.trans
        (ENNReal.ofReal_le_ofReal ((te k).trans (e1 k))))
      refine (integral_mono (ei (p k) t w) ((i.add iw).const_mul 2) ?_).trans ?_
      · intro s
        simp only [Pi.add_apply,f]
        nlinarith [sq_nonneg ((S k).val s w - 2*g s w)]
      rw [integral_const_mul,integral_add' i iw]; exact mul_le_mul_of_nonneg_left (add_le_add e le_rfl) (by norm_num)
    exact (min_le_right _ _).trans (d.trans (le_add_of_nonneg_left cw.1))
  filter_upwards [hs,ig.prod_left_ae,ya,yc t ⟨ht,le_rfl⟩,ec t ⟨ht,le_rfl⟩] with w sw iw aw tw ew
  obtain ⟨D,iD,hD⟩ := pb w iw sw.1
  have cv : Tendsto (fun k => ∫ r in Ioc 0 t, gen u r (Y k r w) ((S k).val r w)) atTop
      (𝓝 (∫ r in Ioc 0 t, gen u r (X r w) (g r w))) := by
    refine tendsto_integral_of_dominated_convergence (fun s => L+D s*L)
      (fun k => (ri (p k) h (mx.mono (F.le _) le_rfl) le_rfl w).aestronglyMeasurable)
      ((integrable_const _).add (iD.mul_const _)) ?_ ?_
    · intro k
      filter_upwards [hD,aeInside (a := 0) (b := t) le_rfl le_rfl] with s ds st
      exact (h.gb st _ _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (ds.1 k) h.pos))
    filter_upwards [hD,aw,aeInside (a := 0) (b := t) le_rfl le_rfl] with s ds ys st
    exact (((h.ck st).1.tendsto _).comp ys).add ((ds.2.pow 2).smul (((h.ck st).2.tendsto _).comp ys))
  refine ((((h.cx ⟨ht,le_rfl⟩).tendsto _).comp tw).sub tendsto_const_nhds |>.sub cv).congr' ?_
  have atc : Tendsto cap atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [ew.eventually (gt_mem_nhds (lt_add_one _)),
    atc.eventually (eventually_ge_atTop (energy g t w + 1))] with k ek ck
  exact (ok k w (ek.le.trans ck)).symm

omit [IsProbabilityMeasure P] in
lemma flux {X R : Ω → ℝ} (mx : Measurable X) (mr : Measurable R) (rp : ∀ w, 0 ≤ R w)
    (hf : ∀ f : ℝ → ℝ≥0∞, Measurable f → (∫⁻ w, ENNReal.ofReal (R w) * f (X w) ∂P) = ∫⁻ w, f (X w) ∂P)
    (f : ℝ → ℂ) (mf : Measurable f) :
    (∫ w, R w • f (X w) ∂P) = ∫ w, f (X w) ∂P := by
  let Q := P.withDensity (fun w => ENNReal.ofReal (R w))
  have e : Q.map X = P.map X := by
    ext A hA
    unfold Q; rw [Measure.map_apply mx hA,Measure.map_apply mx hA,withDensity_apply _ (mx hA)]
    have a := hf (A.indicator (fun _ => 1)) (measurable_const.indicator hA)
    have b : (fun w => ENNReal.ofReal (R w) * A.indicator (fun _ => (1:ℝ≥0∞)) (X w)) =
        (X ⁻¹' A).indicator (fun w => ENNReal.ofReal (R w)) := by
      ext1 w
      by_cases hw : X w ∈ A <;> simp [hw]
    rw [b,lintegral_indicator (mx hA)] at a
    refine a.trans ?_
    change (∫⁻ w, (X ⁻¹' A).indicator (fun _ => (1:ℝ≥0∞)) w ∂P) = _
    rw [lintegral_indicator (mx hA),setLIntegral_const,one_mul]
  have eq : (∫ y, f y ∂Q.map X) = ∫ y, f y ∂P.map X := congrArg (fun μ => ∫ y, f y ∂μ) e
  rw [integral_map mx.aemeasurable mf.aestronglyMeasurable,
    integral_map mx.aemeasurable mf.aestronglyMeasurable] at eq
  unfold Q at eq; rw [integral_withDensity_eq_integral_toReal_smul mr.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at eq
  simpa only [ENNReal.toReal_ofReal (rp _)] using eq

lemma finish (n : Noise P F W) (hw : ∀ᵐ w ∂P, ∀ s, B s w = W s w)
    (ht : 0 ≤ t) (h : Test t u L) {X R : Proc Ω} {q : ℝ × ℝ → ℝ}
    (mx : Measurable[F 0] (X 0)) (mX : Measurable (Function.uncurry X))
    (mg : Measurable (Function.uncurry g)) (mq : Measurable q)
    (mr : Measurable (Function.uncurry R)) (rp : ∀ s w, 0 ≤ R s w)
    (eq : ∀ s w, g s w ^ 2 = R s w * q (s,X s w)^2)
    {b : ℝ} (qb : ∀ s ∈ Ioo 0 t, ∀ x, q (s,x)^2 ≤ b^2)
    (pde : ∀ s ∈ Ioo 0 t, ∀ x, dt u (s,x) + q (s,x)^2 • kx u (s,x) = 0)
    (hf : ∀ᵐ r ∂time t, ∀ f : ℝ → ℝ≥0∞, Measurable f →
      (∫⁻ w, ENNReal.ofReal (R r w) * f (X r w) ∂P) = ∫⁻ w, f (X r w) ∂P)
    (dyn : ∀ r ∈ Icc 0 t, ∃ I, IsItoIntegral P F B (cut g r) I ∧ ∀ᵐ w ∂P, X r w = X 0 w - energy g r w / 2 + I w) :
    (∫ w, u (t,X t w) ∂P) = ∫ w, u (0,X 0 w) ∂P := by
  have ms (r) : Measurable (X r) := mX.comp (measurable_const.prodMk measurable_id)
  have inr : ∀ᵐ r ∂time t, r ∈ Ioo 0 t := aeInside (a := 0) (b := t) le_rfl le_rfl
  have ig : Integrable (fun z : ℝ × Ω => g z.1 z.2 ^ 2) ((time t).prod P) := by
    have m := mg.pow_const (2:ℕ)
    apply (lintegral_ofReal_ne_top_iff_integrable m.aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _)).mp
    rw [lintegral_prod _ m.ennreal_ofReal.aemeasurable]
    refine ne_of_lt (lt_of_le_of_lt (b := ∫⁻ _r, ENNReal.ofReal (b^2) ∂time t)
      (lintegral_mono_ae ?_) ?_)
    · filter_upwards [hf,inr] with r fr hr
      let f := fun x => ENNReal.ofReal (q (r,x)^2)
      have e := fr f (((mq.comp (measurable_const.prodMk measurable_id)).pow_const 2).ennreal_ofReal)
      change (∫⁻ w, ENNReal.ofReal (g r w ^ 2) ∂P) ≤ _
      simp_rw [eq,ENNReal.ofReal_mul (rp _ _)]
      refine e.le.trans ?_
      simpa using (lintegral_mono (μ := P) (f := fun w => f (X r w))
        (g := fun _ => ENNReal.ofReal (b^2)) (fun w => ENNReal.ofReal_le_ofReal (qb r hr _)))
    · rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  let D := fun r w => gen u r (X r w) (g r w)
  have id : Integrable (Function.uncurry D) ((time t).prod P) := by
    refine ((integrable_const L).add (ig.mul_const L)).mono' (mgGen measurable_fst mX mg).aestronglyMeasurable ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := P)).ae inr] with z hz
    exact h.gb hz _ _
  have cancel : (∫ w, (∫ r, D r w ∂time t) ∂P) = 0 := by
    rw [← integral_integral_swap id]
    refine (integral_congr_ae (g := fun _ => 0) ?_).trans (integral_zero _ _)
    filter_upwards [hf,inr,ig.prod_right_ae] with r fr hr ir
    let f := fun x => q (r,x)^2 • kx u (r,x)
    have mf : Measurable f := ((mq.comp (measurable_const.prodMk measurable_id)).pow_const
      2).smul (mkx u |>.comp (measurable_const.prodMk measurable_id))
    have mr' : Measurable fun w => R r w := mr.comp (measurable_const.prodMk measurable_id)
    have e := flux (ms r) mr' (rp r) fr f mf
    have i : Integrable (fun w => dt u (r,X r w)) P := Integrable.of_bound
      (((h.ck hr).1.measurable.comp (ms r)).aestronglyMeasurable)
      L (ae_of_all P fun w => (h.bounds r hr _).1)
    have j : Integrable (fun w => g r w ^ 2 • kx u (r,X r w)) P :=
      ir.smul_bdd L (((h.ck hr).2.measurable.comp (ms r)).aestronglyMeasurable) (ae_of_all _ fun _ => h.kb hr _)
    have a : (fun w => g r w ^ 2 • kx u (r,X r w)) = fun w => R r w • f (X r w) := by
      ext1 w; simp only [eq,mul_smul,f]
    have z (w) : f (X r w) = -dt u (r,X r w) := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact pde r hr _)
    unfold D gen; rw [integral_add i j,a,e]
    simp_rw [z]
    rw [integral_neg,add_neg_cancel]
  have iu (r) (hr : r ∈ Icc 0 t) := Integrable.of_bound
    ((h.cx hr).measurable.comp (ms r)).aestronglyMeasurable L (ae_of_all P fun w => h.val _ hr _)
  have e := ito n hw ht h mx mg ig mX dyn
  have i := iu t ⟨ht,le_rfl⟩
  have j := iu 0 ⟨le_rfl,ht⟩
  have idr : Integrable (fun w => ∫ r, D r w ∂time t) P := id.integral_prod_right
  change (∫ w, ((((fun x => u (t,x)) ∘ X t) - ((fun x => u (0,x)) ∘ X 0)) -
      (fun w => ∫ r, D r w ∂time t)) w ∂P) = 0 at e
  rw [integral_sub' (i.sub j) idr, integral_sub' i j, cancel, sub_zero] at e
  exact sub_eq_zero.mp e

end LsvExpectation
end

open LsvExpectation

theorem OMA.solution : OMA.R_finance_calibrated_lsv_wellposed_R1.H1 := by
  classical
  intro T a b hT ha hab σ hσ Ω M P F B X V hB ax av cx cv vp m mm mp hf d he t ht u hu
  let _inst := hB.prob
  obtain ⟨W,n,hw⟩ := noise hB
  obtain ⟨cd,⟨L,bound⟩,pde⟩ := hu
  let Y : Proc Ω := fun r => X r.toNNReal
  let R : Proc Ω := fun r w => V r.toNNReal w / m (r,Y r w)
  let q := (Icc 0 T ×ˢ (univ : Set ℝ)).piecewise σ (fun _ => 0)
  let g : Proc Ω := fun r w => q (r,Y r w) * √(R r w)
  have my : Measurable (Function.uncurry Y) := (measurable_uncurry_of_continuous_of_measurable cx
      (fun s => (ax s).mono (F.le _) le_rfl)).comp (measurable_fst.real_toNNReal.prodMk measurable_snd)
  have mr : Measurable (Function.uncurry R) := ((measurable_uncurry_of_continuous_of_measurable cv
      (fun s => (av s).mono (F.le _) le_rfl)).comp (measurable_fst.real_toNNReal.prodMk measurable_snd)).div
          (mm.comp (measurable_fst.prodMk my))
  have mq : Measurable q := hσ.smooth.continuousOn.measurable_piecewise continuousOn_const
    (measurableSet_Icc.prod MeasurableSet.univ)
  have mg : Measurable (Function.uncurry g) := (mq.comp (measurable_fst.prodMk my)).mul mr.sqrt
  have rp (r w) : 0 ≤ R r w := div_nonneg (vp _ _) (mp _).le
  have eq (s w) : g s w ^ 2 = R s w * q (s,Y s w)^2 := by
    unfold g; rw [mul_pow,Real.sq_sqrt (rp _ _),mul_comm]
  have qs (s) (hs : s ∈ Icc 0 T) (x) : q (s,x) = σ (s,x) :=
    piecewise_eq_of_mem _ _ _ (show (s,x) ∈ Icc 0 T ×ˢ (univ : Set ℝ) from ⟨hs,trivial⟩)
  have sub : Ioo 0 t ⊆ Icc 0 T := fun _ e => ⟨e.1.le,e.2.le.trans ht.2⟩
  have qb (s) (hs : s ∈ Ioo 0 t) (x) : q (s,x)^2 ≤ b^2 := by
    rw [qs s (sub hs)]
    have h := hσ.mem s (sub hs) x
    exact pow_le_pow_left₀ (ha.le.trans h.1) h.2 _
  have de (s) (hs : s ∈ Ioo 0 t) (x) : dt u (s,x) + q (s,x)^2 • kx u (s,x) = 0 := by
    obtain ⟨e,f,k⟩ := partials cd hs x
    have p := pde s hs x
    rw [e,f,k] at p; rw [qs s (sub hs),kx,smul_smul,← mul_div_assoc,mul_one]
    exact p
  have lp := (norm_nonneg _).trans (bound 0 ⟨le_rfl,ht.1.le⟩ 0).1
  have bb := mul_nonneg (sq_nonneg b) lp
  have test : Test t u (L+b^2*L) := by
    refine ⟨add_nonneg lp bb,cd,fun s hs x => ((bound s hs x).1.trans (le_add_of_nonneg_right bb)),fun s hs x => ?_⟩
    obtain ⟨e,f,_⟩ := partials cd hs x
    obtain ⟨h1,h2⟩ := (bound s (Ioo_subset_Icc_self hs) x).2
    rw [e] at h1; rw [f] at h2
    refine ⟨?_,h1.trans (le_add_of_nonneg_right bb),h2.trans (le_add_of_nonneg_right bb)⟩
    rw [eq_neg_of_add_eq_zero_left (de s hs x),norm_neg,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _)]
    have k : ‖kx u (s,x)‖ ≤ L := by
      rw [kx,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
      linarith [norm_sub_le (dx (dx u) (s,x)) (dx u (s,x))]
    exact (mul_le_mul (qb s hs x) k (norm_nonneg _) (sq_nonneg _)).trans (le_add_of_nonneg_left lp)
  have y0 : Y 0 = X 0 := by simp [Y]
  have mx : Measurable[F 0] (Y 0) := by rw [y0]; exact ax 0
  change (∫ w, u (t,Y t w) ∂P) = ∫ w, u (0,X 0 w) ∂P
  rw [← y0]
  refine finish n hw ht.1.le test mx my mg mq mr rp eq qb de (ae_restrict_of_ae_restrict_of_subset
      (show Ioc 0 t ⊆ Icc 0 T from fun _ hs => ⟨hs.1.le,hs.2.trans ht.2⟩) hf) ?_
  intro r hr
  have cr := Real.coe_toNNReal r hr.1
  have rt := hr.2.trans ht.2
  obtain ⟨I,i,e⟩ := he r.toNNReal (cr.le.trans rt)
  rw [cr] at i; rw [cr] at e
  have dg (s) (hs : s ∈ Ioc 0 r) (w) : d s (X s.toNNReal w) (V s.toNNReal w) = g s w := by
    unfold g; rw [qs s ⟨hs.1.le,hs.2.trans rt⟩]
  have ci : (fun s w => (Ioo 0 r).indicator (fun v => d v (X v.toNNReal w) (V v.toNNReal w)) s) = cut g r := by
    ext s w
    by_cases h : s ∈ Ioo 0 r
    · simp [cut,h,dg s (Ioo_subset_Ioc_self h)]
    simp [cut,h]
  rw [ci] at i
  refine ⟨I,i,?_⟩
  filter_upwards [e] with w ew
  rw [y0,show Y r w = X r.toNNReal w from rfl,ew,intervalIntegral.integral_of_le hr.1,
    setIntegral_congr_fun measurableSet_Ioc
      (f := fun s : ℝ => -(1/2 : ℝ) * d s (X s.toNNReal w) (V s.toNNReal w) ^ 2)
      (g := fun s => -(1/2 : ℝ) * g s w ^ 2)
      (fun s hs => by dsimp only; rw [dg s hs]),integral_const_mul,energy]
  ring
