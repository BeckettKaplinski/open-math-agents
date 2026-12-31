import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H4_R1_H2_R1
import Mathlib

-- Proof of step wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H4.R1.H2.R1.H1
-- Credit: @vince-gonzalez

/-!
The local field algebra is realized by a free scalar field with a continuous mass distribution
whose density is chosen from the given leading coefficient. The labels are finite combinations of
products of derivatives of the field, graded by dimension. Correlations are sums over pairings;
the product expansion follows by splitting each pairing into inner, outgoing and outer lines and
Taylor expanding the outgoing lines about the reference point.
-/

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal
noncomputable section
/-! Energy, momentum and translations on an L² space over any space of particle configurations.
`P ω` is the total energy-momentum of the configuration `ω`. -/
namespace OMA.YMFree
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)

abbrev L2 := Lp ℂ 2 μ
def space : HilbertSpace := ⟨L2 μ⟩

variable {μ}
/-- Multiplication by a measurable function of absolute value at most one. -/
def mulOp (m : Ω → ℂ) (hm : Measurable m) (hb : ∀ ω, ‖m ω‖ ≤ 1) : L2 μ →L[ℂ] L2 μ :=
  have mem : ∀ f : L2 μ, MemLp (fun ω => m ω * f ω) 2 μ := fun f =>
    (Lp.memLp f).of_le (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
      (Eventually.of_forall fun ω => by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hb ω))
  LinearMap.mkContinuous
    { toFun := fun f => (mem f).toLp _
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(mem (f+g)).coeFn_toLp, (mem f).coeFn_toLp, (mem g).coeFn_toLp, Lp.coeFn_add f g,
          Lp.coeFn_add ((mem f).toLp _) ((mem g).toLp _)] with ω h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(mem (c•f)).coeFn_toLp, (mem f).coeFn_toLp, Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((mem f).toLp _)] with ω h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring }
    1 (fun f => by
      rw [one_mul]
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [(mem f).coeFn_toLp] with ω h1
      change ‖(mem f).toLp _ ω‖ ≤ _
      rw [h1, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hb ω))

lemma mulOp_ae (m : Ω → ℂ) (hm hb) (f : L2 μ) : mulOp (μ := μ) m hm hb f =ᵐ[μ] fun ω => m ω * f ω :=
  MemLp.coeFn_toLp ((Lp.memLp f).of_le (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun ω => by change ‖m ω * f ω‖ ≤ _; rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hb ω)))

lemma mulOp_ext {m m' : Ω → ℂ} {hm hb hm' hb'} (h : m = m') : mulOp (μ := μ) m hm hb = mulOp m' hm' hb' := by
  subst h; rfl

lemma mulOp_comp {m m' : Ω → ℂ} (hm hb hm' hb') (f : L2 μ) :
    mulOp (μ := μ) m hm hb (mulOp m' hm' hb' f) =
      mulOp (fun ω => m ω * m' ω) (hm.mul hm') (fun ω => by
        rw [norm_mul]; exact mul_le_one₀ (hb ω) (norm_nonneg _) (hb' ω)) f := by
  apply Lp.ext
  filter_upwards [mulOp_ae m hm hb (mulOp m' hm' hb' f), mulOp_ae m' hm' hb' f, mulOp_ae (fun ω => m ω * m' ω) (hm.mul hm') (fun ω => by
        rw [norm_mul]; exact mul_le_one₀ (hb ω) (norm_nonneg _) (hb' ω)) f] with ω h1 h2 h3
  rw [h1, h2, h3, mul_assoc]

lemma mulOp_one {hm hb} : mulOp (μ := μ) (fun _ => 1) hm hb = ContinuousLinearMap.id ℂ _ := by
  ext1 f; apply Lp.ext
  filter_upwards [mulOp_ae (fun _ => 1) hm hb f] with ω h1
  rw [h1, one_mul]; rfl

lemma inner_mulOp (m : Ω → ℂ) (hm hb) (f g : L2 μ) :
    inner ℂ f (mulOp (μ := μ) m hm hb g) = ∫ ω, m ω * (g ω * (starRingEnd ℂ) (f ω)) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mulOp_ae m hm hb g] with ω h
  rw [h]; change m ω * g ω * (starRingEnd ℂ) (f ω) = _; ring

/-- The measure of the state `f` on configurations. -/
def dens (f : L2 μ) : Measure Ω := μ.withDensity fun ω => (‖f ω‖₊ : ℝ≥0∞) ^ 2

lemma dens_fin (f : L2 μ) : IsFiniteMeasure (dens f) := by
  constructor
  rw [dens, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have := (Lp.memLp f).2
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)] at this
  simpa [enorm_eq_nnnorm] using this

lemma dens_int (f : L2 μ) {m : Ω → ℂ} (hm hb) :
    ∫ ω, m ω ∂(dens f) = inner ℂ f (mulOp (μ := μ) m hm hb f) := by
  rw [inner_mulOp, dens]
  have hae : AEMeasurable (fun ω => ‖f ω‖₊ ^ 2) μ := (Lp.aestronglyMeasurable f).nnnorm.aemeasurable.pow_const 2
  have := integral_withDensity_eq_integral_smul₀ hae m
  push_cast at this
  rw [this]
  apply integral_congr_ae
  filter_upwards with ω
  rw [Complex.mul_conj, NNReal.smul_def]
  simp only [NNReal.coe_pow, coe_nnnorm, Complex.real_smul, Complex.normSq_eq_norm_sq]
  ring

variable (μ) (P : Ω → Spacetime) (hP : Measurable P)

/-- The phase of a translation. -/
def phase (x : Spacetime) (ω : Ω) : ℂ := Complex.exp ((inner ℝ (P ω) x : ℝ) * Complex.I)
include hP in
lemma phase_meas (x : Spacetime) : Measurable (phase P x) := by
  unfold phase
  exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
    ((continuous_id.inner continuous_const).measurable.comp hP)).mul_const _)
lemma phase_norm (x : Spacetime) (ω : Ω) : ‖phase P x ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _

def transOp (x : Spacetime) : L2 μ →L[ℂ] L2 μ := mulOp (phase P x) (phase_meas P hP x) (fun ω => (phase_norm P x ω).le)

lemma transOp_norm (x : Spacetime) (f : L2 μ) : ‖transOp μ P hP x f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae
  filter_upwards [mulOp_ae (phase P x) (phase_meas P hP x) (fun ω => (phase_norm P x ω).le) f] with ω h
  rw [transOp, h, norm_mul, phase_norm, one_mul]

lemma transOp_add (x y : Spacetime) : (transOp μ P hP x).comp (transOp μ P hP y) = transOp μ P hP (x + y) := by
  ext1 f
  rw [ContinuousLinearMap.comp_apply]
  unfold transOp
  rw [mulOp_comp]
  refine congrArg (fun A : L2 μ →L[ℂ] L2 μ => A f) (mulOp_ext ?_)
  funext ω
  simp only [phase, ← Complex.exp_add, inner_add_right]; push_cast; ring_nf

lemma transOp_zero : transOp μ P hP 0 = ContinuousLinearMap.id ℂ _ := by
  rw [← mulOp_one (hm := measurable_const) (hb := fun _ => by simp)]
  apply mulOp_ext; funext ω; simp [phase]

lemma char_eq (f : L2 μ) (x : Spacetime) : charFun ((dens f).map P) x = inner ℂ f (transOp μ P hP x f) := by
  rw [charFun_apply, integral_map hP.aemeasurable (by fun_prop)]
  exact dens_int f (phase_meas P hP x) (fun ω => (phase_norm P x ω).le)

lemma transOp_cont (f : L2 μ) : Continuous fun x => transOp μ P hP x f := by
  haveI := dens_fin f
  have hc : Continuous (charFun ((dens f).map P)) := continuous_charFun
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have key : ∀ y, ‖transOp μ P hP y f - transOp μ P hP x f‖ ^ 2 =
      2 * ‖f‖^2 - 2 * (charFun ((dens f).map P) (y - x)).re := by
    intro y
    have e : transOp μ P hP y f - transOp μ P hP x f = transOp μ P hP x (transOp μ P hP (y - x) f - f) := by
      rw [map_sub, ← ContinuousLinearMap.comp_apply, transOp_add, add_sub_cancel]
    rw [e, transOp_norm, @norm_sub_sq ℂ, transOp_norm, char_eq μ P hP, inner_re_symm]
    simp only [RCLike.re_to_complex]; ring
  have h2 : Tendsto (fun y => ‖transOp μ P hP y f - transOp μ P hP x f‖ ^ 2) (𝓝 x) (𝓝 0) := by
    simp only [key]
    have h3 : Tendsto (fun y => 2 * ‖f‖^2 - 2 * (charFun ((dens f).map P) (y - x)).re) (𝓝 x)
        (𝓝 (2 * ‖f‖^2 - 2 * (charFun ((dens f).map P) (x - x)).re)) := by
      apply Continuous.tendsto
      exact continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp (hc.comp (continuous_id.sub continuous_const))))
    have h4 : 2 * ‖f‖^2 - 2 * (charFun ((dens f).map P) (x - x)).re = 0 := by
      have := key x; rw [sub_self, norm_zero] at this; rw [← this]; norm_num
    rwa [h4] at h3
  have h5 := h2.sqrt
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h5

def translations : TranslationAction (space μ) where
  operator := transOp μ P hP
  identity := transOp_zero μ P hP
  add := transOp_add μ P hP
  unitary := transOp_norm μ P hP
  stronglyContinuous := transOp_cont μ P hP

/-! ### The projections -/
open Classical in
def ind (R : Set Spacetime) (ω : Ω) : ℂ := if P ω ∈ R then 1 else 0
include hP in
lemma ind_meas {R : Set Spacetime} (hR : MeasurableSet R) : Measurable (ind P R) :=
  Measurable.ite (hP hR) measurable_const measurable_const
lemma ind_le (R : Set Spacetime) (ω : Ω) : ‖ind P R ω‖ ≤ 1 := by unfold ind; split_ifs <;> simp

open Classical in
def proj (R : Set Spacetime) : L2 μ →L[ℂ] L2 μ :=
  if hR : MeasurableSet R then mulOp (ind P R) (ind_meas P hP hR) (ind_le P R) else 0

lemma proj_eq {R : Set Spacetime} (hR : MeasurableSet R) :
    proj μ P hP R = mulOp (ind P R) (ind_meas P hP hR) (ind_le P R) := dif_pos hR

lemma proj_ae {R : Set Spacetime} (hR : MeasurableSet R) (f : L2 μ) :
    proj μ P hP R f =ᵐ[μ] fun ω => ind P R ω * f ω := by rw [proj_eq μ P hP hR]; exact mulOp_ae _ _ _ f

lemma diag_id {R : Set Spacetime} (hR : MeasurableSet R) (f : L2 μ) :
    ((((dens f).map P).real R : ℝ) : ℂ) = inner ℂ f (proj μ P hP R f) := by
  rw [proj_eq μ P hP hR, ← dens_int, Measure.real, Measure.map_apply hP hR]
  have : ind P R = (P ⁻¹' R).indicator (fun _ => (1:ℂ)) := by
    funext ω; simp only [ind, indicator, mem_preimage]; rfl
  rw [this, integral_indicator_const _ (hP hR)]
  simp [Measure.real]

lemma proj_norm_sq {R : Set Spacetime} (hR : MeasurableSet R) (f : L2 μ) :
    ‖proj μ P hP R f‖^2 = ((dens f).map P).real R := by
  have h1 : inner ℂ (proj μ P hP R f) (proj μ P hP R f) = inner ℂ f (proj μ P hP R f) := by
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [proj_ae μ P hP hR f] with ω h
    rw [h]; unfold ind; split_ifs <;> simp
  rw [← diag_id μ P hP hR f, inner_self_eq_norm_sq_to_K] at h1
  exact Complex.ofReal_injective (by push_cast; simpa using h1)

lemma proj_sum {R : ℕ → Set Spacetime} (hR : ∀ i, MeasurableSet (R i)) (hd : Pairwise (Function.onFun Disjoint R))
    (f : L2 μ) : HasSum (fun i => proj μ P hP (R i) f) (proj μ P hP (⋃ i, R i) f) := by
  classical
  haveI := dens_fin f
  haveI : IsFiniteMeasure ((dens f).map P) := Measure.isFiniteMeasure_map _ _
  have hU := MeasurableSet.iUnion hR
  have tail : ∀ s : Finset ℕ, proj μ P hP (⋃ i, R i) f - ∑ i ∈ s, proj μ P hP (R i) f =
      proj μ P hP ((⋃ i, R i) \ ⋃ i ∈ s, R i) f := by
    intro s
    have hs : MeasurableSet (⋃ i ∈ s, R i) := Finset.measurableSet_biUnion s fun i _ => hR i
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hs' : MeasurableSet (⋃ i ∈ s, R i) := Finset.measurableSet_biUnion s fun i _ => hR i
      rw [Finset.sum_insert ha, add_comm, ← sub_sub, ih hs']
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (proj μ P hP ((⋃ i, R i) \ ⋃ i ∈ s, R i) f) (proj μ P hP (R a) f),
        proj_ae μ P hP (hU.diff hs') f, proj_ae μ P hP (hR a) f, proj_ae μ P hP (hU.diff hs) f] with ω h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, h4, ← sub_mul]
      congr 1
      have hdis : P ω ∈ R a → P ω ∉ ⋃ i ∈ s, R i := fun h1 h2 => by
        simp only [mem_iUnion] at h2
        obtain ⟨i, hi, h3⟩ := h2
        exact (disjoint_left.1 (hd (show a ≠ i from fun e => ha (e ▸ hi))) h1) h3
      have hin : P ω ∈ R a → P ω ∈ ⋃ i, R i := fun h => mem_iUnion.2 ⟨a, h⟩
      have hins : P ω ∈ (⋃ i ∈ insert a s, R i) ↔ P ω ∈ R a ∨ P ω ∈ ⋃ i ∈ s, R i := by simp
      simp only [ind, Set.mem_sdiff, hins]
      by_cases c1 : P ω ∈ R a
      · simp [c1, hdis c1, hin c1]
      · simp [c1]
  rw [HasSum, SummationFilter.unconditional_filter, tendsto_iff_norm_sub_tendsto_zero]
  have hm : HasSum (fun i => ((dens f).map P).real (R i)) (((dens f).map P).real (⋃ i, R i)) := by
    have := measure_iUnion hd hR (μ := (dens f).map P)
    rw [Measure.real, this, ENNReal.tsum_toReal_eq fun i => measure_ne_top _ _]
    refine (ENNReal.summable_toReal ?_).hasSum
    rw [← this]; exact measure_ne_top _ _
  have hsq : ∀ s : Finset ℕ, ‖∑ i ∈ s, proj μ P hP (R i) f - proj μ P hP (⋃ i, R i) f‖^2 =
      ((dens f).map P).real (⋃ i, R i) - ∑ i ∈ s, ((dens f).map P).real (R i) := by
    intro s
    have hs : MeasurableSet (⋃ i ∈ s, R i) := Finset.measurableSet_biUnion s fun i _ => hR i
    rw [norm_sub_rev, tail s, proj_norm_sq μ P hP (hU.diff hs),
      measureReal_sdiff (iUnion₂_subset fun i _ => subset_iUnion R i) hs,
      measureReal_biUnion_finset (fun i _ j _ hij => hd hij) fun i _ => hR i]
  have h0 : Tendsto (fun s : Finset ℕ => ‖∑ i ∈ s, proj μ P hP (R i) f - proj μ P hP (⋃ i, R i) f‖^2) atTop (𝓝 0) := by
    simp only [hsq]
    have := (tendsto_const_nhds (x := ((dens f).map P).real (⋃ i, R i))).sub hm
    simpa using this
  have h5 := h0.sqrt
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h5

lemma proj_empty : proj μ P hP ∅ = 0 := by
  rw [proj_eq μ P hP MeasurableSet.empty]
  ext1 f; apply Lp.ext
  filter_upwards [mulOp_ae (ind P ∅) (ind_meas P hP MeasurableSet.empty) (ind_le P ∅) f, Lp.coeFn_zero ℂ 2 μ] with ω h1 h2
  rw [h1]; simp only [ind, mem_empty_iff_false, if_false, zero_mul]
  exact h2.symm
lemma proj_univ : proj μ P hP univ = ContinuousLinearMap.id ℂ _ := by
  rw [proj_eq μ P hP MeasurableSet.univ, ← mulOp_one (hm := measurable_const) (hb := fun _ => by simp)]
  apply mulOp_ext; funext ω; simp [ind]
lemma proj_inter {A B : Set Spacetime} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (proj μ P hP A).comp (proj μ P hP B) = proj μ P hP (A ∩ B) := by
  rw [proj_eq μ P hP hA, proj_eq μ P hP hB, proj_eq μ P hP (hA.inter hB)]
  ext1 f
  rw [ContinuousLinearMap.comp_apply, mulOp_comp]
  refine congrArg (fun A : L2 μ →L[ℂ] L2 μ => A f) (mulOp_ext ?_)
  funext ω
  simp only [ind, mem_inter_iff]
  by_cases h1 : P ω ∈ A <;> by_cases h2 : P ω ∈ B <;> simp [h1, h2]
lemma proj_adj {R : Set Spacetime} (hR : MeasurableSet R) : (proj μ P hP R).adjoint = proj μ P hP R := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]
  intro f g
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [proj_ae μ P hP hR f, proj_ae μ P hP hR g] with ω h1 h2
  rw [h1, h2]; unfold ind; split_ifs <;> simp

def energyMomentum : EnergyMomentumMeasure (space μ) where
  projection := proj μ P hP
  empty := proj_empty μ P hP
  univ := proj_univ μ P hP
  intersection hA hB := proj_inter μ P hP hA hB
  selfAdjoint hR := proj_adj μ P hP hR
  countablyAdditive R hR hd f := proj_sum μ P hP hR hd f
  diagonal f := (dens (μ := μ) f).map P
  finite f := by haveI := dens_fin (μ := μ) f; exact Measure.isFiniteMeasure_map _ _
  diagonalIdentity {R} hR f := diag_id μ P hP hR f

/-- The spectrum condition: configurations have energy-momentum in the forward cone. -/
theorem positive (hcone : MeasurableSet forwardCone) (h : ∀ᵐ ω ∂μ, P ω ∈ forwardCone) :
    (energyMomentum μ P hP).projection forwardConeᶜ = 0 := by
  change proj μ P hP _ = 0
  ext1 f; apply Lp.ext
  filter_upwards [proj_ae μ P hP hcone.compl f, h, Lp.coeFn_zero ℂ 2 μ] with ω h1 h2 h3
  rw [h1, ind, if_neg (fun hc : P ω ∈ forwardConeᶜ => hc h2), zero_mul]; exact h3.symm

/-- A vector fixed by all translations lives on the configurations of energy-momentum zero. -/
theorem fixed_support {f : L2 μ} (hf : ∀ x, transOp μ P hP x f = f) : ∀ᵐ ω ∂μ, P ω ≠ 0 → f ω = 0 := by
  have h : ∀ x : Spacetime, ∀ᵐ ω ∂μ, phase P x ω * f ω = f ω := fun x => by
    filter_upwards [mulOp_ae (phase P x) (phase_meas P hP x) (fun ω => (phase_norm P x ω).le) f] with ω h1
    rw [← h1]; change (transOp μ P hP x f) ω = _; rw [hf x]
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense Spacetime
  filter_upwards [(ae_ball_iff hDc).2 fun x _ => h x] with ω hω hPω
  by_contra h0
  have h1 : ∀ x ∈ D, phase P x ω = 1 := fun x hx => mul_right_cancel₀ h0 ((hω x hx).trans (one_mul _).symm)
  have hcont : Continuous fun x => phase P x ω := by unfold phase; fun_prop
  have h2 : ∀ x, phase P x ω = 1 := fun x =>
    (isClosed_eq hcont continuous_const).closure_subset_iff.2 (fun y hy => h1 y hy) (hDd x)
  have h3 := h2 ((Real.pi / ‖P ω‖^2) • P ω)
  have h4 : ‖P ω‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hPω)
  rw [phase, inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ h4, Complex.exp_pi_mul_I] at h3
  norm_num at h3

end OMA.YMFree
end
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal
noncomputable section
/-! The vacuum, and the space of configurations of finitely many particles. -/
namespace OMA.YMFree

section Vacuum
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (P : Ω → Spacetime) (hP : Measurable P)
  (A : Set Ω) (hA : MeasurableSet A) (h1 : μ A = 1)

/-- The state which sits on the set `A` of empty configurations. -/
def vac : L2 μ := indicatorConstLp 2 hA (by rw [h1]; exact ENNReal.one_ne_top) (1:ℂ)

lemma vac_norm : ‖vac μ A hA h1‖ = 1 := by
  rw [vac, norm_indicatorConstLp (by norm_num) (by norm_num)]
  simp [Measure.real, h1]

lemma vac_fixed (h0 : ∀ ω ∈ A, P ω = 0) (x : Spacetime) : transOp μ P hP x (vac μ A hA h1) = vac μ A hA h1 := by
  apply Lp.ext
  filter_upwards [mulOp_ae (phase P x) (phase_meas P hP x) (fun ω => (phase_norm P x ω).le) (vac μ A hA h1),
    indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := by rw [h1]; exact ENNReal.one_ne_top) (c := (1:ℂ))] with ω h2 h3
  rw [transOp, h2]
  change _ * vac μ A hA h1 ω = _
  change vac μ A hA h1 ω = _ at h3
  rw [h3]
  by_cases h : ω ∈ A
  · simp [phase, h0 ω h]
  · simp [h]

/-- **Uniqueness of the vacuum**, when all other configurations have nonzero energy-momentum. -/
theorem vac_unique (hsub : A.Subsingleton) (hne : ∀ᵐ ω ∂μ, ω ∉ A → P ω ≠ 0) {f : L2 μ}
    (hf : ∀ x, transOp μ P hP x f = f) : ∃ c : ℂ, c • vac μ A hA h1 = f := by
  classical
  have hAn : A.Nonempty := by
    rw [nonempty_iff_ne_empty]; rintro rfl; simp at h1
  obtain ⟨a, ha⟩ := hAn
  refine ⟨f a, ?_⟩
  apply Lp.ext
  filter_upwards [fixed_support μ P hP hf, hne, Lp.coeFn_smul (f a) (vac μ A hA h1),
    indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := by rw [h1]; exact ENNReal.one_ne_top) (c := (1:ℂ))] with ω h2 h3 h4 h5
  change vac μ A hA h1 ω = _ at h5
  rw [h4, Pi.smul_apply, h5]
  by_cases h : ω ∈ A
  · rw [hsub h ha]; simp [ha]
  · rw [h2 (h3 h)]; simp [h]
end Vacuum

section Config
variable {M : Type} [MeasurableSpace M] (ν : Measure M) [SigmaFinite ν] (p : M → Spacetime) (hp : Measurable p)

/-- Configurations: a number of particles, and a point of the one-particle space for each. -/
abbrev Conf (M : Type) := Σ n : ℕ, (Fin n → M)

def confMeasure : Measure (Conf M) := Measure.sum fun n => (Measure.pi fun _ : Fin n => ν).map (Sigma.mk n)

def total (ω : Conf M) : Spacetime := ∑ i, p (ω.2 i)

lemma mk_meas (n : ℕ) : Measurable (fun x : Fin n → M => (⟨n, x⟩ : Conf M)) := by
  intro s hs
  exact MeasurableSpace.measurableSet_iInf.1 hs n

include hp in
lemma total_meas : Measurable (total p) := by
  intro s hs
  refine MeasurableSpace.measurableSet_iInf.2 fun n => ?_
  have h : Measurable fun x : Fin n → M => ∑ i, p (x i) :=
    Finset.measurable_sum _ fun i _ => hp.comp (measurable_pi_apply i)
  exact h hs

def empties : Set (Conf M) := {ω | ω.1 = 0}

lemma empties_meas : MeasurableSet (empties (M := M)) := by
  refine MeasurableSpace.measurableSet_iInf.2 fun n => ?_
  change MeasurableSet {x : Fin n → M | n = 0}
  exact MeasurableSet.const _

lemma empties_sub : (empties (M := M)).Subsingleton := by
  rintro ⟨n, x⟩ hn ⟨m, y⟩ hm
  change n = 0 at hn; change m = 0 at hm
  subst hn; subst hm
  congr 1; exact Subsingleton.elim _ _

lemma empties_one : confMeasure ν (empties (M := M)) = 1 := by
  rw [confMeasure, Measure.sum_apply _ empties_meas, tsum_eq_single 0]
  · rw [Measure.map_apply (mk_meas 0) empties_meas]
    have : (fun x : Fin 0 → M => (⟨0, x⟩ : Conf M)) ⁻¹' empties = univ := by ext; simp [empties]
    rw [this, Measure.pi_univ]; simp
  · intro n hn
    rw [Measure.map_apply (mk_meas n) empties_meas]
    have : (fun x : Fin n → M => (⟨n, x⟩ : Conf M)) ⁻¹' empties = ∅ := by ext; simp [empties, hn]
    rw [this, measure_empty]

/-- A property of all particles with probability one holds for all configurations with probability one. -/
lemma conf_ae {Q : M → Prop} (hQ : ∀ᵐ m ∂ν, Q m) : ∀ᵐ ω ∂(confMeasure ν), ∀ i, Q (ω.2 i) := by
  rw [confMeasure, Measure.ae_sum_eq, Filter.eventually_iSup]
  intro n
  let N : Set M := toMeasurable ν {m | ¬ Q m}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : ∀ᵐ m ∂ν, m ∉ N := by
    rw [ae_iff]; simp only [not_not]
    change ν N = 0
    rw [measure_toMeasurable]; exact hQ
  have h : ∀ᵐ x ∂(Measure.pi fun _ : Fin n => ν), ∀ i, x i ∉ N := by
    rw [ae_all_iff]; intro i
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => ν) i).ae hN0
  have hS : MeasurableSet {ω : Conf M | ∀ i, ω.2 i ∉ N} := by
    refine MeasurableSpace.measurableSet_iInf.2 fun k => ?_
    change MeasurableSet {x : Fin k → M | ∀ i, x i ∉ N}
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun i => by
      have h3 : Measurable (fun x : Fin k → M => x i) := measurable_pi_apply i
      exact h3 hN.compl
  have h2 := (ae_map_iff (mk_meas n).aemeasurable hS).2 h
  filter_upwards [h2] with ω hω i
  by_contra hq
  exact hω i (subset_toMeasurable ν _ hq)

lemma cone_closed : IsClosed forwardCone := by
  refine isClosed_le (Continuous.norm ?_) ?_
  · unfold spatial; fun_prop
  · unfold time; fun_prop

lemma cone_add {x y : Spacetime} (hx : x ∈ forwardCone) (hy : y ∈ forwardCone) : x + y ∈ forwardCone := by
  have h1 : ‖spatial x‖ ≤ time x := hx
  have h2 : ‖spatial y‖ ≤ time y := hy
  have h3 : spatial (x + y) = spatial x + spatial y := rfl
  change ‖spatial (x+y)‖ ≤ time x + time y
  rw [h3]; exact (norm_add_le _ _).trans (add_le_add h1 h2)

lemma cone_total (h : ∀ᵐ m ∂ν, p m ∈ forwardCone) : ∀ᵐ ω ∂(confMeasure ν), total p ω ∈ forwardCone := by
  filter_upwards [conf_ae ν h] with ω hω
  exact Finset.sum_induction _ (fun x => x ∈ forwardCone) (fun _ _ => cone_add)
    (by change ‖spatial 0‖ ≤ time 0; simp [spatial, time, EuclideanSpace.norm_eq]) fun i _ => hω i

lemma total_ne (h : ∀ᵐ m ∂ν, 0 < time (p m)) : ∀ᵐ ω ∂(confMeasure ν), ω ∉ empties → total p ω ≠ 0 := by
  filter_upwards [conf_ae ν h] with ω hω hne h0
  have h1 : time (total p ω) = ∑ i, time (p (ω.2 i)) := by
    simp only [time, total]; exact map_sum (EuclideanSpace.proj timeAxis : Spacetime →L[ℝ] ℝ) _ _
  haveI : Nonempty (Fin ω.1) := ⟨⟨0, Nat.pos_of_ne_zero hne⟩⟩
  have h2 : 0 < ∑ i, time (p (ω.2 i)) := Finset.sum_pos (fun i _ => hω i) Finset.univ_nonempty
  rw [← h1, h0] at h2; simp [time] at h2

/-- **The spectrum condition and the unique vacuum** for free particles of positive energy. -/
theorem free_W0 (hc : ∀ᵐ m ∂ν, p m ∈ forwardCone) (hpos : ∀ᵐ m ∂ν, 0 < time (p m)) :
    (∀ (f : L2 (confMeasure ν)) x, charFun ((energyMomentum (confMeasure ν) (total p) (total_meas p hp)).diagonal f) x =
      inner ℂ f (transOp (confMeasure ν) (total p) (total_meas p hp) x f)) ∧
    (energyMomentum (confMeasure ν) (total p) (total_meas p hp)).projection forwardConeᶜ = 0 ∧
    ∀ f : L2 (confMeasure ν), (∀ x, transOp (confMeasure ν) (total p) (total_meas p hp) x f = f) →
      ∃ c : ℂ, c • vac (confMeasure ν) empties empties_meas (empties_one ν) = f :=
  ⟨fun f x => char_eq _ _ _ f x, positive _ _ _ cone_closed.measurableSet (cone_total ν p hc),
    fun _ hf => vac_unique _ _ _ _ _ _ empties_sub (total_ne ν p hpos) hf⟩
end Config
end OMA.YMFree
end
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal
noncomputable section
/-! Bose particles: configurations are seen only through sets which do not depend on the order of the particles. -/
namespace OMA.YMFree
variable {M : Type} [MeasurableSpace M] (ν : Measure M) [SigmaFinite ν] (p : M → Spacetime) (hp : Measurable p)

def BConf (M : Type) := Σ n : ℕ, (Fin n → M)

/-- The measurable sets which are unchanged when the particles are permuted. -/
instance : MeasurableSpace (BConf M) where
  MeasurableSet' s := @MeasurableSet (Conf M) _ s ∧
    ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (x : Fin n → M), (⟨n, x ∘ σ⟩ : Conf M) ∈ s ↔ (⟨n, x⟩ : Conf M) ∈ s
  measurableSet_empty := ⟨MeasurableSet.empty, fun _ _ _ => Iff.rfl⟩
  measurableSet_compl s hs := ⟨hs.1.compl, fun n σ x => not_congr (hs.2 n σ x)⟩
  measurableSet_iUnion f hf := ⟨MeasurableSet.iUnion fun i => (hf i).1, fun n σ x => by
    have h : ∀ y : Conf M, y ∈ (⋃ i, f i) ↔ ∃ i, y ∈ f i := fun y => mem_iUnion
    rw [h, h]; exact exists_congr fun i => (hf i).2 n σ x⟩

def forget (ω : Conf M) : BConf M := ω
lemma forget_meas : Measurable (forget : Conf M → BConf M) := fun _ hs => hs.1

def boseMeasure : Measure (BConf M) := (confMeasure ν).map forget
def btotal (ω : BConf M) : Spacetime := total p ω

include hp in
lemma btotal_meas : Measurable (btotal p) := fun s hs => ⟨total_meas p hp hs, fun n σ x => by
  change (∑ i, p (x (σ i))) ∈ s ↔ (∑ i, p (x i)) ∈ s
  rw [Equiv.sum_comp σ fun i => p (x i)]⟩

def bempties : Set (BConf M) := {ω | ω.1 = 0}
lemma bempties_meas : MeasurableSet (bempties (M := M)) := ⟨empties_meas, fun _ _ _ => Iff.rfl⟩
lemma bempties_sub : (bempties (M := M)).Subsingleton := empties_sub
lemma bempties_one : boseMeasure ν (bempties (M := M)) = 1 := by
  rw [boseMeasure, Measure.map_apply forget_meas bempties_meas]; exact empties_one ν

/-- **Free Bose particles of positive energy**: spectral representation, spectrum in the forward cone, unique vacuum. -/
theorem bose_W0 (hc : ∀ᵐ m ∂ν, p m ∈ forwardCone) (hpos : ∀ᵐ m ∂ν, 0 < time (p m)) :
    (∀ (f : L2 (boseMeasure ν)) x, charFun ((energyMomentum (boseMeasure ν) (btotal p) (btotal_meas p hp)).diagonal f) x =
      inner ℂ f (transOp (boseMeasure ν) (btotal p) (btotal_meas p hp) x f)) ∧
    (energyMomentum (boseMeasure ν) (btotal p) (btotal_meas p hp)).projection forwardConeᶜ = 0 ∧
    ‖vac (boseMeasure ν) bempties bempties_meas (bempties_one ν)‖ = 1 ∧
    ∀ f : L2 (boseMeasure ν), (∀ x, transOp (boseMeasure ν) (btotal p) (btotal_meas p hp) x f = f) →
      ∃ c : ℂ, c • vac (boseMeasure ν) bempties bempties_meas (bempties_one ν) = f := by
  refine ⟨fun f x => char_eq _ _ _ f x, positive _ _ _ cone_closed.measurableSet ?_, vac_norm _ _ _ _,
    fun _ hf => vac_unique _ _ _ _ _ _ bempties_sub ?_ hf⟩
  · exact (ae_map_iff forget_meas.aemeasurable (btotal_meas p hp cone_closed.measurableSet)).2 (cone_total ν p hc)
  · have h : MeasurableSet {ω : BConf M | ω ∉ bempties → btotal p ω ≠ 0} := by
      have e : {ω : BConf M | ω ∉ bempties → btotal p ω ≠ 0} = bempties ∪ (btotal p) ⁻¹' {0}ᶜ := by
        ext ω; simp only [mem_ofPred_eq, mem_union, mem_preimage, mem_compl_iff, mem_singleton_iff]; tauto
      rw [e]; exact bempties_meas.union (btotal_meas p hp (measurableSet_singleton 0).compl)
    exact (ae_map_iff forget_meas.aemeasurable h).2 (total_ne ν p hpos)
end OMA.YMFree
end
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
/-! The short-distance law of a scalar free field whose momenta fill the forward cone. -/
namespace OMA.YMFree

def q (P : Spacetime) : ℝ := minkowskiSquare P
def logw (s : ℝ) : ℝ := Real.log (Real.exp 1 + s)
def F (s : ℝ) : ℝ := s ^ 2 / (logw s) ^ 2

lemma time_cont : Continuous time := by unfold time; fun_prop
lemma spatial_cont : Continuous spatial := by unfold spatial; fun_prop
lemma q_cont : Continuous q := by
  unfold q minkowskiSquare; exact (time_cont.pow 2).sub (spatial_cont.norm.pow 2)
lemma cone_cl : IsClosed forwardCone := isClosed_le spatial_cont.norm time_cont
lemma time_smul (c : ℝ) (P : Spacetime) : time (c • P) = c * time P := rfl
lemma spatial_smul (c : ℝ) (P : Spacetime) : spatial (c • P) = c • spatial P := by ext i; rfl
lemma q_smul (c : ℝ) (P : Spacetime) : q (c • P) = c ^ 2 * q P := by
  unfold q minkowskiSquare; rw [time_smul, spatial_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]; ring
lemma cone_smul {c : ℝ} (hc : 0 < c) (P : Spacetime) : c • P ∈ forwardCone ↔ P ∈ forwardCone := by
  change ‖spatial (c • P)‖ ≤ time (c • P) ↔ ‖spatial P‖ ≤ time P
  rw [time_smul, spatial_smul, norm_smul, Real.norm_of_nonneg hc.le]; exact mul_le_mul_iff_right₀ hc
lemma cone_time {P : Spacetime} (h : P ∈ forwardCone) : 0 ≤ time P := (norm_nonneg _).trans h
lemma cone_q {P : Spacetime} (h : P ∈ forwardCone) : 0 ≤ q P := by
  have h1 : ‖spatial P‖ ≤ time P := h
  unfold q minkowskiSquare; nlinarith [norm_nonneg (spatial P)]
lemma norm_split (P : Spacetime) : ‖P‖ ^ 2 = ‖spatial P‖ ^ 2 + time P ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp only [Real.norm_eq_abs, sq_abs]; rfl
lemma cone_norm {P : Spacetime} (h : P ∈ forwardCone) : ‖P‖ ≤ 2 * time P := by
  have h1 : ‖spatial P‖ ≤ time P := h
  have := norm_split P
  nlinarith [norm_nonneg (spatial P), norm_nonneg P, cone_time h]
lemma q_le (P : Spacetime) : q P ≤ ‖P‖ ^ 2 := by
  rw [norm_split]; unfold q minkowskiSquare; nlinarith [sq_nonneg ‖spatial P‖]

lemma logw_one {s : ℝ} (h : 0 ≤ s) : 1 ≤ logw s := by
  unfold logw; rw [Real.le_log_iff_exp_le (by positivity)]; linarith

/-- The dominating function. -/
def dom (P : Spacetime) : ℝ := (‖P‖ ^ 4 + 1) * Real.exp (-(‖P‖ / 2))
lemma dom_int : Integrable dom := by
  have h := (integrable_one_add_norm (E := Spacetime) (μ := volume) (r := 5) (by simp; norm_num)).const_mul
    (2 ^ 9 * (Nat.factorial 9 : ℝ) * Real.exp (1/2))
  refine h.mono' (by unfold dom; fun_prop) (Eventually.of_forall fun P => ?_)
  have hu := norm_nonneg P
  set u := ‖P‖
  have h1 : ((1 + u)/2) ^ 9 / (Nat.factorial 9 : ℝ) ≤ Real.exp ((1+u)/2) := Real.pow_div_factorial_le_exp _ (by positivity) 9
  have hf : (0:ℝ) < (Nat.factorial 9 : ℝ) := by positivity
  rw [div_le_iff₀ hf] at h1
  have h2 : (1+u)^9 ≤ 2^9 * (Nat.factorial 9 : ℝ) * Real.exp ((1+u)/2) := by
    have : ((1 + u)/2) ^ 9 = (1+u)^9 / 2^9 := div_pow _ _ _
    rw [this, div_le_iff₀ (by positivity)] at h1; linarith
  have h3 : (1+u)^5 * (u^4+1) ≤ (1+u)^9 := by
    have : u^4 + 1 ≤ (1+u)^4 := by nlinarith [pow_nonneg hu 2, pow_nonneg hu 3]
    calc _ ≤ (1+u)^5 * (1+u)^4 := by gcongr
      _ = _ := by ring
  have e1 : Real.exp ((1+u)/2) * Real.exp (-(u/2)) = Real.exp (1/2) := by rw [← Real.exp_add]; congr 1; ring
  have e2 : (1 + u) ^ (-(5:ℝ)) = ((1+u)^5)⁻¹ := by
    rw [Real.rpow_neg (by positivity)]; norm_cast
  rw [Real.norm_of_nonneg (by unfold dom; positivity), e2]
  unfold dom
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc (u^4+1) * Real.exp (-(u/2)) * (1+u)^5 = ((1+u)^5 * (u^4+1)) * Real.exp (-(u/2)) := by ring
    _ ≤ (2^9 * (Nat.factorial 9 : ℝ) * Real.exp ((1+u)/2)) * Real.exp (-(u/2)) := by
        exact mul_le_mul_of_nonneg_right (h3.trans h2) (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, e1]

/-- The two-point function on the time axis, before normalisation. -/
def S (r : ℝ) : ℝ := ∫ P in forwardCone, F (q P) * Real.exp (-r * time P)
def lim0 : ℝ := ∫ P in forwardCone, (q P) ^ 2 / 4 * Real.exp (-time P)

lemma scaled {r : ℝ} (hr : 0 < r) (hr1 : r < 1) : r ^ 8 * (Real.log r⁻¹) ^ 2 * S r =
    ∫ P in forwardCone, (q P) ^ 2 * (Real.log r⁻¹ / logw (r⁻¹ ^ 2 * q P)) ^ 2 * Real.exp (-time P) := by
  have hi : 0 < r⁻¹ := inv_pos.2 hr
  unfold S
  rw [← integral_indicator cone_cl.measurableSet, ← integral_indicator cone_cl.measurableSet]
  have h := Measure.integral_comp_smul (volume : Measure Spacetime) (indicator forwardCone fun P => F (q P) * Real.exp (-r * time P)) r⁻¹
  have hd : Module.finrank ℝ Spacetime = 4 := by simp
  rw [hd, abs_of_pos (by positivity), smul_eq_mul, inv_pow, inv_inv] at h
  have e : r ^ 8 * (Real.log r⁻¹) ^ 2 * ∫ P, indicator forwardCone (fun P => F (q P) * Real.exp (-r * time P)) P =
      r ^ 4 * (Real.log r⁻¹) ^ 2 * (r ^ 4 * ∫ P, indicator forwardCone (fun P => F (q P) * Real.exp (-r * time P)) P) := by ring
  rw [e, ← h, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun P => ?_)
  by_cases hP : P ∈ forwardCone
  · simp only [indicator_of_mem hP, indicator_of_mem ((cone_smul hi P).2 hP), q_smul, time_smul, F]
    have e2 : -r * (r⁻¹ * time P) = -time P := by field_simp
    rw [e2, div_pow, mul_pow]
    have h0 : logw (r⁻¹ ^ 2 * q P) ≠ 0 := by
      have := logw_one (s := r⁻¹ ^ 2 * q P) (mul_nonneg (by positivity) (cone_q hP)); positivity
    field_simp
  · simp only [indicator_of_notMem hP, indicator_of_notMem (fun h => hP ((cone_smul hi P).1 h)), mul_zero]

lemma bound {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {s : ℝ} (hs : 0 ≤ s) :
    s ^ 2 * (Real.log r⁻¹ / logw (r⁻¹ ^ 2 * s)) ^ 2 ≤ s ^ 2 + 1 := by
  have hL : 0 ≤ Real.log r⁻¹ := Real.log_nonneg ((one_le_inv₀ hr).2 hr1.le)
  have h1 := logw_one (s := r⁻¹ ^ 2 * s) (by positivity)
  have h0 : 0 < logw (r⁻¹ ^ 2 * s) := by linarith
  have hq0 : 0 ≤ Real.log r⁻¹ / logw (r⁻¹ ^ 2 * s) := by positivity
  by_cases h : r ≤ s
  · have h2 : Real.log r⁻¹ / logw (r⁻¹ ^ 2 * s) ≤ 1 := by
      rw [div_le_one h0]; unfold logw
      apply Real.log_le_log (by positivity)
      have : r⁻¹ ≤ r⁻¹ ^ 2 * s := by
        calc r⁻¹ = r⁻¹ ^ 2 * r := by field_simp
          _ ≤ _ := by gcongr
      linarith [Real.exp_pos 1]
    have h3 : (Real.log r⁻¹ / logw (r⁻¹ ^ 2 * s)) ^ 2 ≤ 1 := pow_le_one₀ hq0 h2
    nlinarith [sq_nonneg s]
  · push_neg at h
    have h2 : Real.log r⁻¹ / logw (r⁻¹ ^ 2 * s) ≤ r⁻¹ := by
      calc _ ≤ Real.log r⁻¹ := div_le_self hL h1
        _ ≤ r⁻¹ := (Real.log_le_sub_one_of_pos (inv_pos.2 hr)).trans (by linarith)
    have h3 : s * (Real.log r⁻¹ / logw (r⁻¹ ^ 2 * s)) ≤ 1 := by
      calc _ ≤ r * r⁻¹ := mul_le_mul h.le h2 hq0 hr.le
        _ = 1 := mul_inv_cancel₀ hr.ne'
    have h4 : (s * (Real.log r⁻¹ / logw (r⁻¹ ^ 2 * s))) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h3
    rw [mul_pow] at h4; nlinarith [sq_nonneg s]

lemma ratio {s : ℝ} (hs : 0 < s) : Tendsto (fun r : ℝ => Real.log r⁻¹ / logw (r⁻¹ ^ 2 * s)) (𝓝[>] 0) (𝓝 (1/2)) := by
  have hi : Tendsto (fun r : ℝ => r⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have key : Tendsto (fun R : ℝ => Real.log R / logw (R ^ 2 * s)) atTop (𝓝 (1/2)) := by
    have hl := Real.tendsto_log_atTop
    have a1 : Tendsto (fun R : ℝ => Real.log (Real.exp 1 / R ^ 2 + s)) atTop (𝓝 (Real.log s)) := by
      have : Tendsto (fun R : ℝ => Real.exp 1 / R ^ 2 + s) atTop (𝓝 (0 + s)) :=
        (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)).add_const s
      rw [zero_add] at this
      exact (Real.continuousAt_log hs.ne').tendsto.comp this
    have a2 : Tendsto (fun R : ℝ => 2 + Real.log (Real.exp 1 / R ^ 2 + s) / Real.log R) atTop (𝓝 (2 + 0)) :=
      (a1.div_atTop hl).const_add 2
    have a3 := a2.inv₀ (by norm_num)
    rw [add_zero, ← one_div] at a3
    refine a3.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with R hR
    have hR0 : 0 < R := by linarith
    have hlR : 0 < Real.log R := Real.log_pos hR
    have e : logw (R ^ 2 * s) = 2 * Real.log R + Real.log (Real.exp 1 / R ^ 2 + s) := by
      unfold logw
      rw [show Real.exp 1 + R ^ 2 * s = R ^ 2 * (Real.exp 1 / R ^ 2 + s) by field_simp,
        Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
    rw [e, show 2 + Real.log (Real.exp 1 / R ^ 2 + s) / Real.log R = (2 * Real.log R + Real.log (Real.exp 1 / R ^ 2 + s)) / Real.log R by
      field_simp, inv_div]
  exact key.comp hi

lemma dom_bd {P : Spacetime} (hP : P ∈ forwardCone) : (q P ^ 2 + 1) * Real.exp (-time P) ≤ dom P := by
  unfold dom
  have h1 : q P ^ 2 ≤ ‖P‖ ^ 4 := by
    calc q P ^ 2 ≤ (‖P‖ ^ 2) ^ 2 := pow_le_pow_left₀ (cone_q hP) (q_le P) 2
      _ = _ := by ring
  have h2 : Real.exp (-time P) ≤ Real.exp (-(‖P‖/2)) := Real.exp_le_exp.2 (by linarith [cone_norm hP])
  gcongr

theorem short0 : Tendsto (fun r : ℝ => r ^ 8 * (Real.log r⁻¹) ^ 2 * S r) (𝓝[>] 0) (𝓝 lim0) := by
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have h : Tendsto (fun r : ℝ => ∫ P in forwardCone, (q P) ^ 2 * (Real.log r⁻¹ / logw (r⁻¹ ^ 2 * q P)) ^ 2 * Real.exp (-time P))
      (𝓝[>] 0) (𝓝 lim0) := by
    refine tendsto_integral_filter_of_dominated_convergence dom (Eventually.of_forall fun r => ?_) ?_ dom_int.integrableOn ?_
    · have := q_cont.measurable; have := time_cont.measurable
      unfold logw; exact Measurable.aestronglyMeasurable (by fun_prop)
    · filter_upwards [hev] with r hr
      refine (ae_restrict_iff' cone_cl.measurableSet).2 (Eventually.of_forall fun P hP => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_right (bound hr.1 hr.2 (cone_q hP)) (Real.exp_pos _).le).trans (dom_bd hP)
    · refine (ae_restrict_iff' cone_cl.measurableSet).2 (Eventually.of_forall fun P hP => ?_)
      rcases (cone_q hP).eq_or_lt with h0 | h0
      · simp [← h0]
      · have := (((ratio h0).pow 2).const_mul (q P ^ 2)).mul_const (Real.exp (-time P))
        convert this using 2; ring
  exact h.congr' (hev.mono fun r hr => (scaled hr.1 hr.2).symm)

lemma lim0_pos : 0 < lim0 := by
  have hc : Continuous fun P : Spacetime => (q P) ^ 2 / 4 * Real.exp (-time P) := by
    have := q_cont; have := time_cont; fun_prop
  have hi : IntegrableOn (fun P : Spacetime => (q P) ^ 2 / 4 * Real.exp (-time P)) forwardCone := by
    refine dom_int.integrableOn.mono' hc.aestronglyMeasurable
      ((ae_restrict_iff' cone_cl.measurableSet).2 (Eventually.of_forall fun P hP => ?_))
    rw [Real.norm_of_nonneg (by positivity)]
    refine le_trans ?_ (dom_bd hP)
    gcongr; nlinarith [sq_nonneg (q P)]
  unfold lim0
  rw [integral_pos_iff_support_of_nonneg (fun P => by positivity) hi, Measure.restrict_apply' cone_cl.measurableSet]
  let U : Set Spacetime := {P | ‖spatial P‖ < time P}
  have hU : IsOpen U := isOpen_lt spatial_cont.norm time_cont
  have hne : U.Nonempty := ⟨EuclideanSpace.single timeAxis 1, by
    change ‖spatial _‖ < time _
    have h1 : spatial (EuclideanSpace.single timeAxis (1:ℝ)) = 0 := by
      ext i; change (EuclideanSpace.single timeAxis (1:ℝ)) i.castSucc = 0
      have hne : i.castSucc ≠ timeAxis := (Fin.castSucc_lt_last i).ne
      rw [EuclideanSpace.single_apply, if_neg hne]
    have h2 : time (EuclideanSpace.single timeAxis (1:ℝ)) = 1 := by simp [time]
    rw [h1, h2, norm_zero]; exact one_pos⟩
  refine (hU.measure_pos volume hne).trans_le (measure_mono fun P (hP : ‖spatial P‖ < time P) => ⟨?_, hP.le⟩)
  have : 0 < q P := by unfold q minkowskiSquare; nlinarith [norm_nonneg (spatial P)]
  exact (by positivity : (0:ℝ) < (q P) ^ 2 / 4 * Real.exp (-time P)).ne'

/-- **The short-distance law**: every positive amplitude is reached. -/
theorem short (A : ℝ) (hA : 0 < A) : ∃ c : ℝ, 0 < c ∧
    Tendsto (fun r : ℝ => r ^ 8 * (Real.log r⁻¹) ^ 2 * (c * S r)) (𝓝[>] 0) (𝓝 A) := by
  refine ⟨A / lim0, div_pos hA lim0_pos, ?_⟩
  have := short0.const_mul (A / lim0)
  rw [div_mul_cancel₀ _ lim0_pos.ne'] at this
  exact this.congr fun r => by ring
end OMA.YMFree
end
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter
open scoped Topology ENNReal InnerProductSpace
noncomputable section
/-! The Lorentz-invariant one-particle measure with the required short-distance law. -/
namespace OMA.YMFree

def wt (c : ℝ) (P : Spacetime) : ℝ := indicator forwardCone (fun P => c * F (q P)) P
def nu (c : ℝ) : Measure Spacetime := volume.withDensity fun P => ENNReal.ofReal (wt c P)

lemma F_meas : Measurable F := by unfold F logw; fun_prop
lemma F_nn (s : ℝ) : 0 ≤ F s := by unfold F; positivity
lemma wt_meas (c : ℝ) : Measurable (wt c) :=
  ((F_meas.comp q_cont.measurable).const_mul c).indicator cone_cl.measurableSet
lemma wt_nn {c : ℝ} (hc : 0 ≤ c) (P : Spacetime) : 0 ≤ wt c P :=
  indicator_nonneg (fun _ _ => mul_nonneg hc (F_nn _)) P
lemma nu_sf (c : ℝ) : SigmaFinite (nu c) := by
  have h0 : SigmaFinite (volume : Measure Spacetime) := inferInstance
  have h := @SigmaFinite.withDensity Spacetime _ volume h0 (fun P => (wt c P).toNNReal)
  exact h
instance (c : ℝ) : SigmaFinite (nu c) := nu_sf c

/-- The two-point function on the time axis. -/
lemma nu_two {c : ℝ} (hc : 0 ≤ c) (r : ℝ) : ∫ P, Real.exp (-r * time P) ∂nu c = c * S r := by
  rw [nu, integral_withDensity_eq_integral_toReal_smul (wt_meas c).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    S, ← integral_indicator cone_cl.measurableSet, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun P => ?_)
  change (ENNReal.ofReal (wt c P)).toReal • Real.exp (-r * time P) = _
  rw [ENNReal.toReal_ofReal (wt_nn hc P), smul_eq_mul, wt]
  beta_reduce
  by_cases h : P ∈ forwardCone
  · rw [indicator_of_mem h, indicator_of_mem h]; ring
  · rw [indicator_of_notMem h, indicator_of_notMem h]; ring

lemma nu_cone (c : ℝ) : ∀ᵐ P ∂nu c, P ∈ forwardCone := by
  rw [nu, ae_withDensity_iff (wt_meas c).ennreal_ofReal]
  refine Eventually.of_forall fun P h => ?_
  by_contra hP
  exact h (by rw [wt, indicator_of_notMem hP, ENNReal.ofReal_zero])
lemma nu_pos (c : ℝ) : ∀ᵐ P ∂nu c, 0 < time P := by
  have h0 : ∀ᵐ P ∂nu c, P ≠ 0 := (withDensity_absolutelyContinuous _ _).ae_le (show ∀ᵐ P ∂(volume : Measure Spacetime), P ≠ 0 by
    rw [ae_iff]; simp)
  filter_upwards [h0, nu_cone c] with P h1 h2
  have := cone_norm h2
  have := norm_pos_iff.2 h1
  linarith

/-- The measure is invariant under every proper Lorentz transformation. -/
theorem nu_lorentz (c : ℝ) (g : ProperLorentz) : MeasurePreserving (fun P => g.val.val P) (nu c) (nu c) := by
  let e : Spacetime ≃L[ℝ] Spacetime := ContinuousLinearEquiv.unitsEquiv ℝ Spacetime g.val
  have he : ∀ P, e P = g.val.val P := fun _ => rfl
  have hm : Measurable fun P => g.val.val P := g.val.val.continuous.measurable
  have hemb : MeasurableEmbedding fun P => g.val.val P := e.toHomeomorph.measurableEmbedding
  have hv : MeasurePreserving (fun P => g.val.val P) (volume : Measure Spacetime) volume := by
    refine ⟨hm, ?_⟩
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure Spacetime) (f := g.val.val.toLinearMap) (by rw [g.2.1]; exact one_ne_zero)
    rw [g.2.1] at h
    simpa using h
  have hw : ∀ P, wt c (g.val.val P) = wt c P := fun P => by
    have hq : q (g.val.val P) = q P := g.2.2.1 P
    by_cases hP : P ∈ forwardCone
    · rw [wt, wt, indicator_of_mem hP, indicator_of_mem ((g.2.2.2 P).2 hP), hq]
    · rw [wt, wt, indicator_of_notMem hP, indicator_of_notMem fun h => hP ((g.2.2.2 P).1 h)]
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs, nu, withDensity_apply _ (hm hs), withDensity_apply _ hs]
  rw [← hv.setLIntegral_comp_preimage_emb hemb (fun P => ENNReal.ofReal (wt c P)) s]
  simp only [hw]

/-- **The scalar free theory**: for each amplitude there is a Lorentz-invariant one-particle measure whose
Bose Fock space has the spectral representation, positive energy and a unique vacuum, and whose two-point
function has the short-distance law. -/
theorem scalar (A : ℝ) (hA : 0 < A) : ∃ c : ℝ, 0 < c ∧
    Tendsto (fun r : ℝ => r ^ 8 * (Real.log r⁻¹) ^ 2 * ∫ P, Real.exp (-r * time P) ∂nu c) (𝓝[>] 0) (𝓝 A) ∧
    (∀ g : ProperLorentz, MeasurePreserving (fun P => g.val.val P) (nu c) (nu c)) ∧
    (energyMomentum (boseMeasure (nu c)) (btotal id) (btotal_meas id measurable_id)).projection forwardConeᶜ = 0 ∧
    ∀ f : L2 (boseMeasure (nu c)), (∀ x, transOp (boseMeasure (nu c)) (btotal id) (btotal_meas id measurable_id) x f = f) →
      ∃ z : ℂ, z • vac (boseMeasure (nu c)) bempties bempties_meas (bempties_one (nu c)) = f := by
  obtain ⟨c, hc, h⟩ := short A hA
  obtain ⟨_, h2, _, h4⟩ := bose_W0 (nu c) id measurable_id (nu_cone c) (nu_pos c)
  exact ⟨c, hc, by simpa only [nu_two hc.le] using h, nu_lorentz c, h2, h4⟩
end OMA.YMFree
end
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal
noncomputable section
/-! Nice functions on the Bose Fock space over spacetime momenta. -/
namespace OMA.YMFree
abbrev E := Spacetime

/-- Each number of particles `n` has weight `1/n!`. -/
def preFock (ν : Measure E) : Measure (Conf E) := Measure.sum fun n => ((n.factorial : ℝ≥0∞)⁻¹) • (Measure.pi fun _ : Fin n => ν).map (Sigma.mk n)
def fock (ν : Measure E) : Measure (BConf E) := (preFock ν).map forget
def pt (n : ℕ) (x : Fin n → E) : BConf E := forget ⟨n, x⟩
lemma pt_meas (n : ℕ) : Measurable (pt n) := forget_meas.comp (mk_meas n)

lemma fact_inv_ne (n : ℕ) : ((n.factorial : ℝ≥0∞)⁻¹) ≠ ⊤ := ENNReal.inv_ne_top.2 (by exact_mod_cast n.factorial_ne_zero)

lemma fock_lint (ν : Measure E) {g : BConf E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g ω ∂fock ν = ∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ * ∫⁻ x, g (pt n x) ∂(Measure.pi fun _ : Fin n => ν) := by
  rw [fock, lintegral_map hg forget_meas, preFock, lintegral_sum_measure]
  refine tsum_congr fun n => ?_
  rw [lintegral_smul_measure]
  exact congrArg ((n.factorial : ℝ≥0∞)⁻¹ * ·) (lintegral_map (hg.comp forget_meas) (mk_meas n))

lemma fock_int (ν : Measure E) {g : BConf E → ℂ} (hg : Measurable g) {N : ℕ} (h0 : ∀ n, N ≤ n → ∀ x, g (pt n x) = 0)
    (hi : ∀ n, Integrable (fun x => g (pt n x)) (Measure.pi fun _ : Fin n => ν)) : Integrable g (fock ν) := by
  refine ⟨hg.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, fock_lint ν hg.enorm, tsum_eq_sum (s := Finset.range N)]
  · exact ENNReal.sum_lt_top.2 fun n _ => ENNReal.mul_lt_top (fact_inv_ne n).lt_top (hi n).2
  · intro n hn
    have : N ≤ n := by simpa using hn
    simp [h0 n this]

lemma fock_integral (ν : Measure E) {g : BConf E → ℂ} (hg : Measurable g) (hi : Integrable g (fock ν)) :
    ∫ ω, g ω ∂fock ν = ∑' n : ℕ, (n.factorial : ℂ)⁻¹ * ∫ x, g (pt n x) ∂(Measure.pi fun _ : Fin n => ν) := by
  have h1 : Integrable (fun ω => g (forget ω)) (preFock ν) := hi.comp_measurable forget_meas
  rw [fock, integral_map forget_meas.aemeasurable hg.aestronglyMeasurable, preFock, integral_sum_measure h1]
  refine tsum_congr fun n => ?_
  rw [integral_smul_measure]
  have h2 := integral_map (μ := Measure.pi fun _ : Fin n => ν) (mk_meas n).aemeasurable (f := fun ω => g (forget ω)) (hg.comp forget_meas).aestronglyMeasurable
  refine (congrArg (((n.factorial : ℝ≥0∞)⁻¹).toReal • ·) h2).trans ?_
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]; rfl

/-! ### Weights and nice functions -/
def W {n : ℕ} (x : Fin n → E) : ℝ := 1 + ∑ i, time (x i)
def Cn {n : ℕ} (x : Fin n → E) : Prop := ∀ i, x i ∈ forwardCone
lemma W_one {n : ℕ} {x : Fin n → E} (h : Cn x) : 1 ≤ W x := by
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => cone_time (h i); unfold W; linarith
lemma W_meas (n : ℕ) : Measurable (W : (Fin n → E) → ℝ) := by
  unfold W; exact measurable_const.add (Finset.measurable_sum _ fun i _ => time_cont.measurable.comp (measurable_pi_apply i))

structure Good (ν : Measure E) : Prop where
  sf : SigmaFinite ν
  cone : ∀ᵐ P ∂ν, P ∈ forwardCone
  int : Integrable (fun P => ((1 + time P) ^ 10)⁻¹) ν

variable {ν : Measure E}
lemma cn_ae (hν : Good ν) (n : ℕ) : ∀ᵐ x ∂(Measure.pi fun _ : Fin n => ν), Cn x := by
  haveI := hν.sf
  exact ae_all_iff.2 fun i => (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => ν) i).ae hν.cone

lemma W_int (hν : Good ν) {n N : ℕ} (h : n ≤ N) : Integrable (fun x : Fin n → E => (W x ^ (10 * N))⁻¹) (Measure.pi fun _ => ν) := by
  haveI := hν.sf
  have h1 : Integrable (fun x : Fin n → E => ∏ i, ((1 + time (x i)) ^ 10)⁻¹) (Measure.pi fun _ => ν) :=
    Integrable.fintype_prod (f := fun _ P => ((1 + time P) ^ 10)⁻¹) fun _ => hν.int
  refine h1.mono' ((W_meas n).pow_const _).inv.aestronglyMeasurable ?_
  filter_upwards [cn_ae hν n] with x hx
  have hW := W_one hx
  rw [Real.norm_of_nonneg (by positivity), Finset.prod_inv_distrib]
  have hp : ∀ i, 1 ≤ 1 + time (x i) := fun i => by linarith [cone_time (hx i)]
  refine inv_anti₀ (Finset.prod_pos fun i _ => by have := hp i; positivity) ?_
  calc ∏ i, (1 + time (x i)) ^ 10 ≤ ∏ _i : Fin n, W x ^ 10 := by
        refine Finset.prod_le_prod (fun i _ => by have := hp i; positivity) fun i _ => ?_
        have := hp i
        refine pow_le_pow_left₀ (by linarith) ?_ 10
        have := Finset.single_le_sum (fun j _ => cone_time (hx j)) (Finset.mem_univ i)
        unfold W; linarith
    _ = W x ^ (10 * n) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    _ ≤ _ := pow_le_pow_right₀ hW (by omega)

abbrev Raw := (n : ℕ) → (Fin n → E) → ℂ

/-- Nice functions: measurable, symmetric, finitely many particles, rapidly decreasing on the cone. -/
def D0 : Submodule ℂ Raw where
  carrier := {ψ | (∀ n, Measurable (ψ n)) ∧ (∀ n (σ : Equiv.Perm (Fin n)) x, ψ n (x ∘ σ) = ψ n x) ∧
    (∃ N, ∀ n, N ≤ n → ψ n = 0) ∧ ∀ k : ℕ, ∃ C, ∀ n x, Cn x → ‖ψ n x‖ * W x ^ k ≤ C}
  zero_mem' := ⟨fun _ => measurable_const, fun _ _ _ => rfl, ⟨0, fun _ _ => rfl⟩, fun k => ⟨0, fun n x _ => by simp⟩⟩
  add_mem' := by
    rintro a b ⟨a1, a2, ⟨N, a3⟩, a4⟩ ⟨b1, b2, ⟨K, b3⟩, b4⟩
    refine ⟨fun n => (a1 n).add (b1 n), fun n σ x => congrArg₂ (· + ·) (a2 n σ x) (b2 n σ x),
      ⟨max N K, fun n hn => ?_⟩, fun k => ?_⟩
    · change a n + b n = 0; rw [a3 n (le_of_max_le_left hn), b3 n (le_of_max_le_right hn), add_zero]
    · obtain ⟨C, hC⟩ := a4 k; obtain ⟨D, hD⟩ := b4 k
      refine ⟨C + D, fun n x hx => ?_⟩
      have := W_one hx
      calc ‖a n x + b n x‖ * W x ^ k ≤ (‖a n x‖ + ‖b n x‖) * W x ^ k := by gcongr; exact norm_add_le _ _
        _ ≤ _ := by rw [add_mul]; exact add_le_add (hC n x hx) (hD n x hx)
  smul_mem' := by
    rintro c a ⟨a1, a2, ⟨N, a3⟩, a4⟩
    refine ⟨fun n => (a1 n).const_smul c, fun n σ x => congrArg (c • ·) (a2 n σ x), ⟨N, fun n hn => ?_⟩, fun k => ?_⟩
    · change c • a n = 0; rw [a3 n hn, smul_zero]
    · obtain ⟨C, hC⟩ := a4 k
      refine ⟨‖c‖ * C, fun n x hx => ?_⟩
      change ‖c • a n x‖ * _ ≤ _
      rw [norm_smul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hC n x hx) (norm_nonneg _)

def fn (ψ : Raw) (ω : BConf E) : ℂ := ψ ω.1 ω.2
lemma fn_meas {ψ : Raw} (h1 : ∀ n, Measurable (ψ n)) (h2 : ∀ n (σ : Equiv.Perm (Fin n)) x, ψ n (x ∘ σ) = ψ n x) : Measurable (fn ψ) := by
  intro s hs
  refine ⟨MeasurableSpace.measurableSet_iInf.2 fun n => h1 n hs, fun n σ x => ?_⟩
  change ψ n (x ∘ σ) ∈ s ↔ ψ n x ∈ s
  rw [h2]
lemma D0_meas (ψ : D0) : Measurable (fn ψ.1) := fn_meas ψ.2.1 ψ.2.2.1

/-- A product of two nice functions is integrable, with a bound. -/
lemma sq_bound (hν : Good ν) {φ ψ : Raw} {N : ℕ} {C D : ℝ} (hC : ∀ n x, Cn x → ‖φ n x‖ * W x ^ (10 * N) ≤ C)
    (hD : ∀ n x, Cn x → ‖ψ n x‖ * W x ^ 0 ≤ D) (n : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n => ν), ‖φ n x‖ * ‖ψ n x‖ ≤ C * D * (W x ^ (10 * N))⁻¹ := by
  filter_upwards [cn_ae hν n] with x hx
  have hW : 0 < W x ^ (10 * N) := by have := W_one hx; positivity
  have h1 := hC n x hx; have h2 := hD n x hx
  rw [pow_zero, mul_one] at h2
  rw [← div_eq_mul_inv, le_div_iff₀ hW]
  calc _ = (‖φ n x‖ * W x ^ (10*N)) * ‖ψ n x‖ := by ring
    _ ≤ C * D := mul_le_mul h1 h2 (norm_nonneg _) ((by positivity : (0:ℝ) ≤ ‖φ n x‖ * W x ^ (10*N)).trans h1)

lemma prod_int (hν : Good ν) (φ ψ : D0) (n : ℕ) : Integrable (fun x => (starRingEnd ℂ) (φ.1 n x) * ψ.1 n x) (Measure.pi fun _ : Fin n => ν) := by
  obtain ⟨C, hC⟩ := φ.2.2.2.2 (10 * n); obtain ⟨D, hD⟩ := ψ.2.2.2.2 0
  refine ((W_int hν le_rfl).const_mul (C * D)).mono' ?_ ?_
  · exact ((Complex.continuous_conj.measurable.comp (φ.2.1 n)).mul (ψ.2.1 n)).aestronglyMeasurable
  · filter_upwards [sq_bound hν hC hD n] with x hx
    rw [norm_mul, RCLike.norm_conj]; exact hx

lemma pair_int (hν : Good ν) (φ ψ : D0) : Integrable (fun ω => (starRingEnd ℂ) (fn φ.1 ω) * fn ψ.1 ω) (fock ν) := by
  obtain ⟨N, hN⟩ := ψ.2.2.2.1
  refine fock_int ν ((Complex.continuous_conj.measurable.comp (D0_meas φ)).mul (D0_meas ψ)) (N := N) (fun n hn x => ?_) (prod_int hν φ ψ)
  change _ * ψ.1 n x = 0
  rw [hN n hn]; simp

lemma D0_mem (hν : Good ν) (ψ : D0) : MemLp (fn ψ.1) 2 (fock ν) := by
  rw [memLp_two_iff_integrable_sq_norm (D0_meas ψ).aestronglyMeasurable]
  refine (pair_int hν ψ ψ).norm.congr (Eventually.of_forall fun ω => ?_)
  simp only [norm_mul, RCLike.norm_conj]; ring

def emb (hν : Good ν) : D0 →ₗ[ℂ] L2 (fock ν) where
  toFun ψ := (D0_mem hν ψ).toLp _
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma emb_inner (hν : Good ν) (φ ψ : D0) : inner ℂ (emb hν φ) (emb hν ψ) =
    ∑' n : ℕ, (n.factorial : ℂ)⁻¹ * ∫ x, (starRingEnd ℂ) (φ.1 n x) * ψ.1 n x ∂(Measure.pi fun _ : Fin n => ν) := by
  rw [L2.inner_def]
  have e : ∫ ω, inner ℂ (emb hν φ ω) (emb hν ψ ω) ∂fock ν = ∫ ω, (starRingEnd ℂ) (fn φ.1 ω) * fn ψ.1 ω ∂fock ν := by
    refine integral_congr_ae ?_
    filter_upwards [(D0_mem hν φ).coeFn_toLp, (D0_mem hν ψ).coeFn_toLp] with ω h1 h2
    change inner ℂ (((D0_mem hν φ).toLp _ : L2 (fock ν)) ω) (((D0_mem hν ψ).toLp _ : L2 (fock ν)) ω) = _
    rw [h1, h2]; exact mul_comm _ _
  have hm : Measurable fun ω => (starRingEnd ℂ) (fn φ.1 ω) * fn ψ.1 ω := (Complex.continuous_conj.measurable.comp (D0_meas φ)).mul (D0_meas ψ)
  rw [e]; exact fock_integral ν hm (pair_int hν φ ψ)

def J (ν : Measure E) (N : ℕ) : ℝ := ∑ n ∈ Finset.range N, ∫ x, (W x ^ (10 * N))⁻¹ ∂(Measure.pi fun _ : Fin n => ν)

/-- The norm is controlled by one bound. -/
lemma emb_norm (hν : Good ν) (ψ : D0) {N : ℕ} (hN : ∀ n, N ≤ n → ψ.1 n = 0) {C : ℝ}
    (hC : ∀ n x, Cn x → ‖ψ.1 n x‖ * W x ^ (10 * N) ≤ C) : ‖emb hν ψ‖ ^ 2 ≤ C ^ 2 * J ν N := by
  have hC0 : 0 ≤ C := (by have : 0 ≤ ‖ψ.1 0 Fin.elim0‖ * W (Fin.elim0 : Fin 0 → E) ^ (10*N) := by simp [W]
                          exact this.trans (hC 0 _ fun i => i.elim0))
  have hD : ∀ n x, Cn x → ‖ψ.1 n x‖ * W x ^ 0 ≤ C := fun n x hx => by
    refine le_trans ?_ (hC n x hx)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (W_one hx) (Nat.zero_le _)) (norm_nonneg _)
  have h1 : ((‖emb hν ψ‖ ^ 2 : ℝ) : ℂ) = inner ℂ (emb hν ψ) (emb hν ψ) := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [emb_inner, tsum_eq_sum (s := Finset.range N)] at h1
  · have h2 : ‖((‖emb hν ψ‖ ^ 2 : ℝ) : ℂ)‖ = ‖emb hν ψ‖ ^ 2 := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [← h2, h1, J, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hf : ((n.factorial : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast n.factorial_pos)
    have h3 : ‖∫ x, (starRingEnd ℂ) (ψ.1 n x) * ψ.1 n x ∂(Measure.pi fun _ : Fin n => ν)‖ ≤ C ^ 2 * ∫ x, (W x ^ (10 * N))⁻¹ ∂(Measure.pi fun _ : Fin n => ν) := by
      rw [← integral_const_mul]
      refine norm_integral_le_of_norm_le ((W_int hν (Finset.mem_range.1 hn).le).const_mul _) ?_
      filter_upwards [sq_bound hν hC hD n] with x hx
      rw [norm_mul, RCLike.norm_conj, sq]; exact hx
    calc _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hf (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h3
  · intro n hn
    have : N ≤ n := by simpa using hn
    simp [hN n this]
end OMA.YMFree
end
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal
noncomputable section
/-! Creation and annihilation operators on nice functions. -/
namespace OMA.YMFree
variable {ν : Measure E}

/-- One-particle functions which decrease rapidly on the cone. -/
def Dec (h : E → ℂ) : Prop := Measurable h ∧ ∀ k : ℕ, ∃ C, ∀ P ∈ forwardCone, ‖h P‖ * (1 + time P) ^ k ≤ C
lemma Dec.conj {h : E → ℂ} (hh : Dec h) : Dec fun P => (starRingEnd ℂ) (h P) :=
  ⟨Complex.continuous_conj.measurable.comp hh.1, fun k => by simpa only [RCLike.norm_conj] using hh.2 k⟩

abbrev rem {n : ℕ} (i : Fin (n+1)) (x : Fin (n+1) → E) : Fin n → E := fun j => x (i.succAbove j)
abbrev ins {n : ℕ} (y : E) (x : Fin n → E) : Fin (n+1) → E := Fin.cons y x

/-! ### Permutations -/
lemma perm_rem {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (i : Fin (n+1)) : ∃ τ : Equiv.Perm (Fin n), ∀ j, σ (i.succAbove j) = (σ i).succAbove (τ j) := by
  have h : ∀ j, ∃ z, (σ i).succAbove z = σ (i.succAbove j) := fun j =>
    Fin.exists_succAbove_eq fun e => Fin.succAbove_ne i j (σ.injective e)
  choose t ht using h
  have hi : Function.Injective t := fun a b hab => by
    have := ht a; rw [hab, ht b] at this
    exact (Fin.succAbove_right_injective (σ.injective this)).symm
  exact ⟨Equiv.ofBijective t (Finite.injective_iff_bijective.1 hi), fun j => (ht j).symm⟩
lemma perm_ins {n : ℕ} (σ : Equiv.Perm (Fin n)) : ∃ τ : Equiv.Perm (Fin (n+1)), ∀ (y : E) (x : Fin n → E), ins y (x ∘ σ) = ins y x ∘ τ := by
  refine ⟨Equiv.Perm.decomposeFin.symm (0, σ), fun y x => funext fun i => ?_⟩
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [ins]
  · simp [ins]
lemma perm_insert {n : ℕ} (i : Fin (n+1)) : ∃ τ : Equiv.Perm (Fin (n+1)), ∀ (y : E) (x : Fin n → E), (i.insertNth y x : Fin (n+1) → E) = ins y x ∘ τ := by
  refine ⟨(finSuccEquiv' i).trans (finSuccEquiv' 0).symm, fun y x => funext fun k => ?_⟩
  refine Fin.succAboveCases i ?_ (fun j => ?_) k
  · simp [ins]
  · simp [ins]

/-! ### Weights -/
lemma W_rem {n : ℕ} (i : Fin (n+1)) {x : Fin (n+1) → E} (hx : Cn x) : W x ≤ (1 + time (x i)) * W (rem i x) := by
  have h1 : W x = time (x i) + W (rem i x) := by unfold W; rw [Fin.sum_univ_succAbove _ i]; ring
  have h2 := cone_time (hx i)
  have h3 := W_one (x := rem i x) fun j => hx _
  rw [h1]; nlinarith
lemma W_ins {n : ℕ} (y : E) (x : Fin n → E) : W (ins y x) = time y + W x := by
  unfold W ins; rw [Fin.sum_univ_succ]; simp; ring
lemma cn_ins {n : ℕ} {y : E} {x : Fin n → E} (hy : y ∈ forwardCone) (hx : Cn x) : Cn (ins y x) := fun i =>
  Fin.cases hy (fun j => hx j) i

lemma term_bd {h : E → ℂ} {ψ : Raw} {k : ℕ} {B C : ℝ} (hB : ∀ P ∈ forwardCone, ‖h P‖ * (1 + time P) ^ k ≤ B)
    (hC : ∀ n x, Cn x → ‖ψ n x‖ * W x ^ k ≤ C) {n : ℕ} (i : Fin (n+1)) {x : Fin (n+1) → E} (hx : Cn x) :
    ‖h (x i) * ψ n (rem i x)‖ * W x ^ k ≤ B * C := by
  have h1 := hB _ (hx i); have h2 := hC n (rem i x) fun j => hx _
  have h3 := cone_time (hx i)
  have h4 := W_one (x := rem i x) fun j => hx _
  have h5 := W_one hx
  calc ‖h (x i) * ψ n (rem i x)‖ * W x ^ k ≤ (‖h (x i)‖ * ‖ψ n (rem i x)‖) * ((1 + time (x i)) * W (rem i x)) ^ k := by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (W_rem i hx) k) (by positivity)
    _ = (‖h (x i)‖ * (1 + time (x i)) ^ k) * (‖ψ n (rem i x)‖ * W (rem i x) ^ k) := by rw [mul_pow]; ring
    _ ≤ B * C := mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)

/-! ### Creation -/
def crR (h : E → ℂ) (ψ : Raw) : Raw
  | 0 => 0
  | n+1 => fun x => ∑ i, h (x i) * ψ n (rem i x)

lemma cr_bound {h : E → ℂ} {ψ : Raw} {k N : ℕ} {B C : ℝ} (hB : ∀ P ∈ forwardCone, ‖h P‖ * (1 + time P) ^ k ≤ B)
    (hC : ∀ n x, Cn x → ‖ψ n x‖ * W x ^ k ≤ C) (hN : ∀ n, N ≤ n → ψ n = 0) (n : ℕ) (x : Fin n → E) (hx : Cn x) :
    ‖crR h ψ n x‖ * W x ^ k ≤ N * (B * C) := by
  have z : (0:E) ∈ forwardCone := by change ‖spatial 0‖ ≤ time 0; simp [spatial, time, EuclideanSpace.norm_eq]
  have hB0 : 0 ≤ B := le_trans (by simp [time]) (hB 0 z)
  have hC0 : 0 ≤ C := le_trans (by simp [W]) (hC 0 Fin.elim0 fun i => i.elim0)
  match n, x, hx with
  | 0, x, _ => simp only [crR, Pi.zero_apply, norm_zero, zero_mul]; positivity
  | n+1, x, hx =>
    by_cases hn : N ≤ n
    · have : crR h ψ (n+1) x = 0 := by simp [crR, hN n hn]
      rw [this, norm_zero, zero_mul]; positivity
    · have hW := W_one hx
      calc ‖crR h ψ (n+1) x‖ * W x ^ k ≤ (∑ i, ‖h (x i) * ψ n (rem i x)‖) * W x ^ k := by gcongr; exact norm_sum_le _ _
        _ ≤ ∑ _i : Fin (n+1), B * C := by rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i _ => term_bd hB hC i hx
        _ = (n+1 : ℕ) * (B * C) := by simp
        _ ≤ _ := by gcongr; omega

lemma rem_meas {n : ℕ} (i : Fin (n+1)) : Measurable (rem i) := measurable_pi_lambda _ fun _ => measurable_pi_apply _
lemma term_meas {h : E → ℂ} (hh : Measurable h) {n : ℕ} {ψ : (Fin n → E) → ℂ} (hψ : Measurable ψ) (i : Fin (n+1)) :
    Measurable fun x : Fin (n+1) → E => h (x i) * ψ (rem i x) := (hh.comp (measurable_pi_apply i)).mul (hψ.comp (rem_meas i))

lemma cr_mem {h : E → ℂ} (hh : Dec h) (ψ : D0) : crR h ψ.1 ∈ D0 := by
  obtain ⟨ψ, h1, h2, ⟨N, h3⟩, h4⟩ := ψ
  refine ⟨fun n => ?_, fun n σ x => ?_, ⟨N+1, fun n hn => ?_⟩, fun k => ?_⟩
  · match n with
    | 0 => exact measurable_const
    | n+1 => exact Finset.measurable_sum _ fun i _ => term_meas hh.1 (h1 n) i
  · match n, σ, x with
    | 0, σ, x => rfl
    | n+1, σ, x =>
      change ∑ i, h (x (σ i)) * ψ n (fun j => x (σ (i.succAbove j))) = ∑ i, h (x i) * ψ n (rem i x)
      rw [← Equiv.sum_comp σ fun i => h (x i) * ψ n (rem i x)]
      refine Finset.sum_congr rfl fun i _ => ?_
      obtain ⟨τ, hτ⟩ := perm_rem σ i
      have : (fun j => x (σ (i.succAbove j))) = rem (σ i) x ∘ τ := funext fun j => congrArg x (hτ j)
      rw [this, h2]
  · match n with
    | 0 => omega
    | n+1 => funext x; change ∑ i, h (x i) * ψ n (rem i x) = 0; rw [h3 n (by omega)]; simp
  · obtain ⟨B, hB⟩ := hh.2 k; obtain ⟨C, hC⟩ := h4 k
    exact ⟨_, cr_bound hB hC h3⟩

def cr (h : E → ℂ) (hh : Dec h) : D0 →ₗ[ℂ] D0 where
  toFun ψ := ⟨crR h ψ.1, cr_mem hh ψ⟩
  map_add' φ ψ := Subtype.ext (by
    funext n; match n with
    | 0 => exact (add_zero _).symm
    | n+1 => funext x; change ∑ i, h (x i) * (φ.1 n (rem i x) + ψ.1 n (rem i x)) = (∑ i, h (x i) * φ.1 n (rem i x)) + ∑ i, h (x i) * ψ.1 n (rem i x)
             rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => mul_add _ _ _)
  map_smul' c ψ := Subtype.ext (by
    funext n; match n with
    | 0 => funext x; exact (mul_zero c).symm
    | n+1 => funext x; change ∑ i, h (x i) * (c * ψ.1 n (rem i x)) = c * ∑ i, h (x i) * ψ.1 n (rem i x)
             rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring)

/-! ### Annihilation -/
def cset (n : ℕ) : Set (Fin n → E) := {x | Cn x}
lemma cset_meas (n : ℕ) : MeasurableSet (cset n) := by
  have : cset n = ⋂ i, (fun x : Fin n → E => x i) ⁻¹' forwardCone := by ext x; simp [cset, Cn]
  rw [this]; exact MeasurableSet.iInter fun i => (measurable_pi_apply i) cone_cl.measurableSet
lemma cset_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → E) : x ∘ σ ∈ cset n ↔ x ∈ cset n :=
  ⟨fun h i => by have := h (σ.symm i); simpa using this, fun h i => h _⟩
def anI (ν : Measure E) (h : E → ℂ) (ψ : Raw) : Raw := fun n x => ∫ y, h y * ψ (n+1) (ins y x) ∂ν
def anR (ν : Measure E) (h : E → ℂ) (ψ : Raw) : Raw := fun n => (cset n).indicator (anI ν h ψ n)
lemma an_on {h : E → ℂ} {ψ : Raw} {n : ℕ} {x : Fin n → E} (hx : Cn x) : anR ν h ψ n x = ∫ y, h y * ψ (n+1) (ins y x) ∂ν :=
  indicator_of_mem (show x ∈ cset n from hx) _

lemma ins_meas (n : ℕ) : Measurable fun z : (Fin n → E) × E => ins z.2 z.1 := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · exact measurable_snd
  · exact (measurable_pi_apply j).comp measurable_fst

lemma an_dom {h : E → ℂ} {ψ : Raw} {k : ℕ} {B C : ℝ} (hB : ∀ P ∈ forwardCone, ‖h P‖ * (1 + time P) ^ 10 ≤ B)
    (hC : ∀ n x, Cn x → ‖ψ n x‖ * W x ^ k ≤ C) {n : ℕ} {x : Fin n → E} (hx : Cn x) {y : E} (hy : y ∈ forwardCone) :
    ‖h y * ψ (n+1) (ins y x)‖ * W x ^ k ≤ B * C * ((1 + time y) ^ 10)⁻¹ := by
  have h1 := hB y hy; have h2 := hC (n+1) (ins y x) (cn_ins hy hx)
  have ht := cone_time hy
  have hW := W_one hx
  rw [W_ins] at h2
  have h3 : ‖ψ (n+1) (ins y x)‖ * W x ^ k ≤ C := le_trans (by gcongr; linarith) h2
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), norm_mul]
  calc _ = (‖h y‖ * (1 + time y) ^ 10) * (‖ψ (n+1) (ins y x)‖ * W x ^ k) := by ring
    _ ≤ B * C := mul_le_mul h1 h3 (by positivity) (le_trans (by positivity) h1)

lemma an_int (hν : Good ν) {h : E → ℂ} (hh : Dec h) (ψ : D0) {n : ℕ} {x : Fin n → E} (hx : Cn x) :
    Integrable (fun y => h y * ψ.1 (n+1) (ins y x)) ν := by
  obtain ⟨B, hB⟩ := hh.2 10; obtain ⟨C, hC⟩ := ψ.2.2.2.2 0
  refine (hν.int.const_mul (B * C)).mono' ?_ ?_
  · exact (hh.1.mul ((ψ.2.1 (n+1)).comp ((ins_meas n).comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
  · filter_upwards [hν.cone] with y hy
    have := an_dom hB hC hx hy; rwa [pow_zero, mul_one] at this

lemma an_bound (hν : Good ν) {h : E → ℂ} {ψ : Raw} {k : ℕ} {B C : ℝ} (hB : ∀ P ∈ forwardCone, ‖h P‖ * (1 + time P) ^ 10 ≤ B)
    (hC : ∀ n x, Cn x → ‖ψ n x‖ * W x ^ k ≤ C) (n : ℕ) (x : Fin n → E) (hx : Cn x) :
    ‖anR ν h ψ n x‖ * W x ^ k ≤ B * C * ∫ y, ((1 + time y) ^ 10)⁻¹ ∂ν := by
  have hW : 0 < W x ^ k := by have := W_one hx; positivity
  rw [an_on hx, ← le_div_iff₀ hW, mul_div_right_comm, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hν.int.const_mul _) ?_
  filter_upwards [hν.cone] with y hy
  rw [← mul_div_right_comm, le_div_iff₀ hW]; exact an_dom hB hC hx hy

lemma an_mem (hν : Good ν) {h : E → ℂ} (hh : Dec h) (ψ : D0) : anR ν h ψ.1 ∈ D0 := by
  haveI := hν.sf
  obtain ⟨ψ, h1, h2, ⟨N, h3⟩, h4⟩ := ψ
  refine ⟨fun n => ?_, fun n σ x => ?_, ⟨N, fun n hn => ?_⟩, fun k => ?_⟩
  · have hm : Measurable fun z : (Fin n → E) × E => h z.2 * ψ (n+1) (ins z.2 z.1) := (hh.1.comp measurable_snd).mul ((h1 (n+1)).comp (ins_meas n))
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable.indicator (cset_meas n)
  · obtain ⟨τ, hτ⟩ := perm_ins σ
    have hc : anI ν h ψ n (x ∘ σ) = anI ν h ψ n x := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      exact congrArg (h y * ·) ((congrArg (ψ (n+1)) (hτ y x)).trans (h2 (n+1) τ (ins y x)))
    change (cset n).indicator _ (x ∘ σ) = (cset n).indicator _ x
    by_cases hx : x ∈ cset n
    · rw [indicator_of_mem hx, indicator_of_mem ((cset_perm σ x).2 hx), hc]
    · rw [indicator_of_notMem hx, indicator_of_notMem fun h => hx ((cset_perm σ x).1 h)]
  · have : anI ν h ψ n = 0 := by funext x; change ∫ y, h y * ψ (n+1) (ins y x) ∂ν = 0; rw [h3 (n+1) (by omega)]; simp
    change (cset n).indicator (anI ν h ψ n) = 0; rw [this]; funext x; by_cases hx : x ∈ cset n <;> simp [hx]
  · obtain ⟨B, hB⟩ := hh.2 10; obtain ⟨C, hC⟩ := h4 k
    exact ⟨_, an_bound hν hB hC⟩

def an (hν : Good ν) (h : E → ℂ) (hh : Dec h) : D0 →ₗ[ℂ] D0 where
  toFun ψ := ⟨anR ν h ψ.1, an_mem hν hh ψ⟩
  map_add' φ ψ := Subtype.ext (by
    funext n x
    change (cset n).indicator (anI ν h (φ + ψ).1 n) x = (cset n).indicator (anI ν h φ.1 n) x + (cset n).indicator (anI ν h ψ.1 n) x
    by_cases hx : x ∈ cset n
    · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx]
      change ∫ y, h y * (φ.1 (n+1) (ins y x) + ψ.1 (n+1) (ins y x)) ∂ν = (∫ y, h y * φ.1 (n+1) (ins y x) ∂ν) + ∫ y, h y * ψ.1 (n+1) (ins y x) ∂ν
      rw [← integral_add (an_int hν hh φ hx) (an_int hν hh ψ hx)]
      exact integral_congr_ae (Eventually.of_forall fun y => mul_add _ _ _)
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, indicator_of_notMem hx, add_zero])
  map_smul' c ψ := Subtype.ext (by
    funext n x
    change (cset n).indicator (anI ν h (c • ψ).1 n) x = c * (cset n).indicator (anI ν h ψ.1 n) x
    by_cases hx : x ∈ cset n
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      change ∫ y, h y * (c * ψ.1 (n+1) (ins y x)) ∂ν = c * ∫ y, h y * ψ.1 (n+1) (ins y x) ∂ν
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun y => by ring)
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero])

/-- Nice functions which agree on the cone give the same vector. -/
lemma emb_congr (hν : Good ν) {φ ψ : D0} (h : ∀ n x, Cn x → φ.1 n x = ψ.1 n x) : emb hν φ = emb hν ψ := by
  rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero, ← sq_eq_zero_iff]
  obtain ⟨N, hN⟩ := (φ - ψ).2.2.2.1
  refine le_antisymm ((emb_norm hν (φ - ψ) hN (C := 0) fun n x hx => ?_).trans (by simp)) (sq_nonneg _)
  change ‖φ.1 n x - ψ.1 n x‖ * _ ≤ 0
  rw [h n x hx, sub_self, norm_zero, zero_mul]
end OMA.YMFree
end
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal
noncomputable section
/-! Normal-ordered operators given by a kernel in m signed momenta. -/
namespace OMA.YMFree
variable {ν : Measure E}

abbrev Ker (m : ℕ) := (Fin m → E) → ℂ
abbrev hd {m : ℕ} (P : E) (p : Ker (m+1)) : Ker m := fun z => p (Fin.cons P z)
abbrev sh (y : E) (ψ : Raw) : Raw := fun k w => ψ (k+1) (ins y w)
def crp (G : E → Raw) : Raw
  | 0 => 0
  | n+1 => fun x => ∑ i, G (x i) n (rem i x)
/-- Each factor of the product either creates a particle or absorbs one, creations to the left. -/
def Nk (ν : Measure E) : (m : ℕ) → Ker m → Raw → Raw
  | 0, p, ψ => fun n x => p Fin.elim0 * ψ n x
  | m+1, p, ψ => fun n x => crp (fun P => Nk ν m (hd P p) ψ) n x + ∫ y, Nk ν m (hd (-y) p) (sh y ψ) n x ∂ν

/-! ### Scalars -/
lemma crp_smul (c : ℂ) (G : E → Raw) (n x) : crp (fun P n x => c * G P n x) n x = c * crp G n x := by
  match n, x with
  | 0, x => exact (mul_zero c).symm
  | n+1, x => exact (Finset.mul_sum _ _ _).symm
lemma Nk_sp (c : ℂ) : ∀ (m : ℕ) (p : Ker m) (ψ : Raw) (n x), Nk ν m (fun z => c * p z) ψ n x = c * Nk ν m p ψ n x
  | 0, p, ψ, n, x => mul_assoc _ _ _
  | m+1, p, ψ, n, x => by
    change crp (fun P => Nk ν m (fun z => c * hd P p z) ψ) n x + ∫ y, Nk ν m (fun z => c * hd (-y) p z) (sh y ψ) n x ∂ν = c * (_ + _)
    have h : (fun P => Nk ν m (fun z => c * hd P p z) ψ) = fun P n x => c * Nk ν m (hd P p) ψ n x := by funext P n x; exact Nk_sp c m _ _ _ _
    rw [h, crp_smul, mul_add, ← integral_const_mul]
    exact congrArg _ (integral_congr_ae (Eventually.of_forall fun y => Nk_sp c m _ _ _ _))
lemma Nk_sf (c : ℂ) : ∀ (m : ℕ) (p : Ker m) (ψ : Raw) (n x), Nk ν m p (fun n x => c * ψ n x) n x = c * Nk ν m p ψ n x
  | 0, p, ψ, n, x => mul_left_comm _ _ _
  | m+1, p, ψ, n, x => by
    change crp (fun P => Nk ν m (hd P p) (fun n x => c * ψ n x)) n x + ∫ y, Nk ν m (hd (-y) p) (fun k w => c * sh y ψ k w) n x ∂ν = c * (_ + _)
    have h : (fun P => Nk ν m (hd P p) (fun n x => c * ψ n x)) = fun P n x => c * Nk ν m (hd P p) ψ n x := by funext P n x; exact Nk_sf c m _ _ _ _
    rw [h, crp_smul, mul_add, ← integral_const_mul]
    exact congrArg _ (integral_congr_ae (Eventually.of_forall fun y => Nk_sf c m _ _ _ _))

/-! ### Only the cone matters, finitely many particles, symmetry -/
lemma crp_congr {G H : E → Raw} {n : ℕ} {x : Fin n → E} (h : ∀ P k (w : Fin k → E), P ∈ range x → (∀ j, w j ∈ range x) → k < n → G P k w = H P k w) : crp G n x = crp H n x := by
  match n, x, h with
  | 0, x, h => rfl
  | n+1, x, h => exact Finset.sum_congr rfl fun i _ => h _ _ _ ⟨i, rfl⟩ (fun j => ⟨_, rfl⟩) (Nat.lt_succ_self n)
lemma Nk_congr (hν : Good ν) : ∀ (m : ℕ) (p : Ker m) (ψ φ : Raw), (∀ n x, Cn x → ψ n x = φ n x) → ∀ n x, Cn x → Nk ν m p ψ n x = Nk ν m p φ n x
  | 0, p, ψ, φ, h, n, x, hx => congrArg _ (h n x hx)
  | m+1, p, ψ, φ, h, n, x, hx => by
    refine congrArg₂ _ (crp_congr fun P k w _ hw _ => Nk_congr hν m _ _ _ h k w fun j => ?_) (integral_congr_ae ?_)
    · obtain ⟨i, hi⟩ := hw j; rw [← hi]; exact hx i
    · filter_upwards [hν.cone] with y hy
      exact Nk_congr hν m _ _ _ (fun k w hw => h _ _ (cn_ins hy hw)) n x hx
lemma Nk_zero : ∀ (m : ℕ) (p : Ker m) (ψ : Raw) (N : ℕ), (∀ n, N ≤ n → ψ n = 0) → ∀ n, N + m ≤ n → ∀ x, Nk ν m p ψ n x = 0
  | 0, p, ψ, N, h, n, hn, x => by change _ * ψ n x = 0; rw [h n hn]; exact mul_zero _
  | m+1, p, ψ, N, h, n, hn, x => by
    match n, x, hn with
    | n+1, x, hn =>
      change (∑ i, Nk ν m (hd (x i) p) ψ n (rem i x)) + ∫ y, Nk ν m (hd (-y) p) (sh y ψ) (n+1) x ∂ν = 0
      have e1 : ∀ i, Nk ν m (hd (x i) p) ψ n (rem i x) = 0 := fun i => Nk_zero m _ ψ N h n (by omega) _
      have e2 : ∀ y, Nk ν m (hd (-y) p) (sh y ψ) (n+1) x = 0 := fun y => Nk_zero m _ _ N (fun k hk => by funext w; change ψ (k+1) _ = 0; rw [h (k+1) (by omega)]; rfl) (n+1) (by omega) x
      simp [e1, e2]
def Sym (ψ : Raw) : Prop := ∀ n (σ : Equiv.Perm (Fin n)) x, ψ n (x ∘ σ) = ψ n x
lemma Nk_sym : ∀ (m : ℕ) (p : Ker m) (ψ : Raw), Sym ψ → Sym (Nk ν m p ψ)
  | 0, p, ψ, h => fun n σ x => congrArg (p Fin.elim0 * ·) (h n σ x)
  | m+1, p, ψ, h => fun n σ x => by
    refine congrArg₂ _ ?_ (integral_congr_ae (Eventually.of_forall fun y => Nk_sym m _ _ (fun k τ w => ?_) n σ x))
    · match n, σ, x with
      | 0, σ, x => rfl
      | n+1, σ, x =>
        change ∑ i, Nk ν m (hd (x (σ i)) p) ψ n (fun j => x (σ (i.succAbove j))) = ∑ i, Nk ν m (hd (x i) p) ψ n (rem i x)
        rw [← Equiv.sum_comp σ fun i => Nk ν m (hd (x i) p) ψ n (rem i x)]
        refine Finset.sum_congr rfl fun i _ => ?_
        obtain ⟨τ, hτ⟩ := perm_rem σ i
        have : (fun j => x (σ (i.succAbove j))) = rem (σ i) x ∘ τ := funext fun j => congrArg x (hτ j)
        rw [this, Nk_sym m _ ψ h]
    · obtain ⟨ρ, hρ⟩ := perm_ins τ
      exact (congrArg (ψ (k+1)) (hρ y w)).trans (h (k+1) ρ (ins y w))

/-! ### Measurability with parameters -/
lemma cons_meas {Y : Type} [MeasurableSpace Y] {m : ℕ} {a : Y → E} {b : Y → Fin m → E} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun y => (Fin.cons (a y) (b y) : Fin (m+1) → E) :=
  measurable_pi_iff.2 fun i => Fin.cases ha (fun j => (measurable_pi_apply j).comp hb) i
theorem Nk_meas [SigmaFinite ν] : ∀ (m : ℕ) {Y : Type} [MeasurableSpace Y] (p : Y → Ker m) (ψ : Y → Raw),
    (Measurable fun z : Y × (Fin m → E) => p z.1 z.2) → (∀ n, Measurable fun z : Y × (Fin n → E) => ψ z.1 n z.2) →
    ∀ n, Measurable fun z : Y × (Fin n → E) => Nk ν m (p z.1) (ψ z.1) n z.2
  | 0, Y, _, p, ψ, hp, hψ, n => (hp.comp (measurable_fst.prodMk measurable_const)).mul (hψ n)
  | m+1, Y, _, p, ψ, hp, hψ, n => by
    refine Measurable.add ?_ ?_
    · match n with
      | 0 => exact measurable_const
      | n+1 =>
        refine Finset.measurable_sum _ fun i _ => ?_
        have h := Nk_meas m (Y := Y × E) (fun u => hd u.2 (p u.1)) (fun u => ψ u.1)
          (hp.comp ((measurable_fst.comp measurable_fst).prodMk (cons_meas (measurable_snd.comp measurable_fst) measurable_snd)))
          (fun k => (hψ k).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) n
        exact h.comp ((measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)).prodMk ((rem_meas i).comp measurable_snd))
    · have h := Nk_meas m (Y := Y × E) (fun u => hd (-u.2) (p u.1)) (fun u => sh u.2 (ψ u.1))
        (hp.comp ((measurable_fst.comp measurable_fst).prodMk (cons_meas (measurable_snd.comp measurable_fst).neg measurable_snd)))
        (fun k => (hψ (k+1)).comp ((measurable_fst.comp measurable_fst).prodMk (cons_meas (measurable_snd.comp measurable_fst) measurable_snd))) n
      have h2 : Measurable fun u : (Y × (Fin n → E)) × E => Nk ν m (hd (-u.2) (p u.1.1)) (sh u.2 (ψ u.1.1)) n u.1.2 :=
        h.comp (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk (measurable_snd.comp measurable_fst))
      exact (h2.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

/-! ### Bounds -/
def PB (B : ℝ) (M : ℕ) {m : ℕ} (p : Ker m) : Prop := ∀ z, ‖p z‖ ≤ B * ∏ i, (1 + ‖z i‖) ^ M
def RB (C : ℝ) (k : ℕ) (ψ : Raw) : Prop := ∀ n x, Cn x → ‖ψ n x‖ * W x ^ k ≤ C
lemma PB_hd {B : ℝ} {M m : ℕ} {p : Ker (m+1)} (h : PB B M p) (P : E) : PB (B * (1 + ‖P‖) ^ M) M (hd P p) := fun z => by
  refine (h (Fin.cons P z)).trans (le_of_eq ?_)
  rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; ring
lemma cone_two {P : E} (hP : P ∈ forwardCone) : (1 + ‖P‖) ≤ 2 * (1 + time P) := by linarith [cone_norm hP]
lemma RB_sh {C : ℝ} {k l : ℕ} {ψ : Raw} (h : RB C (k + l) ψ) {y : E} (hy : y ∈ forwardCone) : RB (C * ((1 + time y) ^ l)⁻¹) k (sh y ψ) := fun n x hx => by
  have h1 := h _ _ (cn_ins hy hx); rw [W_ins] at h1
  have ht := cone_time hy; have hW := W_one hx
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) h1
  rw [pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans hW) (by linarith) k) (pow_le_pow_left₀ (by linarith) (by linarith) l) (by positivity) (pow_nonneg (by linarith) k)
def Jo (ν : Measure E) : ℝ := ∫ y, ((1 + time y) ^ 10)⁻¹ ∂ν
def Ac (ν : Measure E) (M : ℕ) : ℕ → ℝ
  | 0 => 1
  | m+1 => 2 ^ M * Ac ν M m * (1 + Jo ν)
lemma Jo_nn (hν : Good ν) : 0 ≤ Jo ν := integral_nonneg_of_ae (by filter_upwards [hν.cone] with y hy; have := cone_time hy; change 0 ≤ ((1 + time y) ^ 10)⁻¹; positivity)
lemma Ac_nn (hν : Good ν) (M : ℕ) : ∀ m, 0 ≤ Ac ν M m
  | 0 => zero_le_one
  | m+1 => mul_nonneg (mul_nonneg (by positivity) (Ac_nn hν M m)) (by linarith [Jo_nn hν])
lemma RB_nn {C : ℝ} {k : ℕ} {ψ : Raw} (h : RB C k ψ) : 0 ≤ C := le_trans (by simp [W]) (h 0 Fin.elim0 fun i => i.elim0)
lemma PB_nn {B : ℝ} {M m : ℕ} {p : Ker m} (h : PB B M p) : 0 ≤ B := by have := (norm_nonneg _).trans (h 0); simpa using this
/-- One absorbed particle leaves an integrable factor. -/
lemma absorb {M m n : ℕ} {A B C w t : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hw : 0 ≤ w) (ht : 0 ≤ t) {s : ℝ} (hs0 : 0 ≤ s) (hs : 1 + s ≤ 2 * (1 + t)) :
    A * (B * (1 + s) ^ M) * (C * ((1 + t) ^ (M + 10))⁻¹) * ((n:ℝ) + 1) ^ m * w ≤ (2 ^ M * A * B * C * ((n:ℝ) + 1) ^ m * w) * ((1 + t) ^ 10)⁻¹ := by
  have h1 : (1 + s) ^ M ≤ 2 ^ M * (1 + t) ^ M := by rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) hs M
  calc _ ≤ A * (B * (2 ^ M * (1 + t) ^ M)) * (C * ((1 + t) ^ (M + 10))⁻¹) * ((n:ℝ) + 1) ^ m * w := by gcongr
    _ = _ := by rw [pow_add]; field_simp
theorem Nk_bd (hν : Good ν) (M : ℕ) : ∀ (m : ℕ) {B C : ℝ} {p : Ker m} {ψ : Raw}, PB B M p → RB C (m * (M + 10)) ψ →
    ∀ n (x : Fin n → E), Cn x → ‖Nk ν m p ψ n x‖ ≤ Ac ν M m * B * C * ((n:ℝ) + 1) ^ m * W x ^ (m * M)
  | 0, B, C, p, ψ, hp, hψ, n, x, hx => by
    have h1 := hp Fin.elim0; have h2 := hψ n x hx
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, zero_mul, pow_zero] at h1 h2
    change ‖_ * _‖ ≤ 1 * B * C * _ ^ 0 * W x ^ (0 * M)
    rw [norm_mul, zero_mul, pow_zero, pow_zero, mul_one, mul_one, one_mul]
    exact mul_le_mul h1 h2 (norm_nonneg _) (PB_nn hp)
  | m+1, B, C, p, ψ, hp, hψ, n, x, hx => by
    have hB := PB_nn hp; have hC := RB_nn hψ; have hA := Ac_nn hν M m; have hW := W_one hx; have hJ := Jo_nn hν
    have hk : (m+1) * (M+10) = m * (M+10) + (M+10) := by ring
    rw [hk] at hψ
    have hψ' : RB C (m * (M+10)) ψ := fun n x hx => le_trans (by have := W_one hx; gcongr <;> omega) (hψ n x hx)
    have h1 : ‖crp (fun P => Nk ν m (hd P p) ψ) n x‖ ≤ 2 ^ M * Ac ν M m * B * C * ((n:ℝ)+1) ^ (m+1) * W x ^ ((m+1) * M) := by
      match n, x, hx, hW with
      | 0, x, hx, hW => change ‖(0:ℂ)‖ ≤ _; rw [norm_zero]; positivity
      | n+1, x, hx, hW =>
        have ht : ∀ i, ‖Nk ν m (hd (x i) p) ψ n (rem i x)‖ ≤ 2 ^ M * Ac ν M m * B * C * (((n+1:ℕ):ℝ)+1) ^ m * W x ^ ((m+1) * M) := fun i => by
          have h2 := Nk_bd hν M m (PB_hd hp (x i)) hψ' n (rem i x) fun j => hx _
          have h3 := W_one (x := rem i x) fun j => hx _
          have h4 := cone_time (hx i)
          have h5 : W x = time (x i) + W (rem i x) := by unfold W; rw [Fin.sum_univ_succAbove _ i]; ring
          have h6 : (1 + ‖x i‖) ^ M ≤ 2 ^ M * W x ^ M := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) ((cone_two (hx i)).trans (by linarith)) M
          refine h2.trans ?_
          calc _ ≤ Ac ν M m * (B * (2 ^ M * W x ^ M)) * C * (((n+1:ℕ):ℝ)+1) ^ m * W x ^ (m * M) := by gcongr <;> linarith [Nat.le_succ n]
            _ = _ := by rw [show (m+1) * M = m * M + M by ring, pow_add]; ring
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ht i).trans ?_)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]
        have : (((n+1:ℕ):ℝ)) ≤ ((n+1:ℕ):ℝ) + 1 := by linarith
        calc _ ≤ (((n+1:ℕ):ℝ) + 1) * (2 ^ M * Ac ν M m * B * C * (((n+1:ℕ):ℝ)+1) ^ m * W x ^ ((m+1) * M)) := by gcongr
          _ = _ := by ring
    have h2 : ‖∫ y, Nk ν m (hd (-y) p) (sh y ψ) n x ∂ν‖ ≤ (2 ^ M * Ac ν M m * B * C * ((n:ℝ)+1) ^ m * W x ^ (m * M)) * Jo ν := by
      unfold Jo; rw [← integral_const_mul]
      refine norm_integral_le_of_norm_le (hν.int.const_mul _) ?_
      filter_upwards [hν.cone] with y hy
      refine (Nk_bd hν M m (PB_hd hp (-y)) (RB_sh hψ hy) n x hx).trans ?_
      exact absorb hA hB hC (by positivity) (cone_time hy) (norm_nonneg _) (by rw [norm_neg]; exact cone_two hy)
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    have e1 : ((n:ℝ)+1) ^ m ≤ ((n:ℝ)+1) ^ (m+1) := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (Nat.le_succ m)
    have e2 : W x ^ (m * M) ≤ W x ^ ((m+1) * M) := pow_le_pow_right₀ hW (Nat.mul_le_mul_right _ (Nat.le_succ m))
    calc _ ≤ 2 ^ M * Ac ν M m * B * C * ((n:ℝ)+1) ^ (m+1) * W x ^ ((m+1) * M) + (2 ^ M * Ac ν M m * B * C * ((n:ℝ)+1) ^ (m+1) * W x ^ ((m+1) * M)) * Jo ν := by gcongr
      _ = _ := by change _ = 2 ^ M * Ac ν M m * (1 + Jo ν) * _ * _ * _ * _; ring

/-! ### Integrals pass through -/
lemma absorb_ae (hν : Good ν) (M m : ℕ) {B C : ℝ} {p : Ker (m+1)} {ψ : Raw} (hp : PB B M p) (hψ : RB C ((m+1) * (M+10)) ψ) {n : ℕ} {x : Fin n → E} (hx : Cn x)
    {y : E} (hy : y ∈ forwardCone) : ‖Nk ν m (hd (-y) p) (sh y ψ) n x‖ ≤ (2 ^ M * Ac ν M m * B * C * ((n:ℝ)+1) ^ m * W x ^ (m * M)) * ((1 + time y) ^ 10)⁻¹ := by
  have hW := W_one hx
  rw [show (m+1) * (M+10) = m * (M+10) + (M+10) by ring] at hψ
  refine (Nk_bd hν M m (PB_hd hp (-y)) (RB_sh hψ hy) n x hx).trans ?_
  exact absorb (Ac_nn hν M m) (PB_nn hp) (RB_nn hψ) (by positivity) (cone_time hy) (norm_nonneg _) (by rw [norm_neg]; exact cone_two hy)
lemma RB_low {C : ℝ} {k l : ℕ} (hkl : k ≤ l) {ψ : Raw} (h : RB C l ψ) : RB C k ψ := fun n x hx => le_trans (by have := W_one hx; gcongr <;> omega) (h n x hx)
theorem Nk_integral (hν : Good ν) (M : ℕ) {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [SigmaFinite μ] : ∀ (m : ℕ) {B : ℝ} {p : Ker m} (ψ : Y → Raw) (g : Y → ℝ),
    Measurable p → PB B M p → (∀ n, Measurable fun z : Y × (Fin n → E) => ψ z.1 n z.2) → Integrable g μ → (∀ y, RB (g y) (m * (M+10)) (ψ y)) →
    ∀ n (x : Fin n → E), Cn x → Nk ν m p (fun n x => ∫ y, ψ y n x ∂μ) n x = ∫ y, Nk ν m p (ψ y) n x ∂μ
  | 0, B, p, ψ, g, _, _, _, _, _, n, x, hx => (integral_const_mul _ _).symm
  | m+1, B, p, ψ, g, hpm, hp, hm, hg, hb, n, x, hx => by
    haveI := hν.sf
    have hk : m * (M+10) ≤ (m+1) * (M+10) := Nat.mul_le_mul_right _ (Nat.le_succ m)
    have hhd : ∀ P, Measurable (hd P p) := fun P => hpm.comp (cons_meas measurable_const measurable_id)
    have hI : ∀ P k (w : Fin k → E), Cn w → Integrable (fun y => Nk ν m (hd P p) (ψ y) k w) μ := fun P k w hw => by
      refine ((hg.const_mul (Ac ν M m * (B * (1 + ‖P‖) ^ M))).mul_const (((k:ℝ)+1) ^ m * W w ^ (m * M))).mono' ?_ (Eventually.of_forall fun y => ?_)
      · exact ((Nk_meas m (fun _ : Y => hd P p) ψ ((hhd P).comp measurable_snd) hm k).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      · refine (Nk_bd hν M m (PB_hd hp P) (RB_low hk (hb y)) k w hw).trans (le_of_eq (by ring))
    have hJm : Measurable fun u : Y × E => Nk ν m (hd (-u.2) p) (sh u.2 (ψ u.1)) n x :=
      (Nk_meas m (fun u : Y × E => hd (-u.2) p) (fun u => sh u.2 (ψ u.1)) (hpm.comp (cons_meas (measurable_snd.comp measurable_fst).neg measurable_snd))
        (fun k => (hm (k+1)).comp ((measurable_fst.comp measurable_fst).prodMk (cons_meas (measurable_snd.comp measurable_fst) measurable_snd))) n).comp (measurable_id.prodMk measurable_const)
    have hJ : Integrable (fun u : Y × E => Nk ν m (hd (-u.2) p) (sh u.2 (ψ u.1)) n x) (μ.prod ν) := by
      refine ((hg.mul_prod hν.int).const_mul (2 ^ M * Ac ν M m * B * ((n:ℝ)+1) ^ m * W x ^ (m * M))).mono' hJm.aestronglyMeasurable ?_
      have : ∀ᵐ u ∂(μ.prod ν), u.2 ∈ forwardCone := Measure.quasiMeasurePreserving_snd.ae hν.cone
      filter_upwards [this] with u hu
      exact (absorb_ae hν M m hp (hb u.1) hx hu).trans (le_of_eq (by ring))
    have e1 : crp (fun P => Nk ν m (hd P p) (fun n x => ∫ y, ψ y n x ∂μ)) n x = ∫ y, crp (fun P => Nk ν m (hd P p) (ψ y)) n x ∂μ ∧ Integrable (fun y => crp (fun P => Nk ν m (hd P p) (ψ y)) n x) μ := by
      match n, x, hx with
      | 0, x, hx => exact ⟨(integral_zero _ _).symm, integrable_zero _ _ _⟩
      | n+1, x, hx =>
        have hr : ∀ i, Cn (rem i x) := fun i j => hx _
        refine ⟨?_, integrable_finset_sum _ fun i _ => hI (x i) n (rem i x) (hr i)⟩
        refine Eq.trans ?_ (integral_finset_sum _ fun i _ => hI (x i) n (rem i x) (hr i)).symm
        exact Finset.sum_congr rfl fun i _ => Nk_integral hν M μ m ψ g (hhd _) (PB_hd hp _) hm hg (fun y => RB_low hk (hb y)) n _ (hr i)
    have e2 : ∫ y', Nk ν m (hd (-y') p) (sh y' (fun n x => ∫ y, ψ y n x ∂μ)) n x ∂ν = ∫ y, ∫ y', Nk ν m (hd (-y') p) (sh y' (ψ y)) n x ∂ν ∂μ := by
      rw [integral_integral_swap hJ]
      refine integral_congr_ae ?_
      filter_upwards [hν.cone] with y' hy'
      refine Nk_integral hν M μ m (fun y => sh y' (ψ y)) (fun y => g y * ((1 + time y') ^ (M+10))⁻¹) (hhd _) (PB_hd hp _) ?_ (hg.mul_const _) (fun y => ?_) n x hx
      · exact fun k => (hm (k+1)).comp (measurable_fst.prodMk (cons_meas measurable_const measurable_snd))
      · have h := hb y; rw [show (m+1) * (M+10) = m * (M+10) + (M+10) by ring] at h; exact RB_sh h hy'
    change crp _ n x + _ = ∫ y, (crp (fun P => Nk ν m (hd P p) (ψ y)) n x + ∫ y', Nk ν m (hd (-y') p) (sh y' (ψ y)) n x ∂ν) ∂μ
    rw [integral_add e1.2 hJ.integral_prod_left, ← e1.1, ← e2]

lemma Nk_int (hν : Good ν) (M m : ℕ) {B C : ℝ} {p : Ker (m+1)} {ψ : Raw} (hpm : Measurable p) (hp : PB B M p) (hm : ∀ n, Measurable (ψ n)) (hψ : RB C ((m+1) * (M+10)) ψ)
    {n : ℕ} {x : Fin n → E} (hx : Cn x) : Integrable (fun y => Nk ν m (hd (-y) p) (sh y ψ) n x) ν := by
  haveI := hν.sf
  refine (hν.int.const_mul (2 ^ M * Ac ν M m * B * C * ((n:ℝ)+1) ^ m * W x ^ (m * M))).mono' ?_ ?_
  · exact ((Nk_meas m (fun u : E => hd (-u) p) (fun u => sh u ψ) (hpm.comp (cons_meas measurable_fst.neg measurable_snd))
      (fun k => (hm (k+1)).comp (cons_meas measurable_fst measurable_snd)) n).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · filter_upwards [hν.cone] with y hy; exact absorb_ae hν M m hp hψ hx hy
lemma crp_add (G H : E → Raw) (n x) : crp (fun P n x => G P n x + H P n x) n x = crp G n x + crp H n x := by
  match n, x with
  | 0, x => exact (add_zero _).symm
  | n+1, x => exact Finset.sum_add_distrib
/-- Additivity in the kernel. -/
theorem Nk_addp (hν : Good ν) (M : ℕ) : ∀ (m : ℕ) {B B' C : ℝ} {p q : Ker m} {ψ : Raw}, Measurable p → Measurable q → PB B M p → PB B' M q → (∀ n, Measurable (ψ n)) → RB C (m * (M+10)) ψ →
    ∀ n (x : Fin n → E), Cn x → Nk ν m (fun z => p z + q z) ψ n x = Nk ν m p ψ n x + Nk ν m q ψ n x
  | 0, B, B', C, p, q, ψ, _, _, _, _, _, _, n, x, hx => add_mul _ _ _
  | m+1, B, B', C, p, q, ψ, hpm, hqm, hp, hq, hm, hψ, n, x, hx => by
    have hk : m * (M+10) ≤ (m+1) * (M+10) := Nat.mul_le_mul_right _ (Nat.le_succ m)
    have hc : ∀ P, Measurable fun z : Fin m → E => (Fin.cons P z : Fin (m+1) → E) := fun P => cons_meas measurable_const measurable_id
    have e1 : crp (fun P => Nk ν m (fun z => hd P p z + hd P q z) ψ) n x = crp (fun P => Nk ν m (hd P p) ψ) n x + crp (fun P => Nk ν m (hd P q) ψ) n x := by
      rw [← crp_add]
      refine crp_congr fun P k w _ hw _ => Nk_addp hν M m (hpm.comp (hc P)) (hqm.comp (hc P)) (PB_hd hp P) (PB_hd hq P) hm (RB_low hk hψ) k w fun j => ?_
      obtain ⟨i, hi⟩ := hw j; rw [← hi]; exact hx i
    have e2 : ∫ y, Nk ν m (fun z => hd (-y) p z + hd (-y) q z) (sh y ψ) n x ∂ν = (∫ y, Nk ν m (hd (-y) p) (sh y ψ) n x ∂ν) + ∫ y, Nk ν m (hd (-y) q) (sh y ψ) n x ∂ν := by
      rw [← integral_add (Nk_int hν M m hpm hp hm hψ hx) (Nk_int hν M m hqm hq hm hψ hx)]
      refine integral_congr_ae ?_
      filter_upwards [hν.cone] with y hy
      have h := hψ; rw [show (m+1) * (M+10) = m * (M+10) + (M+10) by ring] at h
      exact Nk_addp hν M m (hpm.comp (hc _)) (hqm.comp (hc _)) (PB_hd hp _) (PB_hd hq _) (fun k => (hm (k+1)).comp (cons_meas measurable_const measurable_id)) (RB_sh h hy) n x hx
    change crp (fun P => Nk ν m (fun z => hd P p z + hd P q z) ψ) n x + ∫ y, Nk ν m (fun z => hd (-y) p z + hd (-y) q z) (sh y ψ) n x ∂ν = _
    rw [e1, e2]; change _ = (_ + _) + (_ + _); ring
/-- Additivity in the state. -/
theorem Nk_addf (hν : Good ν) (M : ℕ) : ∀ (m : ℕ) {B C D : ℝ} {p : Ker m} {ψ φ : Raw}, Measurable p → PB B M p → (∀ n, Measurable (ψ n)) → (∀ n, Measurable (φ n)) → RB C (m * (M+10)) ψ → RB D (m * (M+10)) φ →
    ∀ n (x : Fin n → E), Cn x → Nk ν m p (fun n x => ψ n x + φ n x) n x = Nk ν m p ψ n x + Nk ν m p φ n x
  | 0, B, C, D, p, ψ, φ, _, _, _, _, _, _, n, x, hx => mul_add _ _ _
  | m+1, B, C, D, p, ψ, φ, hpm, hp, hm, hm', hψ, hφ, n, x, hx => by
    have hk : m * (M+10) ≤ (m+1) * (M+10) := Nat.mul_le_mul_right _ (Nat.le_succ m)
    have hc : ∀ P, Measurable fun z : Fin m → E => (Fin.cons P z : Fin (m+1) → E) := fun P => cons_meas measurable_const measurable_id
    have e1 : crp (fun P => Nk ν m (hd P p) (fun n x => ψ n x + φ n x)) n x = crp (fun P => Nk ν m (hd P p) ψ) n x + crp (fun P => Nk ν m (hd P p) φ) n x := by
      rw [← crp_add]
      refine crp_congr fun P k w _ hw _ => Nk_addf hν M m (hpm.comp (hc P)) (PB_hd hp P) hm hm' (RB_low hk hψ) (RB_low hk hφ) k w fun j => ?_
      obtain ⟨i, hi⟩ := hw j; rw [← hi]; exact hx i
    have e2 : ∫ y, Nk ν m (hd (-y) p) (sh y fun n x => ψ n x + φ n x) n x ∂ν = (∫ y, Nk ν m (hd (-y) p) (sh y ψ) n x ∂ν) + ∫ y, Nk ν m (hd (-y) p) (sh y φ) n x ∂ν := by
      rw [← integral_add (Nk_int hν M m hpm hp hm hψ hx) (Nk_int hν M m hpm hp hm' hφ hx)]
      refine integral_congr_ae ?_
      filter_upwards [hν.cone] with y hy
      have h := hψ; have h' := hφ; rw [show (m+1) * (M+10) = m * (M+10) + (M+10) by ring] at h h'
      exact Nk_addf hν M m (hpm.comp (hc _)) (PB_hd hp _) (fun k => (hm (k+1)).comp (cons_meas measurable_const measurable_id)) (fun k => (hm' (k+1)).comp (cons_meas measurable_const measurable_id)) (RB_sh h hy) (RB_sh h' hy) n x hx
    change crp _ n x + _ = (_ + _) + (_ + _); rw [e1, e2]; ring
end OMA.YMFree
end
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal
noncomputable section
/-! Creation is adjoint to annihilation, and the commutation relation. -/
namespace OMA.YMFree
variable {ν : Measure E}

lemma int2 (hν : Good ν) {n : ℕ} {a b : (Fin n → E) → ℂ} (ha : Measurable a) (hb : Measurable b) {C D : ℝ}
    (hC : ∀ x, Cn x → ‖a x‖ * W x ^ (10 * n) ≤ C) (hD : ∀ x, Cn x → ‖b x‖ * W x ^ 0 ≤ D) :
    Integrable (fun x => (starRingEnd ℂ) (a x) * b x) (Measure.pi fun _ : Fin n => ν) := by
  refine ((W_int hν le_rfl).const_mul (C * D)).mono' ((Complex.continuous_conj.measurable.comp ha).mul hb).aestronglyMeasurable ?_
  filter_upwards [cn_ae hν n] with x hx
  have hW : 0 < W x ^ (10 * n) := by have := W_one hx; positivity
  have h1 := hC x hx; have h2 := hD x hx
  rw [pow_zero, mul_one] at h2
  rw [← div_eq_mul_inv, le_div_iff₀ hW, norm_mul, RCLike.norm_conj]
  calc _ = (‖a x‖ * W x ^ (10*n)) * ‖b x‖ := by ring
    _ ≤ C * D := mul_le_mul h1 h2 (norm_nonneg _) ((by positivity : (0:ℝ) ≤ ‖a x‖ * W x ^ (10*n)).trans h1)

lemma adj_term (hν : Good ν) {h : E → ℂ} (hh : Dec h) (φ ψ : D0) {n : ℕ} (i : Fin (n+1)) :
    ∫ x, (starRingEnd ℂ) (h (x i) * φ.1 n (rem i x)) * ψ.1 (n+1) x ∂(Measure.pi fun _ : Fin (n+1) => ν) =
      ∫ x, (starRingEnd ℂ) (φ.1 n x) * anR ν (fun P => (starRingEnd ℂ) (h P)) ψ.1 n x ∂(Measure.pi fun _ : Fin n => ν) := by
  haveI := hν.sf
  obtain ⟨B, hB⟩ := hh.2 (10 * (n+1)); obtain ⟨C, hC⟩ := φ.2.2.2.2 (10 * (n+1)); obtain ⟨D, hD⟩ := ψ.2.2.2.2 0
  have hi := int2 hν (term_meas hh.1 (φ.2.1 n) i) (ψ.2.1 (n+1)) (fun x hx => term_bd hB hC i hx) (hD (n+1))
  have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ν) i).symm
  have he : ∀ z : E × (Fin n → E), (starRingEnd ℂ) (h ((MeasurableEquiv.piFinSuccAbove (fun _ => E) i).symm z i) *
      φ.1 n (rem i ((MeasurableEquiv.piFinSuccAbove (fun _ => E) i).symm z))) * ψ.1 (n+1) ((MeasurableEquiv.piFinSuccAbove (fun _ => E) i).symm z) =
      (starRingEnd ℂ) (φ.1 n z.2) * ((starRingEnd ℂ) (h z.1) * ψ.1 (n+1) (ins z.1 z.2)) := by
    intro z
    obtain ⟨τ, hτ⟩ := perm_insert i
    have e0 : (MeasurableEquiv.piFinSuccAbove (fun _ => E) i).symm z = (i.insertNth z.1 z.2 : Fin (n+1) → E) := rfl
    rw [e0]
    have e1 : (i.insertNth z.1 z.2 : Fin (n+1) → E) i = z.1 := by simp
    have e2 : rem i (i.insertNth z.1 z.2 : Fin (n+1) → E) = z.2 := by funext j; simp [rem]
    have e3 : ψ.1 (n+1) (i.insertNth z.1 z.2 : Fin (n+1) → E) = ψ.1 (n+1) (ins z.1 z.2) := by rw [hτ]; exact ψ.2.2.1 _ _ _
    rw [e1, e2, e3, map_mul]; ring
  have h1 := mp.integral_comp' (g := fun x => (starRingEnd ℂ) (h (x i) * φ.1 n (rem i x)) * ψ.1 (n+1) x)
  have h2 := (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hi
  simp only [Function.comp_def, he] at h1 h2
  rw [← h1]
  refine (integral_prod_symm _ h2).trans (integral_congr_ae ?_)
  filter_upwards [cn_ae hν n] with x hx
  rw [an_on hx]; exact integral_const_mul _ _

/-- **Creation is adjoint to annihilation.** -/
theorem cr_adj (hν : Good ν) {h : E → ℂ} (hh : Dec h) (φ ψ : D0) :
    inner ℂ (emb hν (cr h hh φ)) (emb hν ψ) = inner ℂ (emb hν φ) (emb hν (an hν _ hh.conj ψ)) := by
  rw [emb_inner, emb_inner]
  obtain ⟨N, hN⟩ := ψ.2.2.2.1
  have hs : Summable fun n : ℕ => (n.factorial : ℂ)⁻¹ * ∫ x, (starRingEnd ℂ) ((cr h hh φ).1 n x) * ψ.1 n x ∂(Measure.pi fun _ : Fin n => ν) :=
    summable_of_ne_finset_zero (s := Finset.range N) fun n hn => by
      have : N ≤ n := by simpa using hn
      simp [hN n this]
  rw [hs.tsum_eq_zero_add]
  have z : ∫ x, (starRingEnd ℂ) ((cr h hh φ).1 0 x) * ψ.1 0 x ∂(Measure.pi fun _ : Fin 0 => ν) = 0 := by
    have : (cr h hh φ).1 0 = 0 := rfl
    simp [this]
  rw [z, mul_zero, zero_add]
  refine tsum_congr fun n => ?_
  have hsum : ∫ x, (starRingEnd ℂ) ((cr h hh φ).1 (n+1) x) * ψ.1 (n+1) x ∂(Measure.pi fun _ : Fin (n+1) => ν) =
      ∑ i : Fin (n+1), ∫ x, (starRingEnd ℂ) (h (x i) * φ.1 n (rem i x)) * ψ.1 (n+1) x ∂(Measure.pi fun _ : Fin (n+1) => ν) := by
    obtain ⟨B, hB⟩ := hh.2 (10 * (n+1)); obtain ⟨C, hC⟩ := φ.2.2.2.2 (10 * (n+1)); obtain ⟨D, hD⟩ := ψ.2.2.2.2 0
    rw [← integral_finset_sum _ fun i _ => int2 hν (term_meas hh.1 (φ.2.1 n) i) (ψ.2.1 (n+1)) (fun x hx => term_bd hB hC i hx) (hD (n+1))]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change (starRingEnd ℂ) (∑ i, h (x i) * φ.1 n (rem i x)) * _ = _
    rw [map_sum, Finset.sum_mul]
  rw [hsum, Finset.sum_congr rfl fun i _ => adj_term hν hh φ ψ i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  have hf : ((n+1).factorial : ℂ)⁻¹ * ((n+1 : ℕ) : ℂ) = (n.factorial : ℂ)⁻¹ := by
    have h1 : ((n+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have h2 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    rw [Nat.factorial_succ]; push_cast at h1 ⊢; field_simp
  rw [hf]; rfl

lemma dec_int (hν : Good ν) {g h : E → ℂ} (hg : Dec g) (hh : Dec h) : Integrable (fun y => h y * g y) ν := by
  obtain ⟨B, hB⟩ := hh.2 10; obtain ⟨C, hC⟩ := hg.2 0
  refine (hν.int.const_mul (B * C)).mono' (hh.1.mul hg.1).aestronglyMeasurable ?_
  filter_upwards [hν.cone] with y hy
  have h1 := hB y hy; have h2 := hC y hy
  rw [pow_zero, mul_one] at h2
  have ht := cone_time hy
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), norm_mul]
  calc _ = (‖h y‖ * (1 + time y) ^ 10) * ‖g y‖ := by ring
    _ ≤ B * C := mul_le_mul h1 h2 (norm_nonneg _) (le_trans (by positivity) h1)

/-- **The canonical commutation relation.** -/
theorem ccr (hν : Good ν) {g h : E → ℂ} (hg : Dec g) (hh : Dec h) (ψ : D0) :
    emb hν (an hν h hh (cr g hg ψ)) = emb hν ((∫ y, h y * g y ∂ν) • ψ + cr g hg (an hν h hh ψ)) := by
  refine emb_congr hν fun n x hx => ?_
  change anR ν h (crR g ψ.1) n x = (∫ y, h y * g y ∂ν) * ψ.1 n x + crR g (anR ν h ψ.1) n x
  rw [an_on hx]
  match n, x, hx with
  | 0, x, hx =>
    have e : ∀ y, h y * crR g ψ.1 1 (ins y x) = (h y * g y) * ψ.1 0 x := fun y => by
      change h y * ∑ i : Fin 1, g (ins y x i) * ψ.1 0 (rem i (ins y x)) = _
      rw [Fin.sum_univ_one, show rem 0 (ins y x) = x from Subsingleton.elim _ _]
      change h y * (g y * _) = _; ring
    simp only [e]
    rw [integral_mul_const]; exact (add_zero _).symm
  | n+1, x, hx =>
    have hr : ∀ j : Fin (n+1), Cn (rem j x) := fun j k => hx _
    have e : ∀ y, h y * crR g ψ.1 (n+2) (ins y x) = (h y * g y) * ψ.1 (n+1) x + ∑ j, g (x j) * (h y * ψ.1 (n+1) (ins y (rem j x))) := fun y => by
      change h y * ∑ i : Fin (n+2), g (ins y x i) * ψ.1 (n+1) (rem i (ins y x)) = _
      rw [Fin.sum_univ_succ, mul_add, Finset.mul_sum]
      have e0 : rem 0 (ins y x) = x := by funext j; simp [rem, ins]
      have e1 : ∀ j : Fin (n+1), rem j.succ (ins y x) = ins y (rem j x) := fun j => by
        funext k; refine Fin.cases ?_ (fun l => ?_) k
        · simp [rem, ins]
        · simp [rem, ins]
      rw [e0]
      refine congrArg₂ (· + ·) (by change h y * (g y * _) = _; ring) (Finset.sum_congr rfl fun j _ => ?_)
      rw [e1]; change h y * (g (x j) * _) = _; ring
    simp only [e]
    rw [integral_add ((dec_int hν hg hh).mul_const _) (integrable_finset_sum _ fun j _ => (an_int hν hh ψ (hr j)).const_mul _),
      integral_mul_const, integral_finset_sum _ fun j _ => (an_int hν hh ψ (hr j)).const_mul _]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    rw [integral_const_mul, an_on (hr j)]
end OMA.YMFree
end
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
noncomputable section
/-! From operators with formal adjoints on a space of nice functions to a field system. -/
namespace OMA.YMFree

/-- Operators on a space `V` of nice vectors which is mapped to a Hilbert space. -/
structure PreFields (H : HilbertSpace) (L : FieldLabels) where
  V : Type
  [grp : AddCommGroup V]
  [mod : Module ℂ V]
  emb : V →ₗ[ℂ] H.carrier
  vac : V
  op : L.carrier →ₗ[ℂ] TestFunction →ₗ[ℂ] V →ₗ[ℂ] V
  adj : L.carrier → L.carrier
  adjoint (l) (f : TestFunction) (v w : V) : inner ℂ (emb (op l f v)) (emb w) = inner ℂ (emb v) (emb (op (adj l) (conjugateTest f) w))
  tempered (l) (v : V) : Continuous fun f => emb (op l f v)
instance {H : HilbertSpace} {L : FieldLabels} (P : PreFields H L) : AddCommGroup P.V := P.grp
instance {H : HilbertSpace} {L : FieldLabels} (P : PreFields H L) : Module ℂ P.V := P.mod

namespace PreFields
variable {H : HilbertSpace} {L : FieldLabels} (A : PreFields H L)

def word : List (L.carrier × TestFunction) → A.V
  | [] => A.vac
  | l :: w => A.op l.1 l.2 (word w)
def R0 : Submodule ℂ A.V := Submodule.span ℂ (range A.word)
def dom : Submodule ℂ H.carrier := A.R0.map A.emb

lemma op_R0 (l f) {v : A.V} (hv : v ∈ A.R0) : A.op l f v ∈ A.R0 := by
  have h : A.R0 ≤ A.R0.comap (A.op l f) := Submodule.span_le.2 (by
    rintro _ ⟨w, rfl⟩; exact Submodule.subset_span ⟨(l, f) :: w, rfl⟩)
  exact h hv
/-- A vector which is zero in the Hilbert space stays zero. -/
lemma op_null (l f) {v : A.V} (hv : A.emb v = 0) : A.emb (A.op l f v) = 0 := by
  rw [← inner_self_eq_zero (𝕜 := ℂ), A.adjoint, hv, inner_zero_left]
lemma op_congr (l f) {v w : A.V} (h : A.emb v = A.emb w) : A.emb (A.op l f v) = A.emb (A.op l f w) := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub]; exact A.op_null l f (by rw [map_sub, h, sub_self])

def pre (d : A.dom) : A.V := d.2.choose
lemma pre_mem (d : A.dom) : A.pre d ∈ A.R0 := d.2.choose_spec.1
lemma pre_emb (d : A.dom) : A.emb (A.pre d) = d.1 := d.2.choose_spec.2
lemma act_eq (l f) {v : A.V} {d : A.dom} (h : A.emb v = d.1) : A.emb (A.op l f (A.pre d)) = A.emb (A.op l f v) :=
  A.op_congr l f ((A.pre_emb d).trans h.symm)

def act (l : L.carrier) (f : TestFunction) : A.dom →ₗ[ℂ] A.dom where
  toFun d := ⟨A.emb (A.op l f (A.pre d)), Submodule.mem_map_of_mem (A.op_R0 l f (A.pre_mem d))⟩
  map_add' d e := Subtype.ext (by
    change A.emb (A.op l f (A.pre (d + e))) = A.emb (A.op l f (A.pre d)) + A.emb (A.op l f (A.pre e))
    rw [A.act_eq l f (v := A.pre d + A.pre e) (by rw [map_add, pre_emb, pre_emb]; rfl), map_add, map_add])
  map_smul' c d := Subtype.ext (by
    change A.emb (A.op l f (A.pre (c • d))) = c • A.emb (A.op l f (A.pre d))
    rw [A.act_eq l f (v := c • A.pre d) (by rw [map_smul, pre_emb]; rfl), map_smul, map_smul])

def system : FieldSystem H L where
  domain := A.dom
  vacuum := ⟨A.emb A.vac, Submodule.mem_map_of_mem (Submodule.subset_span ⟨[], rfl⟩)⟩
  field :=
    { toFun := fun l =>
        { toFun := fun f => A.act l f
          map_add' := fun f g => LinearMap.ext fun d => Subtype.ext (by
            change A.emb (A.op l (f + g) (A.pre d)) = A.emb (A.op l f (A.pre d)) + A.emb (A.op l g (A.pre d))
            rw [map_add, LinearMap.add_apply, map_add])
          map_smul' := fun c f => LinearMap.ext fun d => Subtype.ext (by
            change A.emb (A.op l (c • f) (A.pre d)) = c • A.emb (A.op l f (A.pre d))
            rw [map_smul, LinearMap.smul_apply, map_smul]) }
      map_add' := fun l m => LinearMap.ext fun f => LinearMap.ext fun d => Subtype.ext (by
        change A.emb (A.op (l + m) f (A.pre d)) = A.emb (A.op l f (A.pre d)) + A.emb (A.op m f (A.pre d))
        rw [map_add, LinearMap.add_apply, LinearMap.add_apply, map_add])
      map_smul' := fun c l => LinearMap.ext fun f => LinearMap.ext fun d => Subtype.ext (by
        change A.emb (A.op (c • l) f (A.pre d)) = c • A.emb (A.op l f (A.pre d))
        rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul]) }

lemma field_val (l f) (d : A.dom) {v : A.V} (h : A.emb v = d.1) : (A.system.field l f d).1 = A.emb (A.op l f v) := A.act_eq l f h
lemma vector_eq (w : List (L.carrier × TestFunction)) : (A.system.vector w).1 = A.emb (A.word w) := by
  induction w with
  | nil => rfl
  | cons l w ih => exact A.field_val l.1 l.2 (A.system.vector w) ih.symm

/-- **W1 domain axioms**, given a normalized vacuum and density. -/
theorem domain_axioms (h1 : ‖A.emb A.vac‖ = 1) (hd : Dense (A.dom : Set H.carrier)) : A.system.DomainAxioms where
  normalizedVacuum := h1
  denseDomain := hd
  cyclicVacuum := by
    change A.R0.map A.emb = _
    rw [R0, Submodule.map_span, ← range_comp]
    congr 2; funext w; exact (A.vector_eq w).symm
  tempered l d := by
    have := A.tempered l (A.pre d)
    exact this

theorem adjoint_axiom (J : L.carrier →ₛₗ[starRingEnd ℂ] L.carrier) (hJ : ∀ l, J l = A.adj l) : A.system.AdjointAxiom J := by
  intro l f d e
  rw [A.field_val l f d (A.pre_emb d), A.field_val _ _ e (A.pre_emb e), ← A.pre_emb d, ← A.pre_emb e, A.adjoint, hJ]
end PreFields
end OMA.YMFree
end
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace YMCons

open SchwartzMap
section Translate
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma split_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a + b) ^ k ≤ (1 + b) ^ k * (a ^ k + 1) := by
  have h1 : a + b ≤ (1 + b) * max a 1 := by
    have h2 := le_max_left a 1
    have h3 := le_max_right a 1
    nlinarith
  refine (pow_le_pow_left₀ (by positivity) h1 k).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases max_choice a 1 with h | h
  · rw [h]; linarith
  · rw [h, one_pow]; linarith [pow_nonneg ha k]

/-- Decay of a derivative at a nearby point. -/
lemma near_decay (F : 𝓢(E, ℂ)) (k m : ℕ) {x y : E} {c : ℝ} (hc : 0 ≤ c) (h : ‖x‖ ≤ ‖y‖ + c) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ m F y‖ ≤
      (1 + c) ^ k * (SchwartzMap.seminorm ℂ k m F + SchwartzMap.seminorm ℂ 0 m F) := by
  have h1 := SchwartzMap.le_seminorm ℂ k m F y
  have h2 := SchwartzMap.le_seminorm ℂ 0 m F y
  rw [pow_zero, one_mul] at h2
  have h3 : ‖x‖ ^ k ≤ (1 + c) ^ k * (‖y‖ ^ k + 1) :=
    (pow_le_pow_left₀ (norm_nonneg x) h k).trans (split_pow (norm_nonneg y) hc k)
  calc _ ≤ ((1 + c) ^ k * (‖y‖ ^ k + 1)) * ‖iteratedFDeriv ℝ m F y‖ :=
        mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    _ = (1 + c) ^ k * (‖y‖ ^ k * ‖iteratedFDeriv ℝ m F y‖ + ‖iteratedFDeriv ℝ m F y‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)

lemma tr_iter (F : 𝓢(E, ℂ)) (m : ℕ) (v x : E) :
    iteratedFDeriv ℝ m (⇑(SchwartzMap.compSubConstCLM ℂ v F)) x = iteratedFDeriv ℝ m F (x - v) := by
  have h : (⇑(SchwartzMap.compSubConstCLM ℂ v F) : E → ℂ) = fun x => F (x - v) := rfl
  rw [h, iteratedFDeriv_comp_sub]

/-- Translation costs a power of the distance. -/
lemma tr_semi (F : 𝓢(E, ℂ)) (k m : ℕ) (v : E) :
    SchwartzMap.seminorm ℂ k m (SchwartzMap.compSubConstCLM ℂ v F) ≤
      (1 + ‖v‖) ^ k * (SchwartzMap.seminorm ℂ k m F + SchwartzMap.seminorm ℂ 0 m F) := by
  refine SchwartzMap.seminorm_le_bound ℂ k m _ (by positivity) fun x => ?_
  rw [tr_iter]
  refine near_decay F k m (norm_nonneg v) ?_
  have := norm_add_le (x - v) v
  rwa [sub_add_cancel] at this

lemma tr_small (F : 𝓢(E, ℂ)) (k m : ℕ) (v : E) :
    SchwartzMap.seminorm ℂ k m (SchwartzMap.compSubConstCLM ℂ v F - F) ≤
      (1 + ‖v‖) ^ k * (SchwartzMap.seminorm ℂ k (m + 1) F + SchwartzMap.seminorm ℂ 0 (m + 1) F) *
        ‖v‖ := by
  refine SchwartzMap.seminorm_le_bound ℂ k m _ (by positivity) fun x => ?_
  have h6 : iteratedFDeriv ℝ m (⇑(SchwartzMap.compSubConstCLM ℂ v F - F)) x =
      iteratedFDeriv ℝ m F (x - v) - iteratedFDeriv ℝ m F x := by
    have h7 : (⇑(SchwartzMap.compSubConstCLM ℂ v F - F) : E → ℂ) =
        ⇑(SchwartzMap.compSubConstCLM ℂ v F) - ⇑F := rfl
    rw [h7, iteratedFDeriv_sub_apply ((SchwartzMap.compSubConstCLM ℂ v F).smooth m).contDiffAt
      (F.smooth m).contDiffAt, tr_iter]
  rw [h6]
  have hd : Differentiable ℝ (iteratedFDeriv ℝ m F) :=
    (F.smooth ⊤).differentiable_iteratedFDeriv (by exact_mod_cast ENat.coe_lt_top m)
  by_cases hx : ‖x‖ ^ k = 0
  · rw [hx, zero_mul]; positivity
  have hx0 : 0 < ‖x‖ ^ k := lt_of_le_of_ne (by positivity) (Ne.symm hx)
  set D := (1 + ‖v‖) ^ k * (SchwartzMap.seminorm ℂ k (m + 1) F + SchwartzMap.seminorm ℂ 0 (m + 1) F)
  have h1 := (convex_segment x (x - v)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := iteratedFDeriv ℝ m F) (C := D / ‖x‖ ^ k) (fun y _ => hd y) (fun y hy => by
      rw [norm_fderiv_iteratedFDeriv, le_div_iff₀ hx0, mul_comm]
      refine near_decay F k (m + 1) (norm_nonneg v) ?_
      have h2 : ‖x - y‖ ≤ ‖v‖ := by
        have h3 := norm_sub_le_of_mem_segment hy
        rw [sub_sub_cancel_left, norm_neg] at h3
        rwa [norm_sub_rev]
      have := norm_add_le (x - y) y
      rw [sub_add_cancel] at this
      linarith) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [sub_sub_cancel_left, norm_neg, div_mul_eq_mul_div, le_div_iff₀ hx0, mul_comm] at h1
  exact h1

lemma tr_cont (F : 𝓢(E, ℂ)) : Continuous fun v : E => SchwartzMap.compSubConstCLM ℂ v F := by
  refine continuous_iff_continuousAt.2 fun b => ?_
  refine ((schwartz_withSeminorms ℂ E ℂ).tendsto_nhds _ _).2 fun ⟨k, m⟩ ε hε => ?_
  let G := SchwartzMap.compSubConstCLM ℂ b F
  have h1 : Tendsto (fun a : E => (1 + ‖a - b‖) ^ k *
      (SchwartzMap.seminorm ℂ k (m + 1) G + SchwartzMap.seminorm ℂ 0 (m + 1) G) * ‖a - b‖)
      (𝓝 b) (𝓝 0) := by
    have : Continuous fun a : E => (1 + ‖a - b‖) ^ k *
      (SchwartzMap.seminorm ℂ k (m + 1) G + SchwartzMap.seminorm ℂ 0 (m + 1) G) * ‖a - b‖ := by
      fun_prop
    simpa using this.tendsto b
  filter_upwards [h1.eventually (gt_mem_nhds hε)] with a ha
  refine lt_of_le_of_lt ?_ ha
  have h2 : SchwartzMap.compSubConstCLM ℂ a F = SchwartzMap.compSubConstCLM ℂ (a - b) G := by
    ext x
    simp only [G, SchwartzMap.compSubConstCLM_apply]
    congr 1
    abel
  change SchwartzMap.seminorm ℂ k m (SchwartzMap.compSubConstCLM ℂ a F - G) ≤ _
  rw [h2]
  exact tr_small G k m (a - b)

/-- A tempered distribution grows at most like a power under translations. -/
lemma dist_growth (Λ : 𝓢(E, ℂ) →L[ℂ] ℂ) : ∃ (K : ℕ) (q : Seminorm ℂ 𝓢(E, ℂ)), Continuous q ∧
    ∀ v F, ‖Λ (SchwartzMap.compSubConstCLM ℂ v F)‖ ≤ (1 + ‖v‖) ^ K * q F := by
  obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ E ℂ)
    ((normSeminorm ℂ ℂ).comp Λ.toLinearMap) (continuous_norm.comp Λ.continuous)
  let q : Seminorm ℂ 𝓢(E, ℂ) := C • ∑ i ∈ s,
    (SchwartzMap.seminorm ℂ i.1 i.2 + SchwartzMap.seminorm ℂ 0 i.2)
  have hq : ∀ F, q F = C * ∑ i ∈ s,
      (SchwartzMap.seminorm ℂ i.1 i.2 F + SchwartzMap.seminorm ℂ 0 i.2 F) := by
    intro F
    have h1 : ∀ r : Finset (ℕ × ℕ), (∑ i ∈ r, (SchwartzMap.seminorm ℂ i.1 i.2 +
        SchwartzMap.seminorm ℂ 0 i.2) : Seminorm ℂ 𝓢(E, ℂ)) F =
        ∑ i ∈ r, (SchwartzMap.seminorm ℂ i.1 i.2 F + SchwartzMap.seminorm ℂ 0 i.2 F) := by
      intro r
      induction r using Finset.induction_on with
      | empty => simp
      | insert i r hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; rfl
    rw [← h1]
    rfl
  refine ⟨s.sup Prod.fst, q, ?_, fun v F => ?_⟩
  · have : (⇑q : 𝓢(E, ℂ) → ℝ) = fun F => C * ∑ i ∈ s,
      (SchwartzMap.seminorm ℂ i.1 i.2 F + SchwartzMap.seminorm ℂ 0 i.2 F) := funext hq
    rw [this]
    refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
    exact ((schwartz_withSeminorms ℂ E ℂ).continuous_seminorm (i.1, i.2)).add
      ((schwartz_withSeminorms ℂ E ℂ).continuous_seminorm (0, i.2))
  · refine (hC _).trans ?_
    rw [hq, ← mul_assoc, mul_comm _ (C : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ C.2
    refine Seminorm.finset_sup_apply_le (by positivity) fun i hi => ?_
    refine (tr_semi F i.1 i.2 v).trans ?_
    refine mul_le_mul (pow_le_pow_right₀ (by linarith [norm_nonneg v]) (Finset.le_sup hi)) ?_
      (by positivity) (by positivity)
    exact Finset.single_le_sum (f := fun i : ℕ × ℕ => SchwartzMap.seminorm ℂ i.1 i.2 F +
      SchwartzMap.seminorm ℂ 0 i.2 F) (fun _ _ => by positivity) hi

end Translate

end YMCons
end
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace YMCons

open SchwartzMap
section Mollify
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma iter_cont (F : 𝓢(E, ℂ)) (m : ℕ) : Continuous (iteratedFDeriv ℝ m F) :=
  (F.smooth ⊤).continuous_iteratedFDeriv (by exact_mod_cast le_top)

lemma iter_diff (F : 𝓢(E, ℂ)) (m : ℕ) : Differentiable ℝ (iteratedFDeriv ℝ m F) :=
  (F.smooth ⊤).differentiable_iteratedFDeriv (by exact_mod_cast ENat.coe_lt_top m)

lemma iter_le (F : 𝓢(E, ℂ)) (m : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ m F x‖ ≤ SchwartzMap.seminorm ℂ 0 m F := by
  simpa using SchwartzMap.le_seminorm ℂ 0 m F x

/-- Bounded continuous functions with values in the `m`-th derivatives. -/
def Jet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) : Type _ :=
  BoundedContinuousFunction E (E [×m]→L[ℝ] ℂ)

instance (m : ℕ) : NormedAddCommGroup (Jet E m) :=
  inferInstanceAs (NormedAddCommGroup (BoundedContinuousFunction E (E [×m]→L[ℝ] ℂ)))

instance (m : ℕ) : NormedSpace ℂ (Jet E m) :=
  inferInstanceAs (NormedSpace ℂ (BoundedContinuousFunction E (E [×m]→L[ℝ] ℂ)))

instance (m : ℕ) : CompleteSpace (Jet E m) :=
  inferInstanceAs (CompleteSpace (BoundedContinuousFunction E (E [×m]→L[ℝ] ℂ)))

/-- Evaluation at a point. -/
def Jet.ev (m : ℕ) (x : E) : Jet E m →L[ℂ] (E [×m]→L[ℝ] ℂ) :=
  BoundedContinuousFunction.evalCLM ℂ x

lemma Jet.ext {m : ℕ} {f g : Jet E m} (h : ∀ x, Jet.ev m x f = Jet.ev m x g) : f = g :=
  BoundedContinuousFunction.ext h

lemma Jet.le {m : ℕ} {f : Jet E m} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖Jet.ev m x f‖ ≤ C) : ‖f‖ ≤ C :=
  (BoundedContinuousFunction.norm_le (f := f) hC).2 h

lemma Jet.ev_le {m : ℕ} (f : Jet E m) (x : E) : ‖Jet.ev m x f‖ ≤ ‖f‖ :=
  BoundedContinuousFunction.norm_coe_le_norm f x

lemma smul_meas {X V : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : X → ℂ} {g : X → V} (hf : Continuous f) (hg : Continuous g) :
    AEStronglyMeasurable (fun x => f x • g x) μ :=
  (hf.smul hg).aestronglyMeasurable

lemma iso_int {X A B : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] (L : A ≃ₗᵢ[ℝ] B) (f : X → A) :
    L (∫ v, f v ∂μ) = ∫ v, L (f v) ∂μ :=
  (L.toContinuousLinearEquiv.integral_comp_comm f).symm

/-- A weighted derivative of a test as a bounded continuous function. -/
def jet (k m : ℕ) : 𝓢(E, ℂ) →ₗ[ℂ] Jet E m where
  toFun F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => ‖x‖ ^ k • iteratedFDeriv ℝ m F x)
    ((continuous_norm.pow k).smul (iter_cont F m)) (SchwartzMap.seminorm ℂ k m F) (fun x => by
      rw [norm_smul, norm_pow, norm_norm]
      exact SchwartzMap.le_seminorm ℂ k m F x)
  map_add' F G := by
    refine Jet.ext fun x => ?_
    change ‖x‖ ^ k • iteratedFDeriv ℝ m (⇑F + ⇑G) x = ‖x‖ ^ k • iteratedFDeriv ℝ m F x +
      ‖x‖ ^ k • iteratedFDeriv ℝ m G x
    rw [iteratedFDeriv_add_apply (F.smooth m).contDiffAt (G.smooth m).contDiffAt, smul_add]
  map_smul' c F := by
    refine Jet.ext fun x => ?_
    change ‖x‖ ^ k • iteratedFDeriv ℝ m (c • ⇑F) x = c • (‖x‖ ^ k • iteratedFDeriv ℝ m F x)
    rw [iteratedFDeriv_const_smul_apply (F.smooth m).contDiffAt, smul_comm]

lemma jet_apply (k m : ℕ) (F : 𝓢(E, ℂ)) (x : E) :
    Jet.ev m x (jet k m F) = ‖x‖ ^ k • iteratedFDeriv ℝ m F x := rfl

lemma jet_le (k m : ℕ) (F : 𝓢(E, ℂ)) : ‖jet k m F‖ ≤ SchwartzMap.seminorm ℂ k m F :=
  Jet.le (apply_nonneg _ _) fun x => by
    rw [jet_apply, norm_smul, norm_pow, norm_norm]
    exact SchwartzMap.le_seminorm ℂ k m F x

lemma le_jet (k m : ℕ) (F : 𝓢(E, ℂ)) : SchwartzMap.seminorm ℂ k m F ≤ ‖jet k m F‖ :=
  SchwartzMap.seminorm_le_bound ℂ k m F (norm_nonneg _) fun x => by
    have := Jet.ev_le (jet k m F) x
    rwa [jet_apply, norm_smul, norm_pow, norm_norm] at this

lemma jet_cont (k m : ℕ) (F : 𝓢(E, ℂ)) :
    Continuous fun v : E => jet k m (SchwartzMap.compSubConstCLM ℂ v F) := by
  refine continuous_iff_continuousAt.2 fun b => ?_
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h1 : Continuous fun v : E => SchwartzMap.seminorm ℂ k m
      (SchwartzMap.compSubConstCLM ℂ v F - SchwartzMap.compSubConstCLM ℂ b F) :=
    ((schwartz_withSeminorms ℂ E ℂ).continuous_seminorm (k, m)).comp
      ((tr_cont F).sub continuous_const)
  have h2 := h1.tendsto b
  simp only [sub_self, map_zero] at h2
  refine squeeze_zero (fun _ => norm_nonneg _) (fun v => ?_) h2
  rw [← map_sub]
  exact jet_le k m _

variable [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [SecondCountableTopology E]
  [(volume : Measure E).IsAddHaarMeasure]

lemma conv_int (f g : 𝓢(E, ℂ)) (m : ℕ) (x : E) :
    Integrable fun v => f v • iteratedFDeriv ℝ m g (x - v) := by
  refine (f.integrable.norm.mul_const (SchwartzMap.seminorm ℂ 0 m g)).mono'
    (f.continuous.smul ((iter_cont g m).comp
      (continuous_const.sub continuous_id))).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (iter_le g m _) (norm_nonneg _)

/-- The derivatives of a convolution fall on the second factor. -/
lemma conv_deriv (f g : 𝓢(E, ℂ)) (m : ℕ) :
    iteratedFDeriv ℝ m (fun x => ∫ v, f v * g (x - v)) =
      fun x => ∫ v, f v • iteratedFDeriv ℝ m g (x - v) := by
  induction m with
  | zero =>
    funext x
    rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    let L := (continuousMultilinearCurryFin0 ℝ E ℂ).symm
    change L _ = ∫ v, f v • L (g (x - v))
    refine (iso_int L fun v => f v * g (x - v)).trans (integral_congr_ae (Eventually.of_forall fun v => ?_))
    ext w
    rfl
  | succ m ih =>
    funext x
    have hd : HasFDerivAt (fun x => ∫ v, f v • iteratedFDeriv ℝ m g (x - v))
        (∫ v, f v • fderiv ℝ (iteratedFDeriv ℝ m g) (x - v)) x := by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (s := univ)
        (F' := fun x v => f v • fderiv ℝ (iteratedFDeriv ℝ m g) (x - v))
        (bound := fun v => ‖f v‖ * SchwartzMap.seminorm ℂ 0 (m + 1) g) univ_mem
        (Eventually.of_forall fun y => (conv_int f g m y).aestronglyMeasurable) (conv_int f g m x)
        ?_ (Eventually.of_forall fun v y _ => ?_) (f.integrable.norm.mul_const _)
        (Eventually.of_forall fun v y _ => ?_)
      · have h1 : Continuous (fderiv ℝ (iteratedFDeriv ℝ m g)) := by
          rw [fderiv_iteratedFDeriv]
          exact (LinearIsometryEquiv.continuous _).comp (iter_cont g (m + 1))
        exact smul_meas f.continuous (h1.comp (continuous_const.sub continuous_id))
      · rw [norm_smul, norm_fderiv_iteratedFDeriv]
        exact mul_le_mul_of_nonneg_left (iter_le g (m + 1) _) (norm_nonneg _)
      · have h1 := (iter_diff g m (y - v)).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const v)
        exact h1.const_smul (f v)
    rw [iteratedFDeriv_succ_eq_comp_left, ih, Function.comp_apply, hd.fderiv]
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) ℂ).symm
    change L _ = ∫ v, f v • L (fderiv ℝ (iteratedFDeriv ℝ m g) (x - v))
    refine (iso_int L fun v => f v • fderiv ℝ (iteratedFDeriv ℝ m g) (x - v)).trans
      (integral_congr_ae (Eventually.of_forall fun v => ?_))
    ext w
    rfl

lemma conv_symm (f g : 𝓢(E, ℂ)) (m : ℕ) (x : E) :
    ∫ v, f v • iteratedFDeriv ℝ m g (x - v) = ∫ v, g v • iteratedFDeriv ℝ m f (x - v) := by
  have h : (fun x => ∫ v, f v * g (x - v)) = fun x => ∫ v, g v * f (x - v) := by
    funext x
    rw [← integral_sub_left_eq_self (fun v => f v * g (x - v)) volume x]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only
    rw [sub_sub_cancel, mul_comm]
  have h1 := congrFun (conv_deriv f g m) x
  rw [h, conv_deriv g f m] at h1
  exact h1.symm

lemma poly_int (f : 𝓢(E, ℂ)) (K : ℕ) : Integrable fun v => ‖f v‖ * (1 + ‖v‖) ^ K := by
  have h1 := (f.integrable.norm.const_mul ((1 + 1) ^ K)).add
    ((f.integrable_pow_mul volume K).const_mul ((1 + 1) ^ K))
  have hf := f.continuous
  refine h1.mono' (by fun_prop : Continuous fun v => ‖f v‖ * (1 + ‖v‖) ^ K).aestronglyMeasurable
    (Eventually.of_forall fun a => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h2 := split_pow (norm_nonneg a) zero_le_one K
  rw [add_comm ‖a‖ 1] at h2
  have h4 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (f a))
  simp only [Pi.add_apply]
  linarith

lemma jet_int (F φ : 𝓢(E, ℂ)) (k m : ℕ) :
    Integrable fun v => F v • jet k m (SchwartzMap.compSubConstCLM ℂ v φ) := by
  refine ((poly_int F k).mul_const (SchwartzMap.seminorm ℂ k m φ +
    SchwartzMap.seminorm ℂ 0 m φ)).mono'
    (F.continuous.smul (jet_cont k m φ)).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  rw [norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((jet_le k m _).trans (tr_semi φ k m v)) (norm_nonneg _)

/-- Averaging the translates of a narrow bump with weight `F` gives nearly `F`. -/
lemma jet_near (F φ : 𝓢(E, ℂ)) (k m : ℕ) {η : ℝ} (hη : 0 ≤ η) (h1 : ∫ v, φ v = 1)
    (h2 : ∫ v, ‖φ v‖ = 1) (h3 : ∀ v, φ v ≠ 0 →
      SchwartzMap.seminorm ℂ k m (SchwartzMap.compSubConstCLM ℂ v F - F) ≤ η) :
    ‖(∫ v, F v • jet k m (SchwartzMap.compSubConstCLM ℂ v φ)) - jet k m F‖ ≤ η := by
  refine Jet.le hη fun x => ?_
  have e1 : Jet.ev m x (∫ v, F v • jet k m (SchwartzMap.compSubConstCLM ℂ v φ)) =
      ‖x‖ ^ k • ∫ v, φ v • iteratedFDeriv ℝ m F (x - v) := by
    have h4 := (Jet.ev m x).integral_comp_comm (jet_int F φ k m)
    refine h4.symm.trans ?_
    rw [← conv_symm F φ m x, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    change F v • (‖x‖ ^ k • iteratedFDeriv ℝ m (⇑(SchwartzMap.compSubConstCLM ℂ v φ)) x) = _
    rw [tr_iter, smul_comm]
  have e2 : iteratedFDeriv ℝ m F x = ∫ v, φ v • iteratedFDeriv ℝ m F x := by
    rw [integral_smul_const, h1, one_smul]
  rw [map_sub, e1, jet_apply]
  refine (congrArg norm (smul_sub (‖x‖ ^ k) (∫ v, φ v • iteratedFDeriv ℝ m F (x - v))
    (iteratedFDeriv ℝ m F x)).symm).trans_le ?_
  conv_lhs => rw [e2]
  rw [← integral_sub (conv_int φ F m x) (φ.integrable.smul_const _), ← integral_smul]
  have h5 : η = ∫ v, ‖φ v‖ * η := by rw [integral_mul_const, h2, one_mul]
  rw [h5]
  refine norm_integral_le_of_norm_le (φ.integrable.norm.mul_const η)
    (Eventually.of_forall fun v => ?_)
  by_cases hv : φ v = 0
  · simp [hv]
  rw [← smul_sub, smul_comm, norm_smul]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (h3 v hv)) (norm_nonneg _)
  have h6 := SchwartzMap.le_seminorm ℂ k m (SchwartzMap.compSubConstCLM ℂ v F - F) x
  have h7 : iteratedFDeriv ℝ m (⇑(SchwartzMap.compSubConstCLM ℂ v F - F)) x =
      iteratedFDeriv ℝ m F (x - v) - iteratedFDeriv ℝ m F x := by
    have h8 : (⇑(SchwartzMap.compSubConstCLM ℂ v F - F) : E → ℂ) =
        ⇑(SchwartzMap.compSubConstCLM ℂ v F) - ⇑F := rfl
    rw [h8, iteratedFDeriv_sub_apply ((SchwartzMap.compSubConstCLM ℂ v F).smooth m).contDiffAt
      (F.smooth m).contDiffAt, tr_iter]
  rw [h7] at h6
  rwa [norm_smul, norm_pow, norm_norm]

/-- A space of tests with arbitrarily narrow bumps and all their translates is dense. -/
theorem mollify (D : Submodule ℂ 𝓢(E, ℂ)) (hD : ∀ δ > 0, ∃ φ : 𝓢(E, ℂ), ∫ v, φ v = 1 ∧
    ∫ v, ‖φ v‖ = 1 ∧ (∀ v, φ v ≠ 0 → ‖v‖ < δ) ∧ ∀ v, SchwartzMap.compSubConstCLM ℂ v φ ∈ D) :
    Dense (D : Set 𝓢(E, ℂ)) := by
  intro F
  refine mem_closure_iff_nhds.2 fun U hU => ?_
  obtain ⟨s, r, hr, hs⟩ := ((schwartz_withSeminorms ℂ E ℂ).mem_nhds_iff F U).1 hU
  have h1 : ∀ᶠ v in 𝓝 (0 : E), ∀ i ∈ s,
      SchwartzMap.seminorm ℂ i.1 i.2 (SchwartzMap.compSubConstCLM ℂ v F - F) < r / 4 := by
    refine (Finset.eventually_all s).2 fun i _ => ?_
    have h2 : Continuous fun v : E => SchwartzMap.seminorm ℂ i.1 i.2
        (SchwartzMap.compSubConstCLM ℂ v F - F) :=
      ((schwartz_withSeminorms ℂ E ℂ).continuous_seminorm i).comp
        ((tr_cont F).sub continuous_const)
    have h3 := h2.tendsto 0
    rw [SchwartzMap.compSubConstCLM_zero] at h3
    simp only [ContinuousLinearMap.id_apply, sub_self, map_zero] at h3
    exact h3.eventually (gt_mem_nhds (by positivity))
  obtain ⟨δ, hδ, hδ1⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨φ, hφ1, hφ2, hφ3, hφ4⟩ := hD δ hδ
  let W := ∀ i : s, Jet E i.1.2
  let J : 𝓢(E, ℂ) →ₗ[ℂ] W := LinearMap.pi fun i : s => jet i.1.1 i.1.2
  let K : Submodule ℂ W := (D.map J).topologicalClosure
  have hK : IsClosed (K : Set W) := Submodule.isClosed_topologicalClosure _
  have hi : Integrable fun v => F v • J (SchwartzMap.compSubConstCLM ℂ v φ) :=
    Integrable.of_eval fun i => jet_int F φ i.1.1 i.1.2
  let I : W := ∫ v, F v • J (SchwartzMap.compSubConstCLM ℂ v φ)
  have hI : I ∈ K := by
    have h2 := K.mkQL.integral_comp_comm hi
    have h3 : ∀ v, K.mkQL (F v • J (SchwartzMap.compSubConstCLM ℂ v φ)) = 0 := fun v =>
      (Submodule.Quotient.mk_eq_zero K).2 (K.smul_mem _ (Submodule.le_topologicalClosure _
        (Submodule.mem_map_of_mem (hφ4 v))))
    simp only [h3, integral_zero] at h2
    exact (Submodule.Quotient.mk_eq_zero K).1 h2.symm
  obtain ⟨w, hw, hw1⟩ := Metric.mem_closure_iff.1 hI (r / 4) (by positivity)
  obtain ⟨G, hG, rfl⟩ := hw
  refine ⟨G, hs ?_, hG⟩
  rw [Seminorm.mem_ball]
  refine Seminorm.finset_sup_apply_lt hr fun i hi' => ?_
  change SchwartzMap.seminorm ℂ i.1 i.2 (G - F) < r
  refine (le_jet i.1 i.2 _).trans_lt ?_
  have h4 : ‖I ⟨i, hi'⟩ - jet i.1 i.2 F‖ ≤ r / 4 := by
    have h5 : I ⟨i, hi'⟩ = ∫ v, F v • jet i.1 i.2 (SchwartzMap.compSubConstCLM ℂ v φ) :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun i : s =>
        Jet E i.1.2) ⟨i, hi'⟩).integral_comp_comm hi).symm
    rw [h5]
    refine jet_near F φ i.1 i.2 (by positivity) hφ1 hφ2 fun v hv => (hδ1 ?_ i hi').le
    rw [dist_zero_right]
    exact hφ3 v hv
  have h6 : ‖I ⟨i, hi'⟩ - jet i.1 i.2 G‖ < r / 4 := by
    rw [dist_eq_norm] at hw1
    exact (norm_le_pi_norm (I - J G) ⟨i, hi'⟩).trans_lt hw1
  have h7 : jet i.1 i.2 (G - F) = (I ⟨i, hi'⟩ - jet i.1 i.2 F) - (I ⟨i, hi'⟩ - jet i.1 i.2 G) := by
    rw [map_sub]; abel
  rw [h7]
  exact (norm_sub_le _ _).trans_lt (by linarith)

end Mollify

end YMCons
end
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace YMCons

open SchwartzMap
section Products
lemma tensor_smooth {N : ℕ} (t : Fin N → YangMills.TestFunction) :
    ContDiff ℝ ∞ (Hierarchy.tensorTest t) := by
  unfold Hierarchy.tensorTest
  refine contDiff_prod fun i _ => ?_
  exact ((t i).smooth ⊤).comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N => Spacetime) i).contDiff

lemma tensor_compact {N : ℕ} {t : Fin N → YangMills.TestFunction}
    (ht : ∀ i, HasCompactSupport (t i : Spacetime → ℂ)) :
    HasCompactSupport (Hierarchy.tensorTest t) := by
  have h1 : IsCompact (univ.pi fun i => tsupport (t i : Spacetime → ℂ)) :=
    isCompact_univ_pi fun i => ht i
  refine HasCompactSupport.intro (h1.image
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin N => Spacetime).symm.continuous) fun x hx => ?_
  by_contra h
  refine hx ⟨x.ofLp, fun i _ => subset_tsupport _ ?_, rfl⟩
  exact fun h0 => h (Finset.prod_eq_zero (Finset.mem_univ i) h0)

lemma tensor_tr {n : ℕ} (v : Points n) (f : Fin n → YangMills.TestFunction) (x : Points n) :
    Hierarchy.tensorTest f (x - v) =
      Hierarchy.tensorTest (fun i => SchwartzMap.compSubConstCLM ℂ (v.ofLp i) (f i)) x := rfl

/-- A narrow product bump of integral one. -/
lemma bump (n : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ (φ : 𝓢(Points n, ℂ)) (c : ℂ)
    (f : Fin n → YangMills.TestFunction), (∀ x, φ x = c * Hierarchy.tensorTest f x) ∧
    ∫ v, φ v = 1 ∧ ∫ v, ‖φ v‖ = 1 ∧ ∀ v, φ v ≠ 0 → ‖v‖ < δ := by
  have he : 0 < δ / (n + 1) := by positivity
  let b : ContDiffBump (0 : Spacetime) := ⟨δ / (n + 1) / 2, δ / (n + 1), by positivity, by linarith⟩
  have hbs : HasCompactSupport fun x => (b x : ℂ) := b.hasCompactSupport.comp_left Complex.ofReal_zero
  let f0 : YangMills.TestFunction :=
    hbs.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  let f : Fin n → YangMills.TestFunction := fun _ => f0
  have hf0 : ∀ x, f0 x = (b x : ℂ) := fun _ => rfl
  let ρ : Points n → ℝ := fun x => ∏ i, b (x.ofLp i)
  have hρ : ∀ x, Hierarchy.tensorTest f x = (ρ x : ℂ) := by
    intro x
    simp only [ρ, Complex.ofReal_prod]
    rfl
  have hc : HasCompactSupport (Hierarchy.tensorTest f) := tensor_compact fun _ => hbs
  have hρ0 : ∀ x, 0 ≤ ρ x := fun x => Finset.prod_nonneg fun i _ => b.nonneg
  have hρe : ρ = fun x => (Hierarchy.tensorTest f x).re := by
    funext x; rw [hρ, Complex.ofReal_re]
  have hρc : Continuous ρ := by
    rw [hρe]; exact Complex.continuous_re.comp (tensor_smooth f).continuous
  have hρs : HasCompactSupport ρ := by
    rw [hρe]; exact hc.comp_left Complex.zero_re
  have hpos : 0 < ∫ x, ρ x := by
    refine hρc.integral_pos_of_hasCompactSupport_nonneg_nonzero hρs hρ0 (x := 0) ?_
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    change b (0 : Spacetime) ≠ 0
    exact (b.pos_of_mem_ball (mem_ball_self b.rOut_pos)).ne'
  let ψ : 𝓢(Points n, ℂ) := hc.toSchwartzMap (tensor_smooth f)
  have hψ : ∀ x, ψ x = (ρ x : ℂ) := hρ
  let c : ℝ := (∫ x, ρ x)⁻¹
  have hc0 : 0 < c := inv_pos.2 hpos
  refine ⟨(c : ℂ) • ψ, c, f, fun x => rfl, ?_, ?_, fun v hv => ?_⟩
  · have h1 : ∀ v, ((c : ℂ) • ψ) v = ((c * ρ v : ℝ) : ℂ) := fun v => by
      rw [SchwartzMap.smul_apply, hψ, smul_eq_mul, Complex.ofReal_mul]
    simp only [h1]
    rw [integral_complex_ofReal, integral_const_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
  · have h1 : ∀ v, ‖((c : ℂ) • ψ) v‖ = c * ρ v := fun v => by
      rw [SchwartzMap.smul_apply, hψ, smul_eq_mul, ← Complex.ofReal_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg hc0.le (hρ0 v))]
    simp only [h1]
    rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']
  · have h1 : ρ v ≠ 0 := fun h => hv (by rw [SchwartzMap.smul_apply, hψ, h]; simp)
    have h2 : ∀ i, ‖v.ofLp i‖ ≤ δ / (n + 1) := by
      intro i
      have h3 : b (v.ofLp i) ≠ 0 := Finset.prod_ne_zero_iff.1 h1 i (Finset.mem_univ i)
      have h4 : v.ofLp i ∈ Function.support b := h3
      rw [b.support_eq, mem_ball_zero_iff] at h4
      exact h4.le
    have h5 : v = ∑ i, PiLp.single 2 i (v.ofLp i) := by
      ext j : 1
      simp [PiLp.single_apply]
    have h6 : ‖v‖ ≤ n * (δ / (n + 1)) := by
      rw [h5]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (δ / (n + 1)) fun i _ => ?_).trans ?_)
      · rw [PiLp.norm_single]; exact h2 i
      · simp
    refine h6.trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith

theorem products_dense (n : ℕ) : Dense (Submodule.span ℂ {F : 𝓢(Points n, ℂ) |
    ∃ f : Fin n → YangMills.TestFunction, ∀ x, F x = Hierarchy.tensorTest f x} :
      Set 𝓢(Points n, ℂ)) := by
  refine mollify _ fun δ hδ => ?_
  obtain ⟨φ, c, f, h1, h2, h3, h4⟩ := bump n hδ
  refine ⟨φ, h2, h3, h4, fun v => ?_⟩
  by_cases hc : c = 0
  · exfalso
    have : ∀ x, φ x = 0 := fun x => by rw [h1, hc, zero_mul]
    simp [this] at h2
  have h5 : c⁻¹ • SchwartzMap.compSubConstCLM ℂ v φ ∈ {F : 𝓢(Points n, ℂ) |
      ∃ f : Fin n → YangMills.TestFunction, ∀ x, F x = Hierarchy.tensorTest f x} := by
    refine ⟨fun i => SchwartzMap.compSubConstCLM ℂ (v.ofLp i) (f i), fun x => ?_⟩
    rw [← tensor_tr, SchwartzMap.smul_apply, SchwartzMap.compSubConstCLM_apply, h1, smul_eq_mul,
      inv_mul_cancel_left₀ hc]
  have h6 := Submodule.smul_mem _ c (Submodule.subset_span (R := ℂ) h5)
  rwa [smul_inv_smul₀ hc] at h6

end Products

end YMCons
end
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal SchwartzMap ContDiff
noncomputable section
/-! A square integrable function orthogonal to all products of test functions is zero. -/
namespace OMA.YMFree
variable {ν : Measure E}

lemma sup_cont {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (s : Finset (ℕ × ℕ)) :
    Continuous fun F : 𝓢(V, ℂ) => s.sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2) F :=
  Finset.sup_induction (p := fun q : Seminorm ℂ 𝓢(V, ℂ) => Continuous q) continuous_const
    (fun a ha b hb => by rw [Seminorm.coe_sup]; exact ha.sup hb)
    (fun m _ => (schwartz_withSeminorms ℂ V ℂ).continuous_seminorm m)

lemma W_le {n : ℕ} (x : Fin n → E) : W x ≤ (n+1) * (1 + ‖(WithLp.toLp 2 x : Points n)‖) := by
  have h : ∀ i, time (x i) ≤ ‖(WithLp.toLp 2 x : Points n)‖ := fun i =>
    (le_abs_self _).trans ((PiLp.norm_apply_le (x i) timeAxis).trans (PiLp.norm_apply_le (WithLp.toLp 2 x : Points n) i))
  have h1 : ∑ i, time (x i) ≤ n * ‖(WithLp.toLp 2 x : Points n)‖ := by
    calc _ ≤ ∑ _i : Fin n, ‖(WithLp.toLp 2 x : Points n)‖ := Finset.sum_le_sum fun i _ => h i
      _ = _ := by simp
  unfold W; nlinarith [norm_nonneg (WithLp.toLp 2 x : Points n), (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

/-- A bound for test functions of many variables on the cone. -/
lemma test_bd {n : ℕ} (k : ℕ) (F : 𝓢(Points n, ℂ)) {x : Fin n → E} (hx : Cn x) :
    ‖F (WithLp.toLp 2 x)‖ ≤ ((n+1) ^ k * (2 ^ k * (Finset.Iic (k, 0)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2) F)) * (W x ^ k)⁻¹ := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, 0)) le_rfl le_rfl F (WithLp.toLp 2 x)
  rw [norm_iteratedFDeriv_zero] at h
  have hW := W_one hx
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc _ ≤ ‖F (WithLp.toLp 2 x)‖ * ((n+1) * (1 + ‖(WithLp.toLp 2 x : Points n)‖)) ^ k := by gcongr; exact W_le x
    _ = (n+1)^k * ((1 + ‖(WithLp.toLp 2 x : Points n)‖) ^ k * ‖F (WithLp.toLp 2 x)‖) := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr

lemma W_mem (hν : Good ν) (n : ℕ) : MemLp (fun x : Fin n → E => (W x ^ (10 * n))⁻¹) 2 (Measure.pi fun _ => ν) := by
  have hm : Measurable fun x : Fin n → E => (W x ^ (10 * n))⁻¹ := ((W_meas n).pow_const _).inv
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  refine (W_int hν le_rfl).mono' (hm.norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [cn_ae hν n] with x hx
  have hW := W_one hx
  have h1 : (W x ^ (10 * n))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hW)
  have h0 : 0 ≤ (W x ^ (10 * n))⁻¹ := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg h0]; nlinarith

theorem ortho (hν : Good ν) {n : ℕ} {v : (Fin n → E) → ℂ} (hv : MemLp v 2 (Measure.pi fun _ : Fin n => ν))
    (h : ∀ f : Fin n → YangMills.TestFunction, ∫ x, (∏ i, f i (x i)) * v x ∂(Measure.pi fun _ : Fin n => ν) = 0) :
    v =ᵐ[Measure.pi fun _ : Fin n => ν] 0 := by
  haveI := hν.sf
  let μ := Measure.pi fun _ : Fin n => ν
  let G : (Fin n → E) → ℝ := fun x => (W x ^ (10 * n))⁻¹ * ‖v x‖
  have hG : Integrable G μ := (W_mem hν n).integrable_mul hv.norm
  have hFm : ∀ F : 𝓢(Points n, ℂ), Measurable fun x : Fin n → E => F (WithLp.toLp 2 x) := fun F =>
    F.continuous.measurable.comp (WithLp.measurable_toLp 2 _)
  let p : 𝓢(Points n, ℂ) → ℝ := fun F => (n+1) ^ (10*n) * (2 ^ (10*n) * (Finset.Iic (10*n, 0)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2) F)
  have hb : ∀ F : 𝓢(Points n, ℂ), ∀ᵐ x ∂μ, ‖F (WithLp.toLp 2 x) * v x‖ ≤ p F * G x := fun F => by
    filter_upwards [cn_ae hν n] with x hx
    rw [norm_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (test_bd (10*n) F hx) (norm_nonneg _)
  have hi : ∀ F : 𝓢(Points n, ℂ), Integrable (fun x => F (WithLp.toLp 2 x) * v x) μ := fun F =>
    (hG.const_mul _).mono' ((hFm F).aestronglyMeasurable.mul hv.1) (hb F)
  let T : 𝓢(Points n, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun F => ∫ x, F (WithLp.toLp 2 x) * v x ∂μ
      map_add' := fun F K => by rw [← integral_add (hi F) (hi K)]; exact integral_congr_ae (Eventually.of_forall fun x => add_mul _ _ _)
      map_smul' := fun c F => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun x => mul_assoc _ _ _) }
  have hTb : ∀ F, ‖T F‖ ≤ p F * ∫ x, G x ∂μ := fun F => by
    rw [← integral_const_mul]; exact norm_integral_le_of_norm_le (hG.const_mul _) (hb F)
  have hTc : Continuous T := by
    refine continuous_of_tendsto_nhds_zero T.toAddMonoidHom ?_
    have hpc : Continuous fun F => p F * ∫ x, G x ∂μ := by
      have : Continuous fun F : 𝓢(Points n, ℂ) => (Finset.Iic (10*n, 0)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2) F :=
        sup_cont _
      fun_prop
    have h0 := hpc.tendsto 0
    simp only [p, map_zero, mul_zero, zero_mul] at h0
    exact squeeze_zero_norm hTb h0
  have hT0 : ∀ F, T F = 0 := by
    have hz : IsClosed {F | T F = 0} := isClosed_eq hTc continuous_const
    have hs : (Submodule.span ℂ {F : 𝓢(Points n, ℂ) | ∃ f : Fin n → YangMills.TestFunction, ∀ x, F x = Hierarchy.tensorTest f x} : Set 𝓢(Points n, ℂ)) ⊆ {F | T F = 0} := by
      change _ ≤ LinearMap.ker T
      refine Submodule.span_le.2 ?_
      rintro F ⟨f, hf⟩
      change ∫ x, F (WithLp.toLp 2 x) * v x ∂μ = 0
      rw [← h f]; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      beta_reduce; rw [hf]; rfl
    intro F
    exact hz.closure_subset_iff.2 hs (YMCons.products_dense n F)
  have hloc : LocallyIntegrable v μ := by
    refine (locallyIntegrable_iff).2 fun K hK => ?_
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    have hbd : ∀ᵐ x ∂μ.restrict K, ‖v x‖ ≤ (1 + n * R) ^ (10*n) * G x := by
      filter_upwards [ae_restrict_of_ae (cn_ae hν n), ae_restrict_mem hK.measurableSet] with x hx hxK
      have hW := W_one hx
      have h1 : W x ≤ 1 + n * R := by
        have : ∑ i, time (x i) ≤ ∑ _i : Fin n, R := Finset.sum_le_sum fun i _ =>
          (le_abs_self _).trans ((PiLp.norm_apply_le (x i) timeAxis).trans ((norm_le_pi_norm x i).trans (hR x hxK)))
        unfold W; simpa using this
      have h2 : W x ^ (10*n) ≤ (1 + n*R) ^ (10*n) := pow_le_pow_left₀ (by linarith) h1 _
      calc ‖v x‖ = W x ^ (10*n) * ((W x ^ (10*n))⁻¹ * ‖v x‖) := by rw [mul_inv_cancel_left₀ (by positivity)]
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)
    exact (hG.integrableOn.const_mul _).mono' hv.1.restrict hbd
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g hg hgs => ?_
  let L : Points n ≃L[ℝ] (Fin n → E) := PiLp.continuousLinearEquiv 2 ℝ _
  have hgc : HasCompactSupport fun y : Points n => ((g (L y) : ℝ) : ℂ) :=
    (hgs.comp_homeomorph L.toHomeomorph).comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero
  have hgd : ContDiff ℝ ∞ fun y : Points n => ((g (L y) : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp (hg.comp L.contDiff)
  have := hT0 (hgc.toSchwartzMap hgd)
  change ∫ x, (hgc.toSchwartzMap hgd) (WithLp.toLp 2 x) * v x ∂μ = 0 at this
  rw [← this]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact Complex.real_smul
end OMA.YMFree
end
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal SchwartzMap FourierTransform
noncomputable section
/-! The smeared scalar field. -/
namespace OMA.YMFree
variable {ν : Measure E}

def tau : ℝ := (2 * Real.pi)⁻¹
lemma tau_pos : 0 < tau := by unfold tau; positivity
lemma tau_le : 1 ≤ 7 * tau := by
  unfold tau; rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith [Real.pi_lt_d2]
def hat (s : ℝ) (f : TestFunction) (P : E) : ℂ := (𝓕 f : 𝓢(E, ℂ)) (s • P)
def bnd (k : ℕ) (f : TestFunction) : ℝ := 7 ^ k * (2 ^ k * (Finset.Iic (k, 0)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2) (𝓕 f : 𝓢(E, ℂ)))
lemma bnd_cont (k : ℕ) : Continuous (bnd k) := by
  have h1 : Continuous fun f : TestFunction => (𝓕 f : 𝓢(E, ℂ)) := (SchwartzMap.fourierTransformCLM ℂ : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ)).continuous
  exact continuous_const.mul (continuous_const.mul ((sup_cont _).comp h1))
lemma bnd_zero (k : ℕ) : bnd k 0 = 0 := by
  have : (𝓕 (0 : 𝓢(E, ℂ)) : 𝓢(E, ℂ)) = 0 := map_zero (SchwartzMap.fourierTransformCLM ℂ : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ))
  unfold bnd; rw [this, map_zero]; ring
lemma hat_bd {s : ℝ} (hs : |s| = tau) (f : TestFunction) (k : ℕ) {P : E} (hP : P ∈ forwardCone) : ‖hat s f P‖ * (1 + time P) ^ k ≤ bnd k f := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, 0)) le_rfl le_rfl (𝓕 f : 𝓢(E, ℂ)) (s • P)
  rw [norm_iteratedFDeriv_zero, norm_smul, Real.norm_eq_abs, hs] at h
  have ht := cone_time hP
  have h1 : time P ≤ ‖P‖ := (le_abs_self _).trans (PiLp.norm_apply_le P timeAxis)
  have h2 : 1 + time P ≤ 7 * (1 + tau * ‖P‖) := by nlinarith [tau_le, norm_nonneg P]
  calc _ ≤ ‖hat s f P‖ * (7 * (1 + tau * ‖P‖)) ^ k := by gcongr
    _ = 7 ^ k * ((1 + tau * ‖P‖) ^ k * ‖(𝓕 f : 𝓢(E, ℂ)) (s • P)‖) := by rw [mul_pow, hat]; ring
    _ ≤ _ := by unfold bnd; gcongr
lemma hat_dec {s : ℝ} (hs : |s| = tau) (f : TestFunction) : Dec (hat s f) :=
  ⟨(𝓕 f : 𝓢(E, ℂ)).continuous.measurable.comp (measurable_const_smul s), fun k => ⟨_, fun _ hP => hat_bd hs f k hP⟩⟩
lemma tp : |tau| = tau := abs_of_pos tau_pos
lemma tm : |-tau| = tau := by rw [abs_neg, tp]
lemma hat_conj (s : ℝ) (f : TestFunction) : (fun P => (starRingEnd ℂ) (hat s f P)) = hat (-s) (conjugateTest f) := by
  funext P
  have e : ∀ (g : 𝓢(E, ℂ)) (w : E), (𝓕 g : 𝓢(E, ℂ)) w = ∫ v, Complex.exp (↑(-2 * Real.pi * inner ℝ v w) * Complex.I) • g v := fun g w => by
    rw [SchwartzMap.fourier_coe]; exact Real.fourier_eq' _ _
  unfold hat
  rw [e, e, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  change (starRingEnd ℂ) (Complex.exp _ * f v) = Complex.exp _ * (starRingEnd ℂ) (f v)
  rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, inner_smul_right, inner_smul_right]
  congr 2; push_cast; ring
lemma hat_add (s : ℝ) (f g : TestFunction) (P : E) : hat s (f + g) P = hat s f P + hat s g P := by
  have : (𝓕 (f + g) : 𝓢(E, ℂ)) = 𝓕 f + 𝓕 g := map_add (SchwartzMap.fourierTransformCLM ℂ : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ)) f g
  unfold hat; rw [this]; rfl
lemma hat_smul (s : ℝ) (c : ℂ) (f : TestFunction) (P : E) : hat s (c • f) P = c * hat s f P := by
  have : (𝓕 (c • f) : 𝓢(E, ℂ)) = c • 𝓕 f := map_smul (SchwartzMap.fourierTransformCLM ℂ : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ)) c f
  unfold hat; rw [this]; rfl

/-! ### Linearity in the one-particle function -/
lemma cr_add {f g h : E → ℂ} (hf : Dec f) (hg : Dec g) (hh : Dec h) (e : ∀ P, h P = f P + g P) (ψ : D0) : cr h hh ψ = cr f hf ψ + cr g hg ψ := by
  apply Subtype.ext; funext n; match n with
  | 0 => exact (add_zero _).symm
  | n+1 => funext x; change ∑ i, h (x i) * ψ.1 n (rem i x) = (∑ i, f (x i) * ψ.1 n (rem i x)) + ∑ i, g (x i) * ψ.1 n (rem i x)
           rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by rw [e]; ring
lemma cr_smul {f h : E → ℂ} (hf : Dec f) (hh : Dec h) (c : ℂ) (e : ∀ P, h P = c * f P) (ψ : D0) : cr h hh ψ = c • cr f hf ψ := by
  apply Subtype.ext; funext n; match n with
  | 0 => funext x; exact (mul_zero c).symm
  | n+1 => funext x; change ∑ i, h (x i) * ψ.1 n (rem i x) = c * ∑ i, f (x i) * ψ.1 n (rem i x)
           rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [e]; ring
lemma an_add (hν : Good ν) {f g h : E → ℂ} (hf : Dec f) (hg : Dec g) (hh : Dec h) (e : ∀ P, h P = f P + g P) (ψ : D0) :
    an hν h hh ψ = an hν f hf ψ + an hν g hg ψ := by
  apply Subtype.ext; funext n x
  change (cset n).indicator (anI ν h ψ.1 n) x = (cset n).indicator (anI ν f ψ.1 n) x + (cset n).indicator (anI ν g ψ.1 n) x
  by_cases hx : x ∈ cset n
  · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx]
    refine Eq.trans ?_ (integral_add (an_int hν hf ψ hx) (an_int hν hg ψ hx))
    exact integral_congr_ae (Eventually.of_forall fun y => by beta_reduce; rw [e]; ring)
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, indicator_of_notMem hx, add_zero]
lemma an_smul (hν : Good ν) {f h : E → ℂ} (hf : Dec f) (hh : Dec h) (c : ℂ) (e : ∀ P, h P = c * f P) (ψ : D0) :
    an hν h hh ψ = c • an hν f hf ψ := by
  apply Subtype.ext; funext n x
  change (cset n).indicator (anI ν h ψ.1 n) x = c * (cset n).indicator (anI ν f ψ.1 n) x
  by_cases hx : x ∈ cset n
  · rw [indicator_of_mem hx, indicator_of_mem hx]
    refine Eq.trans ?_ (integral_const_mul c _)
    exact integral_congr_ae (Eventually.of_forall fun y => by beta_reduce; rw [e]; ring)
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]

/-- The smeared field on nice functions. -/
def Fld (hν : Good ν) (f : TestFunction) : D0 →ₗ[ℂ] D0 := cr (hat (-tau) f) (hat_dec tm f) + an hν (hat tau f) (hat_dec tp f)
def FldL (hν : Good ν) : TestFunction →ₗ[ℂ] D0 →ₗ[ℂ] D0 where
  toFun := Fld hν
  map_add' f g := LinearMap.ext fun ψ => by
    change cr _ _ ψ + an hν _ _ ψ = (cr _ _ ψ + an hν _ _ ψ) + (cr _ _ ψ + an hν _ _ ψ)
    rw [cr_add (hat_dec tm f) (hat_dec tm g) (hat_dec tm (f+g)) (hat_add _ f g), an_add hν (hat_dec tp f) (hat_dec tp g) (hat_dec tp (f+g)) (hat_add _ f g)]
    abel
  map_smul' c f := LinearMap.ext fun ψ => by
    change cr _ _ ψ + an hν _ _ ψ = c • (cr _ _ ψ + an hν _ _ ψ)
    rw [cr_smul (hat_dec tm f) (hat_dec tm (c • f)) c (hat_smul _ c f), an_smul hν (hat_dec tp f) (hat_dec tp (c • f)) c (hat_smul _ c f), smul_add]

lemma Fld_adj (hν : Good ν) (f : TestFunction) (φ ψ : D0) :
    inner ℂ (emb hν (Fld hν f φ)) (emb hν ψ) = inner ℂ (emb hν φ) (emb hν (Fld hν (conjugateTest f) ψ)) := by
  have a1 : an hν _ (hat_dec tm f).conj = an hν (hat tau (conjugateTest f)) (hat_dec tp _) := by
    congr 1; rw [hat_conj, neg_neg]
  have c1 : cr _ (hat_dec tp f).conj = cr (hat (-tau) (conjugateTest f)) (hat_dec tm _) := by
    congr 1; rw [hat_conj]
  have a2 : an hν _ (hat_dec tp f).conj.conj = an hν (hat tau f) (hat_dec tp f) := by
    congr 1; funext P; exact Complex.conj_conj _
  change inner ℂ (emb hν (cr _ _ φ + an hν _ _ φ)) _ = inner ℂ _ (emb hν (cr _ _ ψ + an hν _ _ ψ))
  rw [map_add, map_add, inner_add_left, inner_add_right, cr_adj, a1, add_comm]
  congr 1
  rw [← inner_conj_symm, ← a2, ← cr_adj hν (hat_dec tp f).conj ψ φ, inner_conj_symm, c1]

/-! ### Continuity in the test function -/
lemma cont_of_sq {T : TestFunction →ₗ[ℂ] L2 (fock ν)} {b : TestFunction → ℝ} (hb : Continuous b) (h0 : b 0 = 0) (K : ℝ)
    (h : ∀ f, ‖T f‖ ^ 2 ≤ b f ^ 2 * K) : Continuous T := by
  refine continuous_of_tendsto_nhds_zero T.toAddMonoidHom ?_
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 : Tendsto (fun f => Real.sqrt (b f ^ 2 * K)) (𝓝 0) (𝓝 0) := by
    have := (Real.continuous_sqrt.comp ((hb.pow 2).mul_const K)).tendsto 0
    simpa [h0, Function.comp_def] using this
  exact squeeze_zero (fun _ => norm_nonneg _) (fun f => Real.le_sqrt_of_sq_le (h f)) h1

lemma Fld_cont (hν : Good ν) (ψ : D0) : Continuous fun f => emb hν (Fld hν f ψ) := by
  obtain ⟨N, hN⟩ := ψ.2.2.2.1
  obtain ⟨C, hC⟩ := ψ.2.2.2.2 (10 * (N+1)); obtain ⟨D, hD⟩ := ψ.2.2.2.2 (10 * N)
  let T1 : TestFunction →ₗ[ℂ] L2 (fock ν) :=
    { toFun := fun f => emb hν (cr _ (hat_dec tm f) ψ)
      map_add' := fun f g => by rw [cr_add (hat_dec tm f) (hat_dec tm g) (hat_dec tm (f+g)) (hat_add _ f g), map_add]
      map_smul' := fun c f => by rw [cr_smul (hat_dec tm f) (hat_dec tm (c • f)) c (hat_smul _ c f), map_smul]; rfl }
  let T2 : TestFunction →ₗ[ℂ] L2 (fock ν) :=
    { toFun := fun f => emb hν (an hν _ (hat_dec tp f) ψ)
      map_add' := fun f g => by rw [an_add hν (hat_dec tp f) (hat_dec tp g) (hat_dec tp (f+g)) (hat_add _ f g), map_add]
      map_smul' := fun c f => by rw [an_smul hν (hat_dec tp f) (hat_dec tp (c • f)) c (hat_smul _ c f), map_smul]; rfl }
  have h1 : Continuous T1 := cont_of_sq (b := fun f => N * (bnd (10*(N+1)) f * C)) (by have := bnd_cont (10*(N+1)); fun_prop) (by simp [bnd_zero]) (J ν (N+1)) fun f => by
    refine emb_norm hν (cr _ (hat_dec tm f) ψ) (N := N+1) (fun n hn => ?_) (cr_bound (fun _ hP => hat_bd tm f _ hP) hC hN)
    match n with
    | 0 => omega
    | n+1 => funext x; change ∑ i, _ * ψ.1 n (rem i x) = 0; rw [hN n (by omega)]; simp
  have h2 : Continuous T2 := cont_of_sq (b := fun f => bnd 10 f * D * ∫ y, ((1 + time y) ^ 10)⁻¹ ∂ν) (by have := bnd_cont 10; fun_prop) (by simp [bnd_zero]) (J ν N) fun f => by
    refine emb_norm hν (an hν _ (hat_dec tp f) ψ) (N := N) (fun n hn => ?_) (an_bound hν (fun _ hP => hat_bd tp f _ hP) hD)
    funext x
    have : anI ν (hat tau f) ψ.1 n x = 0 := by change ∫ y, _ * ψ.1 (n+1) (ins y x) ∂ν = 0; rw [hN (n+1) (by omega)]; simp
    change (cset n).indicator (anI ν (hat tau f) ψ.1 n) x = 0
    by_cases hx : x ∈ cset n
    · rw [indicator_of_mem hx, this]
    · rw [indicator_of_notMem hx]
  have e : (fun f => emb hν (Fld hν f ψ)) = fun f => T1 f + T2 f := funext fun f => map_add _ _ _
  rw [e]; exact h1.add h2

/-! ### The vacuum and the field system -/
def om0 : Raw
  | 0 => fun _ => 1
  | _+1 => 0
def om : D0 := ⟨om0, fun n => match n with | 0 => measurable_const | _+1 => measurable_const,
  fun n _ _ => match n with | 0 => rfl | _+1 => rfl, ⟨1, fun n hn => match n with | 0 => by omega | _+1 => rfl⟩,
  fun k => ⟨1, fun n x _ => match n with
    | 0 => by simp [om0, W]
    | _+1 => by simp [om0]⟩⟩
lemma om_norm (hν : Good ν) : ‖emb hν om‖ = 1 := by
  have h : inner ℂ (emb hν om) (emb hν om) = (1:ℂ) := by
    rw [emb_inner, tsum_eq_single 0]
    · have : ∀ x : Fin 0 → E, (starRingEnd ℂ) (om.1 0 x) * om.1 0 x = 1 := fun x => by simp [om, om0]
      simp [this, Measure.real]
    · intro n hn; match n with
      | 0 => exact absurd rfl hn
      | n+1 => have : om.1 (n+1) = 0 := rfl
               simp [this]
  have h2 : ((‖emb hν om‖ ^ 2 : ℝ) : ℂ) = 1 := Eq.trans (by rw [inner_self_eq_norm_sq_to_K]; norm_cast) h
  have h3 : ‖emb hν om‖ ^ 2 = 1 := by exact_mod_cast h2
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3

def one : FieldLabels := ⟨ℂ⟩
def fields (hν : Good ν) : PreFields (space (fock ν)) one where
  V := D0
  emb := emb hν
  vac := om
  op := LinearMap.toSpanSingleton ℂ _ (FldL hν)
  adj := fun z : ℂ => (starRingEnd ℂ) z
  adjoint := fun (z : ℂ) f φ ψ => by
    change inner ℂ (emb hν (z • Fld hν f φ)) (emb hν ψ) = inner ℂ (emb hν φ) (emb hν ((starRingEnd ℂ) z • Fld hν (conjugateTest f) ψ))
    rw [map_smul, map_smul, inner_smul_left, inner_smul_right, Fld_adj]
  tempered := fun (z : ℂ) ψ => by
    have : (fun f => emb hν (z • Fld hν f ψ)) = fun f => z • emb hν (Fld hν f ψ) := funext fun f => map_smul _ _ _
    change Continuous fun f => emb hν (z • Fld hν f ψ)
    rw [this]; exact (Fld_cont hν ψ).const_smul z
end OMA.YMFree
end
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal SchwartzMap FourierTransform
noncomputable section
/-! The smeared normal-ordered product as an operator on nice functions. -/
namespace OMA.YMFree
variable {ν : Measure E}

/-! ### The smearing factor on all of momentum space -/
lemma hat_all {s : ℝ} (hs : |s| = tau) (f : TestFunction) (k : ℕ) (P : E) : ‖hat s f P‖ * (1 + ‖P‖) ^ k ≤ bnd k f := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, 0)) le_rfl le_rfl (𝓕 f : 𝓢(E, ℂ)) (s • P)
  rw [norm_iteratedFDeriv_zero, norm_smul, Real.norm_eq_abs, hs] at h
  have h2 : 1 + ‖P‖ ≤ 7 * (1 + tau * ‖P‖) := by nlinarith [tau_le, norm_nonneg P]
  calc _ ≤ ‖hat s f P‖ * (7 * (1 + tau * ‖P‖)) ^ k := by gcongr
    _ = 7 ^ k * ((1 + tau * ‖P‖) ^ k * ‖(𝓕 f : 𝓢(E, ℂ)) (s • P)‖) := by rw [mul_pow, hat]; ring
    _ ≤ _ := by unfold bnd; gcongr
lemma hat_cont (s : ℝ) (f : TestFunction) : Continuous (hat s f) := (𝓕 f : 𝓢(E, ℂ)).continuous.comp (continuous_const_smul s)
lemma bnd_nn (k : ℕ) (f : TestFunction) : 0 ≤ bnd k f := le_trans (by positivity) (hat_all tm f k 0)

def sm {n : ℕ} (x : Fin n → E) : E := ∑ i, x i
lemma sm_meas (n : ℕ) : Measurable (sm : (Fin n → E) → E) := Finset.measurable_sum _ fun i _ => measurable_pi_apply i
lemma sm_W {n : ℕ} {x : Fin n → E} (hx : Cn x) : 1 + ‖sm x‖ ≤ 2 * W x := by
  have h1 : ‖sm x‖ ≤ ∑ i, 2 * time (x i) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => cone_norm (hx i))
  rw [← Finset.mul_sum] at h1; unfold W; linarith
lemma W_sm {n : ℕ} (x : Fin n → E) : W x ≤ 1 + ‖sm x‖ := by
  have h1 : time (sm x) = ∑ i, time (x i) := map_sum (EuclideanSpace.proj timeAxis : Spacetime →L[ℝ] ℝ) _ _
  have h2 : time (sm x) ≤ ‖sm x‖ := (le_abs_self _).trans (PiLp.norm_apply_le (sm x) timeAxis)
  unfold W; linarith

/-- The state with the smearing factor, at final total momentum `v`. -/
def Th (f : TestFunction) (ψ : Raw) (v : E) : Raw := fun n x => hat (-tau) f (v - sm x) * ψ n x
lemma Th_bd {f : TestFunction} {ψ : Raw} {k l : ℕ} {C : ℝ} (hC : RB C (k + l) ψ) (v : E) : RB (2 ^ k * bnd k f * C * ((1 + ‖v‖) ^ k)⁻¹) l (Th f ψ v) := fun n x hx => by
  have h1 := hat_all tm f k (v - sm x); have h2 := hC n x hx
  have hW := W_one hx; have hs := sm_W hx
  have h3 : 1 + ‖v‖ ≤ (1 + ‖v - sm x‖) * (2 * W x) := by
    have : ‖v‖ ≤ ‖v - sm x‖ + ‖sm x‖ := by simpa using norm_add_le (v - sm x) (sm x)
    nlinarith [norm_nonneg (v - sm x), norm_nonneg (sm x)]
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  change ‖_ * _‖ * _ * _ ≤ _
  rw [norm_mul]
  calc _ ≤ ‖hat (-tau) f (v - sm x)‖ * ‖ψ n x‖ * W x ^ l * ((1 + ‖v - sm x‖) * (2 * W x)) ^ k := by gcongr
    _ = 2 ^ k * (‖hat (-tau) f (v - sm x)‖ * (1 + ‖v - sm x‖) ^ k) * (‖ψ n x‖ * W x ^ (k + l)) := by rw [mul_pow, mul_pow, pow_add]; ring
    _ ≤ 2 ^ k * bnd k f * C := mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (by positivity) (mul_nonneg (by positivity) (bnd_nn _ _))
lemma Th_meas (f : TestFunction) {ψ : Raw} (h : ∀ n, Measurable (ψ n)) (n : ℕ) : Measurable fun z : E × (Fin n → E) => Th f ψ z.1 n z.2 :=
  ((hat_cont _ f).measurable.comp (measurable_fst.sub ((sm_meas n).comp measurable_snd))).mul ((h n).comp measurable_snd)

/-- Admissible kernels. -/
structure KG {m : ℕ} (p : Ker m) : Prop where
  meas : Measurable p
  bd : ∃ B M, PB B M p
def Wk (ν : Measure E) {m : ℕ} (p : Ker m) (f : TestFunction) (ψ : Raw) : Raw := fun n => (cset n).indicator fun x => Nk ν m p (Th f ψ (sm x)) n x
lemma Wk_on {m : ℕ} (p : Ker m) (f : TestFunction) (ψ : Raw) {n : ℕ} {x : Fin n → E} (hx : Cn x) : Wk ν p f ψ n x = Nk ν m p (Th f ψ (sm x)) n x := indicator_of_mem (show x ∈ cset n from hx) _
lemma Wk_off {m : ℕ} (p : Ker m) (f : TestFunction) (ψ : Raw) {n : ℕ} {x : Fin n → E} (hx : ¬ Cn x) : Wk ν p f ψ n x = 0 := indicator_of_notMem (show x ∉ cset n from hx) _
lemma Th_zero {f : TestFunction} {ψ : Raw} {N : ℕ} (h : ∀ n, N ≤ n → ψ n = 0) (v : E) : ∀ n, N ≤ n → Th f ψ v n = 0 := fun n hn => by funext x; unfold Th; rw [h n hn]; exact mul_zero _
lemma Wk_zero {m : ℕ} (p : Ker m) (f : TestFunction) {ψ : Raw} {N : ℕ} (h : ∀ n, N ≤ n → ψ n = 0) : ∀ n, N + m ≤ n → Wk ν p f ψ n = 0 := fun n hn => by
  funext x; by_cases hx : Cn x
  · rw [Wk_on p f ψ hx]; exact Nk_zero m p _ N (Th_zero h _) n hn x
  · exact Wk_off p f ψ hx
/-- The basic estimate, linear in the smearing seminorm. -/
lemma Wk_bd (hν : Good ν) {m M : ℕ} {B : ℝ} {p : Ker m} (hp : PB B M p) (f : TestFunction) {ψ : Raw} {N k : ℕ} (hN : ∀ n, N ≤ n → ψ n = 0) {C : ℝ} (hC : RB C ((k + m * M) + m * (M + 10)) ψ) :
    RB (Ac ν M m * B * (2 ^ (k + m * M) * bnd (k + m * M) f * C) * ((N:ℝ) + m + 1) ^ m) k (Wk ν p f ψ) := fun n x hx => by
  have hA := Ac_nn hν M m; have hB := PB_nn hp; have hC0 := RB_nn hC; have hb := bnd_nn (k + m * M) f; have hW := W_one hx
  by_cases hn : N + m ≤ n
  · rw [Wk_zero p f hN n hn]; change ‖(0:ℂ)‖ * _ ≤ _; rw [norm_zero, zero_mul]; positivity
  rw [Wk_on p f ψ hx]
  have h := Nk_bd hν M m hp (Th_bd hC (f := f) (sm x)) n x hx
  have h1 : (n:ℝ) + 1 ≤ N + m + 1 := by have : (n:ℝ) ≤ (N + m : ℕ) := by exact_mod_cast (not_le.1 hn).le
                                        push_cast at this; linarith
  have h2 : ((1 + ‖sm x‖) ^ (k + m * M))⁻¹ * W x ^ (m * M) * W x ^ k ≤ 1 := by
    rw [mul_assoc, ← pow_add, add_comm (m * M) k, inv_mul_le_one₀ (by positivity)]
    exact pow_le_pow_left₀ (by linarith) (W_sm x) _
  calc _ ≤ (Ac ν M m * B * (2 ^ (k + m * M) * bnd (k + m * M) f * C * ((1 + ‖sm x‖) ^ (k + m * M))⁻¹) * ((n:ℝ) + 1) ^ m * W x ^ (m * M)) * W x ^ k := by gcongr
    _ = (Ac ν M m * B * (2 ^ (k + m * M) * bnd (k + m * M) f * C) * ((n:ℝ) + 1) ^ m) * (((1 + ‖sm x‖) ^ (k + m * M))⁻¹ * W x ^ (m * M) * W x ^ k) := by ring
    _ ≤ (Ac ν M m * B * (2 ^ (k + m * M) * bnd (k + m * M) f * C) * ((n:ℝ) + 1) ^ m) * 1 := by gcongr
    _ ≤ _ := by rw [mul_one]; gcongr
lemma Wk_mem (hν : Good ν) {m : ℕ} {p : Ker m} (hp : KG p) (f : TestFunction) (ψ : D0) : Wk ν p f ψ.1 ∈ D0 := by
  haveI := hν.sf
  obtain ⟨B, M, hB⟩ := hp.bd
  obtain ⟨N, hN⟩ := ψ.2.2.2.1
  refine ⟨fun n => ?_, fun n σ x => ?_, ⟨N + m, Wk_zero p f hN⟩, fun k => ?_⟩
  · have h := Nk_meas (ν := ν) m (Y := E) (fun _ => p) (fun v => Th f ψ.1 v) (hp.meas.comp measurable_snd) (Th_meas f ψ.2.1) n
    exact (h.comp ((sm_meas n).prodMk measurable_id)).indicator (cset_meas n)
  · by_cases hx : Cn x
    · rw [Wk_on _ _ _ hx, Wk_on _ _ _ ((cset_perm σ x).2 hx)]
      have e : ∀ {k : ℕ} (τ : Equiv.Perm (Fin k)) (w : Fin k → E), sm (w ∘ τ) = sm w := fun τ w => Equiv.sum_comp τ w
      rw [e σ x]
      exact Nk_sym m p _ (fun k τ w => by unfold Th; rw [e τ w, ψ.2.2.1 k τ w]) n σ x
    · rw [Wk_off _ _ _ hx, Wk_off _ _ _ fun h => hx ((cset_perm σ x).1 h)]
  · obtain ⟨C, hC⟩ := ψ.2.2.2.2 ((k + m * M) + m * (M + 10))
    exact ⟨_, Wk_bd hν hB f hN hC⟩
lemma Th_RB {f : TestFunction} (ψ : D0) (k : ℕ) (v : E) : ∃ C, RB C k (Th f ψ.1 v) := by
  obtain ⟨C, hC⟩ := ψ.2.2.2.2 (0 + k); exact ⟨_, Th_bd hC v⟩
lemma Th_m1 (f : TestFunction) (ψ : D0) (v : E) (n : ℕ) : Measurable (Th f ψ.1 v n) :=
  ((hat_cont _ f).measurable.comp (measurable_const.sub (sm_meas n))).mul (ψ.2.1 n)

/-- The smeared normal-ordered product with kernel `p`. -/
def Wp (hν : Good ν) {m : ℕ} (p : Ker m) (hp : KG p) (f : TestFunction) : D0 →ₗ[ℂ] D0 where
  toFun ψ := ⟨Wk ν p f ψ.1, Wk_mem hν hp f ψ⟩
  map_add' φ ψ := Subtype.ext (by
    funext n x
    change Wk ν p f (φ + ψ).1 n x = Wk ν p f φ.1 n x + Wk ν p f ψ.1 n x
    by_cases hx : Cn x
    · obtain ⟨B, M, hB⟩ := hp.bd
      obtain ⟨C, hC⟩ := Th_RB (f := f) φ (m * (M+10)) (sm x); obtain ⟨D, hD⟩ := Th_RB (f := f) ψ (m * (M+10)) (sm x)
      rw [Wk_on _ _ _ hx, Wk_on _ _ _ hx, Wk_on _ _ _ hx, ← Nk_addf hν M m hp.meas hB (Th_m1 f φ _) (Th_m1 f ψ _) hC hD n x hx]
      congr 1; funext k w; exact mul_add _ _ _
    · rw [Wk_off _ _ _ hx, Wk_off _ _ _ hx, Wk_off _ _ _ hx, add_zero])
  map_smul' c ψ := Subtype.ext (by
    funext n x
    change Wk ν p f (c • ψ).1 n x = c * Wk ν p f ψ.1 n x
    by_cases hx : Cn x
    · rw [Wk_on _ _ _ hx, Wk_on _ _ _ hx, ← Nk_sf]
      congr 1; funext k w; exact mul_left_comm _ _ _
    · rw [Wk_off _ _ _ hx, Wk_off _ _ _ hx, mul_zero])
lemma Wp_on (hν : Good ν) {m : ℕ} (p : Ker m) (hp : KG p) (f : TestFunction) (ψ : D0) {n : ℕ} {x : Fin n → E} (hx : Cn x) : (Wp hν p hp f ψ).1 n x = Nk ν m p (Th f ψ.1 (sm x)) n x := Wk_on p f ψ.1 hx
lemma D0_ext {φ ψ : D0} (h : ∀ n x, φ.1 n x = ψ.1 n x) : φ = ψ := Subtype.ext (funext fun n => funext fun x => h n x)
lemma Wp_off (hν : Good ν) {m : ℕ} (p : Ker m) (hp : KG p) (f : TestFunction) (ψ : D0) {n : ℕ} {x : Fin n → E} (hx : ¬ Cn x) : (Wp hν p hp f ψ).1 n x = 0 := Wk_off p f ψ.1 hx

/-! ### Linearity in the test function and in the kernel -/
lemma Wp_addf (hν : Good ν) {m : ℕ} (p : Ker m) (hp : KG p) (f g : TestFunction) (ψ : D0) : Wp hν p hp (f + g) ψ = Wp hν p hp f ψ + Wp hν p hp g ψ := D0_ext fun n x => by
  change _ = (Wp hν p hp f ψ).1 n x + (Wp hν p hp g ψ).1 n x
  by_cases hx : Cn x
  · obtain ⟨B, M, hB⟩ := hp.bd
    obtain ⟨C, hC⟩ := Th_RB (f := f) ψ (m * (M+10)) (sm x); obtain ⟨D, hD⟩ := Th_RB (f := g) ψ (m * (M+10)) (sm x)
    rw [Wp_on _ _ _ _ _ hx, Wp_on _ _ _ _ _ hx, Wp_on _ _ _ _ _ hx, ← Nk_addf hν M m hp.meas hB (Th_m1 f ψ _) (Th_m1 g ψ _) hC hD n x hx]
    congr 1; funext k w; unfold Th; rw [hat_add]; exact add_mul _ _ _
  · rw [Wp_off _ _ _ _ _ hx, Wp_off _ _ _ _ _ hx, Wp_off _ _ _ _ _ hx, add_zero]
lemma Wp_smulf (hν : Good ν) {m : ℕ} (p : Ker m) (hp : KG p) (c : ℂ) (f : TestFunction) (ψ : D0) : Wp hν p hp (c • f) ψ = c • Wp hν p hp f ψ := D0_ext fun n x => by
  change _ = c * (Wp hν p hp f ψ).1 n x
  by_cases hx : Cn x
  · rw [Wp_on _ _ _ _ _ hx, Wp_on _ _ _ _ _ hx, ← Nk_sf]
    congr 1; funext k w; unfold Th; rw [hat_smul]; exact mul_assoc _ _ _
  · rw [Wp_off _ _ _ _ _ hx, Wp_off _ _ _ _ _ hx, mul_zero]
lemma PB_up {m M M' : ℕ} {B : ℝ} {p : Ker m} (h : PB B M p) (hM : M ≤ M') : PB B M' p := fun z => (h z).trans (by
  have := PB_nn h
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun i _ => by positivity) fun i _ => pow_le_pow_right₀ (by linarith [norm_nonneg (z i)]) hM) this)
lemma PB_add {m M : ℕ} {B B' : ℝ} {p q : Ker m} (h : PB B M p) (h' : PB B' M q) : PB (B + B') M (fun z => p z + q z) := fun z => (norm_add_le _ _).trans (by rw [add_mul]; exact add_le_add (h z) (h' z))
lemma KG.add {m : ℕ} {p q : Ker m} (hp : KG p) (hq : KG q) : KG (fun z => p z + q z) := by
  obtain ⟨B, M, h⟩ := hp.bd; obtain ⟨B', M', h'⟩ := hq.bd
  exact ⟨hp.meas.add hq.meas, _, _, PB_add (PB_up h (le_max_left M M')) (PB_up h' (le_max_right M M'))⟩
lemma KG.smul {m : ℕ} {p : Ker m} (hp : KG p) (c : ℂ) : KG (fun z => c * p z) := by
  obtain ⟨B, M, h⟩ := hp.bd
  exact ⟨hp.meas.const_mul c, ‖c‖ * B, M, fun z => by rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h z) (norm_nonneg _)⟩
lemma Wp_addp (hν : Good ν) {m : ℕ} {p q r : Ker m} (hp : KG p) (hq : KG q) (hr : KG r) (e : ∀ z, r z = p z + q z) (f : TestFunction) (ψ : D0) : Wp hν r hr f ψ = Wp hν p hp f ψ + Wp hν q hq f ψ := D0_ext fun n x => by
  change _ = (Wp hν p hp f ψ).1 n x + (Wp hν q hq f ψ).1 n x
  by_cases hx : Cn x
  · obtain ⟨B, M, h⟩ := hp.bd; obtain ⟨B', M', h'⟩ := hq.bd
    obtain ⟨C, hC⟩ := Th_RB (f := f) ψ (m * (max M M'+10)) (sm x)
    rw [Wp_on _ _ _ _ _ hx, Wp_on _ _ _ _ _ hx, Wp_on _ _ _ _ _ hx, ← Nk_addp hν (max M M') m hp.meas hq.meas (PB_up h (le_max_left M M')) (PB_up h' (le_max_right M M')) (Th_m1 f ψ _) hC n x hx]
    rw [show r = fun z => p z + q z from funext e]
  · rw [Wp_off _ _ _ _ _ hx, Wp_off _ _ _ _ _ hx, Wp_off _ _ _ _ _ hx, add_zero]
lemma Wp_smulp (hν : Good ν) {m : ℕ} {p r : Ker m} (hp : KG p) (hr : KG r) (c : ℂ) (e : ∀ z, r z = c * p z) (f : TestFunction) (ψ : D0) : Wp hν r hr f ψ = c • Wp hν p hp f ψ := D0_ext fun n x => by
  change _ = c * (Wp hν p hp f ψ).1 n x
  by_cases hx : Cn x
  · rw [Wp_on _ _ _ _ _ hx, Wp_on _ _ _ _ _ hx, ← Nk_sp, show r = fun z => c * p z from funext e]
  · rw [Wp_off _ _ _ _ _ hx, Wp_off _ _ _ _ _ hx, mul_zero]

/-- **Temperedness.** -/
theorem Wp_cont (hν : Good ν) {m : ℕ} (p : Ker m) (hp : KG p) (ψ : D0) : Continuous fun f => emb hν (Wp hν p hp f ψ) := by
  obtain ⟨B, M, hB⟩ := hp.bd
  obtain ⟨N, hN⟩ := ψ.2.2.2.1
  let k := 10 * (N + m)
  obtain ⟨C, hC⟩ := ψ.2.2.2.2 ((k + m * M) + m * (M + 10))
  let T : TestFunction →ₗ[ℂ] L2 (fock ν) :=
    { toFun := fun f => emb hν (Wp hν p hp f ψ)
      map_add' := fun f g => by rw [Wp_addf, map_add]
      map_smul' := fun c f => by rw [Wp_smulf, map_smul]; rfl }
  exact cont_of_sq (T := T) (b := fun f => Ac ν M m * B * (2 ^ (k + m * M) * bnd (k + m * M) f * C) * ((N:ℝ) + m + 1) ^ m)
    (by have := bnd_cont (k + m * M); fun_prop) (by simp [bnd_zero]) (J ν (N + m)) fun f => emb_norm hν (Wp hν p hp f ψ) (Wk_zero p f hN) (Wk_bd hν hB f hN hC)
end OMA.YMFree
end
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
noncomputable section
/-! Lorentz maps: the reflection of space, transposes, boosts. -/
namespace OMA.YMFree

def mk (p : Space) (t : ℝ) : Spacetime := WithLp.toLp 2 (Fin.snoc (fun i : Fin 3 => p i) t : Fin 4 → ℝ)
@[simp] lemma time_mk (p : Space) (t : ℝ) : time (mk p t) = t := by
  change (Fin.snoc (fun i : Fin 3 => p i) t : Fin 4 → ℝ) (Fin.last 3) = t; exact Fin.snoc_last _ _
@[simp] lemma spatial_mk (p : Space) (t : ℝ) : spatial (mk p t) = p := by ext i; simp [spatial, mk]
lemma st_ext {v w : Spacetime} (h1 : spatial v = spatial w) (h2 : time v = time w) : v = w := by
  ext i; refine Fin.lastCases h2 (fun j => ?_) i
  exact congrArg (fun z : Space => z j) h1
@[simp] lemma time_add' (v w : Spacetime) : time (v + w) = time v + time w := rfl
@[simp] lemma spatial_add' (v w : Spacetime) : spatial (v + w) = spatial v + spatial w := rfl
@[simp] lemma time_smul' (c : ℝ) (v : Spacetime) : time (c • v) = c * time v := rfl
@[simp] lemma spatial_smul' (c : ℝ) (v : Spacetime) : spatial (c • v) = c • spatial v := by ext i; rfl
lemma inner_split (v w : Spacetime) : inner ℝ v w = inner ℝ (spatial v) (spatial w) + time v * time w := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
  congr 1; change time w * time v = _; ring

/-- Linear maps given by the space part and the time part. -/
def lin (A : Spacetime → Space) (B : Spacetime → ℝ) (h1 : ∀ v w, A (v + w) = A v + A w) (h2 : ∀ (c : ℝ) v, A (c • v) = c • A v)
    (h3 : ∀ v w, B (v + w) = B v + B w) (h4 : ∀ (c : ℝ) v, B (c • v) = c * B v) : Spacetime →L[ℝ] Spacetime :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => mk (A v) (B v)
      map_add' := fun v w => st_ext (by simp [h1]) (by simp [h3])
      map_smul' := fun c v => st_ext (by simp [h2]) (by simp [h4]) }
lemma lin_apply (A B h1 h2 h3 h4) (v : Spacetime) : lin A B h1 h2 h3 h4 v = mk (A v) (B v) := rfl

def th : Spacetime →L[ℝ] Spacetime := lin (fun v => -spatial v) time (fun v w => by simp [add_comm]) (fun c v => by simp) (fun _ _ => rfl) (fun _ _ => rfl)
@[simp] lemma th_time (v : Spacetime) : time (th v) = time v := time_mk _ _
@[simp] lemma th_spatial (v : Spacetime) : spatial (th v) = -spatial v := spatial_mk _ _
lemma th_th (v : Spacetime) : th (th v) = v := st_ext (by simp) (by simp)
lemma q_th (v : Spacetime) : minkowskiSquare (th v) = minkowskiSquare v := by simp [minkowskiSquare]
lemma cone_th (v : Spacetime) : th v ∈ forwardCone ↔ v ∈ forwardCone := by simp [forwardCone]
lemma th_sym (v w : Spacetime) : inner ℝ v (th w) = inner ℝ (th v) w := by rw [inner_split, inner_split]; simp
lemma q_inner (v : Spacetime) : minkowskiSquare v = inner ℝ v (th v) := by
  rw [inner_split]; simp [minkowskiSquare, inner_neg_right]; ring

lemma lor_inv (g : ProperLorentz) (v : Spacetime) : (g.val⁻¹).val (g.val.val v) = v := by
  change ((g.val⁻¹).val * g.val.val) v = v; rw [Units.inv_mul]; rfl
lemma lor_inv' (g : ProperLorentz) (v : Spacetime) : g.val.val ((g.val⁻¹).val v) = v := by
  change (g.val.val * (g.val⁻¹).val) v = v; rw [Units.mul_inv]; rfl
lemma lor_polar (g : ProperLorentz) (v w : Spacetime) : inner ℝ (g.val.val v) (th (g.val.val w)) = inner ℝ v (th w) := by
  have h1 := g.2.2.1 (v + w); have h2 := g.2.2.1 v; have h3 := g.2.2.1 w
  simp only [q_inner, map_add, inner_add_left, inner_add_right] at h1 h2 h3
  have s1 : inner ℝ (g.val.val w) (th (g.val.val v)) = inner ℝ (g.val.val v) (th (g.val.val w)) := by rw [th_sym, real_inner_comm]
  have s2 : inner ℝ w (th v) = inner ℝ v (th w) := by rw [th_sym, real_inner_comm]
  linarith

/-- The transpose of a Lorentz map. -/
def trg (g : ProperLorentz) : ProperLorentz :=
  ⟨⟨th * (g.val⁻¹).val * th, th * g.val.val * th,
    by ext1 v; change th ((g.val⁻¹).val (th (th (g.val.val (th v))))) = v; rw [th_th, lor_inv, th_th],
    by ext1 v; change th (g.val.val (th (th ((g.val⁻¹).val (th v))))) = v; rw [th_th, lor_inv', th_th]⟩,
   by
    have e : ((th * (g.val⁻¹).val * th : Spacetime →L[ℝ] Spacetime)).toLinearMap = th.toLinearMap * (g.val⁻¹).val.toLinearMap * th.toLinearMap := rfl
    have h1 : th.toLinearMap * th.toLinearMap = 1 := LinearMap.ext th_th
    have h2 : (g.val⁻¹).val.toLinearMap * g.val.val.toLinearMap = 1 := LinearMap.ext (lor_inv g)
    have h3 := congrArg LinearMap.det h1; have h4 := congrArg LinearMap.det h2
    rw [map_mul, map_one] at h3 h4
    rw [g.2.1, mul_one] at h4
    change LinearMap.det ((th * (g.val⁻¹).val * th : Spacetime →L[ℝ] Spacetime)).toLinearMap = 1
    rw [e, map_mul, map_mul, h4, mul_one, h3],
   fun v => by
    change minkowskiSquare (th ((g.val⁻¹).val (th v))) = _
    rw [q_th, ← g.2.2.1, lor_inv', q_th],
   fun v => by
    change th ((g.val⁻¹).val (th v)) ∈ _ ↔ _
    rw [cone_th, ← g.2.2.2, lor_inv', cone_th]⟩
def tr (g : ProperLorentz) (v : Spacetime) : Spacetime := th ((g.val⁻¹).val (th v))
lemma trg_val (g : ProperLorentz) (v : Spacetime) : (trg g).val.val v = tr g v := rfl
lemma tr_inner (g : ProperLorentz) (P v : Spacetime) : inner ℝ P (g.val.val v) = inner ℝ (tr g P) v := by
  have h := lor_polar g v ((g.val⁻¹).val (th P))
  rw [lor_inv', th_th] at h
  rw [real_inner_comm, h, tr, real_inner_comm]
lemma tr_cone (g : ProperLorentz) (v : Spacetime) : tr g v ∈ forwardCone ↔ v ∈ forwardCone := (trg g).2.2.2 v
lemma tr_meas (g : ProperLorentz) : Measurable (tr g) := (trg g).val.val.continuous.measurable

lemma vol_lor (g : ProperLorentz) : MeasurePreserving (fun P => g.val.val P) (volume : Measure Spacetime) volume := by
  refine ⟨g.val.val.continuous.measurable, ?_⟩
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure Spacetime) (f := g.val.val.toLinearMap) (by rw [g.2.1]; exact one_ne_zero)
  rw [g.2.1] at h
  simpa using h

/-! ### Boosts -/
section Boost
variable (u : Space)
abbrev al (v : Spacetime) : ℝ := inner ℝ (spatial v) u
def bst (l : ℝ) : Spacetime →L[ℝ] Spacetime :=
  lin (fun v => spatial v + (((l + l⁻¹)/2 - 1) * al u v + (l - l⁻¹)/2 * time v) • u) (fun v => (l + l⁻¹)/2 * time v + (l - l⁻¹)/2 * al u v)
    (fun v w => by simp only [al, spatial_add', time_add', inner_add_left]; module)
    (fun c v => by simp only [al, spatial_smul', time_smul', real_inner_smul_left]; module)
    (fun v w => by simp only [al, spatial_add', time_add', inner_add_left]; ring)
    (fun c v => by simp only [al, spatial_smul', time_smul', real_inner_smul_left]; ring)
lemma bst_time (l : ℝ) (v) : time (bst u l v) = (l + l⁻¹)/2 * time v + (l - l⁻¹)/2 * al u v := time_mk _ _
lemma bst_spatial (l : ℝ) (v) : spatial (bst u l v) = spatial v + (((l + l⁻¹)/2 - 1) * al u v + (l - l⁻¹)/2 * time v) • u := spatial_mk _ _
variable {u} (hu : ‖u‖ = 1)
include hu
lemma bst_al (l : ℝ) (v) : al u (bst u l v) = (l + l⁻¹)/2 * al u v + (l - l⁻¹)/2 * time v := by
  rw [al, bst_spatial, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu]; ring
lemma bst_mul {l m : ℝ} (hl : l ≠ 0) (hm : m ≠ 0) (v) : bst u l (bst u m v) = bst u (l * m) v := by
  apply st_ext
  · rw [bst_spatial, bst_al hu, bst_time, bst_spatial, bst_spatial, add_assoc, ← add_smul]
    congr 2; field_simp; ring
  · rw [bst_time, bst_al hu, bst_time, bst_time]; field_simp; ring
omit hu in
lemma bst_one (v) : bst u 1 v = v := st_ext (by rw [bst_spatial]; norm_num) (by rw [bst_time]; norm_num)
def rfl' (u : Space) : Spacetime →L[ℝ] Spacetime := lin (fun v => spatial v - (2 * al u v) • u) time
    (fun v w => by simp only [al, spatial_add', inner_add_left]; module) (fun c v => by simp only [al, spatial_smul', real_inner_smul_left]; module) (fun _ _ => rfl) (fun _ _ => rfl)
omit hu in
lemma rfl_time (v) : time (rfl' u v) = time v := time_mk _ _
omit hu in
lemma rfl_spatial (v) : spatial (rfl' u v) = spatial v - (2 * al u v) • u := spatial_mk _ _
lemma rfl_al (v) : al u (rfl' u v) = -al u v := by
  rw [al, rfl_spatial, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu]; ring
lemma rfl_rfl (v) : rfl' u (rfl' u v) = v := st_ext (by rw [rfl_spatial, rfl_al hu, rfl_spatial]; module) (by rw [rfl_time, rfl_time])
lemma rfl_bst {l : ℝ} (v) : rfl' u (bst u l (rfl' u v)) = bst u l⁻¹ v := by
  apply st_ext
  · rw [rfl_spatial, bst_al hu, bst_spatial, rfl_al hu, rfl_time, rfl_spatial, bst_spatial, inv_inv]; module
  · rw [rfl_time, bst_time, rfl_al hu, rfl_time, bst_time, inv_inv]; ring
lemma bst_det {l : ℝ} (hl : 0 < l) : LinearMap.det (bst u l).toLinearMap = 1 := by
  have key : ∀ m : ℝ, 0 < m → LinearMap.det (bst u m).toLinearMap ^ 2 = 1 := fun m hm => by
    have h1 : (rfl' u).toLinearMap * (rfl' u).toLinearMap = 1 := LinearMap.ext (rfl_rfl hu)
    have h2 : (rfl' u).toLinearMap * (bst u m).toLinearMap * (rfl' u).toLinearMap = (bst u m⁻¹).toLinearMap := LinearMap.ext (rfl_bst hu)
    have h3 : (bst u m).toLinearMap * (bst u m⁻¹).toLinearMap = 1 := LinearMap.ext fun v => by
      change bst u m (bst u m⁻¹ v) = v
      rw [bst_mul hu hm.ne' (inv_ne_zero hm.ne'), mul_inv_cancel₀ hm.ne', bst_one]
    have d1 := congrArg LinearMap.det h1; have d2 := congrArg LinearMap.det h2; have d3 := congrArg LinearMap.det h3
    simp only [map_mul, map_one] at d1 d2 d3
    rw [← d2] at d3
    calc _ = LinearMap.det (bst u m).toLinearMap * (LinearMap.det (rfl' u).toLinearMap * LinearMap.det (bst u m).toLinearMap * LinearMap.det (rfl' u).toLinearMap) / (LinearMap.det (rfl' u).toLinearMap * LinearMap.det (rfl' u).toLinearMap) := by rw [d1]; linear_combination (LinearMap.det (bst u m).toLinearMap ^ 2) * (-d1)
      _ = 1 := by rw [d3, d1]; norm_num
  have h := congrArg LinearMap.det (show (bst u (Real.sqrt l)).toLinearMap * (bst u (Real.sqrt l)).toLinearMap = (bst u l).toLinearMap from LinearMap.ext fun v => by
    change bst u _ (bst u _ v) = _
    have := (Real.sqrt_pos.2 hl).ne'
    rw [bst_mul hu this this, Real.mul_self_sqrt hl.le]; rfl)
  rw [map_mul, ← sq, key _ (Real.sqrt_pos.2 hl)] at h
  exact h.symm
lemma bst_q {l : ℝ} (hl : 0 < l) (v) : minkowskiSquare (bst u l v) = minkowskiSquare v := by
  have h : ‖spatial (bst u l v)‖ ^ 2 = ‖spatial v‖ ^ 2 + 2 * (((l + l⁻¹)/2 - 1) * al u v + (l - l⁻¹)/2 * time v) * al u v + (((l + l⁻¹)/2 - 1) * al u v + (l - l⁻¹)/2 * time v) ^ 2 := by
    rw [bst_spatial, norm_add_sq_real, real_inner_smul_right, norm_smul, hu, Real.norm_eq_abs, mul_one, sq_abs]; ring
  unfold minkowskiSquare
  rw [h, bst_time]; field_simp; ring
lemma al_le (v : Spacetime) : |al u v| ≤ ‖spatial v‖ := by have := abs_real_inner_le_norm (spatial v) u; rwa [hu, mul_one] at this
lemma bst_cone1 {l : ℝ} (hl : 0 < l) {v} (hv : v ∈ forwardCone) : bst u l v ∈ forwardCone := by
  have h1 := (al_le hu v).trans hv
  have h2 := abs_le.1 h1
  have hl' := inv_pos.2 hl
  have ht : 0 ≤ time (bst u l v) := by
    rw [bst_time]
    have : (l + l⁻¹)/2 * time v + (l - l⁻¹)/2 * al u v = l * (time v + al u v)/2 + l⁻¹ * (time v - al u v)/2 := by ring
    rw [this]
    have a1 : 0 ≤ l * (time v + al u v) := mul_nonneg hl.le (by linarith)
    have a2 : 0 ≤ l⁻¹ * (time v - al u v) := mul_nonneg hl'.le (by linarith)
    linarith
  have hq : 0 ≤ minkowskiSquare (bst u l v) := by rw [bst_q hu hl]; exact cone_q hv
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) ht two_ne_zero).1 (by unfold minkowskiSquare at hq; linarith)
def boost {l : ℝ} (hl : 0 < l) : ProperLorentz :=
  ⟨⟨bst u l, bst u l⁻¹, by ext1 v; change bst u l (bst u l⁻¹ v) = v; rw [bst_mul hu hl.ne' (inv_ne_zero hl.ne'), mul_inv_cancel₀ hl.ne', bst_one],
    by ext1 v; change bst u l⁻¹ (bst u l v) = v; rw [bst_mul hu (inv_ne_zero hl.ne') hl.ne', inv_mul_cancel₀ hl.ne', bst_one]⟩,
   bst_det hu hl, bst_q hu hl, fun v => ⟨fun h => by
    have := bst_cone1 hu (inv_pos.2 hl) h
    change bst u l⁻¹ (bst u l v) ∈ _ at this
    rwa [bst_mul hu (inv_ne_zero hl.ne') hl.ne', inv_mul_cancel₀ hl.ne', bst_one] at this, bst_cone1 hu hl⟩⟩
end Boost
/-- Invariance under all proper Lorentz maps. -/
def Inv (ν : Measure Spacetime) : Prop := ∀ g : ProperLorentz, MeasurePreserving (fun P => g.val.val P) ν ν
end OMA.YMFree
end
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Complex
open scoped Topology InnerProductSpace
noncomputable section
/-! At spacelike points the regularized two-point function becomes even. -/
namespace OMA.YMFree
variable {ν : Measure E}

lemma exp_bd {δ : ℝ} (hδ : 0 < δ) : ∃ C, 0 ≤ C ∧ ∀ t, 0 ≤ t → Real.exp (-δ * t) * (1 + t) ≤ C * ((1 + t) ^ 10)⁻¹ := by
  refine ⟨(Nat.factorial 11 : ℝ) * (δ ^ 11)⁻¹ * Real.exp δ, by positivity, fun t ht => ?_⟩
  have h := Real.pow_div_factorial_le_exp (δ * (1 + t)) (by positivity) 11
  rw [div_le_iff₀ (by positivity), mul_pow] at h
  have e : Real.exp (δ * (1 + t)) * Real.exp (-δ * t) = Real.exp δ := by rw [← Real.exp_add]; congr 1; ring
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h2 : (1+t)^11 ≤ (δ^11)⁻¹ * (Real.exp (δ * (1 + t)) * (Nat.factorial 11 : ℝ)) := by
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]; linarith
  calc _ = (1+t)^11 * Real.exp (-δ * t) := by ring
    _ ≤ ((δ^11)⁻¹ * (Real.exp (δ * (1 + t)) * (Nat.factorial 11 : ℝ))) * Real.exp (-δ * t) := by gcongr
    _ = (Nat.factorial 11 : ℝ) * (δ^11)⁻¹ * (Real.exp (δ * (1 + t)) * Real.exp (-δ * t)) := by ring
    _ = _ := by rw [e]
lemma exp1_int (hν : Good ν) {δ : ℝ} (hδ : 0 < δ) : Integrable (fun P => Real.exp (-δ * time P) * (1 + time P)) ν := by
  obtain ⟨C, hC, h⟩ := exp_bd hδ
  have := time_cont
  refine (hν.int.const_mul C).mono' (by fun_prop) ?_
  filter_upwards [hν.cone] with P hP
  have ht := cone_time hP
  rw [Real.norm_of_nonneg (by positivity)]; exact h _ ht
lemma exp_int (hν : Good ν) {δ : ℝ} (hδ : 0 < δ) : Integrable (fun P => Real.exp (-δ * time P)) ν := by
  have := time_cont
  refine (exp1_int hν hδ).mono' (by fun_prop) ?_
  filter_upwards [hν.cone] with P hP
  have ht := cone_time hP
  rw [Real.norm_of_nonneg (by positivity)]; nlinarith [Real.exp_pos (-δ * time P)]

section Rot
variable (u : Space)
def ex (U V : ℂ) (P : E) : ℂ := I * (((time P + al u P : ℝ) : ℂ) * U + ((time P - al u P : ℝ) : ℂ) * V) / 2
def Ph (ν : Measure E) (U V : ℂ) : ℂ := ∫ P, cexp (ex u U V P) ∂ν
lemma al_cont : Continuous (al u) := by unfold al; exact spatial_cont.inner continuous_const
lemma ex_re (U V : ℂ) (P : E) : (ex u U V P).re = -((time P + al u P) * U.im + (time P - al u P) * V.im) / 2 := by
  simp [ex, Complex.div_re, Complex.mul_re, Complex.mul_im]
variable {u} (hu : ‖u‖ = 1)
include hu
lemma al_bd {P : E} (hP : P ∈ forwardCone) : 0 ≤ time P + al u P ∧ 0 ≤ time P - al u P := by
  have := abs_le.1 ((al_le hu P).trans hP); constructor <;> linarith
lemma ex_bd {U V : ℂ} {δ : ℝ} (h1 : δ ≤ U.im) (h2 : δ ≤ V.im) {P : E} (hP : P ∈ forwardCone) : ‖cexp (ex u U V P)‖ ≤ Real.exp (-δ * time P) := by
  rw [Complex.norm_exp, ex_re]
  obtain ⟨a, b⟩ := al_bd hu hP
  apply Real.exp_le_exp.2
  nlinarith [mul_le_mul_of_nonneg_left h1 a, mul_le_mul_of_nonneg_left h2 b]
omit hu in
lemma ex_cont (U V : ℂ) : Continuous (ex u U V) := by
  have := time_cont; have := al_cont u; unfold ex; fun_prop

/-- Real boosts do not change the value. -/
lemma Ph_real (hi : Inv ν) (U V : ℂ) {l : ℝ} (hl : 0 < l) : Ph u ν (l * U) ((l:ℂ)⁻¹ * V) = Ph u ν U V := by
  have mp := hi (boost hu hl)
  have hemb : MeasurableEmbedding fun P => (boost hu hl).val.val P := (ContinuousLinearEquiv.unitsEquiv ℝ Spacetime (boost hu hl).val).toHomeomorph.measurableEmbedding
  have h := mp.integral_comp hemb fun P => cexp (ex u U V P)
  unfold Ph; rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun P => ?_)
  beta_reduce
  congr 1
  change _ = ex u U V (bst u l P)
  unfold ex
  rw [bst_al hu, bst_time]
  have hl' : (l:ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  push_cast; field_simp; ring

/-- The same for the imaginary boost which turns a spacelike point into a purely imaginary one. -/
lemma Ph_rot (hν : Good ν) (hi : Inv ν) {U V : ℂ} (h1 : 0 < U.im) (h2 : 0 < V.im) (h3 : 0 < U.re) (h4 : V.re < 0) :
    Ph u ν (I * U) (I⁻¹ * V) = Ph u ν U V := by
  let O : Set ℂ := {l | 0 < (l * U).im} ∩ {l | 0 < ((starRingEnd ℂ) l * V).im}
  have hO : IsOpen O := (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt continuous_const (by fun_prop))
  have hconv : Convex ℝ O := by
    refine Convex.inter ?_ ?_
    · exact convex_halfSpace_gt ⟨fun a b => by (simp [add_mul]; try ring), fun c a => by (simp; try ring)⟩ 0
    · exact convex_halfSpace_gt ⟨fun a b => by (simp [add_mul]; try ring), fun c a => by (simp; try ring)⟩ 0
  have hO0 : ∀ l ∈ O, l ≠ 0 := by rintro l ⟨h, _⟩ rfl; simp at h
  have him : ∀ l : ℂ, l ≠ 0 → (l⁻¹ * V).im = ((starRingEnd ℂ) l * V).im / normSq l := fun l hl => by
    rw [Complex.inv_def]
    have : (starRingEnd ℂ) l * (((normSq l)⁻¹ : ℝ) : ℂ) * V = (((normSq l)⁻¹ : ℝ) : ℂ) * ((starRingEnd ℂ) l * V) := by ring
    rw [this, Complex.im_ofReal_mul]; ring
  have hd : DifferentiableOn ℂ (fun l => Ph u ν (l * U) (l⁻¹ * V)) O := by
    intro l0 hl0
    have n0 := hO0 l0 hl0
    have p2 : 0 < (l0⁻¹ * V).im := by rw [him l0 n0]; exact div_pos hl0.2 (normSq_pos.2 n0)
    have p1 : 0 < (l0 * U).im := hl0.1
    obtain ⟨δ, hδ, d1, d2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < (l0 * U).im ∧ δ < (l0⁻¹ * V).im :=
      ⟨min (l0 * U).im (l0⁻¹ * V).im / 2, by positivity, by have := min_le_left (l0 * U).im (l0⁻¹ * V).im; have := lt_min p1 p2; linarith,
        by have := min_le_right (l0 * U).im (l0⁻¹ * V).im; have := lt_min p1 p2; linarith⟩
    let M : ℝ := ‖(l0^2)⁻¹ * V‖ + 1
    have e1 : ∀ᶠ l in 𝓝 l0, δ < (l * U).im := (Continuous.tendsto (by fun_prop) l0).eventually_const_lt d1
    have ci : ContinuousAt (fun l : ℂ => (l⁻¹ * V).im) l0 := Complex.continuous_im.continuousAt.comp ((continuousAt_inv₀ n0).mul continuousAt_const)
    have cj : ContinuousAt (fun l : ℂ => ‖(l^2)⁻¹ * V‖) l0 := (((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 n0)).mul continuousAt_const).norm
    have e2 : ∀ᶠ l in 𝓝 l0, δ < (l⁻¹ * V).im := ci.eventually_const_lt d2
    have e3 : ∀ᶠ l in 𝓝 l0, ‖(l^2)⁻¹ * V‖ < M := cj.eventually_lt_const (by simp [M])
    have e4 : ∀ᶠ l in 𝓝 l0, l ≠ 0 := isOpen_ne.mem_nhds n0
    let F' : ℂ → E → ℂ := fun l P => cexp (ex u (l * U) (l⁻¹ * V) P) * ex u U (-((l^2)⁻¹ * V)) P
    have hF' : Continuous (F' l0) := (Complex.continuous_exp.comp (ex_cont _ _)).mul (ex_cont _ _)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := ν) (F := fun l P => cexp (ex u (l * U) (l⁻¹ * V) P)) (F' := F')
      (bound := fun P => (‖U‖ + M) * (Real.exp (-δ * time P) * (1 + time P))) (((e1.and e2).and e3).and e4) (Eventually.of_forall fun l => (Complex.continuous_exp.comp (ex_cont _ _)).aestronglyMeasurable)
      ?_ hF'.aestronglyMeasurable ?_ ((exp1_int hν hδ).const_mul _) ?_).2.differentiableAt.differentiableWithinAt
    · refine (exp_int hν hδ).mono' (Complex.continuous_exp.comp (ex_cont _ _)).aestronglyMeasurable ?_
      filter_upwards [hν.cone] with P hP
      exact ex_bd hu d1.le d2.le hP
    · filter_upwards [hν.cone] with P hP
      rintro l ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩
      obtain ⟨b1, b2⟩ := al_bd hu hP
      have ht := cone_time hP
      have h5 := ex_bd hu a1.le a2.le hP
      have h6 : ‖ex u U (-((l^2)⁻¹ * V)) P‖ ≤ (‖U‖ + M) * (1 + time P) := by
        unfold ex
        rw [norm_div, norm_mul, Complex.norm_I, one_mul]
        have n1 : ‖((time P + al u P : ℝ) : ℂ) * U + ((time P - al u P : ℝ) : ℂ) * (-((l^2)⁻¹ * V))‖ ≤ (time P + al u P) * ‖U‖ + (time P - al u P) * M := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg b1]
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg b2, norm_neg]; exact mul_le_mul_of_nonneg_left a3.le b2
        have hM : 0 ≤ M := by positivity
        have hU := norm_nonneg U
        have : ‖(2:ℂ)‖ = 2 := by simp
        rw [this, div_le_iff₀ two_pos]
        nlinarith [mul_nonneg b1 hM, mul_nonneg b2 hU]
      change ‖cexp _ * ex u U _ P‖ ≤ _
      rw [norm_mul]
      calc _ ≤ Real.exp (-δ * time P) * ((‖U‖ + M) * (1 + time P)) := mul_le_mul h5 h6 (norm_nonneg _) (Real.exp_pos _).le
        _ = _ := by ring
    · refine Eventually.of_forall fun P => ?_
      rintro l ⟨_, a4⟩
      have h7 : HasDerivAt (fun l : ℂ => ex u (l * U) (l⁻¹ * V) P) (ex u U (-((l^2)⁻¹ * V)) P) l := by
        have k1 : HasDerivAt (fun l : ℂ => l * U) U l := by simpa using (hasDerivAt_id l).mul_const U
        have k2 : HasDerivAt (fun l : ℂ => l⁻¹ * V) (-((l^2)⁻¹ * V)) l := by simpa using (hasDerivAt_inv a4).mul_const V
        exact (((k1.const_mul _).add (k2.const_mul _)).const_mul I).div_const 2
      exact h7.cexp
  have h1O : (1:ℂ) ∈ O := ⟨by simpa using h1, by simpa using h2⟩
  have hIO : I ∈ O := ⟨by simpa using h3, by simpa using h4⟩
  have hfr : ∃ᶠ l in 𝓝[≠] (1:ℂ), Ph u ν (l * U) (l⁻¹ * V) = Ph u ν U V := by
    have ht : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] 1) (𝓝[≠] (1:ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x hx h
      have : x = 1 := Complex.ofReal_injective (by simpa using h)
      exact (ne_of_gt hx) this
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact Ph_real hu hi U V (one_pos.trans hx)
  exact (hd.analyticOnNhd hO).eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const hconv.isPreconnected h1O hfr hIO
end Rot

/-- The regularized two-point function. -/
def Wr (ν : Measure E) (ε : ℝ) (z : E) : ℂ := ∫ P, cexp (I * ((inner ℝ P z : ℝ) : ℂ) - (ε * time P : ℝ)) ∂ν
def gap (z : E) : ℝ := ‖spatial z‖ - |time z|
lemma gap_pos {z : E} (hz : z ∈ spacelike) : 0 < gap z := by
  have h : minkowskiSquare z < 0 := hz
  unfold minkowskiSquare at h
  have : |time z| < ‖spatial z‖ := abs_lt_of_sq_lt_sq (by linarith) (norm_nonneg _)
  unfold gap; linarith

/-- The rotated form of the two-point function at a spacelike point. -/
def Wi (ν : Measure E) (z : E) (ε : ℝ) : ℂ := ∫ P, cexp (-((time P * ‖spatial z‖ + inner ℝ (spatial P) (spatial z) * time z / ‖spatial z‖ : ℝ) : ℂ) -
  I * ((ε * (inner ℝ (spatial P) (spatial z) / ‖spatial z‖) : ℝ) : ℂ)) ∂ν
lemma Wr_eq (hν : Good ν) (hi : Inv ν) {z : E} (hz : z ∈ spacelike) {ε : ℝ} (hε : 0 < ε) : Wr ν ε z = Wi ν z ε := by
  have hg := gap_pos hz
  unfold gap at hg
  have hr : 0 < ‖spatial z‖ := by linarith [abs_nonneg (time z)]
  have ha := abs_lt.1 (show |time z| < ‖spatial z‖ by linarith)
  let u : Space := ‖spatial z‖⁻¹ • spatial z
  have hu : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  have hal : ∀ P, al u P = inner ℝ (spatial P) (spatial z) / ‖spatial z‖ := fun P => by rw [al, real_inner_smul_right]; ring
  let U : ℂ := ((‖spatial z‖ + time z : ℝ) : ℂ) + I * ε
  let V : ℂ := ((time z - ‖spatial z‖ : ℝ) : ℂ) + I * ε
  have h := Ph_rot (u := u) hu hν hi (U := U) (V := V) (by simpa [U] using hε) (by simpa [V] using hε) (by simp [U]; linarith) (by simp [V]; linarith)
  have e1 : Wr ν ε z = Ph u ν U V := by
    refine integral_congr_ae (Eventually.of_forall fun P => ?_)
    beta_reduce; congr 1
    have hc : (‖spatial z‖ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [inner_split]; unfold ex; rw [hal]; simp only [U, V]; push_cast; field_simp
    ring_nf; simp only [Complex.I_sq]; ring
  have e2 : Wi ν z ε = Ph u ν (I * U) (I⁻¹ * V) := by
    refine integral_congr_ae (Eventually.of_forall fun P => ?_)
    beta_reduce; congr 1
    have hc : (‖spatial z‖ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    unfold ex; rw [hal, Complex.inv_I]; simp only [U, V]; push_cast; field_simp
    ring_nf; simp only [Complex.I_sq, show I ^ 3 = -I by rw [pow_succ, I_sq]; ring]; ring
  rw [e1, e2, h]

lemma Wi_exp (z P : E) (ε : ℝ) (hP : P ∈ forwardCone) (hz : 0 < gap z) : ‖cexp (-((time P * ‖spatial z‖ + inner ℝ (spatial P) (spatial z) * time z / ‖spatial z‖ : ℝ) : ℂ) -
    I * ((ε * (inner ℝ (spatial P) (spatial z) / ‖spatial z‖) : ℝ) : ℂ))‖ ≤ Real.exp (-gap z * time P) := by
  have hr : 0 < ‖spatial z‖ := by unfold gap at hz; linarith [abs_nonneg (time z)]
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.2
  have hre : (-((time P * ‖spatial z‖ + inner ℝ (spatial P) (spatial z) * time z / ‖spatial z‖ : ℝ) : ℂ) -
    I * ((ε * (inner ℝ (spatial P) (spatial z) / ‖spatial z‖) : ℝ) : ℂ)).re = -(time P * ‖spatial z‖ + inner ℝ (spatial P) (spatial z) * time z / ‖spatial z‖) := by
    rw [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im]; ring
  rw [hre]
  have h1 : |inner ℝ (spatial P) (spatial z) * time z / ‖spatial z‖| ≤ time P * |time z| := by
    rw [abs_div, abs_mul, abs_of_pos hr, div_le_iff₀ hr]
    have := abs_real_inner_le_norm (spatial P) (spatial z)
    have hP' : ‖spatial P‖ ≤ time P := hP
    calc _ ≤ (time P * ‖spatial z‖) * |time z| := by gcongr; exact this.trans (by gcongr)
      _ = _ := by ring
  have := (abs_le.1 h1).1
  unfold gap; linarith

lemma Wi_cont (z : E) (ε : ℝ) : Continuous fun P : E => cexp (-((time P * ‖spatial z‖ + inner ℝ (spatial P) (spatial z) * time z / ‖spatial z‖ : ℝ) : ℂ) -
    I * ((ε * (inner ℝ (spatial P) (spatial z) / ‖spatial z‖) : ℝ) : ℂ)) := by
  have := time_cont; have := spatial_cont; fun_prop

/-- One bound for all regulators. -/
theorem Wr_bd (hν : Good ν) (hi : Inv ν) {z : E} (hz : z ∈ spacelike) {ε : ℝ} (hε : 0 < ε) {δ : ℝ} (hδ : 0 < δ) (h : δ ≤ gap z) :
    ‖Wr ν ε z‖ ≤ ∫ P, Real.exp (-δ * time P) ∂ν := by
  rw [Wr_eq hν hi hz hε]
  refine norm_integral_le_of_norm_le (exp_int hν hδ) ?_
  filter_upwards [hν.cone] with P hP
  refine (Wi_exp z P ε hP (gap_pos hz)).trans (Real.exp_le_exp.2 ?_)
  nlinarith [cone_time hP]

theorem Wr_lim (hν : Good ν) (hi : Inv ν) {z : E} (hz : z ∈ spacelike) : Tendsto (fun ε => Wr ν ε z - Wr ν ε (-z)) (𝓝[>] 0) (𝓝 0) := by
  have key : ∀ w ∈ spacelike, Tendsto (fun ε => Wr ν ε w) (𝓝[>] 0) (𝓝 (Wi ν w 0)) := fun w hw => by
    have h : Tendsto (Wi ν w) (𝓝[>] 0) (𝓝 (Wi ν w 0)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun P => Real.exp (-gap w * time P))
        (Eventually.of_forall fun ε => (Wi_cont w ε).aestronglyMeasurable) (Eventually.of_forall fun ε => ?_) (exp_int hν (gap_pos hw)) (Eventually.of_forall fun P => ?_)
      · filter_upwards [hν.cone] with P hP; exact Wi_exp w P ε hP (gap_pos hw)
      · refine (Continuous.tendsto ?_ (0:ℝ)).mono_left nhdsWithin_le_nhds
        fun_prop
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (Wr_eq hν hi hw hε).symm
  have hsn : spatial (-z) = -spatial z := by ext i; rfl
  have htn : time (-z) = -time z := rfl
  have hz' : -z ∈ spacelike := by
    change minkowskiSquare (-z) < 0; unfold minkowskiSquare; rw [hsn, htn, norm_neg, neg_sq]; exact hz
  have e : Wi ν (-z) 0 = Wi ν z 0 := by
    unfold Wi; refine integral_congr_ae (Eventually.of_forall fun P => ?_)
    beta_reduce; rw [hsn, htn, norm_neg, inner_neg_right]; congr 2
    · congr 2; ring
    · congr 2; ring
  have := (key z hz).sub (key (-z) hz')
  rwa [e, sub_self] at this
end OMA.YMFree
end
end

section
open MeasureTheory Set Filter SchwartzMap ContDiff
open scoped Topology InnerProductSpace
noncomputable section
namespace OMA.YMFree
/-- Compactly supported Schwartz functions are sequentially dense. -/
lemma cutoff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [HasContDiffBump E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : SchwartzMap E F) :
    ∃ u : ℕ → SchwartzMap E F, (∀ j, HasCompactSupport (u j : E → F)) ∧ (∀ j x, f x = 0 → u j x = 0) ∧
      Tendsto u atTop (𝓝 f) := by
  let χ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  let r : ℕ → ℝ := fun j => ((j : ℝ) + 1)⁻¹
  have hr0 : ∀ j, 0 < r j := fun j => by positivity
  have hr1 : ∀ j, r j ≤ 1 := fun j => inv_le_one_of_one_le₀ (by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith)
  let c : ℕ → E → ℝ := fun j x => χ (r j • x)
  have hcs : ∀ j, ContDiff ℝ ∞ (c j) := fun j =>
    χ.contDiff.comp (contDiff_const_smul (r j))
  have hcc : ∀ j, HasCompactSupport (c j) := fun j =>
    χ.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero (r j) (hr0 j).ne')
  have hM : ∀ i : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ j x, ‖iteratedFDeriv ℝ i (c j) x‖ ≤ M := by
    intro i
    have hc : Continuous (iteratedFDeriv ℝ i (χ : E → ℝ)) :=
      (χ.contDiff (n := ⊤)).continuous_iteratedFDeriv (by exact_mod_cast le_top)
    obtain ⟨M, hM⟩ := (χ.hasCompactSupport.iteratedFDeriv (𝕜 := ℝ) i).exists_bound_of_continuous hc
    refine ⟨M, (norm_nonneg _).trans (hM 0), fun j x => ?_⟩
    let L : E →L[ℝ] E := r j • ContinuousLinearMap.id ℝ E
    have hL : ‖L‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
      change ‖r j • y‖ ≤ 1 * ‖y‖
      rw [norm_smul, Real.norm_of_nonneg (hr0 j).le]
      exact mul_le_mul_of_nonneg_right (hr1 j) (norm_nonneg y)
    have he : iteratedFDeriv ℝ i (c j) x =
        (iteratedFDeriv ℝ i (χ : E → ℝ) (L x)).compContinuousLinearMap fun _ => L :=
      L.iteratedFDeriv_comp_right (χ.contDiff (n := ⊤)) x (by exact_mod_cast le_top)
    rw [he]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    calc _ ≤ ‖iteratedFDeriv ℝ i (χ : E → ℝ) (L x)‖ * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hL)
      _ ≤ M := by
          rw [mul_one]
          exact hM _
  choose M hM0 hM using hM
  have hsm : ∀ j, ContDiff ℝ ∞ fun x => c j x • f x := fun j => (hcs j).smul (f.smooth ⊤)
  have hsc : ∀ j, HasCompactSupport fun x => c j x • f x := fun j => (hcc j).smul_right
  let u : ℕ → SchwartzMap E F := fun j => (hsc j).toSchwartzMap (hsm j)
  have hu : ∀ j x, u j x = c j x • f x := fun _ _ => rfl
  refine ⟨u, hsc, fun j x h => by rw [hu, h, smul_zero], ((schwartz_withSeminorms ℝ E F).tendsto_nhds_atTop u f).2 ?_⟩
  rintro ⟨k, n⟩ ε hε
  let S : ℕ → ℝ := fun i => SchwartzMap.seminorm ℝ (k + 1) i f
  let K : ℝ := (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * M i * S (n - i)) + S n
  have hS : ∀ i, 0 ≤ S i := fun i => apply_nonneg _ _
  have hK : 0 ≤ K := add_nonneg (Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hM0 i)) (hS _)) (hS n)
  have hbound : ∀ j, SchwartzMap.seminorm ℝ k n (u j - f) ≤ r j * K := by
    intro j
    refine SchwartzMap.seminorm_le_bound ℝ k n _ (mul_nonneg (hr0 j).le hK) fun x => ?_
    have hfun : (⇑(u j - f) : E → F) = (fun x => c j x • f x) - ⇑f := by
      ext y
      rfl
    rcases lt_or_ge ‖x‖ ((j : ℝ) + 1) with hx | hx
    · have hz : (⇑(u j - f) : E → F) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
        have h1 : c j y = 1 := by
          refine χ.one_of_mem_closedBall ?_
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hr0 j).le]
          change ((j : ℝ) + 1)⁻¹ * ‖y‖ ≤ 1
          rw [inv_mul_le_one₀ (by positivity)]
          exact le_of_lt hy
        rw [hfun]
        simp [h1]
      have h0 : iteratedFDeriv ℝ n (⇑(u j - f)) x = 0 := by
        rw [(hz.iteratedFDeriv ℝ n).eq_of_nhds]
        exact congrFun iteratedFDeriv_fun_zero x
      rw [h0, norm_zero, mul_zero]
      exact mul_nonneg (hr0 j).le hK
    · have hd : iteratedFDeriv ℝ n (⇑(u j - f)) x =
          iteratedFDeriv ℝ n (fun x => c j x • f x) x - iteratedFDeriv ℝ n f x := by
        rw [hfun]
        exact iteratedFDeriv_sub_apply
          ((hsm j).of_le (by exact_mod_cast le_top)).contDiffAt (f.smooth n).contDiffAt
      have h1 : ‖iteratedFDeriv ℝ n (fun x => c j x • f x) x‖ ≤
          ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * M i * ‖iteratedFDeriv ℝ (n - i) f x‖ :=
        (norm_iteratedFDeriv_smul_le (hcs j) (f.smooth ⊤) x (by exact_mod_cast le_top)).trans
          (Finset.sum_le_sum fun i _ => by
            gcongr
            exact hM i j x)
      have h2 : ‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ n (⇑(u j - f)) x‖ ≤ K := by
        rw [hd]
        calc _ ≤ ‖x‖ ^ (k + 1) * ((∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * M i *
              ‖iteratedFDeriv ℝ (n - i) f x‖) + ‖iteratedFDeriv ℝ n f x‖) := by
              gcongr
              exact (norm_sub_le _ _).trans (add_le_add h1 le_rfl)
          _ = (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * M i *
              (‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (n - i) f x‖)) +
              ‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ n f x‖ := by
              rw [mul_add, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun i _ => ?_
              ring
          _ ≤ K := by
              refine add_le_add (Finset.sum_le_sum fun i _ => ?_)
                (SchwartzMap.le_seminorm ℝ (k + 1) n f x)
              exact mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℝ (k + 1) (n - i) f x)
                (mul_nonneg (Nat.cast_nonneg _) (hM0 i))
      have hrx : 1 ≤ r j * ‖x‖ := by
        change 1 ≤ ((j : ℝ) + 1)⁻¹ * ‖x‖
        rwa [← div_eq_inv_mul, one_le_div (by positivity)]
      calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (⇑(u j - f)) x‖
          ≤ (r j * ‖x‖) * (‖x‖ ^ k * ‖iteratedFDeriv ℝ n (⇑(u j - f)) x‖) :=
            le_mul_of_one_le_left (by positivity) hrx
        _ = r j * (‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ n (⇑(u j - f)) x‖) := by ring
        _ ≤ r j * K := mul_le_mul_of_nonneg_left h2 (hr0 j).le
  have hlim : Tendsto (fun j => r j * K) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const K
    simpa [r] using h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
  exact ⟨N, fun j hj => (hbound j).trans_lt (hN j hj)⟩
end OMA.YMFree
end
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal SchwartzMap FourierTransform
noncomputable section
/-! The vacuum is cyclic: products of smeared fields on the vacuum are dense. -/
namespace OMA.YMFree
variable {ν : Measure E}

/-! ### Reaching all products of creation operators -/
/-- `n` creation operators on the vacuum. -/
def cw : (n : ℕ) → (Fin n → TestFunction) → D0
  | 0, _ => om
  | n+1, f => cr (hat (-tau) (f 0)) (hat_dec tm _) (cw n (Fin.tail f))

def Pn (n : ℕ) : Submodule ℂ D0 := Submodule.span ℂ {ψ | ∃ m, m < n ∧ ∃ f, ψ = cw m f}
lemma Pn_mono {m n : ℕ} (h : m ≤ n) : Pn m ≤ Pn n := Submodule.span_mono fun _ ⟨k, hk, hf⟩ => ⟨k, hk.trans_le h, hf⟩
def Ke (hν : Good ν) : Submodule ℂ D0 := LinearMap.ker (emb hν)
lemma cr_null (hν : Good ν) {h : E → ℂ} (hh : Dec h) {ψ : D0} (hψ : ψ ∈ Ke hν) : cr h hh ψ ∈ Ke hν := by
  have h0 : emb hν ψ = 0 := hψ
  change emb hν _ = 0
  rw [← inner_self_eq_zero (𝕜 := ℂ), cr_adj, h0, inner_zero_left]
lemma Fld_null (hν : Good ν) (f : TestFunction) {ψ : D0} (hψ : ψ ∈ Ke hν) : Fld hν f ψ ∈ Ke hν := by
  have h0 : emb hν ψ = 0 := hψ
  change emb hν _ = 0
  rw [← inner_self_eq_zero (𝕜 := ℂ), Fld_adj, h0, inner_zero_left]

lemma cr_Pn (hν : Good ν) (f : TestFunction) {n : ℕ} {ψ : D0} (hψ : ψ ∈ Pn n ⊔ Ke hν) : cr (hat (-tau) f) (hat_dec tm f) ψ ∈ Pn (n+1) ⊔ Ke hν := by
  have h : Pn n ⊔ Ke hν ≤ (Pn (n+1) ⊔ Ke hν).comap (cr (hat (-tau) f) (hat_dec tm f)) := by
    refine sup_le (Submodule.span_le.2 ?_) fun φ hφ => Submodule.mem_sup_right (cr_null hν _ hφ)
    rintro _ ⟨m, hm, g, rfl⟩
    exact Submodule.mem_sup_left (Submodule.subset_span ⟨m+1, by omega, Fin.cons f g, by simp [cw]⟩)
  exact h hψ

lemma an_cw (hν : Good ν) {h : E → ℂ} (hh : Dec h) : ∀ (n : ℕ) (f : Fin n → TestFunction), an hν h hh (cw n f) ∈ Pn n ⊔ Ke hν
  | 0, f => Submodule.mem_sup_right (by
      change emb hν _ = 0
      rw [← map_zero (emb hν)]
      refine emb_congr hν fun n x hx => ?_
      change anR ν h om0 n x = 0
      rw [an_on hx]; simp [om0])
  | n+1, f => by
      have h1 := an_cw hν hh n (Fin.tail f)
      have h2 : (∫ y, h y * hat (-tau) (f 0) y ∂ν) • cw n (Fin.tail f) + cr _ (hat_dec tm (f 0)) (an hν h hh (cw n (Fin.tail f))) ∈ Pn (n+1) ⊔ Ke hν :=
        add_mem (Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.subset_span ⟨n, by omega, _, rfl⟩))) (cr_Pn hν _ h1)
      have h3 : an hν h hh (cw (n+1) f) - ((∫ y, h y * hat (-tau) (f 0) y ∂ν) • cw n (Fin.tail f) + cr _ (hat_dec tm (f 0)) (an hν h hh (cw n (Fin.tail f)))) ∈ Ke hν := by
        change emb hν _ = 0
        rw [map_sub, sub_eq_zero]; exact ccr hν (hat_dec tm (f 0)) hh _
      have := add_mem h2 (Submodule.mem_sup_right h3)
      rwa [add_sub_cancel] at this

def RR (hν : Good ν) : Submodule ℂ D0 := Submodule.span ℂ (range (PreFields.word (fields hν) : List (ℂ × TestFunction) → D0))
lemma om_RR (hν : Good ν) : om ∈ RR hν := by unfold RR; exact Submodule.subset_span ⟨[], rfl⟩
lemma cw_reach (hν : Good ν) (n : ℕ) : ∀ f : Fin n → TestFunction, cw n f ∈ RR hν ⊔ Ke hν := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => exact fun f => Submodule.mem_sup_left (om_RR hν)
    | n+1 =>
      intro f
      have hF : ∀ ψ ∈ RR hν ⊔ Ke hν, Fld hν (f 0) ψ ∈ RR hν ⊔ Ke hν := by
        have h : RR hν ⊔ Ke hν ≤ (RR hν ⊔ Ke hν).comap (Fld hν (f 0)) := by
          refine sup_le (fun φ hφ => Submodule.mem_sup_left ?_) fun φ hφ => Submodule.mem_sup_right (Fld_null hν _ hφ)
          have h1 := (fields hν).op_R0 (1:ℂ) (f 0) hφ
          have h2 : (fields hν).op (1:ℂ) (f 0) φ = Fld hν (f 0) φ := one_smul ℂ (Fld hν (f 0) φ)
          rwa [h2] at h1
        exact h
      have hP : Pn n ⊔ Ke hν ≤ RR hν ⊔ Ke hν := sup_le (Submodule.span_le.2 (by rintro _ ⟨m, hm, g, rfl⟩; exact ih m (by omega) g)) le_sup_right
      have h1 := hF _ (ih n (by omega) (Fin.tail f))
      have h2 := hP (an_cw hν (hat_dec tp (f 0)) n (Fin.tail f))
      have h3 : cw (n+1) f = Fld hν (f 0) (cw n (Fin.tail f)) - an hν _ (hat_dec tp (f 0)) (cw n (Fin.tail f)) := (add_sub_cancel_right _ _).symm
      rw [h3]; exact sub_mem h1 h2

/-! ### Integrals against products of creation operators -/
lemma dom_mem (hν : Good ν) {n : ℕ} {a : (Fin n → E) → ℂ} (ha : Measurable a) {C : ℝ} (hC : ∀ x, Cn x → ‖a x‖ * W x ^ (10 * n) ≤ C) :
    MemLp a 2 (Measure.pi fun _ : Fin n => ν) := by
  refine ((W_mem hν n).const_mul C).mono' ha.aestronglyMeasurable ?_
  filter_upwards [cn_ae hν n] with x hx
  have hW : 0 < W x ^ (10 * n) := by have := W_one hx; positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hW]; exact hC x hx
lemma pair (hν : Good ν) {n : ℕ} {a v : (Fin n → E) → ℂ} (ha : MemLp a 2 (Measure.pi fun _ : Fin n => ν)) (hv : MemLp v 2 (Measure.pi fun _ : Fin n => ν)) :
    Integrable (fun x => (starRingEnd ℂ) (a x) * v x) (Measure.pi fun _ : Fin n => ν) := ha.star.integrable_mul hv

def Sy {n : ℕ} (v : (Fin n → E) → ℂ) : Prop := ∀ (σ : Equiv.Perm (Fin n)) x, v (x ∘ σ) = v x

/-- Splitting off one particle. -/
lemma split1 (hν : Good ν) {n : ℕ} (i : Fin (n+1)) {h : E → ℂ} {a : (Fin n → E) → ℂ} {v : (Fin (n+1) → E) → ℂ} (hs : Sy v)
    (hi : Integrable (fun x => (starRingEnd ℂ) (h (x i) * a (rem i x)) * v x) (Measure.pi fun _ : Fin (n+1) => ν)) :
    ∫ x, (starRingEnd ℂ) (h (x i) * a (rem i x)) * v x ∂(Measure.pi fun _ : Fin (n+1) => ν) =
      ∫ y, (starRingEnd ℂ) (h y) * ∫ x, (starRingEnd ℂ) (a x) * v (ins y x) ∂(Measure.pi fun _ : Fin n => ν) ∂ν := by
  haveI := hν.sf
  have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ν) i).symm
  have he : ∀ z : E × (Fin n → E), (starRingEnd ℂ) (h ((MeasurableEquiv.piFinSuccAbove (fun _ => E) i).symm z i) *
      a (rem i ((MeasurableEquiv.piFinSuccAbove (fun _ => E) i).symm z))) * v ((MeasurableEquiv.piFinSuccAbove (fun _ => E) i).symm z) =
      (starRingEnd ℂ) (h z.1) * ((starRingEnd ℂ) (a z.2) * v (ins z.1 z.2)) := by
    intro z
    obtain ⟨τ, hτ⟩ := perm_insert i
    have e0 : (MeasurableEquiv.piFinSuccAbove (fun _ => E) i).symm z = (i.insertNth z.1 z.2 : Fin (n+1) → E) := rfl
    rw [e0]
    have e1 : (i.insertNth z.1 z.2 : Fin (n+1) → E) i = z.1 := by simp
    have e2 : rem i (i.insertNth z.1 z.2 : Fin (n+1) → E) = z.2 := by funext j; simp [rem]
    have e3 : v (i.insertNth z.1 z.2 : Fin (n+1) → E) = v (ins z.1 z.2) := by rw [hτ]; exact hs _ _
    rw [e1, e2, e3, map_mul]; ring
  have h1 := mp.integral_comp' (g := fun x => (starRingEnd ℂ) (h (x i) * a (rem i x)) * v x)
  have h2 := (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hi
  simp only [Function.comp_def, he] at h1 h2
  rw [← h1]
  refine (integral_prod _ h2).trans (integral_congr_ae (Eventually.of_forall fun y => ?_))
  exact integral_const_mul ((starRingEnd ℂ) (h y)) _

/-- The slices of a square integrable function are square integrable. -/
lemma slice (hν : Good ν) {n : ℕ} {v : (Fin (n+1) → E) → ℂ} (hm : Measurable v) (hv : MemLp v 2 (Measure.pi fun _ : Fin (n+1) => ν)) :
    ∀ᵐ y ∂ν, MemLp (fun x => v (ins y x)) 2 (Measure.pi fun _ : Fin n => ν) := by
  haveI := hν.sf
  have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ν) 0).symm
  have h1 := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hv
  have h2 := ((mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 h1).prod_right_ae
  filter_upwards [h2] with y hy
  have hm2 : Measurable fun x : Fin n → E => v (ins y x) := hm.comp ((ins_meas n).comp (measurable_id.prodMk measurable_const))
  rw [memLp_two_iff_integrable_sq_norm hm2.aestronglyMeasurable]
  refine hy.congr (Eventually.of_forall fun x => ?_)
  change ‖v ((0 : Fin (n+1)).insertNth y x)‖ ^ 2 = _
  rw [Fin.insertNth_zero']

lemma cw_bd (n : ℕ) (f : Fin n → TestFunction) (k : ℕ) : ∃ C, ∀ m x, Cn x → ‖(cw n f).1 m x‖ * W x ^ k ≤ C := (cw n f).2.2.2.2 k

/-- A product of one-particle functions decreases rapidly. -/
lemma prod_bd : ∀ (n : ℕ) (f : Fin n → TestFunction) (k : ℕ), ∃ C, ∀ x : Fin n → E, Cn x → ‖∏ i, hat (-tau) (f i) (x i)‖ * W x ^ k ≤ C
  | 0, f, k => ⟨1, fun x _ => by simp [W]⟩
  | n+1, f, k => by
    obtain ⟨C, hC⟩ := prod_bd n (Fin.tail f) k
    obtain ⟨B, hB⟩ := (hat_dec tm (f 0)).2 k
    refine ⟨B * C, fun x hx => ?_⟩
    have hr : Cn (rem 0 x) := fun j => hx _
    have h1 := hB _ (hx 0); have h2 := hC _ hr
    have h3 := cone_time (hx 0); have h4 := W_one hr; have h5 := W_one hx
    rw [Fin.prod_univ_succ, norm_mul]
    have e : (∏ i : Fin n, hat (-tau) (f i.succ) (x i.succ)) = ∏ i, hat (-tau) (Fin.tail f i) (rem 0 x i) := rfl
    rw [e]
    calc _ ≤ (‖hat (-tau) (f 0) (x 0)‖ * ‖∏ i, hat (-tau) (Fin.tail f i) (rem 0 x i)‖) * ((1 + time (x 0)) * W (rem 0 x)) ^ k := by gcongr; exact W_rem 0 hx
      _ = (‖hat (-tau) (f 0) (x 0)‖ * (1 + time (x 0)) ^ k) * (‖∏ i, hat (-tau) (Fin.tail f i) (rem 0 x i)‖ * W (rem 0 x) ^ k) := by rw [mul_pow]; ring
      _ ≤ B * C := mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)
lemma prod_meas (n : ℕ) (f : Fin n → TestFunction) : Measurable fun x : Fin n → E => ∏ i, hat (-tau) (f i) (x i) :=
  Finset.measurable_prod _ fun i _ => (hat_dec tm (f i)).1.comp (measurable_pi_apply i)

lemma cw_int (hν : Good ν) : ∀ (n : ℕ) (f : Fin n → TestFunction) (v : (Fin n → E) → ℂ), Measurable v → Sy v → MemLp v 2 (Measure.pi fun _ : Fin n => ν) →
    ∫ x, (starRingEnd ℂ) ((cw n f).1 n x) * v x ∂(Measure.pi fun _ : Fin n => ν) =
      n.factorial * ∫ x, (starRingEnd ℂ) (∏ i, hat (-tau) (f i) (x i)) * v x ∂(Measure.pi fun _ : Fin n => ν)
  | 0, f, v, _, _, _ => by
    have : ∀ x, (cw 0 f).1 0 x = 1 := fun x => rfl
    simp [this]
  | n+1, f, v, hm, hs, hv => by
    obtain ⟨B, hB⟩ := (hat_dec tm (f 0)).2 (10 * (n+1)); obtain ⟨C, hC⟩ := cw_bd n (Fin.tail f) (10 * (n+1))
    have hi : ∀ i : Fin (n+1), Integrable (fun x => (starRingEnd ℂ) (hat (-tau) (f 0) (x i) * (cw n (Fin.tail f)).1 n (rem i x)) * v x) (Measure.pi fun _ : Fin (n+1) => ν) := fun i =>
      pair hν (dom_mem hν (term_meas (hat_dec tm (f 0)).1 ((cw n (Fin.tail f)).2.1 n) i) (fun x hx => term_bd hB hC i hx)) hv
    have h1 : ∫ x, (starRingEnd ℂ) ((cw (n+1) f).1 (n+1) x) * v x ∂(Measure.pi fun _ : Fin (n+1) => ν) =
        ∑ i : Fin (n+1), ∫ x, (starRingEnd ℂ) (hat (-tau) (f 0) (x i) * (cw n (Fin.tail f)).1 n (rem i x)) * v x ∂(Measure.pi fun _ : Fin (n+1) => ν) := by
      rw [← integral_finset_sum _ fun i _ => hi i]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change (starRingEnd ℂ) (∑ i, hat (-tau) (f 0) (x i) * (cw n (Fin.tail f)).1 n (rem i x)) * _ = _
      rw [map_sum, Finset.sum_mul]
    have h2 : ∫ y, (starRingEnd ℂ) (hat (-tau) (f 0) y) * ∫ x, (starRingEnd ℂ) ((cw n (Fin.tail f)).1 n x) * v (ins y x) ∂(Measure.pi fun _ : Fin n => ν) ∂ν =
        n.factorial * ∫ y, (starRingEnd ℂ) (hat (-tau) (f 0) y) * ∫ x, (starRingEnd ℂ) (∏ i, hat (-tau) (Fin.tail f i) (x i)) * v (ins y x) ∂(Measure.pi fun _ : Fin n => ν) ∂ν := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [slice hν hm hv] with y hy
      rw [cw_int hν n (Fin.tail f) (fun x => v (ins y x)) (hm.comp ((ins_meas n).comp (measurable_id.prodMk measurable_const)))
        (fun σ x => by obtain ⟨τ, hτ⟩ := perm_ins σ; beta_reduce; rw [hτ]; exact hs _ _) hy]
      ring
    have e : ∀ x : Fin (n+1) → E, ∏ i, hat (-tau) (f i) (x i) = hat (-tau) (f 0) (x 0) * ∏ i, hat (-tau) (Fin.tail f i) (rem 0 x i) := fun x => Fin.prod_univ_succ _
    obtain ⟨D, hD⟩ := prod_bd (n+1) f (10 * (n+1))
    have hi2 := pair hν (dom_mem hν (prod_meas (n+1) f) hD) hv
    simp only [e] at hi2 ⊢
    rw [split1 hν 0 (a := fun x => ∏ i, hat (-tau) (Fin.tail f i) (x i)) hs hi2, h1, Finset.sum_congr rfl fun i _ => split1 hν i hs (hi i), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, h2, Nat.factorial_succ]
    push_cast; ring

/-- Every test function is the conjugate of the momentum function of another one. -/
lemma hat_onto (g : TestFunction) : ∃ f : TestFunction, ∀ P, (starRingEnd ℂ) (hat (-tau) f P) = g P := by
  let L : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 tau⁻¹ (inv_ne_zero tau_pos.ne'))
  let g1 : 𝓢(E, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L g
  let k : 𝓢(E, ℂ) := 𝓕⁻ g1
  refine ⟨conjugateTest k, fun P => ?_⟩
  have h := congrFun (hat_conj (-tau) (conjugateTest k)) P
  have hk : conjugateTest (conjugateTest k) = k := by ext x; exact Complex.conj_conj _
  rw [h, hk, neg_neg, hat]
  have h2 : (𝓕 k : 𝓢(E, ℂ)) = g1 := FourierTransform.fourier_fourierInv_eq g1
  rw [h2]
  change g (tau⁻¹ • (tau • P)) = g P
  rw [inv_smul_smul₀ tau_pos.ne']

/-- A vector orthogonal to all products of creation operators on the vacuum is zero. -/
theorem cw_total (hν : Good ν) (u : L2 (fock ν)) (hu : ∀ n (f : Fin n → TestFunction), inner ℂ (emb hν (cw n f)) u = 0) : u = 0 := by
  haveI := hν.sf
  let g : BConf E → ℂ := u
  have hg : Measurable g := (Lp.stronglyMeasurable u).measurable
  have hg2 : MemLp g 2 (fock ν) := Lp.memLp u
  let v : (n : ℕ) → (Fin n → E) → ℂ := fun n x => g (pt n x)
  have hvm : ∀ n, Measurable (v n) := fun n => hg.comp (pt_meas n)
  have hvs : ∀ n, Sy (v n) := fun n σ x =>
    ((hg (measurableSet_singleton (g (pt n x)))).2 n σ x).2 rfl
  have hv2 : ∀ n, MemLp (v n) 2 (Measure.pi fun _ : Fin n => ν) := fun n => by
    refine ⟨(hvm n).aestronglyMeasurable, ?_⟩
    have h1 := hg2.2
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)] at h1 ⊢
    rw [fock_lint ν (hg.enorm.pow_const _)] at h1
    have h2 := (ENNReal.le_tsum n).trans_lt h1
    exact (ENNReal.mul_lt_top_iff.1 h2).elim (fun h => h.2) fun h => h.elim
      (fun h => absurd h (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))) fun h => by rw [h]; exact ENNReal.zero_lt_top
  have h0 : ∀ n (f : Fin n → TestFunction), ∫ x, (starRingEnd ℂ) ((cw n f).1 n x) * v n x ∂(Measure.pi fun _ : Fin n => ν) = 0 := fun n f => by
    have h1 := hu n f
    have hm : Measurable fun ω => (starRingEnd ℂ) (fn (cw n f).1 ω) * g ω := (Complex.continuous_conj.measurable.comp (D0_meas _)).mul hg
    have h2 : inner ℂ (emb hν (cw n f)) u = ∫ ω, (starRingEnd ℂ) (fn (cw n f).1 ω) * g ω ∂fock ν := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(D0_mem hν (cw n f)).coeFn_toLp] with ω h3
      change inner ℂ (((D0_mem hν (cw n f)).toLp _ : L2 (fock ν)) ω) (u ω) = _
      rw [h3]; exact mul_comm _ _
    have hz : ∀ (m : ℕ) (f : Fin m → TestFunction) k, k ≠ m → (cw m f).1 k = 0 := by
      intro m
      induction m with
      | zero => intro f k hk; match k with
                | 0 => exact absurd rfl hk
                | k+1 => rfl
      | succ m ih => intro f k hk; match k with
                | 0 => rfl
                | k+1 => funext x; change ∑ i, _ * (cw m (Fin.tail f)).1 k (rem i x) = 0; rw [ih _ k (by omega)]; simp
    rw [h2, fock_integral ν hm ((D0_mem hν (cw n f)).star.integrable_mul hg2), tsum_eq_single n] at h1
    · exact (mul_eq_zero.1 h1).resolve_left (inv_ne_zero (by exact_mod_cast n.factorial_ne_zero))
    · intro k hk
      have : ∀ x, fn (cw n f).1 (pt k x) = 0 := fun x => congrFun (hz n f k hk) x
      simp [this]
  have hv0 : ∀ n, v n =ᵐ[Measure.pi fun _ : Fin n => ν] 0 := fun n => by
    refine ortho hν (hv2 n) fun k => ?_
    choose f hf using fun i => hat_onto (k i)
    have h1 := h0 n f
    rw [cw_int hν n f (v n) (hvm n) (hvs n) (hv2 n)] at h1
    have h2 := (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast n.factorial_ne_zero)
    simpa only [map_prod, hf] using h2
  have hl : ∫⁻ ω, ‖g ω‖ₑ ∂fock ν = 0 := by
    rw [fock_lint ν hg.enorm, ENNReal.tsum_eq_zero]
    intro n
    have : ∫⁻ x, ‖g (pt n x)‖ₑ ∂(Measure.pi fun _ : Fin n => ν) = 0 := by
      rw [lintegral_eq_zero_iff (hvm n).enorm]
      filter_upwards [hv0 n] with x hx
      change ‖v n x‖ₑ = 0; rw [hx]; simp
    rw [this, mul_zero]
  rw [lintegral_eq_zero_iff hg.enorm] at hl
  apply Lp.ext
  filter_upwards [hl, Lp.coeFn_zero ℂ 2 (fock ν)] with ω h1 h2
  change g ω = (0 : L2 (fock ν)) ω
  rw [h2]; exact enorm_eq_zero.1 h1

/-- **The vacuum is cyclic**: the domain is dense. -/
theorem dense_dom (hν : Good ν) : Dense ((fields hν).dom : Set (space (fock ν)).carrier) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro u hu
  refine cw_total hν u fun n f => ?_
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (cw_reach hν n f)
  have : emb hν (cw n f) = emb hν a := by rw [← hab, map_add, show emb hν b = 0 from hb, add_zero]
  rw [this]; exact hu _ (Submodule.mem_map_of_mem ha)

/-- **W1** for the scalar field. -/
theorem scalar_W1 (hν : Good ν) : (fields hν).system.DomainAxioms ∧
    (fields hν).system.AdjointAxiom (starLinearEquiv ℂ : ℂ ≃ₗ⋆[ℂ] ℂ).toLinearMap :=
  ⟨(fields hν).domain_axioms (om_norm hν) (dense_dom hν), (fields hν).adjoint_axiom _ fun _ => rfl⟩

/-- The measure with the short-distance law is admissible. -/
theorem nu_good {c : ℝ} (hc : 0 ≤ c) : Good (nu c) where
  sf := inferInstance
  cone := nu_cone c
  int := by
    have hm : Measurable fun P : E => ((1 + time P) ^ 10)⁻¹ := ((measurable_const.add time_cont.measurable).pow_const _).inv
    rw [nu, integrable_withDensity_iff_integrable_smul' (wt_meas c).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have h := (integrable_one_add_norm (E := E) (μ := volume) (r := 6) (by simp; norm_num)).const_mul (c * 2 ^ 6)
    refine h.mono' (((wt_meas c).ennreal_ofReal.ennreal_toReal).smul hm).aestronglyMeasurable (Eventually.of_forall fun P => ?_)
    have hn : 0 ≤ c * 2 ^ 6 * (1 + ‖P‖) ^ (-(6:ℝ)) := by positivity
    rw [ENNReal.toReal_ofReal (wt_nn hc P)]
    by_cases hP : P ∈ forwardCone
    · have ht := cone_time hP
      have hF : F (q P) ≤ (1 + time P) ^ 4 := by
        have h1 : F (q P) ≤ q P ^ 2 := div_le_self (sq_nonneg _) (one_le_pow₀ (logw_one (cone_q hP)))
        have h2 : q P ≤ (1 + time P) ^ 2 := by unfold q minkowskiSquare; nlinarith [sq_nonneg ‖spatial P‖]
        calc _ ≤ q P ^ 2 := h1
          _ ≤ ((1 + time P) ^ 2) ^ 2 := pow_le_pow_left₀ (cone_q hP) h2 2
          _ = _ := by ring
      have h3 : 1 + ‖P‖ ≤ 2 * (1 + time P) := by linarith [cone_norm hP]
      rw [wt, indicator_of_mem hP, smul_eq_mul, Real.norm_of_nonneg (by have := F_nn (q P); positivity)]
      have e6 : (1 + ‖P‖) ^ (-(6:ℝ)) = ((1 + ‖P‖) ^ 6)⁻¹ := by rw [Real.rpow_neg (by positivity)]; norm_cast
      rw [e6]
      calc c * F (q P) * ((1 + time P) ^ 10)⁻¹ ≤ c * (1 + time P) ^ 4 * ((1 + time P) ^ 10)⁻¹ := by gcongr
        _ = c * ((1 + time P) ^ 6)⁻¹ := by field_simp
        _ ≤ c * (2 ^ 6 * ((1 + ‖P‖) ^ 6)⁻¹) := by
          gcongr
          rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
          exact pow_le_pow_left₀ (by positivity) h3 6
        _ = _ := by ring
    · rw [wt, indicator_of_notMem hP, zero_smul, norm_zero]; exact hn
end OMA.YMFree
end
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills YangMills.FieldSystem
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal SchwartzMap FourierTransform
noncomputable section
/-! The field commutes with itself at spacelike separation. -/
namespace OMA.YMFree
variable {ν : Measure E}

/-! ### Creation operators commute, and so do annihilation operators -/
def swp (n : ℕ) : Fin (n+2) × Fin (n+1) ≃ Fin (n+2) × Fin (n+1) where
  toFun p := (p.1.succAbove p.2, p.2.predAbove p.1)
  invFun p := (p.1.succAbove p.2, p.2.predAbove p.1)
  left_inv p := Prod.ext (Fin.succAbove_succAbove_predAbove _ _) (Fin.predAbove_predAbove_succAbove _ _)
  right_inv p := Prod.ext (Fin.succAbove_succAbove_predAbove _ _) (Fin.predAbove_predAbove_succAbove _ _)
lemma cr_comm {f g : E → ℂ} (hf : Dec f) (hg : Dec g) (ψ : D0) : cr f hf (cr g hg ψ) = cr g hg (cr f hf ψ) := by
  apply Subtype.ext; funext n x
  match n, x with
  | 0, x => rfl
  | 1, x => change ∑ i : Fin 1, f (x i) * 0 = ∑ i : Fin 1, g (x i) * 0; simp
  | n+2, x =>
    change ∑ i, f (x i) * ∑ j, g (x (i.succAbove j)) * ψ.1 n (fun k => x (i.succAbove (j.succAbove k))) =
      ∑ i, g (x i) * ∑ j, f (x (i.succAbove j)) * ψ.1 n (fun k => x (i.succAbove (j.succAbove k)))
    simp only [Finset.mul_sum]
    rw [← Fintype.sum_prod_type' (f := fun (i : Fin (n+2)) (j : Fin (n+1)) => f (x i) * (g (x (i.succAbove j)) * ψ.1 n (fun k => x (i.succAbove (j.succAbove k))))),
      ← Fintype.sum_prod_type' (f := fun (i : Fin (n+2)) (j : Fin (n+1)) => g (x i) * (f (x (i.succAbove j)) * ψ.1 n (fun k => x (i.succAbove (j.succAbove k)))))]
    refine Fintype.sum_equiv (swp n) _ _ ?_
    rintro ⟨i, j⟩
    change f (x i) * (g (x (i.succAbove j)) * _) = g (x (i.succAbove j)) * (f (x ((i.succAbove j).succAbove (j.predAbove i))) * ψ.1 n (fun k => x ((i.succAbove j).succAbove ((j.predAbove i).succAbove k))))
    simp only [Fin.succAbove_succAbove_predAbove, Fin.succAbove_succAbove_succAbove_predAbove]
    ring
lemma an_cc (hν : Good ν) {F : E → ℂ} (hF : Dec F) : an hν _ hF.conj.conj = an hν F hF := by
  congr 1; funext P; exact Complex.conj_conj _
lemma an_comm (hν : Good ν) {f g : E → ℂ} (hf : Dec f) (hg : Dec g) (ψ : D0) : emb hν (an hν f hf (an hν g hg ψ)) = emb hν (an hν g hg (an hν f hf ψ)) := by
  have key : ∀ φ, inner ℂ (emb hν φ) (emb hν (an hν f hf (an hν g hg ψ))) = inner ℂ (emb hν φ) (emb hν (an hν g hg (an hν f hf ψ))) := fun φ => by
    rw [← an_cc hν hf, ← an_cc hν hg, ← cr_adj, ← cr_adj, ← cr_adj, ← cr_adj, cr_comm]
    all_goals first | exact hf.conj | exact hg.conj
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ)]
  nth_rw 1 [← map_sub]
  rw [inner_sub_right, key, sub_self]

/-- The commutator number. -/
def Cm (ν : Measure E) (f g : TestFunction) : ℂ := (∫ P, hat tau f P * hat (-tau) g P ∂ν) - ∫ P, hat tau g P * hat (-tau) f P ∂ν
theorem commutator (hν : Good ν) (f g : TestFunction) (ψ : D0) :
    emb hν (Fld hν f (Fld hν g ψ)) = emb hν (Fld hν g (Fld hν f ψ)) + Cm ν f g • emb hν ψ := by
  change emb hν (cr _ (hat_dec tm f) (cr _ (hat_dec tm g) ψ + an hν _ (hat_dec tp g) ψ) + an hν _ (hat_dec tp f) (cr _ (hat_dec tm g) ψ + an hν _ (hat_dec tp g) ψ)) =
    emb hν (cr _ (hat_dec tm g) (cr _ (hat_dec tm f) ψ + an hν _ (hat_dec tp f) ψ) + an hν _ (hat_dec tp g) (cr _ (hat_dec tm f) ψ + an hν _ (hat_dec tp f) ψ)) + _
  simp only [map_add, ccr, map_smul]
  rw [cr_comm (hat_dec tm f) (hat_dec tm g), an_comm hν (hat_dec tp f) (hat_dec tp g)]
  unfold Cm; module

/-! ### Regularization -/
lemma hat_form (s : ℝ) (f : TestFunction) (P : E) : hat (s * tau) f P = ∫ x, Complex.exp (-(((s * inner ℝ P x : ℝ) : ℂ) * Complex.I)) * f x := by
  unfold hat
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  beta_reduce
  rw [smul_eq_mul, inner_smul_right, real_inner_comm, ← neg_mul, ← Complex.ofReal_neg]
  congr 4; unfold tau; field_simp

def Gg (s ε : ℝ) (f g : TestFunction) (P : E) (z : E × E) : ℂ :=
  Complex.exp (Complex.I * ((inner ℝ P (s • (z.2 - z.1)) : ℝ) : ℂ) - (ε * time P : ℝ)) * (f z.1 * g z.2)
lemma Gg_norm (s ε : ℝ) (f g : TestFunction) (P : E) (z : E × E) : ‖Gg s ε f g P z‖ = Real.exp (-ε * time P) * (‖f z.1‖ * ‖g z.2‖) := by
  unfold Gg; rw [norm_mul, norm_mul, Complex.norm_exp]; congr 2
  simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.ofReal_re]; ring
lemma Gg_int (hν : Good ν) (s : ℝ) {ε : ℝ} (hε : 0 < ε) (f g : TestFunction) :
    Integrable (Function.uncurry (Gg s ε f g)) (ν.prod ((volume : Measure E).prod volume)) := by
  haveI := hν.sf
  have h := (exp_int hν hε).mul_prod ((f.integrable (μ := (volume : Measure E))).norm.mul_prod (g.integrable (μ := (volume : Measure E))).norm)
  refine h.mono' (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall fun p => (Gg_norm s ε f g p.1 p.2).le)
  have := time_cont; have := f.continuous; have := g.continuous
  unfold Function.uncurry Gg; fun_prop
lemma reg (hν : Good ν) (s : ℝ) {ε : ℝ} (hε : 0 < ε) (f g : TestFunction) :
    Integrable (fun z : E × E => Wr ν ε (s • (z.2 - z.1)) * (f z.1 * g z.2)) ((volume : Measure E).prod volume) ∧
    ∫ P, ((Real.exp (-ε * time P) : ℝ) : ℂ) * (hat (s * tau) f P * hat (-s * tau) g P) ∂ν =
      ∫ z : E × E, Wr ν ε (s • (z.2 - z.1)) * (f z.1 * g z.2) ∂((volume : Measure E).prod volume) := by
  haveI := hν.sf
  have hG := Gg_int hν s hε f g
  have e : ∀ z : E × E, ∫ P, Gg s ε f g P z ∂ν = Wr ν ε (s • (z.2 - z.1)) * (f z.1 * g z.2) := fun z => integral_mul_const _ _
  refine ⟨by simpa only [Function.uncurry, e] using hG.integral_prod_right, ?_⟩
  simp only [← e]
  rw [← integral_integral_swap hG]
  refine integral_congr_ae (Eventually.of_forall fun P => ?_)
  beta_reduce
  rw [hat_form, hat_form, ← integral_prod_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  unfold Gg; beta_reduce
  rw [Complex.ofReal_exp]
  have : Complex.exp (Complex.I * ((inner ℝ P (s • (z.2 - z.1)) : ℝ) : ℂ) - (ε * time P : ℝ)) = Complex.exp ((-ε * time P : ℝ) : ℂ) *
      (Complex.exp (-(((s * inner ℝ P z.1 : ℝ) : ℂ) * Complex.I)) * Complex.exp (-(((-s * inner ℝ P z.2 : ℝ) : ℂ) * Complex.I))) := by
    rw [← Complex.exp_add, ← Complex.exp_add, inner_smul_right, inner_sub_right]; congr 1; push_cast; ring
  rw [this]; ring
lemma reg_lim (hν : Good ν) {F G : E → ℂ} (hF : Dec F) (hG : Dec G) :
    Tendsto (fun ε : ℝ => ∫ P, ((Real.exp (-ε * time P) : ℝ) : ℂ) * (F P * G P) ∂ν) (𝓝[>] 0) (𝓝 (∫ P, F P * G P ∂ν)) := by
  have hi := dec_int hν hG hF
  have ht := time_cont
  refine tendsto_integral_filter_of_dominated_convergence (fun P => ‖F P * G P‖) (Eventually.of_forall fun ε => ?_) ?_ hi.norm (Eventually.of_forall fun P => ?_)
  · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hi.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [hν.cone] with P hP
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
    have : 0 < ε := hε
    nlinarith [cone_time hP]
  · have h : Continuous fun ε : ℝ => ((Real.exp (-ε * time P) : ℝ) : ℂ) * (F P * G P) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds

lemma gap_cont : Continuous gap := by have := spatial_cont; have := time_cont; unfold gap; fun_prop
lemma gap_neg (z : E) : gap (-z) = gap z := by
  have hsn : spatial (-z) = -spatial z := by ext i; rfl
  have htn : time (-z) = -time z := rfl
  unfold gap; rw [hsn, htn, norm_neg, abs_neg]
lemma sl_neg {z : E} (h : z ∈ spacelike) : -z ∈ spacelike := by
  have hsn : spatial (-z) = -spatial z := by ext i; rfl
  have htn : time (-z) = -time z := rfl
  change minkowskiSquare (-z) < 0; unfold minkowskiSquare; rw [hsn, htn, norm_neg, neg_sq]; exact h

lemma gap_min {A B : Set E} (hA : IsCompact A) (hB : IsCompact B) (h : ∀ x ∈ A, ∀ y ∈ B, x - y ∈ spacelike) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ A, ∀ y ∈ B, δ ≤ gap (x - y) := by
  have c1 : Continuous fun p : E × E => gap (p.1 - p.2) := gap_cont.comp (continuous_fst.sub continuous_snd)
  rcases (A ×ˢ B).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun x hx y hy => ?_⟩
    have : (x, y) ∈ A ×ˢ B := ⟨hx, hy⟩
    rw [he] at this; exact this.elim
  · obtain ⟨p, hp, hm⟩ := (hA.prod hB).exists_isMinOn hne c1.continuousOn
    exact ⟨gap (p.1 - p.2), gap_pos (h _ hp.1 _ hp.2), fun x hx y hy => isMinOn_iff.1 hm (x, y) ⟨hx, hy⟩⟩

/-- The commutator number vanishes for compact, spacelike separated supports. -/
lemma Cm_cpt (hν : Good ν) (hi : Inv ν) (f g : TestFunction) (hf : HasCompactSupport (f : E → ℂ)) (hg : HasCompactSupport (g : E → ℂ)) (h : SpacelikeSeparated f g) : Cm ν f g = 0 := by
  haveI := hν.sf
  obtain ⟨δ, hδ, hgap⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, δ ≤ gap (x - y) := by
    exact gap_min hf hg h
  have l1 := reg_lim hν (hat_dec tp f) (hat_dec tm g)
  have l2 := reg_lim hν (hat_dec tm f) (hat_dec tp g)
  have l3 : Tendsto (fun ε : ℝ => ∫ z : E × E, (Wr ν ε (z.2 - z.1) - Wr ν ε (-(z.2 - z.1))) * (f z.1 * g z.2) ∂((volume : Measure E).prod volume)) (𝓝[>] 0) (𝓝 (∫ z : E × E, 0 ∂((volume : Measure E).prod volume))) := by
    have hfg := ((f.integrable (μ := (volume : Measure E))).norm.mul_prod (g.integrable (μ := (volume : Measure E))).norm).const_mul (2 * ∫ P, Real.exp (-δ * time P) ∂ν)
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hfg (Eventually.of_forall fun z => ?_)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have a1 := (reg hν 1 hε f g).1; have a2 := (reg hν (-1) hε f g).1
      refine (a1.sub a2).aestronglyMeasurable.congr (Eventually.of_forall fun z => ?_)
      change Wr ν ε ((1:ℝ) • (z.2 - z.1)) * _ - Wr ν ε ((-1:ℝ) • (z.2 - z.1)) * _ = _
      rw [one_smul, neg_one_smul]; ring
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine Eventually.of_forall fun z => ?_
      by_cases h0 : f z.1 = 0
      · simp [h0]
      by_cases h1 : g z.2 = 0
      · simp [h1]
      have m1 := subset_tsupport f h0; have m2 := subset_tsupport g h1
      have s1 := h _ m1 _ m2
      have g1 := hgap _ m1 _ m2
      have b1 := Wr_bd hν hi s1 hε hδ g1
      have b2 := Wr_bd hν hi (sl_neg s1) hε hδ (by rwa [gap_neg])
      rw [neg_sub] at b2 ⊢
      rw [norm_mul, norm_mul]
      gcongr
      exact (norm_sub_le _ _).trans (by linarith)
    · by_cases h0 : f z.1 = 0
      · simp [h0]
      by_cases h1 : g z.2 = 0
      · simp [h1]
      have s1 := sl_neg (h _ (subset_tsupport f h0) _ (subset_tsupport g h1))
      rw [neg_sub] at s1
      simpa using (Wr_lim hν hi s1).mul_const (f z.1 * g z.2)
  rw [integral_zero] at l3
  have e : (fun ε : ℝ => ∫ z : E × E, (Wr ν ε (z.2 - z.1) - Wr ν ε (-(z.2 - z.1))) * (f z.1 * g z.2) ∂((volume : Measure E).prod volume)) =ᶠ[𝓝[>] 0]
      fun ε => (∫ P, ((Real.exp (-ε * time P) : ℝ) : ℂ) * (hat tau f P * hat (-tau) g P) ∂ν) - ∫ P, ((Real.exp (-ε * time P) : ℝ) : ℂ) * (hat (-tau) f P * hat tau g P) ∂ν := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨a1, b1⟩ := reg hν 1 hε f g; obtain ⟨a2, b2⟩ := reg hν (-1) hε f g
    simp only [one_mul, neg_mul, neg_neg] at b1 b2
    simp only [neg_mul]
    rw [b1, b2, ← integral_sub a1 a2]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    beta_reduce
    rw [one_smul, neg_one_smul]; ring
  have := tendsto_nhds_unique (l3.congr' e) (l1.sub l2)
  unfold Cm; rw [this]; congr 1
  exact integral_congr_ae (Eventually.of_forall fun P => mul_comm _ _)

/-! ### All supports -/
def Vv (hν : Good ν) (f g : TestFunction) : ℂ := inner ℂ (emb hν om) (emb hν (Fld hν f (Fld hν g om)))
lemma Cm_eq (hν : Good ν) (f g : TestFunction) : Cm ν f g = Vv hν f g - Vv hν g f := by
  unfold Vv
  rw [commutator hν f g om, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, om_norm]; simp
lemma Vv_l (hν : Good ν) (g : TestFunction) : Continuous fun f => Vv hν f g := continuous_const.inner (Fld_cont hν _)
lemma Vv_r (hν : Good ν) (f : TestFunction) : Continuous fun g => Vv hν f g := by
  have hc : conjugateTest (conjugateTest f) = f := by ext x; exact Complex.conj_conj (f x)
  have : (fun g => Vv hν f g) = fun g => inner ℂ (emb hν (Fld hν (conjugateTest f) om)) (emb hν (Fld hν g om)) := funext fun g => by rw [Fld_adj, hc]; rfl
  rw [this]; exact continuous_const.inner (Fld_cont hν _)
theorem Cm_zero (hν : Good ν) (hi : Inv ν) (f g : TestFunction) (h : SpacelikeSeparated f g) : Cm ν f g = 0 := by
  obtain ⟨u, uc, us, ul⟩ := cutoff f; obtain ⟨v, vc, vs, vl⟩ := cutoff g
  have ts : ∀ {a b : TestFunction}, (∀ x, b x = 0 → a x = 0) → tsupport (a : E → ℂ) ⊆ tsupport (b : E → ℂ) := fun hab => closure_mono fun x hx h0 => hx (hab x h0)
  have h0 : ∀ j k, Cm ν (u j) (v k) = 0 := fun j k => Cm_cpt hν hi _ _ (uc j) (vc k) fun x hx y hy => h x (ts (us j) hx) y (ts (vs k) hy)
  have cl : ∀ g, Continuous fun f => Cm ν f g := fun g => by simp only [Cm_eq hν]; exact (Vv_l hν g).sub (Vv_r hν g)
  have cr' : ∀ f, Continuous fun g => Cm ν f g := fun f => by simp only [Cm_eq hν]; exact (Vv_r hν f).sub (Vv_l hν f)
  have h1 : ∀ k, Cm ν f (v k) = 0 := fun k => by
    refine tendsto_nhds_unique (((cl (v k)).tendsto f).comp ul) ?_
    simp only [Function.comp_def, h0]; exact tendsto_const_nhds
  refine tendsto_nhds_unique (((cr' f).tendsto g).comp vl) ?_
  simp only [Function.comp_def, h1]; exact tendsto_const_nhds

lemma comm_sm (hν : Good ν) (hi : Inv ν) (l m : ℂ) (f g : TestFunction) (h : SpacelikeSeparated f g) (ψ : D0) :
    emb hν (l • Fld hν f (m • Fld hν g ψ)) = emb hν (m • Fld hν g (l • Fld hν f ψ)) := by
  simp only [map_smul]
  rw [commutator hν f g ψ, Cm_zero hν hi f g h, zero_smul, add_zero, smul_comm]

/-- **W3: local commutativity.** -/
theorem scalar_W3 (hν : Good ν) (hi : Inv ν) : (fields hν).system.LocalCommutativity := by
  intro l m f g h d
  apply Subtype.ext
  let ψ : D0 := (fields hν).pre d
  have hψ : (fields hν).emb ψ = d.1 := (fields hν).pre_emb d
  rw [(fields hν).field_val l f _ (v := (fields hν).op m g ψ) ((fields hν).field_val m g d hψ).symm,
    (fields hν).field_val m g _ (v := (fields hν).op l f ψ) ((fields hν).field_val l f d hψ).symm]
  exact comm_sm hν hi l m f g h ψ
end OMA.YMFree
end
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal SchwartzMap FourierTransform
noncomputable section
/-! What commutes with the smeared fields commutes with their normal-ordered products. -/
namespace OMA.YMFree
variable {ν : Measure E}

def WN (hν : Good ν) : (m : ℕ) → (Fin m → TestFunction) → (D0 →ₗ[ℂ] D0)
  | 0, _ => LinearMap.id
  | m+1, h => (cr _ (hat_dec tm (h 0))).comp (WN hν m fun i => h i.succ) + (WN hν m fun i => h i.succ).comp (an hν _ (hat_dec tp (h 0)))

/-! ### Adjoints -/
def Adj (hν : Good ν) (S S' : D0 →ₗ[ℂ] D0) : Prop := ∀ φ ψ, inner ℂ (emb hν (S φ)) (emb hν ψ) = inner ℂ (emb hν φ) (emb hν (S' ψ))
lemma Adj.symm {hν : Good ν} {S S' : D0 →ₗ[ℂ] D0} (h : Adj hν S S') : Adj hν S' S := fun φ ψ => by rw [← inner_conj_symm, ← h, inner_conj_symm]
lemma Adj.null {hν : Good ν} {S S' : D0 →ₗ[ℂ] D0} (h : Adj hν S S') {φ : D0} (h0 : emb hν φ = 0) : emb hν (S φ) = 0 := by
  rw [← inner_self_eq_zero (𝕜 := ℂ), h, h0, inner_zero_left]
lemma Adj.congr {hν : Good ν} {S S' : D0 →ₗ[ℂ] D0} (h : Adj hν S S') {φ ψ : D0} (h0 : emb hν φ = emb hν ψ) : emb hν (S φ) = emb hν (S ψ) := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub]; exact h.null (by rw [map_sub, h0, sub_self])
lemma ct_ct (f : TestFunction) : conjugateTest (conjugateTest f) = f := by ext x; exact Complex.conj_conj (f x)
lemma cr_A (hν : Good ν) (f : TestFunction) : Adj hν (cr _ (hat_dec tm f)) (an hν _ (hat_dec tp (conjugateTest f))) := fun φ ψ => by
  have a1 : an hν _ (hat_dec tm f).conj = an hν (hat tau (conjugateTest f)) (hat_dec tp _) := by congr 1; rw [hat_conj, neg_neg]
  rw [cr_adj, a1]
lemma an_A (hν : Good ν) (f : TestFunction) : Adj hν (an hν _ (hat_dec tp f)) (cr _ (hat_dec tm (conjugateTest f))) := by
  have h := (cr_A hν (conjugateTest f)).symm; rwa [ct_ct] at h
lemma WN_A (hν : Good ν) : ∀ (m : ℕ) (h : Fin m → TestFunction), Adj hν (WN hν m h) (WN hν m fun i => conjugateTest (h i))
  | 0, h => fun _ _ => rfl
  | m+1, h => fun φ ψ => by
    change inner ℂ (emb hν (cr _ (hat_dec tm (h 0)) (WN hν m (fun i => h i.succ) φ) + WN hν m (fun i => h i.succ) (an hν _ (hat_dec tp (h 0)) φ))) (emb hν ψ) =
      inner ℂ (emb hν φ) (emb hν (cr _ (hat_dec tm (conjugateTest (h 0))) (WN hν m (fun i => conjugateTest (h i.succ)) ψ) + WN hν m (fun i => conjugateTest (h i.succ)) (an hν _ (hat_dec tp (conjugateTest (h 0))) ψ)))
    rw [map_add, map_add, inner_add_left, inner_add_right, cr_A hν, WN_A hν m, WN_A hν m, an_A hν, add_comm]
lemma Fld_A (hν : Good ν) (f : TestFunction) : Adj hν (Fld hν f) (Fld hν (conjugateTest f)) := Fld_adj hν f

/-! ### Passing an annihilation operator through a product -/
inductive Sp (hν : Good ν) (H : Set TestFunction) : ℕ → (D0 →ₗ[ℂ] D0) → Prop
  | zero (m) : Sp hν H m 0
  | add {m X Y} : Sp hν H m X → Sp hν H m Y → Sp hν H m (X + Y)
  | smul {m X} (c : ℂ) : Sp hν H m X → Sp hν H m (c • X)
  | wn {m k} (h : Fin k → TestFunction) : (∀ i, h i ∈ H) → k < m → Sp hν H m (WN hν k h)
lemma Sp.up {hν : Good ν} {H : Set TestFunction} {m : ℕ} {X} (h : Sp hν H m X) (g : TestFunction) (hg : g ∈ H) :
    Sp hν H (m+1) ((cr _ (hat_dec tm g)).comp X + X.comp (an hν _ (hat_dec tp g))) := by
  induction h with
  | zero => rw [LinearMap.comp_zero, LinearMap.zero_comp, add_zero]; exact Sp.zero _
  | @add X Y _ _ h1 h2 =>
    have : (cr _ (hat_dec tm g)).comp (X + Y) + (X + Y).comp (an hν _ (hat_dec tp g)) = ((cr _ (hat_dec tm g)).comp X + X.comp (an hν _ (hat_dec tp g))) + ((cr _ (hat_dec tm g)).comp Y + Y.comp (an hν _ (hat_dec tp g))) := by
      rw [LinearMap.comp_add, LinearMap.add_comp]; abel
    rw [this]; exact h1.add h2
  | @smul X c _ h1 =>
    have : (cr _ (hat_dec tm g)).comp (c • X) + (c • X).comp (an hν _ (hat_dec tp g)) = c • ((cr _ (hat_dec tm g)).comp X + X.comp (an hν _ (hat_dec tp g))) := by
      rw [LinearMap.comp_smul, LinearMap.smul_comp, smul_add]
    rw [this]; exact h1.smul c
  | @wn k h hh hk =>
    have h2 := Sp.wn (hν := hν) (H := H) (m := m+1) (k := k+1) (Fin.cons g h) (fun i => Fin.cases hg hh i) (by omega)
    exact h2
lemma Sp.lift {hν : Good ν} {H : Set TestFunction} {m : ℕ} {X} (h : Sp hν H m X) : Sp hν H (m+1) X := by
  induction h with
  | zero => exact Sp.zero _
  | add _ _ h1 h2 => exact h1.add h2
  | smul c _ h1 => exact h1.smul c
  | wn h hh hk => exact Sp.wn h hh (by omega)
theorem an_WN (hν : Good ν) (H : Set TestFunction) (g : TestFunction) : ∀ (m : ℕ) (h : Fin m → TestFunction), (∀ i, h i ∈ H) →
    ∃ X, Sp hν H m X ∧ ∀ ψ, emb hν (an hν _ (hat_dec tp g) (WN hν m h ψ)) = emb hν (WN hν m h (an hν _ (hat_dec tp g) ψ)) + emb hν (X ψ)
  | 0, h, _ => ⟨0, Sp.zero _, fun ψ => by rw [LinearMap.zero_apply, map_zero, add_zero]; rfl⟩
  | m+1, h, hh => by
    obtain ⟨X, hX, e⟩ := an_WN hν H g m (fun i => h i.succ) fun i => hh _
    let K : ℂ := ∫ y, hat tau g y * hat (-tau) (h 0) y ∂ν
    refine ⟨K • WN hν m (fun i => h i.succ) + ((cr _ (hat_dec tm (h 0))).comp X + X.comp (an hν _ (hat_dec tp (h 0)))),
      ((Sp.wn _ (fun i => hh _) (Nat.lt_succ_self m)).smul K).add (hX.up _ (hh 0)), fun ψ => ?_⟩
    change emb hν (an hν _ _ (cr _ (hat_dec tm (h 0)) (WN hν m _ ψ) + WN hν m _ (an hν _ (hat_dec tp (h 0)) ψ))) =
      emb hν (cr _ (hat_dec tm (h 0)) (WN hν m _ (an hν _ _ ψ)) + WN hν m _ (an hν _ (hat_dec tp (h 0)) (an hν _ _ ψ))) +
      emb hν (K • WN hν m _ ψ + (cr _ (hat_dec tm (h 0)) (X ψ) + X (an hν _ (hat_dec tp (h 0)) ψ)))
    have e1 := (cr_A hν (h 0)).congr (φ := an hν _ (hat_dec tp g) (WN hν m (fun i => h i.succ) ψ)) (ψ := WN hν m (fun i => h i.succ) (an hν _ (hat_dec tp g) ψ) + X ψ) (by rw [e, map_add])
    have e2 := (WN_A hν m fun i => h i.succ).congr (an_comm hν (hat_dec tp g) (hat_dec tp (h 0)) ψ)
    simp only [map_add, map_smul] at e1 ⊢
    rw [ccr, map_add, map_smul, e1, e, e2]
    abel

/-! ### Commutants -/
def Com (hν : Good ν) (T S : D0 →ₗ[ℂ] D0) : Prop := ∀ ψ, emb hν (T (S ψ)) = emb hν (S (T ψ))
lemma Com.symm {hν : Good ν} {T S : D0 →ₗ[ℂ] D0} (h : Com hν T S) : Com hν S T := fun ψ => (h ψ).symm
theorem com_WN (hν : Good ν) (H : Set TestFunction) {T T' : D0 →ₗ[ℂ] D0} (hT : Adj hν T T') (hc : ∀ f ∈ H, Com hν T (Fld hν f)) :
    ∀ (m : ℕ) (h : Fin m → TestFunction), (∀ i, h i ∈ H) → Com hν T (WN hν m h) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro h hh
    match m, h, hh, ih with
    | 0, h, hh, ih => exact fun ψ => rfl
    | m+1, h, hh, ih =>
      obtain ⟨X, hX, e⟩ := an_WN hν H (h 0) m (fun i => h i.succ) fun i => hh _
      have cX : Com hν T X := by
        have : ∀ k X, Sp hν H k X → k ≤ m + 1 → Com hν T X := fun k X hX => by
          induction hX with
          | zero => intro _ ψ; rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
          | add _ _ h1 h2 => intro hk ψ; rw [LinearMap.add_apply, LinearMap.add_apply, map_add, map_add, map_add, h1 hk, h2 hk]
          | smul c _ h1 => intro hk ψ; rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul, map_smul, h1 hk]
          | wn t ht hk' => intro hk; exact ih _ (by omega) t ht
        exact this m X hX (Nat.le_succ m)
      have c0 := ih m (Nat.lt_succ_self m) (fun i => h i.succ) fun i => hh _
      have e' : ∀ ψ, emb hν (WN hν (m+1) h ψ) = emb hν (Fld hν (h 0) (WN hν m (fun i => h i.succ) ψ) - X ψ) := fun ψ => by
        change emb hν (cr _ (hat_dec tm (h 0)) (WN hν m _ ψ) + WN hν m _ (an hν _ (hat_dec tp (h 0)) ψ)) = emb hν ((cr _ (hat_dec tm (h 0)) (WN hν m _ ψ) + an hν _ (hat_dec tp (h 0)) (WN hν m _ ψ)) - X ψ)
        rw [map_sub, map_add, map_add, e]; abel
      intro ψ
      rw [hT.congr (e' ψ), e', map_sub, map_sub, map_sub, cX ψ, hc _ (hh 0), (Fld_A hν (h 0)).congr (c0 ψ)]
end OMA.YMFree
end
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal SchwartzMap FourierTransform
noncomputable section
/-! The Poincaré group acts on the Fock space, and the field is covariant. -/
namespace OMA.YMFree
variable {ν : Measure E}

/-! ### The group -/
def pone : PoincareCoordinates := (⟨1, by simp, fun _ => rfl, fun _ => Iff.rfl⟩, 0)
def lmul (g h : ProperLorentz) : ProperLorentz :=
  ⟨g.val * h.val, by
    have e : (g.val * h.val).val.toLinearMap = g.val.val.toLinearMap * h.val.val.toLinearMap := rfl
    rw [e, map_mul, g.2.1, h.2.1, one_mul],
   fun x => (g.2.2.1 (h.val.val x)).trans (h.2.2.1 x), fun x => (g.2.2.2 (h.val.val x)).trans (h.2.2.2 x)⟩
def pmul (s t : PoincareCoordinates) : PoincareCoordinates := (lmul s.1 t.1, s.1.val.val t.2 + s.2)
lemma tr_mul (g h : ProperLorentz) (v : E) : tr (lmul g h) v = tr h (tr g v) := by
  change th (((g.val * h.val)⁻¹).val (th v)) = th ((h.val⁻¹).val (th (th ((g.val⁻¹).val (th v)))))
  rw [th_th, mul_inv_rev]; rfl
lemma tr_one (v : E) : tr pone.1 v = v := by
  change th (((1 : (E →L[ℝ] E)ˣ)⁻¹).val (th v)) = v
  rw [inv_one]; exact th_th v
lemma tr_add (g : ProperLorentz) (v w : E) : tr g (v + w) = tr g v + tr g w := map_add (trg g).val.val v w
lemma tr_sum (g : ProperLorentz) {n : ℕ} (x : Fin n → E) : ∑ i, tr g (x i) = tr g (∑ i, x i) := (map_sum (trg g).val.val x _).symm

/-! ### Action on configurations -/
def mv (g : ProperLorentz) (ω : BConf E) : BConf E := pt ω.1 fun i => tr g (ω.2 i)
lemma mv_pt (g : ProperLorentz) {n : ℕ} (x : Fin n → E) : mv g (pt n x) = pt n (tr g ∘ x) := rfl
lemma trn_meas (g : ProperLorentz) (n : ℕ) : Measurable fun x : Fin n → E => tr g ∘ x := measurable_pi_lambda _ fun i => (tr_meas g).comp (measurable_pi_apply i)
lemma mv_meas (g : ProperLorentz) : Measurable (mv g) := fun s hs =>
  ⟨MeasurableSpace.measurableSet_iInf.2 fun n => ((pt_meas n).comp (trn_meas g n)) hs, fun n σ x => hs.2 n σ (tr g ∘ x)⟩
lemma tr_mp (hi : Inv ν) (g : ProperLorentz) : MeasurePreserving (tr g) ν ν := hi (trg g)
lemma trn_mp (hν : Good ν) (hi : Inv ν) (g : ProperLorentz) (n : ℕ) :
    MeasurePreserving (fun x : Fin n → E => tr g ∘ x) (Measure.pi fun _ => ν) (Measure.pi fun _ => ν) := by
  haveI := hν.sf
  exact measurePreserving_pi _ _ fun _ => tr_mp hi g
lemma mv_mp (hν : Good ν) (hi : Inv ν) (g : ProperLorentz) : MeasurePreserving (mv g) (fock ν) (fock ν) := by
  refine ⟨mv_meas g, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply (mv_meas g) hs, ← lintegral_indicator_one hs, ← lintegral_indicator_one (mv_meas g hs),
    fock_lint ν (measurable_one.indicator hs), fock_lint ν (measurable_one.indicator (mv_meas g hs))]
  refine tsum_congr fun n => ?_
  exact congrArg (((n.factorial : ℝ≥0∞)⁻¹) * ·) ((trn_mp hν hi g n).lintegral_comp ((measurable_one.indicator hs).comp (pt_meas n)))

def tot (ω : BConf E) : E := btotal id ω
lemma tot_meas : Measurable tot := btotal_meas id measurable_id
lemma tot_mv (g : ProperLorentz) (ω : BConf E) : tot (mv g ω) = tr g (tot ω) := tr_sum g ω.2

abbrev Tr (ν : Measure E) (a : E) : L2 (fock ν) →L[ℂ] L2 (fock ν) := transOp (fock ν) tot tot_meas a
def Lo (hν : Good ν) (hi : Inv ν) (g : ProperLorentz) : L2 (fock ν) →ₗᵢ[ℂ] L2 (fock ν) := Lp.compMeasurePreservingₗᵢ ℂ (mv g) (mv_mp hν hi g)
lemma Lo_ae (hν : Good ν) (hi : Inv ν) (g : ProperLorentz) (u : L2 (fock ν)) : Lo hν hi g u =ᵐ[fock ν] fun ω => u (mv g ω) :=
  Lp.coeFn_compMeasurePreserving u (mv_mp hν hi g)
lemma Tr_ae (a : E) (u : L2 (fock ν)) : Tr ν a u =ᵐ[fock ν] fun ω => phase tot a ω * u ω := mulOp_ae _ _ _ u
def Un (hν : Good ν) (hi : Inv ν) (s : PoincareCoordinates) : L2 (fock ν) →L[ℂ] L2 (fock ν) := (Tr ν s.2).comp (Lo hν hi s.1).toContinuousLinearMap
lemma Un_ae (hν : Good ν) (hi : Inv ν) (s : PoincareCoordinates) (u : L2 (fock ν)) : Un hν hi s u =ᵐ[fock ν] fun ω => phase tot s.2 ω * u (mv s.1 ω) := by
  filter_upwards [Tr_ae s.2 (Lo hν hi s.1 u), Lo_ae hν hi s.1 u] with ω h1 h2
  change Tr ν s.2 (Lo hν hi s.1 u) ω = _; rw [h1, h2]
lemma Un_norm (hν : Good ν) (hi : Inv ν) (s) (u : L2 (fock ν)) : ‖Un hν hi s u‖ = ‖u‖ :=
  (transOp_norm (fock ν) tot tot_meas s.2 _).trans ((Lo hν hi s.1).norm_map u)
lemma Un_one (hν : Good ν) (hi : Inv ν) (a : E) : Un hν hi (pone.1, a) = Tr ν a := by
  ext1 u; apply Lp.ext
  filter_upwards [Un_ae hν hi (pone.1, a) u, Tr_ae a u] with ω h1 h2
  rw [h1, h2]
  have : mv pone.1 ω = ω := by change pt ω.1 _ = ω; simp only [tr_one]; rfl
  rw [this]
lemma Un_mul (hν : Good ν) (hi : Inv ν) (s t) : Un hν hi (pmul s t) = (Un hν hi s).comp (Un hν hi t) := by
  ext1 u; apply Lp.ext
  filter_upwards [Un_ae hν hi (pmul s t) u, Un_ae hν hi s (Un hν hi t u), (mv_mp hν hi s.1).quasiMeasurePreserving.ae (Un_ae hν hi t u)] with ω h1 h2 h3
  rw [h1, ContinuousLinearMap.comp_apply, h2, h3]
  have e1 : mv (pmul s t).1 ω = mv t.1 (mv s.1 ω) := by
    change pt ω.1 _ = pt ω.1 _
    congr 1; funext i; exact tr_mul _ _ _
  have e2 : phase tot (pmul s t).2 ω = phase tot s.2 ω * phase tot t.2 (mv s.1 ω) := by
    unfold phase; rw [← Complex.exp_add, tot_mv, ← tr_inner]
    change Complex.exp (((inner ℝ (tot ω) (s.1.val.val t.2 + s.2) : ℝ) : ℂ) * _) = _
    rw [inner_add_right]; congr 1; push_cast; ring
  rw [e1, e2, mul_assoc]

/-! ### Action on nice functions -/
def Rm (s : PoincareCoordinates) (ψ : Raw) : Raw := fun n x => phase (fun x : Fin n → E => ∑ i, x i) s.2 x * ψ n (tr s.1 ∘ x)
lemma time_tr (g : ProperLorentz) {P : E} (hP : P ∈ forwardCone) : time P ≤ 2 * ‖g.val.val‖ * time (tr g P) := by
  have h1 : P = th (g.val.val (th (tr g P))) := by unfold tr; rw [th_th, lor_inv', th_th]
  have h2 : tr g P ∈ forwardCone := (tr_cone g P).2 hP
  have nth : ∀ v, ‖th v‖ = ‖v‖ := fun v => by
    have a := norm_split (th v); have b := norm_split v
    rw [th_spatial, th_time, norm_neg, ← b] at a
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 a
  calc time P ≤ ‖P‖ := (le_abs_self _).trans (PiLp.norm_apply_le P timeAxis)
    _ = ‖g.val.val (th (tr g P))‖ := by conv_lhs => rw [h1, nth]
    _ ≤ ‖g.val.val‖ * ‖tr g P‖ := by rw [← nth (tr g P)]; exact g.val.val.le_opNorm _
    _ ≤ ‖g.val.val‖ * (2 * time (tr g P)) := by gcongr; exact cone_norm h2
    _ = _ := by ring
lemma cn_tr (g : ProperLorentz) {n : ℕ} {x : Fin n → E} : Cn (tr g ∘ x) ↔ Cn x := forall_congr' fun i => tr_cone g (x i)
lemma W_tr (g : ProperLorentz) {R : ℝ} (hR : ‖g.val.val‖ ≤ R) {n : ℕ} {x : Fin n → E} (hx : Cn x) : W x ≤ (1 + 2 * R) * W (tr g ∘ x) := by
  have hR0 := (norm_nonneg _).trans hR
  have h2 := W_one ((cn_tr g).2 hx)
  have h1 : ∑ i, time (x i) ≤ 2 * R * ∑ i, time (tr g (x i)) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => (time_tr g (hx i)).trans ?_
    have := cone_time ((tr_cone g _).2 (hx i)); gcongr
  have e : W (tr g ∘ x) = 1 + ∑ i, time (tr g (x i)) := rfl
  unfold W at h2 ⊢; simp only [Function.comp] at h2 ⊢; nlinarith
lemma Rm_bd (s : PoincareCoordinates) {R : ℝ} (hR : ‖s.1.val.val‖ ≤ R) {ψ : Raw} {k : ℕ} {C : ℝ} (hC : ∀ n x, Cn x → ‖ψ n x‖ * W x ^ k ≤ C) (n : ℕ) (x : Fin n → E) (hx : Cn x) :
    ‖Rm s ψ n x‖ * W x ^ k ≤ (1 + 2 * R) ^ k * C := by
  have hR0 := (norm_nonneg _).trans hR
  have h1 := hC n _ ((cn_tr s.1).2 hx)
  have h2 := W_one hx
  unfold Rm; rw [norm_mul, phase_norm, one_mul]
  calc _ ≤ ‖ψ n (tr s.1 ∘ x)‖ * ((1 + 2*R) * W (tr s.1 ∘ x)) ^ k := by gcongr; exact W_tr s.1 hR hx
    _ = (1 + 2*R)^k * (‖ψ n (tr s.1 ∘ x)‖ * W (tr s.1 ∘ x) ^ k) := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr
lemma sum_meas (n : ℕ) : Measurable fun x : Fin n → E => ∑ i, x i := Finset.measurable_sum _ fun i _ => measurable_pi_apply i
def Rn (s : PoincareCoordinates) (ψ : D0) : D0 := ⟨Rm s ψ.1, fun n => (phase_meas _ (sum_meas n) s.2).mul ((ψ.2.1 n).comp (trn_meas s.1 n)),
  fun n σ x => by
    unfold Rm phase
    beta_reduce
    rw [show ∑ i, (x ∘ σ) i = ∑ i, x i from Equiv.sum_comp σ x]
    exact congrArg _ (ψ.2.2.1 n σ (tr s.1 ∘ x)),
  by obtain ⟨N, hN⟩ := ψ.2.2.2.1; exact ⟨N, fun n hn => by funext x; unfold Rm; rw [hN n hn]; simp⟩,
  fun k => by obtain ⟨C, hC⟩ := ψ.2.2.2.2 k; exact ⟨_, Rm_bd s le_rfl hC⟩⟩
lemma Un_emb (hν : Good ν) (hi : Inv ν) (s) (ψ : D0) : Un hν hi s (emb hν ψ) = emb hν (Rn s ψ) := by
  apply Lp.ext
  have h0 := (D0_mem hν ψ).coeFn_toLp
  filter_upwards [Un_ae hν hi s (emb hν ψ), (mv_mp hν hi s.1).quasiMeasurePreserving.ae h0, (D0_mem hν (Rn s ψ)).coeFn_toLp] with ω h1 h2 h3
  rw [h1]
  change _ * ((D0_mem hν ψ).toLp _ : L2 (fock ν)) (mv s.1 ω) = ((D0_mem hν (Rn s ψ)).toLp _ : L2 (fock ν)) ω
  rw [h2, h3]; rfl

/-! ### Test functions -/
def tst (s : PoincareCoordinates) (f : TestFunction) : TestFunction :=
  SchwartzMap.compSubConstCLM ℂ s.2 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.unitsEquiv ℝ E (s.1.val⁻¹)) f)
lemma tst_apply (s) (f : TestFunction) (x : E) : tst s f x = f ((s.1.val⁻¹).val (x - s.2)) := rfl
lemma hat_tst (c : ℝ) (s : PoincareCoordinates) (f : TestFunction) (P : E) :
    hat c (tst s f) P = Complex.exp (((-2 * Real.pi * c * inner ℝ P s.2 : ℝ) : ℂ) * Complex.I) * hat c f (tr s.1 P) := by
  have e : ∀ (g : 𝓢(E, ℂ)) (w : E), (𝓕 g : 𝓢(E, ℂ)) w = ∫ v, Complex.exp (↑(-2 * Real.pi * inner ℝ v w) * Complex.I) • g v := fun g w => by
    rw [SchwartzMap.fourier_coe]; exact Real.fourier_eq' _ _
  have hemb : MeasurableEmbedding fun v => s.1.val.val v := (ContinuousLinearEquiv.unitsEquiv ℝ E s.1.val).toHomeomorph.measurableEmbedding
  unfold hat
  rw [e, e, ← integral_const_mul]
  rw [← integral_add_right_eq_self (μ := (volume : Measure E)) _ s.2, ← (vol_lor s.1).integral_comp hemb]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  beta_reduce
  rw [tst_apply, add_sub_cancel_right, lor_inv, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [inner_smul_right, inner_smul_right, inner_add_left, real_inner_comm P, tr_inner, real_inner_comm P s.2, real_inner_comm v]
  push_cast; ring
lemma tau_id : 2 * Real.pi * tau = 1 := by unfold tau; field_simp

lemma ph_sum (a : E) {n : ℕ} (i : Fin (n+1)) (x : Fin (n+1) → E) :
    phase (fun x : Fin (n+1) → E => ∑ i, x i) a x = Complex.exp (((inner ℝ (x i) a : ℝ) : ℂ) * Complex.I) * phase (fun x : Fin n → E => ∑ i, x i) a (rem i x) := by
  unfold phase; beta_reduce; rw [← Complex.exp_add, Fin.sum_univ_succAbove _ i, inner_add_left]; change _ = Complex.exp (_ + ((inner ℝ (∑ j, x (i.succAbove j)) a : ℝ) : ℂ) * _); congr 1; push_cast; ring

/-- **Covariance on nice functions.** -/
theorem cov (hν : Good ν) (hi : Inv ν) (s : PoincareCoordinates) (f : TestFunction) (ψ : D0) : Rn s (Fld hν f ψ) = Fld hν (tst s f) (Rn s ψ) := by
  apply Subtype.ext; funext n x
  have hm : ∀ P, hat (-tau) (tst s f) P = Complex.exp (((inner ℝ P s.2 : ℝ) : ℂ) * Complex.I) * hat (-tau) f (tr s.1 P) := fun P => by
    rw [hat_tst, show -2 * Real.pi * -tau * inner ℝ P s.2 = inner ℝ P s.2 by linear_combination (inner ℝ P s.2) * tau_id]
  have hp : ∀ P, hat tau (tst s f) P = Complex.exp (-(((inner ℝ P s.2 : ℝ) : ℂ) * Complex.I)) * hat tau f (tr s.1 P) := fun P => by
    rw [hat_tst]; congr 2; rw [← neg_mul]; congr 1
    have : -2 * Real.pi * tau * inner ℝ P s.2 = -inner ℝ P s.2 := by linear_combination (-inner ℝ P s.2) * tau_id
    rw [this]; push_cast; rfl
  have c1 : phase (fun x : Fin n → E => ∑ i, x i) s.2 x * crR (hat (-tau) f) ψ.1 n (tr s.1 ∘ x) = crR (hat (-tau) (tst s f)) (Rm s ψ.1) n x := by
    match n, x with
    | 0, x => exact mul_zero _
    | n+1, x =>
      change _ * ∑ i, _ = ∑ i, _
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [ph_sum s.2 i, hm]; unfold Rm
      change _ * (hat (-tau) f (tr s.1 (x i)) * ψ.1 n (tr s.1 ∘ rem i x)) = _; ring
  have c2 : phase (fun x : Fin n → E => ∑ i, x i) s.2 x * anR ν (hat tau f) ψ.1 n (tr s.1 ∘ x) = anR ν (hat tau (tst s f)) (Rm s ψ.1) n x := by
    by_cases hx : x ∈ cset n
    · have hx' : Cn (tr s.1 ∘ x) := (cn_tr s.1).2 hx
      rw [an_on hx', an_on hx, ← integral_const_mul]
      have hemb : MeasurableEmbedding (tr s.1) := (ContinuousLinearEquiv.unitsEquiv ℝ E (trg s.1).val).toHomeomorph.measurableEmbedding
      rw [← (tr_mp hi s.1).integral_comp hemb]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      beta_reduce
      rw [hp]; unfold Rm
      have h0 := ph_sum s.2 0 (ins y x)
      have e0 : rem 0 (ins y x) = x := by funext j; simp [rem, ins]
      have e1 : (ins y x : Fin (n+1) → E) 0 = y := rfl
      have e2 : tr s.1 ∘ ins y x = ins (tr s.1 y) (tr s.1 ∘ x) := by
        funext i; refine Fin.cases ?_ (fun j => ?_) i
        · rfl
        · simp [ins]
      rw [h0, e0, e1, e2, Complex.exp_neg]
      have := Complex.exp_ne_zero (((inner ℝ y s.2 : ℝ) : ℂ) * Complex.I)
      field_simp
    · have hx' : tr s.1 ∘ x ∉ cset n := fun h => hx ((cn_tr s.1).1 h)
      unfold anR; rw [indicator_of_notMem hx, indicator_of_notMem hx', mul_zero]
  change _ * (crR _ ψ.1 n _ + anR ν _ ψ.1 n _) = crR _ (Rm s ψ.1) n x + anR ν _ (Rm s ψ.1) n x
  rw [mul_add, c1, c2]

lemma Rn_om (s) : Rn s om = om := by
  apply Subtype.ext; funext n x
  match n with
  | 0 => change phase _ _ x * 1 = 1; simp [phase]
  | n+1 => exact mul_zero _

/-! ### Strong continuity -/
instance fcU : FirstCountableTopology (E →L[ℝ] E)ˣ := by
  haveI : FirstCountableTopology (E →L[ℝ] E)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.isInducing.firstCountableTopology
  exact Units.isEmbedding_embedProduct.isInducing.firstCountableTopology
instance : FirstCountableTopology ProperLorentz := Topology.IsInducing.subtypeVal.firstCountableTopology

lemma cont_nice (hν : Good ν) (ψ : D0) (hc : ∀ n, Continuous (ψ.1 n)) : Continuous fun s => emb hν (Rn s ψ) := by
  rw [continuous_iff_continuousAt]; intro s0
  obtain ⟨N, hN⟩ := ψ.2.2.2.1
  obtain ⟨C, hC⟩ := ψ.2.2.2.2 (10 * N)
  let R : ℝ := ‖s0.1.val.val‖ + 1
  have hnc : Continuous fun s : PoincareCoordinates => ‖s.1.val.val‖ := (Units.continuous_val.comp (continuous_subtype_val.comp continuous_fst)).norm
  have hR : ∀ᶠ s : PoincareCoordinates in 𝓝 s0, ‖s.1.val.val‖ ≤ R := (hnc.tendsto s0).eventually_le_const (by simp [R])
  have hR0 : ‖s0.1.val.val‖ ≤ R := by simp [R]
  let B : ℝ := (1 + 2 * R) ^ (10 * N) * C
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsq : ∀ s, ‖emb hν (Rn s ψ) - emb hν (Rn s0 ψ)‖ ^ 2 = ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ * ∫ x, ‖Rm s ψ.1 n x - Rm s0 ψ.1 n x‖ ^ 2 ∂(Measure.pi fun _ : Fin n => ν) := fun s => by
    rw [← map_sub]
    have h1 : ((‖emb hν (Rn s ψ - Rn s0 ψ)‖ ^ 2 : ℝ) : ℂ) = inner ℂ (emb hν (Rn s ψ - Rn s0 ψ)) (emb hν (Rn s ψ - Rn s0 ψ)) := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [emb_inner, tsum_eq_sum (s := Finset.range N)] at h1
    · have h2 : ((‖emb hν (Rn s ψ - Rn s0 ψ)‖ ^ 2 : ℝ) : ℂ) = ((∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ * ∫ x, ‖Rm s ψ.1 n x - Rm s0 ψ.1 n x‖ ^ 2 ∂(Measure.pi fun _ : Fin n => ν) : ℝ) : ℂ) := by
        rw [h1, Complex.ofReal_sum]; refine Finset.sum_congr rfl fun n _ => ?_
        rw [Complex.ofReal_mul, ← integral_complex_ofReal]; congr 1
        · push_cast; rfl
        · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          change (starRingEnd ℂ) (Rm s ψ.1 n x - Rm s0 ψ.1 n x) * (Rm s ψ.1 n x - Rm s0 ψ.1 n x) = _
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      exact Complex.ofReal_injective h2
    · intro n hn
      have hn' : N ≤ n := by simpa using hn
      have : (Rn s ψ - Rn s0 ψ).1 n = 0 := by
        funext x; change Rm s ψ.1 n x - Rm s0 ψ.1 n x = 0; unfold Rm; rw [hN n hn']; simp
      simp [this]
  have hlim : Tendsto (fun s => ‖emb hν (Rn s ψ) - emb hν (Rn s0 ψ)‖ ^ 2) (𝓝 s0) (𝓝 0) := by
    simp only [hsq]
    rw [← Finset.sum_const_zero (s := Finset.range N)]
    refine tendsto_finset_sum _ fun n hn => ?_
    rw [← mul_zero ((n.factorial : ℝ)⁻¹)]
    refine Tendsto.const_mul _ ?_
    rw [← integral_zero (Fin n → E) ℝ (μ := Measure.pi fun _ : Fin n => ν)]
    refine tendsto_integral_filter_of_dominated_convergence (fun x => (2 * B) ^ 2 * (W x ^ (10 * N))⁻¹) (Eventually.of_forall fun s => ?_) ?_
      ((W_int hν (Finset.mem_range.1 hn).le).const_mul _) (Eventually.of_forall fun x => ?_)
    · exact ((((Rn s ψ).2.1 n).sub ((Rn s0 ψ).2.1 n)).norm.pow_const 2).aestronglyMeasurable
    · filter_upwards [hR] with s hs
      filter_upwards [cn_ae hν n] with x hx
      have h1 := Rm_bd s hs hC n x hx; have h2 := Rm_bd s0 hR0 hC n x hx
      have hW : 1 ≤ W x ^ (10 * N) := one_le_pow₀ (W_one hx)
      have h3 : ‖Rm s ψ.1 n x - Rm s0 ψ.1 n x‖ * W x ^ (10*N) ≤ 2 * B := by
        calc _ ≤ (‖Rm s ψ.1 n x‖ + ‖Rm s0 ψ.1 n x‖) * W x ^ (10*N) := by gcongr; exact norm_sub_le _ _
          _ ≤ _ := by rw [add_mul]; linarith
      rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      set z := ‖Rm s ψ.1 n x - Rm s0 ψ.1 n x‖
      have hz : 0 ≤ z := norm_nonneg _
      calc z ^ 2 * W x ^ (10*N) ≤ z ^ 2 * (W x ^ (10*N)) ^ 2 := by gcongr; nlinarith
        _ = (z * W x ^ (10*N)) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) h3 2
    · have hct : Continuous fun s : PoincareCoordinates => Rm s ψ.1 n x := by
        unfold Rm phase
        refine Continuous.mul (by fun_prop) ((hc n).comp (continuous_pi fun i => ?_))
        have hinv : Continuous fun s : PoincareCoordinates => (s.1.val⁻¹).val := Units.continuous_val.comp (continuous_inv.comp (continuous_subtype_val.comp continuous_fst))
        exact th.continuous.comp (hinv.clm_apply continuous_const)
      have h0 : Tendsto (fun s => ‖Rm s ψ.1 n x - Rm s0 ψ.1 n x‖ ^ 2) (𝓝 s0) (𝓝 (‖Rm s0 ψ.1 n x - Rm s0 ψ.1 n x‖ ^ 2)) := ((hct.sub continuous_const).norm.pow 2).tendsto s0
      rwa [sub_self, norm_zero, zero_pow two_ne_zero] at h0
  have := (Real.continuous_sqrt.tendsto 0).comp hlim
  simpa [Function.comp_def, Real.sqrt_sq] using this

lemma cw_cont : ∀ (n : ℕ) (f : Fin n → TestFunction) (m : ℕ), Continuous ((cw n f).1 m)
  | 0, _, 0 => continuous_const
  | 0, _, _+1 => continuous_const
  | _+1, _, 0 => continuous_const
  | n+1, f, m+1 => by
    change Continuous fun x : Fin (m+1) → E => ∑ i, hat (-tau) (f 0) (x i) * (cw n (Fin.tail f)).1 m (rem i x)
    have h1 : Continuous (hat (-tau) (f 0)) := (𝓕 (f 0) : 𝓢(E, ℂ)).continuous.comp (continuous_const_smul _)
    have h2 := cw_cont n (Fin.tail f) m
    exact continuous_finset_sum _ fun i _ => (h1.comp (continuous_apply i)).mul (h2.comp (continuous_pi fun j => continuous_apply _))

lemma Un_cont (hν : Good ν) (hi : Inv ν) (u : L2 (fock ν)) : Continuous fun s => Un hν hi s u := by
  let V : Submodule ℂ (L2 (fock ν)) :=
    { carrier := {u | Continuous fun s => Un hν hi s u}
      zero_mem' := by simp only [mem_setOf_eq, map_zero]; exact continuous_const
      add_mem' := fun {a b} ha hb => by simp only [mem_setOf_eq, map_add]; exact ha.add hb
      smul_mem' := fun c a ha => by simp only [mem_setOf_eq, map_smul]; exact ha.const_smul c }
  have hcl : V.topologicalClosure ≤ V := by
    intro a ha
    change Continuous fun s => Un hν hi s a
    refine continuous_of_uniform_approx_of_continuous fun U hU => ?_
    obtain ⟨ε, hε, hU⟩ := Metric.mem_uniformity_dist.1 hU
    obtain ⟨b, hb, hab⟩ := Metric.mem_closure_iff.1 (show a ∈ closure (V : Set (L2 (fock ν))) from ha) ε hε
    refine ⟨fun s => Un hν hi s b, hb, fun s => hU ?_⟩
    rw [dist_eq_norm, ← map_sub, Un_norm, ← dist_eq_norm]; exact hab
  have hd : V.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro v hv
    refine cw_total hν v fun n f => hv _ ?_
    change Continuous fun s => Un hν hi s (emb hν (cw n f))
    simp only [Un_emb]; exact cont_nice hν _ (cw_cont n f)
  exact hcl (by rw [hd]; trivial)

/-- **The Poincaré action.** -/
def action (hν : Good ν) (hi : Inv ν) : PoincareAction (space (fock ν)) one where
  Symmetry := PoincareCoordinates
  one := ⟨pone⟩
  mul := ⟨pmul⟩
  topology := inferInstance
  onStates := Un hν hi
  onLabels := fun _ => LinearEquiv.refl ℂ _
  onTests := tst
  pureTranslation := fun a => (pone.1, a)
  identity := (Un_one hν hi 0).trans (transOp_zero (fock ν) tot tot_meas)
  composition := Un_mul hν hi
  unitary := Un_norm hν hi
  stronglyContinuous := Un_cont hν hi
  coordinates := Homeomorph.refl _
  identityCoordinates := ⟨rfl, rfl⟩
  productCoordinates := fun _ _ => ⟨rfl, rfl⟩
  translationCoordinates := fun _ => ⟨rfl, rfl⟩
  pullback := fun _ _ _ => rfl
  translationZero := rfl
  translationAdd := fun x y => by
    refine Prod.ext (Subtype.ext (one_mul _).symm) ?_
    change x + y = y + x; exact add_comm _ _
end OMA.YMFree
end
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal SchwartzMap FourierTransform
noncomputable section
/-! Product kernels, the averaging formula, limits of kernels. -/
namespace OMA.YMFree
variable {ν : Measure E}

/-! ### Products of one-particle functions -/
def prd {m : ℕ} (q : Fin m → E → ℂ) : Ker m := fun z => ∏ i, q i (z i)
lemma hd_prd {m : ℕ} (q : Fin (m+1) → E → ℂ) (P : E) : hd P (prd q) = fun z => q 0 P * prd (fun i => q i.succ) z := by
  funext z; change ∏ i, q i ((Fin.cons P z : Fin (m+1) → E) i) = _
  rw [Fin.prod_univ_succ]; rfl
structure PG (q : E → ℂ) (B : ℝ) (M : ℕ) : Prop where
  meas : Measurable q
  one : 1 ≤ B
  bd : ∀ P, ‖q P‖ ≤ B * (1 + ‖P‖) ^ M
lemma prd_meas {m : ℕ} {q : Fin m → E → ℂ} {B : ℝ} {M : ℕ} (h : ∀ i, PG (q i) B M) : Measurable (prd q) :=
  Finset.measurable_prod _ fun i _ => (h i).meas.comp (measurable_pi_apply i)
lemma prd_PB {m : ℕ} {q : Fin m → E → ℂ} {B : ℝ} {M : ℕ} (h : ∀ i, PG (q i) B M) : PB (B ^ m) M (prd q) := fun z => by
  unfold prd; rw [norm_prod]
  refine (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => (h i).bd (z i)).trans (le_of_eq ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
lemma prd_KG {m : ℕ} {q : Fin m → E → ℂ} {B : ℝ} {M : ℕ} (h : ∀ i, PG (q i) B M) : KG (prd q) := ⟨prd_meas h, _, _, prd_PB h⟩
theorem Nk_prd (hν : Good ν) {m : ℕ} {q : Fin (m+1) → E → ℂ} {B : ℝ} {M : ℕ} (h : ∀ i, PG (q i) B M) (ψ : D0) {n : ℕ} {x : Fin n → E} (hx : Cn x) :
    Nk ν (m+1) (prd q) ψ.1 n x = crR (q 0) (Nk ν m (prd fun i => q i.succ) ψ.1) n x + Nk ν m (prd fun i => q i.succ) (anR ν (fun y => q 0 (-y)) ψ.1) n x := by
  haveI := hν.sf
  have e1 : crp (fun P => Nk ν m (hd P (prd q)) ψ.1) n x = crR (q 0) (Nk ν m (prd fun i => q i.succ) ψ.1) n x := by
    match n, x with
    | 0, x => rfl
    | n+1, x => refine Finset.sum_congr rfl fun i _ => ?_
                beta_reduce; rw [hd_prd]; exact Nk_sp _ m _ _ _ _
  have e2 : ∫ y, Nk ν m (hd (-y) (prd q)) (sh y ψ.1) n x ∂ν = Nk ν m (prd fun i => q i.succ) (anR ν (fun y => q 0 (-y)) ψ.1) n x := by
    rw [Nk_congr hν m _ (anR ν (fun y => q 0 (-y)) ψ.1) (fun n x => ∫ y, q 0 (-y) * ψ.1 (n+1) (ins y x) ∂ν) (fun n x hx => an_on hx) n x hx]
    obtain ⟨C, hC⟩ := ψ.2.2.2.2 (m * (M+10) + (M+10))
    have hC0 := RB_nn hC
    have hB1 := (h 0).one
    rw [Nk_congr hν m _ _ (fun n x => ∫ y, forwardCone.indicator (fun y => q 0 (-y) * ψ.1 (n+1) (ins y x)) y ∂ν) (fun n x hx => integral_congr_ae (by
      filter_upwards [hν.cone] with y hy; rw [indicator_of_mem hy])) n x hx]
    have hmm : ∀ n, Measurable fun z : E × (Fin n → E) => q 0 (-z.1) * ψ.1 (n+1) (ins z.1 z.2) := fun n =>
      ((h 0).meas.comp measurable_fst.neg).mul ((ψ.2.1 (n+1)).comp (cons_meas measurable_fst measurable_snd))
    refine Eq.trans ?_ (Nk_integral hν M ν m (fun y n x => forwardCone.indicator (fun y => q 0 (-y) * ψ.1 (n+1) (ins y x)) y) (fun y => |2 ^ M * B * C * ((1 + time y) ^ 10)⁻¹|) (prd_meas fun i => h i.succ) (prd_PB fun i => h i.succ) (fun n => ?_)
      ((hν.int.const_mul (2 ^ M * B * C)).abs) (fun y k w hw => ?_) n x hx).symm
    · refine integral_congr_ae ?_
      filter_upwards [hν.cone] with y hy
      rw [hd_prd, Nk_sp, ← Nk_sf]
      congr 1; funext n x; rw [indicator_of_mem hy]
    · exact (hmm n).indicator (measurable_fst cone_cl.measurableSet)
    · beta_reduce
      by_cases hy : y ∈ forwardCone
      · rw [indicator_of_mem hy]
        refine le_trans ?_ (le_abs_self _)
        have h1 := RB_sh hC hy k w hw; have h2 := (h 0).bd (-y); have ht := cone_time hy
        rw [norm_neg] at h2
        have h3 : (1 + ‖y‖) ^ M ≤ 2 ^ M * (1 + time y) ^ M := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (cone_two hy) M
        have hW := W_one hw
        rw [norm_mul, mul_assoc]
        calc _ ≤ (B * (2 ^ M * (1 + time y) ^ M)) * (C * ((1 + time y) ^ (M+10))⁻¹) := mul_le_mul (h2.trans (by gcongr)) h1 (by positivity) (by positivity)
          _ = _ := by rw [pow_add]; field_simp
      · rw [indicator_of_notMem hy, norm_zero, zero_mul]; exact abs_nonneg _
  change crp _ n x + _ = _; rw [e1, e2]

lemma hat_PG {s : ℝ} (hs : |s| = tau) (f : TestFunction) (M : ℕ) : PG (hat s f) (1 + bnd 0 f) M := ⟨(hat_cont s f).measurable, by linarith [bnd_nn 0 f], fun P => by
  have h := hat_all hs f 0 P; rw [pow_zero, mul_one] at h
  have h2 : 1 ≤ (1 + ‖P‖) ^ M := one_le_pow₀ (by linarith [norm_nonneg P])
  nlinarith [bnd_nn 0 f]⟩
lemma PG.up {q : E → ℂ} {B B' : ℝ} {M M' : ℕ} (h : PG q B M) (hB : B ≤ B') (hM : M ≤ M') : PG q B' M' := ⟨h.meas, h.one.trans hB, fun P => (h.bd P).trans (by
  have := h.one
  exact mul_le_mul hB (pow_le_pow_right₀ (by linarith [norm_nonneg P]) hM) (by positivity) (by linarith))⟩
lemma PG_all {m : ℕ} {q : Fin m → E → ℂ} (h : ∀ i, ∃ B M, PG (q i) B M) : ∃ B M, ∀ i, PG (q i) B M := by
  choose B M h using h
  refine ⟨1 + ∑ i, B i, ∑ i, M i, fun i => (h i).up ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))⟩
  have := Finset.single_le_sum (f := B) (fun j _ => zero_le_one.trans (h j).one) (Finset.mem_univ i)
  linarith
lemma hats_PG {m : ℕ} (h : Fin m → TestFunction) (M : ℕ) : ∃ B, ∀ i, PG (hat (-tau) (h i)) B M := by
  refine ⟨1 + ∑ i, (1 + bnd 0 (h i)), fun i => (hat_PG tm (h i) M).up ?_ le_rfl⟩
  have := Finset.single_le_sum (f := fun i => 1 + bnd 0 (h i)) (fun j _ => by have := bnd_nn 0 (h j); positivity) (Finset.mem_univ i)
  beta_reduce at this; linarith
theorem WN_eq (hν : Good ν) : ∀ (m : ℕ) (h : Fin m → TestFunction) (ψ : D0) (n : ℕ) (x : Fin n → E), Cn x → (WN hν m h ψ).1 n x = Nk ν m (prd fun i => hat (-tau) (h i)) ψ.1 n x
  | 0, h, ψ, n, x, hx => by change ψ.1 n x = (∏ i : Fin 0, _) * ψ.1 n x; simp
  | m+1, h, ψ, n, x, hx => by
    obtain ⟨B, hB⟩ := hats_PG h 0
    rw [Nk_prd hν hB ψ hx]
    have e : (fun y => hat (-tau) (h 0) (-y)) = hat tau (h 0) := by funext y; unfold hat; rw [smul_neg, neg_smul, neg_neg]
    rw [e]
    change crR _ (WN hν m (fun i => h i.succ) ψ).1 n x + (WN hν m (fun i => h i.succ) (an hν _ (hat_dec tp (h 0)) ψ)).1 n x = _
    congr 1
    · match n, x, hx with
      | 0, x, hx => rfl
      | n+1, x, hx => exact Finset.sum_congr rfl fun i _ => congrArg _ (WN_eq hν m _ ψ n _ fun j => hx _)
    · exact WN_eq hν m _ _ n x hx

/-! ### Translation of the kernel -/
def ch (y P : E) : ℂ := Complex.exp (((inner ℝ P y : ℝ) : ℂ) * Complex.I)
lemma ch_add (y P Q : E) : ch y (P + Q) = ch y P * ch y Q := by unfold ch; rw [← Complex.exp_add, inner_add_left]; congr 1; push_cast; ring
lemma ch_norm (y P : E) : ‖ch y P‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma ch_cont : Continuous fun z : E × E => ch z.1 z.2 := by unfold ch; fun_prop
lemma ch_neg (y P : E) : ch y (-P) * ch y P = 1 := by rw [← ch_add, neg_add_cancel]; simp [ch]
theorem Nk_ch (y : E) : ∀ (m : ℕ) (p : Ker m) (ψ : Raw) (n) (x : Fin n → E), Nk ν m (fun z => ch y (sm z) * p z) ψ n x = Nk ν m p (fun k w => ch y (sm x - sm w) * ψ k w) n x
  | 0, p, ψ, n, x => by
    change (ch y (sm Fin.elim0) * p _) * ψ n x = p _ * (ch y (sm x - sm x) * ψ n x)
    have e1 : sm (Fin.elim0 : Fin 0 → E) = 0 := by simp [sm]
    have e2 : ch y 0 = 1 := by simp [ch]
    rw [e1, sub_self, e2]; ring
  | m+1, p, ψ, n, x => by
    have hh : ∀ P, (hd P fun z : Fin (m+1) → E => ch y (sm z) * p z) = fun z => ch y P * (ch y (sm z) * hd P p z) := fun P => by
      funext z; change ch y (∑ i, (Fin.cons P z : Fin (m+1) → E) i) * _ = _
      rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; rw [ch_add, mul_assoc]; rfl
    refine congrArg₂ _ ?_ (integral_congr_ae (Eventually.of_forall fun y' => ?_))
    · match n, x with
      | 0, x => rfl
      | n+1, x =>
        refine Finset.sum_congr rfl fun i _ => ?_
        beta_reduce
        rw [hh, Nk_sp, Nk_ch y m, ← Nk_sf]
        congr 1; funext k w
        rw [← mul_assoc, ← ch_add]; congr 2
        have : sm x = x i + sm (rem i x) := Fin.sum_univ_succAbove _ i
        rw [this]; abel
    · beta_reduce
      rw [hh, Nk_sp, Nk_ch y m, ← Nk_sf]
      congr 1; funext k w
      change _ = ch y (sm x - sm (ins y' w)) * ψ (k+1) (ins y' w)
      rw [← mul_assoc, ← ch_add]; congr 2
      have : sm (ins y' w) = y' + sm w := by unfold sm ins; rw [Fin.sum_univ_succ]; simp
      rw [this]; abel

lemma hat_ch (f : TestFunction) (P : E) : hat (-tau) f P = ∫ y, f y * ch y P := by
  have h := hat_form (-1) f P
  rw [neg_one_mul] at h; rw [h]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  beta_reduce; unfold ch; rw [mul_comm]; congr 2; push_cast; ring
/-- **The averaging formula**, pointwise. -/
theorem Wp_avg (hν : Good ν) {m : ℕ} {p : Ker m} (hp : KG p) (f : TestFunction) (ψ : D0) {n : ℕ} {x : Fin n → E} (hx : Cn x) :
    (Wp hν p hp f ψ).1 n x = ∫ y, f y * Nk ν m (fun z => ch y (sm z) * p z) ψ.1 n x := by
  obtain ⟨B, M, hB⟩ := hp.bd
  obtain ⟨C, hC⟩ := ψ.2.2.2.2 (m * (M+10))
  have hf := f.continuous.measurable
  rw [Wp_on hν p hp f ψ hx]
  have e : Th f ψ.1 (sm x) = fun k w => ∫ y, f y * (ch y (sm x - sm w) * ψ.1 k w) := by
    funext k w; unfold Th; rw [hat_ch, ← integral_mul_const]; simp only [mul_assoc]
  rw [e, Nk_integral hν M volume m (fun y k w => f y * (ch y (sm x - sm w) * ψ.1 k w)) (fun y => ‖f y‖ * C) hp.meas hB (fun k => ?_) ((f.integrable (μ := volume)).norm.mul_const C) (fun y k w hw => ?_) n x hx]
  · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    beta_reduce; rw [Nk_sf, Nk_ch]
  · exact (hf.comp measurable_fst).mul ((ch_cont.measurable.comp (measurable_fst.prodMk (measurable_const.sub ((sm_meas k).comp measurable_snd)))).mul ((ψ.2.1 k).comp measurable_snd))
  · rw [norm_mul, norm_mul, ch_norm, one_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hC k w hw) (norm_nonneg _)

/-! ### Inner products as finite sums -/
lemma emb_sum (hν : Good ν) (χ ψ : D0) {N : ℕ} (hN : ∀ n, N ≤ n → χ.1 n = 0) : inner ℂ (emb hν χ) (emb hν ψ) =
    ∑ n ∈ Finset.range N, (n.factorial : ℂ)⁻¹ * ∫ x, (starRingEnd ℂ) (χ.1 n x) * ψ.1 n x ∂(Measure.pi fun _ : Fin n => ν) := by
  rw [emb_inner]; refine tsum_eq_sum fun n hn => ?_
  have : N ≤ n := by simpa using hn
  simp [hN n this]
lemma chi_int (hν : Good ν) (χ : D0) (n : ℕ) (a : ℕ) : Integrable (fun x : Fin n → E => ‖χ.1 n x‖ * W x ^ a) (Measure.pi fun _ => ν) := by
  obtain ⟨C, hC⟩ := χ.2.2.2.2 (a + 10 * n)
  refine ((W_int hν le_rfl).const_mul C).mono' (((χ.2.1 n).norm.mul ((W_meas n).pow_const a)).aestronglyMeasurable) ?_
  filter_upwards [cn_ae hν n] with x hx
  have hW : 0 < W x := by have := W_one hx; linarith
  rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_assoc, ← pow_add]; exact hC n x hx
/-- **The averaging formula** for inner products. -/
theorem Wp_inner (hν : Good ν) {m : ℕ} {p : Ker m} (hp : KG p) (f : TestFunction) (χ ψ : D0) (Q : E → D0)
    (hQ : ∀ y n x, Cn x → (Q y).1 n x = Nk ν m (fun z => ch y (sm z) * p z) ψ.1 n x) :
    inner ℂ (emb hν χ) (emb hν (Wp hν p hp f ψ)) = ∫ y, f y * inner ℂ (emb hν χ) (emb hν (Q y)) := by
  haveI := hν.sf
  obtain ⟨N, hN⟩ := χ.2.2.2.1
  obtain ⟨B, M, hB⟩ := hp.bd
  obtain ⟨C, hC⟩ := ψ.2.2.2.2 (m * (M+10))
  have hf := f.continuous.measurable
  have hbd : ∀ y n (x : Fin n → E), Cn x → ‖Nk ν m (fun z => ch y (sm z) * p z) ψ.1 n x‖ ≤ Ac ν M m * B * C * ((n:ℝ)+1) ^ m * W x ^ (m * M) := fun y n x hx =>
    Nk_bd hν M m (fun z => by rw [norm_mul, ch_norm, one_mul]; exact hB z) hC n x hx
  have hI : ∀ n, Integrable (fun u : (Fin n → E) × E => (starRingEnd ℂ) (χ.1 n u.1) * (f u.2 * Nk ν m (fun z => ch u.2 (sm z) * p z) ψ.1 n u.1)) ((Measure.pi fun _ : Fin n => ν).prod volume) := fun n => by
    refine (((chi_int hν χ n (m * M)).mul_prod (f.integrable (μ := volume)).norm).const_mul (Ac ν M m * B * C * ((n:ℝ)+1) ^ m)).mono' ?_ ?_
    · have h := Nk_meas (ν := ν) m (Y := E) (fun y z => ch y (sm z) * p z) (fun _ => ψ.1) ((ch_cont.measurable.comp (measurable_fst.prodMk ((sm_meas m).comp measurable_snd))).mul (hp.meas.comp measurable_snd)) (fun k => (ψ.2.1 k).comp measurable_snd) n
      exact ((Complex.continuous_conj.measurable.comp ((χ.2.1 n).comp measurable_fst)).mul ((hf.comp measurable_snd).mul (h.comp measurable_swap))).aestronglyMeasurable
    · have : ∀ᵐ u ∂((Measure.pi fun _ : Fin n => ν).prod (volume : Measure E)), Cn u.1 := Measure.quasiMeasurePreserving_fst.ae (cn_ae hν n)
      filter_upwards [this] with u hu
      rw [norm_mul, norm_mul, RCLike.norm_conj]
      calc _ ≤ ‖χ.1 n u.1‖ * (‖f u.2‖ * (Ac ν M m * B * C * ((n:ℝ)+1) ^ m * W u.1 ^ (m * M))) := by gcongr; exact hbd _ _ _ hu
        _ = _ := by ring
  rw [emb_sum hν χ _ hN]
  have e : ∀ y, f y * inner ℂ (emb hν χ) (emb hν (Q y)) = ∑ n ∈ Finset.range N, (n.factorial : ℂ)⁻¹ * ∫ x, (starRingEnd ℂ) (χ.1 n x) * (f y * Nk ν m (fun z => ch y (sm z) * p z) ψ.1 n x) ∂(Measure.pi fun _ : Fin n => ν) := fun y => by
    rw [emb_sum hν χ _ hN, Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_left_comm, ← integral_const_mul]; congr 1
    refine integral_congr_ae ?_
    filter_upwards [cn_ae hν n] with x hx; rw [hQ y n x hx]; ring
  simp only [e]
  rw [integral_finset_sum _ fun n _ => ((hI n).integral_prod_right).const_mul _]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_const_mul, ← integral_integral_swap (hI n)]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [cn_ae hν n] with x hx
  rw [Wp_avg hν hp f ψ hx, ← integral_const_mul]

/-! ### Limits of kernels -/
theorem Nk_lim (hν : Good ν) (M : ℕ) : ∀ (m : ℕ) {B C : ℝ} {p : ℕ → Ker m} {q : Ker m} {ψ : Raw}, (∀ j, Measurable (p j)) → (∀ j, PB B M (p j)) → (∀ z, Tendsto (fun j => p j z) atTop (𝓝 (q z))) →
    (∀ n, Measurable (ψ n)) → RB C (m * (M+10)) ψ → ∀ n (x : Fin n → E), Cn x → Tendsto (fun j => Nk ν m (p j) ψ n x) atTop (𝓝 (Nk ν m q ψ n x))
  | 0, B, C, p, q, ψ, _, _, hl, _, _, n, x, hx => (hl _).mul_const _
  | m+1, B, C, p, q, ψ, hpm, hp, hl, hm, hψ, n, x, hx => by
    haveI := hν.sf
    have hk : m * (M+10) ≤ (m+1) * (M+10) := Nat.mul_le_mul_right _ (Nat.le_succ m)
    have hc : ∀ P, Measurable fun z : Fin m → E => (Fin.cons P z : Fin (m+1) → E) := fun P => cons_meas measurable_const measurable_id
    refine Tendsto.add ?_ ?_
    · match n, x, hx with
      | 0, x, hx => exact tendsto_const_nhds
      | n+1, x, hx => exact tendsto_finset_sum _ fun i _ => Nk_lim hν M m (fun j => (hpm j).comp (hc _)) (fun j => PB_hd (hp j) _) (fun z => hl _) hm (RB_low hk hψ) n _ fun j => hx _
    · refine tendsto_integral_of_dominated_convergence (fun y => (2 ^ M * Ac ν M m * B * C * ((n:ℝ)+1) ^ m * W x ^ (m * M)) * ((1 + time y) ^ 10)⁻¹) (fun j => (Nk_int hν M m (hpm j) (hp j) hm hψ hx).aestronglyMeasurable) (hν.int.const_mul _) (fun j => ?_) ?_
      · filter_upwards [hν.cone] with y hy; exact absorb_ae hν M m (hp j) hψ hx hy
      · filter_upwards [hν.cone] with y hy
        have h := hψ; rw [show (m+1) * (M+10) = m * (M+10) + (M+10) by ring] at h
        exact Nk_lim hν M m (fun j => (hpm j).comp (hc _)) (fun j => PB_hd (hp j) _) (fun z => hl _) (fun k => (hm (k+1)).comp (cons_meas measurable_const measurable_id)) (RB_sh h hy) n x hx
/-- Matrix elements follow pointwise limits of kernels with one bound. -/
theorem Wp_lim (hν : Good ν) {m M : ℕ} {B : ℝ} {p : ℕ → Ker m} {q : Ker m} (hp : ∀ j, KG (p j)) (hq : KG q) (hb : ∀ j, PB B M (p j)) (hl : ∀ z, Tendsto (fun j => p j z) atTop (𝓝 (q z)))
    (f : TestFunction) (χ ψ : D0) : Tendsto (fun j => inner ℂ (emb hν χ) (emb hν (Wp hν (p j) (hp j) f ψ))) atTop (𝓝 (inner ℂ (emb hν χ) (emb hν (Wp hν q hq f ψ)))) := by
  obtain ⟨N, hN⟩ := χ.2.2.2.1; obtain ⟨N', hN'⟩ := ψ.2.2.2.1
  obtain ⟨C, hC⟩ := ψ.2.2.2.2 ((0 + m * M) + m * (M + 10))
  simp only [emb_sum hν χ _ hN]
  refine tendsto_finset_sum _ fun n _ => Tendsto.const_mul _ ?_
  have hi := chi_int hν χ n 0
  simp only [pow_zero, mul_one] at hi
  refine tendsto_integral_of_dominated_convergence (fun x => ‖χ.1 n x‖ * (Ac ν M m * B * (2 ^ (0 + m * M) * bnd (0 + m * M) f * C) * ((N':ℝ) + m + 1) ^ m)) (fun j => ?_) (hi.mul_const _) (fun j => ?_) ?_
  · exact ((Complex.continuous_conj.measurable.comp (χ.2.1 n)).mul ((Wp hν (p j) (hp j) f ψ).2.1 n)).aestronglyMeasurable
  · filter_upwards [cn_ae hν n] with x hx
    have h := Wk_bd hν (hb j) f hN' hC n x hx
    rw [pow_zero, mul_one] at h
    rw [norm_mul, RCLike.norm_conj]; exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  · filter_upwards [cn_ae hν n] with x hx
    refine Tendsto.const_mul _ ?_
    simp only [Wp_on hν _ _ f ψ hx]
    obtain ⟨D, hD⟩ := Th_RB (f := f) ψ (m * (M+10)) (sm x)
    exact Nk_lim hν M m (fun j => (hp j).meas) hb hl (Th_m1 f ψ _) hD n x hx
end OMA.YMFree
end
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal
noncomputable section
/-! Sums over pairings, and Wick's theorem for the normal-ordered products. -/
namespace OMA.YMFree
variable {ν : Measure E}

section Pick
variable {A : Type}
/-- All ways to take one element out of a list. -/
def pick : List A → List (A × List A)
  | [] => []
  | a :: L => (a, L) :: (pick L).map fun t => (t.1, a :: t.2)
def sp (L : List A) (F : A → List A → ℂ) : ℂ := ((pick L).map fun t => F t.1 t.2).sum
@[simp] lemma sp_nil (F : A → List A → ℂ) : sp [] F = 0 := rfl
lemma sp_cons (a : A) (L : List A) (F : A → List A → ℂ) : sp (a :: L) F = F a L + sp L fun b M => F b (a :: M) := by
  unfold sp; rw [pick, List.map_cons, List.sum_cons, List.map_map]; rfl
lemma pick_mem : ∀ {L : List A} {t : A × List A}, t ∈ pick L → t.1 ∈ L ∧ t.2.Sublist L ∧ t.2.length + 1 = L.length
  | [], t, h => by cases h
  | a :: L, t, h => by
    rw [pick, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨s, hs, rfl⟩
    · exact ⟨List.mem_cons_self, List.sublist_cons_self _ _, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := pick_mem hs
      exact ⟨List.mem_cons_of_mem _ h1, h2.cons₂ a, by simp only [List.length_cons]; omega⟩
lemma sp_congr {L : List A} {F G : A → List A → ℂ} (h : ∀ b M, b ∈ L → M.Sublist L → M.length + 1 = L.length → F b M = G b M) : sp L F = sp L G := by
  unfold sp; congr 1; exact List.map_congr_left fun t ht => h _ _ (pick_mem ht).1 (pick_mem ht).2.1 (pick_mem ht).2.2
lemma sp_add (L : List A) (F G : A → List A → ℂ) : sp L (fun b M => F b M + G b M) = sp L F + sp L G := List.sum_map_add
lemma sp_mul (r : ℂ) (L : List A) (F : A → List A → ℂ) : sp L (fun b M => r * F b M) = r * sp L F := List.sum_map_mul_left _ _ _
lemma sp_zero (L : List A) : sp L (fun _ _ => 0) = 0 := by unfold sp; simp
lemma sp_sum {ι : Type} (s : Finset ι) (L : List A) (F : ι → A → List A → ℂ) : sp L (fun b M => ∑ i ∈ s, F i b M) = ∑ i ∈ s, sp L (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sp_zero]
  | insert i s hi ih => simp only [Finset.sum_insert hi]; rw [sp_add, ih]
lemma sp_app : ∀ (T L : List A) (F : A → List A → ℂ), sp (T ++ L) F = sp T (fun b M => F b (M ++ L)) + sp L fun b M => F b (T ++ M)
  | [], L, F => by simp
  | a :: T, L, F => by rw [List.cons_append, sp_cons, sp_app T L, sp_cons]; simp only [List.cons_append]; ring
/-- Taking two elements out in either order. -/
lemma sp_swap : ∀ (L : List A) (F : A → A → List A → ℂ), sp L (fun b M => sp M fun c N => F b c N) = sp L fun b M => sp M fun c N => F c b N
  | [], F => rfl
  | a :: L, F => by
    rw [sp_cons, sp_cons]; simp only [sp_cons]
    rw [sp_add, sp_add, sp_swap L fun b c N => F b c (a :: N)]; ring

/-! ### The sum over all pairings -/
variable (g : A → A → ℂ)
def Hf : ℕ → List A → ℂ
  | _, [] => 1
  | 0, _ :: _ => 0
  | k+1, a :: L => sp L fun b M => g a b * Hf k M
lemma Hf_fuel : ∀ (k : ℕ) (L : List A), L.length ≤ k → Hf g k L = Hf g L.length L
  | 0, [], _ => rfl
  | k+1, [], _ => rfl
  | k+1, a :: L, h => by
    simp only [List.length_cons] at h ⊢
    exact sp_congr fun b M _ _ hM => by rw [Hf_fuel k M (by omega), Hf_fuel L.length M (by omega)]
  termination_by k L => L.length
def Haf (L : List A) : ℂ := Hf g L.length L
@[simp] lemma Haf_nil : Haf g [] = 1 := rfl
lemma Haf_cons (a : A) (L : List A) : Haf g (a :: L) = sp L fun b M => g a b * Haf g M := by
  change sp L (fun b M => g a b * Hf g L.length M) = _
  exact sp_congr fun b M _ _ hM => by rw [Hf_fuel g L.length M (by omega)]; rfl
/-- Only the values on pairs in list order matter. -/
lemma Haf_congr {g h : A → A → ℂ} {R : A → A → Prop} (hR : ∀ a b, R a b → g a b = h a b) : ∀ (L : List A), L.Pairwise R → Haf g L = Haf h L
  | [], _ => rfl
  | a :: L, hL => by
    rw [Haf_cons, Haf_cons]
    rw [List.pairwise_cons] at hL
    exact sp_congr fun b M hb hM hl => by rw [hR a b (hL.1 b hb), Haf_congr hR M (hL.2.sublist hM)]
  termination_by L => L.length
  decreasing_by simp only [List.length_cons]; omega
lemma sp_perm {F : A → List A → ℂ} : ∀ {L L' : List A}, L.Perm L' → (∀ b M M', M.length + 1 = L.length → M.Perm M' → F b M = F b M') → sp L F = sp L' F := by
  intro L L' h
  induction h generalizing F with
  | nil => intro _; rfl
  | @cons a L L' h ih =>
    intro hF
    rw [sp_cons, sp_cons, hF a L L' rfl h, ih fun b M M' hl hM => hF b _ _ (by simp only [List.length_cons]; omega) (hM.cons a)]
  | @swap a b L =>
    intro hF
    rw [sp_cons, sp_cons, sp_cons, sp_cons]
    have : sp L (fun c M => F c (b :: a :: M)) = sp L fun c M => F c (a :: b :: M) := sp_congr fun c M _ _ hl => hF c _ _ (by simp only [List.length_cons]; omega) (List.Perm.swap a b M)
    rw [this]; ring
  | @trans L L' L'' h h' ih ih' =>
    intro hF
    rw [ih hF, ih' fun b M M' hl hM => hF b M M' (by rw [h.length_eq]; exact hl) hM]
/-- For a symmetric pair function the order of the list is irrelevant. -/
theorem Haf_perm (hg : ∀ a b, g a b = g b a) : ∀ {L L' : List A}, L.Perm L' → Haf g L = Haf g L' := by
  have key : ∀ k : ℕ, ∀ L L' : List A, L.length ≤ k → L.Perm L' → Haf g L = Haf g L' := by
    intro k
    induction k with
    | zero => intro L L' hk h; have : L = [] := List.length_eq_zero_iff.1 (by omega); subst this; rw [h.nil_eq]
    | succ k IH =>
      intro L L' hk h
      induction h with
      | nil => rfl
      | @cons a L L' h _ =>
        rw [Haf_cons, Haf_cons]
        simp only [List.length_cons] at hk
        exact sp_perm h fun b M M' hl hM => by rw [IH M M' (by omega) hM]
      | @swap a b L =>
        rw [Haf_cons, Haf_cons, sp_cons, sp_cons, hg b a]
        congr 1
        have e : ∀ u v : A, sp L (fun c M => g u c * Haf g (v :: M)) = sp L fun c M => sp M fun d N => g u c * (g v d * Haf g N) := fun u v => by
          congr 1; funext c M; rw [Haf_cons, sp_mul]
        rw [e, e, sp_swap]
        congr 1; funext c M; congr 1; funext d N; ring
      | @trans L L' L'' h h' ih ih' => rw [ih hk, ih' (by rw [← h.length_eq]; exact hk)]
  exact fun {L L'} h => key L.length L L' le_rfl h
lemma sp_map {B : Type} (φ : B → A) : ∀ (L : List B) (F : A → List A → ℂ), sp (L.map φ) F = sp L fun b M => F (φ b) (M.map φ)
  | [], F => rfl
  | a :: L, F => by rw [List.map_cons, sp_cons, sp_map φ L, sp_cons]; rfl
lemma Haf_map {B : Type} (φ : B → A) : ∀ L : List B, Haf g (L.map φ) = Haf (fun a b => g (φ a) (φ b)) L
  | [] => rfl
  | a :: L => by
    rw [List.map_cons, Haf_cons, Haf_cons, sp_map]
    exact sp_congr fun b M _ _ hl => by rw [Haf_map φ M]
  termination_by L => L.length
  decreasing_by simp only [List.length_cons]; omega

/-! ### States with some legs left open -/
variable (c : A → E → ℂ)
def Pf : ℕ → List A → Raw
  | _, [] => om0
  | 0, _ :: _ => 0
  | k+1, a :: L => fun n x => crR (c a) (Pf k L) n x + sp L fun b M => g a b * Pf k M n x
lemma Pf_fuel : ∀ (k : ℕ) (L : List A), L.length ≤ k → Pf g c k L = Pf g c L.length L
  | 0, [], _ => rfl
  | k+1, [], _ => rfl
  | k+1, a :: L, h => by
    simp only [List.length_cons] at h ⊢
    funext n x
    change crR (c a) (Pf g c k L) n x + _ = crR (c a) (Pf g c L.length L) n x + _
    rw [Pf_fuel k L (by omega)]
    exact congrArg _ (sp_congr fun b M _ _ hM => by rw [Pf_fuel k M (by omega), Pf_fuel L.length M (by omega)])
  termination_by k L => L.length
def PH (L : List A) : Raw := Pf g c L.length L
lemma PH_nil : PH g c [] = om0 := rfl
lemma PH_cons (a : A) (L : List A) (n x) : PH g c (a :: L) n x = crR (c a) (PH g c L) n x + sp L fun b M => g a b * PH g c M n x :=
  congrArg (crR (c a) (PH g c L) n x + ·) (sp_congr fun b M _ _ hM => by rw [Pf_fuel g c L.length M (by omega)]; rfl)
lemma PH_zero : ∀ (L : List A) (x : Fin 0 → E), PH g c L 0 x = Haf g L
  | [], x => rfl
  | a :: L, x => by
    rw [PH_cons, Haf_cons]
    change 0 + _ = _
    rw [zero_add]; exact sp_congr fun b M _ _ hl => by rw [PH_zero M x]
  termination_by L => L.length
  decreasing_by simp only [List.length_cons]; omega
lemma crR_sp (h : E → ℂ) (L : List A) (F : A → List A → Raw) (n x) : crR h (fun n x => sp L fun b M => F b M n x) n x = sp L fun b M => crR h (F b M) n x := by
  match n, x with
  | 0, x => exact (sp_zero L).symm
  | n+1, x =>
    change ∑ i, h (x i) * sp L _ = sp L fun b M => ∑ i, h (x i) * _
    rw [sp_sum]; exact Finset.sum_congr rfl fun i _ => (sp_mul _ _ _).symm
lemma crR_mul (h : E → ℂ) (r : ℂ) (ψ : Raw) (n x) : crR h (fun n x => r * ψ n x) n x = r * crR h ψ n x := by
  match n, x with
  | 0, x => exact (mul_zero r).symm
  | n+1, x =>
    change ∑ i, h (x i) * (r * _) = r * ∑ i, h (x i) * _
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
/-- Fixing one particle takes one open leg. -/
theorem PH_sh (y : E) : ∀ (L : List A) (n) (w : Fin n → E), PH g c L (n+1) (ins y w) = sp L fun b M => c b y * PH g c M n w
  | [], n, w => rfl
  | a :: L, n, w => by
    have e1 : crR (c a) (PH g c L) (n+1) (ins y w) = c a y * PH g c L n w + crR (c a) (fun n w => sp L fun b M => c b y * PH g c M n w) n w := by
      change ∑ i : Fin (n+1), c a (ins y w i) * PH g c L n (rem i (ins y w)) = _
      rw [Fin.sum_univ_succ]
      congr 1
      match n, w with
      | 0, w => simp; rfl
      | n+1, w =>
        refine Finset.sum_congr rfl fun i _ => ?_
        have : rem i.succ (ins y w) = ins y (rem i w) := by
          funext j; refine Fin.cases ?_ (fun j => ?_) j
          · change (Fin.cons y w : Fin (n+2) → E) (i.succ.succAbove 0) = _; rw [Fin.succ_succAbove_zero]; rfl
          · change (Fin.cons y w : Fin (n+2) → E) (i.succ.succAbove j.succ) = _; rw [Fin.succ_succAbove_succ]; rfl
        rw [this, PH_sh y L]; rfl
    have e2 : sp L (fun b M => g a b * PH g c M (n+1) (ins y w)) = sp L fun b M => sp M fun d N => c b y * (g a d * PH g c N n w) := by
      rw [sp_swap]
      refine sp_congr fun b M _ _ hl => ?_
      rw [PH_sh y M, ← sp_mul]; congr 1; funext d N; ring
    rw [PH_cons, e1, e2, sp_cons, crR_sp, add_assoc, ← sp_add]
    congr 2; funext b M
    rw [PH_cons, sp_mul, crR_mul, mul_add]
  termination_by L => L.length
  decreasing_by all_goals simp only [List.length_cons]; omega
end Pick

/-! ### Finite sums of such states -/
section St
variable {A : Type} (g : A → A → ℂ) (c : A → E → ℂ)
def St (J : List (ℂ × List A)) : Raw := fun n x => (J.map fun j => j.1 * PH g c j.2 n x).sum
def Xi (ξ : E → ℂ) {n : ℕ} (x : Fin n → E) : ℂ := ∏ i, ξ (x i)
lemma Xi_rem (ξ : E → ℂ) {n : ℕ} (x : Fin (n+1) → E) (i : Fin (n+1)) : Xi ξ x = ξ (x i) * Xi ξ (rem i x) := Fin.prod_univ_succAbove _ i
lemma Xi_ins (ξ : E → ℂ) {n : ℕ} (y : E) (x : Fin n → E) : Xi ξ (ins y x) = ξ y * Xi ξ x := by unfold Xi; rw [Fin.prod_univ_succ]; rfl
def abs1 (ξ : E → ℂ) (y : E) (J : List (ℂ × List A)) : List (ℂ × List A) := J.flatMap fun j => (pick j.2).map fun t => (j.1 * (ξ y * c t.1 y), t.2)
lemma sum_flat {α β : Type} (f : α → List β) (h : β → ℂ) (J : List α) : ((J.flatMap f).map h).sum = (J.map fun a => ((f a).map h).sum).sum := by
  induction J with
  | nil => rfl
  | cons a J ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
lemma abs1_sum (ξ : E → ℂ) (y : E) (J : List (ℂ × List A)) (F : List A → ℂ) : ((abs1 c ξ y J).map fun j => j.1 * F j.2).sum = (J.map fun j => j.1 * sp j.2 fun b M => ξ y * c b y * F M).sum := by
  unfold abs1; rw [sum_flat]; congr 1; refine List.map_congr_left fun j _ => ?_
  rw [← sp_mul, sp, List.map_map]; congr 1; refine List.map_congr_left fun t _ => ?_
  change j.1 * (ξ y * c t.1 y) * F t.2 = _; ring
lemma int_list {α : Type} (J : List α) (F : α → E → ℂ) (h : ∀ a ∈ J, Integrable (F a) ν) : Integrable (fun y => (J.map fun a => F a y).sum) ν ∧ ∫ y, (J.map fun a => F a y).sum ∂ν = (J.map fun a => ∫ y, F a y ∂ν).sum := by
  induction J with
  | nil => simp
  | cons a J ih =>
    obtain ⟨h1, h2⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have h3 := h a List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]
    exact ⟨h3.add h1, by rw [integral_add h3 h1, h2]⟩
/-- **Wick's theorem**, one vertex at a time. -/
theorem Nk_St (ξ : E → ℂ) : ∀ (m : ℕ) (q : Fin m → E → ℂ) (a : Fin m → A) (J : List (ℂ × List A)), (∀ i P, q i P = ξ P * c (a i) P) → (∀ i j, g (a i) (a j) = 0) →
    (∀ i, ∀ j ∈ J, ∀ b ∈ j.2, Integrable (fun y => q i (-y) * (ξ y * c b y)) ν ∧ g (a i) b = ∫ y, q i (-y) * (ξ y * c b y) ∂ν) →
    ∀ n (x : Fin n → E), Nk ν m (prd q) (fun k w => Xi ξ w * St g c J k w) n x = Xi ξ x * St g c (J.map fun j => (j.1, List.ofFn a ++ j.2)) n x
  | 0, q, a, J, _, _, _, n, x => by
    change (∏ i : Fin 0, _) * _ = _
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, List.ofFn_zero, List.nil_append]
    congr 2; exact (List.map_id' J).symm
  | m+1, q, a, J, h1, h0, h2, n, x => by
    let T := List.ofFn fun i : Fin m => a i.succ
    have hT : List.ofFn a = a 0 :: T := List.ofFn_succ
    have IH := fun J' h2' n x => Nk_St ξ m (fun i => q i.succ) (fun i => a i.succ) J' (fun i => h1 i.succ) (fun i j => h0 _ _) h2' n x
    have ec : crp (fun P => Nk ν (m) (hd P (prd q)) fun k w => Xi ξ w * St g c J k w) n x = Xi ξ x * (J.map fun j => j.1 * crR (c (a 0)) (PH g c (T ++ j.2)) n x).sum := by
      match n, x with
      | 0, x => change 0 = _; symm; refine mul_eq_zero_of_right _ ?_; change (J.map fun j => j.1 * 0).sum = 0; simp
      | n+1, x =>
        change ∑ i, Nk ν m (hd (x i) (prd q)) (fun k w => Xi ξ w * St g c J k w) n (rem i x) = Xi ξ x * (J.map fun j => j.1 * ∑ i, c (a 0) (x i) * PH g c (T ++ j.2) n (rem i x)).sum
        have hs : (J.map fun j => j.1 * ∑ i, c (a 0) (x i) * PH g c (T ++ j.2) n (rem i x)).sum = ∑ i, c (a 0) (x i) * (J.map fun j => j.1 * PH g c (T ++ j.2) n (rem i x)).sum := by
          clear h2 
          induction J with
          | nil => simp
          | cons j J ih => simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]; rw [ih, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun i _ => by ring
        rw [hs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hd_prd, Nk_sp, IH J (fun i => h2 i.succ), h1, Xi_rem ξ x i]
        unfold St; rw [List.map_map]; simp only [Function.comp_def]; ring
    have ea : ∀ y, Nk ν m (hd (-y) (prd q)) (sh y fun k w => Xi ξ w * St g c J k w) n x = Xi ξ x * (J.map fun j => j.1 * sp j.2 fun b M => q 0 (-y) * (ξ y * c b y) * PH g c (T ++ M) n x).sum := fun y => by
      have e1 : (sh y fun k w => Xi ξ w * St g c J k w) = fun k w => Xi ξ w * St g c (abs1 c ξ y J) k w := by
        funext k w
        change Xi ξ (ins y w) * (J.map fun j => j.1 * PH g c j.2 (k+1) (ins y w)).sum = Xi ξ w * ((abs1 c ξ y J).map fun j => j.1 * (fun L => PH g c L k w) j.2).sum
        rw [abs1_sum c ξ y J fun L => PH g c L k w, Xi_ins, mul_comm (ξ y), mul_assoc, ← List.sum_map_mul_left]
        congr 2; refine List.map_congr_left fun j _ => ?_
        rw [PH_sh, mul_left_comm, ← sp_mul]; congr 2; funext b M; ring
      rw [hd_prd, Nk_sp, e1, IH (abs1 c ξ y J) fun i j hj b hb => by
        unfold abs1 at hj; rw [List.mem_flatMap] at hj
        obtain ⟨j', hj', hj⟩ := hj; rw [List.mem_map] at hj; obtain ⟨t, ht, rfl⟩ := hj
        exact h2 i.succ j' hj' b ((pick_mem ht).2.1.subset hb)]
      unfold St; rw [List.map_map]; simp only [Function.comp_def]
      rw [abs1_sum c ξ y J fun L => PH g c (T ++ L) n x, mul_left_comm, ← List.sum_map_mul_left]
      congr 2; refine List.map_congr_left fun j _ => ?_
      rw [mul_left_comm, ← sp_mul]; congr 2; funext b M; ring
    have ei : ∫ y, Nk ν m (hd (-y) (prd q)) (sh y fun k w => Xi ξ w * St g c J k w) n x ∂ν = Xi ξ x * (J.map fun j => j.1 * sp j.2 fun b M => g (a 0) b * PH g c (T ++ M) n x).sum := by
      simp only [ea]; rw [integral_const_mul]; congr 1
      have h3 : ∀ j ∈ J, Integrable (fun y => sp j.2 fun b M => q 0 (-y) * (ξ y * c b y) * PH g c (T ++ M) n x) ν ∧
          ∫ y, (sp j.2 fun b M => q 0 (-y) * (ξ y * c b y) * PH g c (T ++ M) n x) ∂ν = sp j.2 fun b M => g (a 0) b * PH g c (T ++ M) n x := fun j hj => by
        have h4 := int_list (ν := ν) (pick j.2) (fun t y => q 0 (-y) * (ξ y * c t.1 y) * PH g c (T ++ t.2) n x) fun t ht => (h2 0 j hj t.1 (pick_mem ht).1).1.mul_const _
        refine ⟨h4.1, h4.2.trans ?_⟩
        unfold sp; congr 1; refine List.map_congr_left fun t ht => ?_
        rw [integral_mul_const, ← (h2 0 j hj t.1 (pick_mem ht).1).2]
      rw [(int_list J (fun j y => j.1 * sp j.2 fun b M => q 0 (-y) * (ξ y * c b y) * PH g c (T ++ M) n x) fun j hj => (h3 j hj).1.const_mul _).2]
      congr 1; refine List.map_congr_left fun j hj => ?_
      rw [integral_const_mul, (h3 j hj).2]
    change crp _ n x + _ = _
    rw [ec, ei, ← mul_add, ← List.sum_map_add]
    congr 1; unfold St; rw [List.map_map]; congr 1
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_def]
    rw [hT, List.cons_append, PH_cons, sp_app, ← mul_add]
    have h5 : sp T (fun b M => g (a 0) b * PH g c (M ++ j.2) n x) = 0 := by
      rw [← sp_zero T]; refine sp_congr fun b M hb _ _ => ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hb
      rw [h0, zero_mul]
    rw [h5, zero_add]
end St
end OMA.YMFree
end
end

section
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
/-! Pairings: splitting into inner and outgoing legs, derivatives of sums over pairings, and a Taylor bound. -/
namespace OMA.YMFree
section Split
variable {A : Type}
/-- All ways to split a list in two. -/
def spt : List A → List (List A × List A)
  | [] => [([], [])]
  | a :: L => ((spt L).map fun t => (a :: t.1, t.2)) ++ (spt L).map fun t => (t.1, a :: t.2)
def ss (L : List A) (F : List A → List A → ℂ) : ℂ := ((spt L).map fun t => F t.1 t.2).sum
lemma ss_nil (F : List A → List A → ℂ) : ss [] F = F [] [] := by simp [ss, spt]
lemma ss_cons (a : A) (L : List A) (F : List A → List A → ℂ) : ss (a :: L) F = ss L (fun S R => F (a :: S) R) + ss L fun S R => F S (a :: R) := by
  unfold ss; rw [spt, List.map_append, List.sum_append, List.map_map, List.map_map]; rfl
lemma ss_add (L : List A) (F G : List A → List A → ℂ) : ss L (fun S R => F S R + G S R) = ss L F + ss L G := List.sum_map_add
lemma ss_mul (r : ℂ) (L : List A) (F : List A → List A → ℂ) : ss L (fun S R => r * F S R) = r * ss L F := List.sum_map_mul_left _ _ _
lemma spt_mem : ∀ {L : List A} {t : List A × List A}, t ∈ spt L → (t.1 ++ t.2).Perm L
  | [], t, h => by rw [spt, List.mem_singleton] at h; subst h; exact List.Perm.refl _
  | a :: L, t, h => by
    rw [spt, List.mem_append, List.mem_map, List.mem_map] at h
    rcases h with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · exact (spt_mem hs).cons a
    · exact List.perm_middle.trans ((spt_mem hs).cons a)
lemma ss_congr {L : List A} {F G : List A → List A → ℂ} (h : ∀ S R, (S ++ R).Perm L → F S R = G S R) : ss L F = ss L G := by
  unfold ss; congr 1; exact List.map_congr_left fun t ht => h _ _ (spt_mem ht)
lemma sp_ss : ∀ (L : List A) (F : A → List A → List A → ℂ), sp L (fun b M => ss M fun S R => F b S R) = ss L fun S R => sp R fun b R' => F b S R'
  | [], F => by rw [ss_nil]; rfl
  | a :: L, F => by
    rw [sp_cons, ss_cons]; simp only [ss_cons, sp_cons]
    rw [sp_add, ss_add, sp_ss L fun b S R => F b (a :: S) R, sp_ss L fun b S R => F b S (a :: R)]; ring
lemma lsw {α β : Type} (J : List α) (K : List β) (F : α → β → ℂ) : (J.map fun a => (K.map fun b => F a b).sum).sum = (K.map fun b => (J.map fun a => F a b).sum).sum := by
  induction J with
  | nil => simp
  | cons a J ih => simp only [List.map_cons, List.sum_cons]; rw [ih, List.sum_map_add]
lemma Haf_mem {g h : A → A → ℂ} (L : List A) (hL : ∀ a ∈ L, ∀ b ∈ L, g a b = h a b) : Haf g L = Haf h L :=
  Haf_congr (R := fun a b => g a b = h a b) (fun _ _ h => h) L (List.pairwise_of_forall_mem_list hL)
/-- **Inner and outgoing legs.** -/
theorem Haf_split {g h : A → A → ℂ} {p q : A → Prop} (h0 : ∀ a b, p a → p b → h a b = 0) (h1 : ∀ a b, p a → q b → h a b = g a b) (h2 : ∀ a b, q a → q b → h a b = g a b) :
    ∀ (L : List A), (∀ a ∈ L, p a) → ∀ B : List A, (∀ b ∈ B, q b) → Haf g (L ++ B) = ss L fun S R => Haf g R * Haf h (S ++ B)
  | [], _, B, hB => by
    rw [ss_nil, Haf_nil, one_mul]; simp only [List.nil_append]
    exact Haf_mem B fun a ha b hb => (h2 a b (hB a ha) (hB b hb)).symm
  | a :: L, hL, B, hB => by
    have ha := hL a List.mem_cons_self
    have hL' : ∀ b ∈ L, p b := fun b hb => hL b (List.mem_cons_of_mem _ hb)
    rw [List.cons_append, Haf_cons, sp_app, ss_cons]
    have e1 : sp L (fun b M => g a b * Haf g (M ++ B)) = ss L fun S R => Haf g (a :: R) * Haf h (S ++ B) := by
      rw [sp_congr (G := fun b M => ss M fun S R => g a b * (Haf g R * Haf h (S ++ B))) fun b M _ hs hl => by
        rw [ss_mul, Haf_split h0 h1 h2 M (fun c hc => hL' c (hs.subset hc)) B hB]]
      rw [sp_ss]; refine ss_congr fun S R _ => ?_
      rw [Haf_cons, mul_comm, ← sp_mul]; exact sp_congr fun b M _ _ _ => by ring
    have e2 : sp B (fun b M => g a b * Haf g (L ++ M)) = ss L fun S R => Haf g R * Haf h (a :: S ++ B) := by
      rw [sp_congr (G := fun b M => ss L fun S R => Haf g R * (h a b * Haf h (S ++ M))) fun b M hb hs hl => by
        rw [Haf_split h0 h1 h2 L hL' M fun c hc => hB c (hs.subset hc), ← h1 a b ha (hB b hb), ← ss_mul]
        exact ss_congr fun S R _ => by ring]
      refine (lsw (pick B) (spt L) fun t s => Haf g s.2 * (h a t.1 * Haf h (s.1 ++ t.2))).trans ?_
      change ss L (fun S R => sp B fun b M => Haf g R * (h a b * Haf h (S ++ M))) = _
      refine ss_congr fun S R hp => ?_
      change sp B (fun b M => Haf g R * (h a b * Haf h (S ++ M))) = _
      rw [sp_mul, List.cons_append, Haf_cons, sp_app, sp_congr (L := S) (G := fun _ _ => 0) fun b M hb _ _ => by
        rw [h0 a b ha (hL' b (hp.subset (List.mem_append_left _ hb))), zero_mul], sp_zero, zero_add]
    rw [e1, e2]; ring
  termination_by L => L.length
  decreasing_by all_goals simp only [List.length_cons]; omega
end Split

section Der
variable {A : Type} {V : Type} [AddCommGroup V] [Module ℂ V]
/-- Replace one leg. -/
def Dl (δ : A → List (ℂ × A)) : List A → List (ℂ × List A)
  | [] => []
  | a :: L => ((δ a).map fun t => (t.1, t.2 :: L)) ++ (Dl δ L).map fun t => (t.1, a :: t.2)
def Ds (δ : A → List (ℂ × A)) (F : List A → V) (L : List A) : V := ((Dl δ L).map fun t => t.1 • F t.2).sum
lemma Ds_nil (δ : A → List (ℂ × A)) (F : List A → V) : Ds δ F [] = 0 := rfl
lemma Ds_cons (δ : A → List (ℂ × A)) (F : List A → V) (a L) : Ds δ F (a :: L) = ((δ a).map fun t => t.1 • F (t.2 :: L)).sum + Ds δ (fun M => F (a :: M)) L := by
  unfold Ds; rw [Dl, List.map_append, List.sum_append, List.map_map, List.map_map]; rfl
lemma Ds_add (δ : A → List (ℂ × A)) (F G : List A → V) (L) : Ds δ (fun M => F M + G M) L = Ds δ F L + Ds δ G L := by
  unfold Ds; simp only [smul_add]; exact List.sum_map_add
lemma Ds_mul (δ : A → List (ℂ × A)) (r : ℂ) (F : List A → ℂ) (L) : Ds δ (fun M => r * F M) L = r * Ds δ F L := by
  unfold Ds; rw [← List.sum_map_mul_left]; congr 1; exact List.map_congr_left fun t _ => by simp only [smul_eq_mul]; ring
lemma Ds_sum {β : Type} (δ : A → List (ℂ × A)) (J : List β) (F : β → List A → ℂ) (L) : Ds δ (fun M => (J.map fun j => F j M).sum) L = (J.map fun j => Ds δ (F j) L).sum := by
  unfold Ds; rw [← lsw]; congr 1; exact List.map_congr_left fun t _ => by rw [smul_eq_mul, ← List.sum_map_mul_left]; rfl
lemma sp_Ds (δ : A → List (ℂ × A)) : ∀ (L : List A) (F : A → List A → ℂ), Ds δ (fun M => sp M F) L = sp L fun b M => ((δ b).map fun t => t.1 * F t.2 M).sum + Ds δ (F b) M
  | [], F => rfl
  | a :: L, F => by
    rw [Ds_cons, sp_cons]; simp only [sp_cons]
    rw [Ds_add, sp_Ds δ L fun b M => F b (a :: M)]
    have e1 : ((δ a).map fun t => t.1 • (F t.2 L + sp L fun b M => F b (t.2 :: M))).sum = ((δ a).map fun t => t.1 * F t.2 L).sum + sp L fun b M => ((δ a).map fun t => t.1 * F b (t.2 :: M)).sum := by
      simp only [smul_eq_mul, mul_add]; rw [List.sum_map_add]; congr 1
      refine Eq.trans ?_ (lsw (δ a) (pick L) fun t s => t.1 * F s.1 (t.2 :: s.2))
      congr 1; exact List.map_congr_left fun t _ => (sp_mul t.1 L _).symm
    rw [e1]
    have e2 : ∀ b M, Ds δ (F b) (a :: M) = ((δ a).map fun t => t.1 * F b (t.2 :: M)).sum + Ds δ (fun N => F b (a :: N)) M := fun b M => Ds_cons δ (F b) a M
    simp only [e2, sp_add]; ring
lemma hd_sum {β : Type} {t : ℝ} (J : List β) (F : β → ℝ → ℂ) (F' : β → ℂ) (h : ∀ j ∈ J, HasDerivAt (F j) (F' j) t) : HasDerivAt (fun t => (J.map fun j => F j t).sum) (J.map F').sum t := by
  induction J with
  | nil => exact hasDerivAt_const t 0
  | cons j J ih => simp only [List.map_cons, List.sum_cons]; exact (h j List.mem_cons_self).add (ih fun k hk => h k (List.mem_cons_of_mem _ hk))
/-- **Derivative of a sum over pairings.** -/
theorem Haf_deriv (δ : A → List (ℂ × A)) (g : ℝ → A → A → ℂ) (t : ℝ) (hg : ∀ a b, HasDerivAt (fun t => g t a b) (((δ a).map fun s => s.1 * g t s.2 b).sum + ((δ b).map fun s => s.1 * g t a s.2).sum) t) :
    ∀ L, HasDerivAt (fun t => Haf (g t) L) (Ds δ (Haf (g t)) L) t
  | [] => hasDerivAt_const t 1
  | a :: L => by
    have h1 : HasDerivAt (fun t => Haf (g t) (a :: L)) (sp L fun b M => (((δ a).map fun s => s.1 * g t s.2 b).sum + ((δ b).map fun s => s.1 * g t a s.2).sum) * Haf (g t) M + g t a b * Ds δ (Haf (g t)) M) t := by
      simp only [Haf_cons]
      exact hd_sum (pick L) (fun s t => g t a s.1 * Haf (g t) s.2) _ fun s hs => (hg a s.1).mul (by have := (pick_mem hs).2.2; exact Haf_deriv δ g t hg s.2)
    refine h1.congr_deriv ?_
    rw [Ds_cons]; simp only [Haf_cons]; rw [sp_Ds]
    have e1 : ((δ a).map fun s => s.1 • sp L fun b M => g t s.2 b * Haf (g t) M).sum = sp L fun b M => ((δ a).map fun s => s.1 * g t s.2 b).sum * Haf (g t) M := by
      refine Eq.trans ?_ ((lsw (δ a) (pick L) fun s u => s.1 * (g t s.2 u.1 * Haf (g t) u.2)).trans ?_)
      · congr 1; exact List.map_congr_left fun s _ => (sp_mul s.1 L _).symm
      · change sp L (fun b M => ((δ a).map fun s => s.1 * (g t s.2 b * Haf (g t) M)).sum) = _
        exact sp_congr fun b M _ _ _ => by rw [← List.sum_map_mul_right]; congr 1; exact List.map_congr_left fun s _ => by ring
    rw [e1, ← sp_add]; refine sp_congr fun b M _ _ _ => ?_
    rw [Ds_mul, add_mul, ← List.sum_map_mul_right, ← List.sum_map_mul_right]
    have : ((δ b).map fun s => s.1 * g t a s.2 * Haf (g t) M) = (δ b).map fun s => s.1 * (g t a s.2 * Haf (g t) M) := List.map_congr_left fun s _ => by ring
    rw [this]; ring
  termination_by L => L.length
  decreasing_by simp only [List.length_cons]; omega
/-- Legs that are not moved. -/
lemma Ds_fix {B : Type} (δ : A → List (ℂ × A)) (δ' : B → List (ℂ × B)) (f : A → B) (hf : ∀ a, δ' (f a) = (δ a).map fun t => (t.1, f t.2)) (T : List B) (hT : ∀ b ∈ T, δ' b = []) :
    ∀ (S : List A) (F : List B → V), Ds δ' F (S.map f ++ T) = Ds δ (fun S' => F (S'.map f ++ T)) S
  | [], F => by
    rw [List.map_nil, List.nil_append, Ds_nil]
    clear hf
    induction T generalizing F with
    | nil => rfl
    | cons b T ih => rw [Ds_cons, hT b List.mem_cons_self, ih fun c hc => hT c (List.mem_cons_of_mem _ hc)]; simp
  | a :: S, F => by rw [List.map_cons, List.cons_append, Ds_cons, Ds_cons, hf, List.map_map, Ds_fix δ δ' f hf T hT S]; rfl
lemma Ds_lin {W : Type} [AddCommGroup W] [Module ℂ W] (δ : A → List (ℂ × A)) (φ : V →ₗ[ℂ] W) (F : List A → V) (L) : φ (Ds δ F L) = Ds δ (fun M => φ (F M)) L := by
  unfold Ds; induction Dl δ L with
  | nil => exact map_zero φ
  | cons t J ih => simp only [List.map_cons, List.sum_cons]; rw [map_add, map_smul, ih]
lemma It_lin {W : Type} [AddCommGroup W] [Module ℂ W] (δ : A → List (ℂ × A)) (φ : V →ₗ[ℂ] W) (F : List A → V) : ∀ n L, φ ((Ds δ)^[n] F L) = (Ds δ)^[n] (fun M => φ (F M)) L
  | 0, L => rfl
  | n+1, L => by rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Ds_lin]; congr 1; funext M; exact It_lin δ φ F n M
def dgL (dg : A → ℕ) (L : List A) : ℕ := (L.map dg).sum
lemma Dl_dg {δ : A → List (ℂ × A)} {dg : A → ℕ} (h : ∀ a, ∀ t ∈ δ a, dg t.2 = dg a + 1) : ∀ L, ∀ t ∈ Dl δ L, dgL dg t.2 = dgL dg L + 1
  | [], t, ht => by cases ht
  | a :: L, t, ht => by
    rw [Dl, List.mem_append, List.mem_map, List.mem_map] at ht
    rcases ht with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · unfold dgL; simp only [List.map_cons, List.sum_cons]; rw [h a s hs]; ring
    · have := Dl_dg h L s hs; unfold dgL at this ⊢; simp only [List.map_cons, List.sum_cons]; rw [this]; ring
lemma It_congr {δ : A → List (ℂ × A)} {dg : A → ℕ} (h : ∀ a, ∀ t ∈ δ a, dg t.2 = dg a + 1) (F G : List A → V) : ∀ n L, (∀ M, dgL dg M = dgL dg L + n → F M = G M) → (Ds δ)^[n] F L = (Ds δ)^[n] G L
  | 0, L, hF => hF L rfl
  | n+1, L, hF => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; unfold Ds; congr 1
    refine List.map_congr_left fun t ht => ?_
    have := Dl_dg h L t ht
    have h2 := It_congr h F G n t.2 fun M hM => hF M (by rw [hM, this]; ring)
    unfold Ds at h2; rw [h2]
end Der

section Bd
variable {A W : Type} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
lemma ls_norm {β : Type} (J : List β) (F : β → V) (N : β → ℝ) (h : ∀ j ∈ J, ‖F j‖ ≤ N j) : ‖(J.map F).sum‖ ≤ (J.map N).sum := by
  induction J with
  | nil => simp
  | cons j J ih => simp only [List.map_cons, List.sum_cons]; exact (norm_add_le _ _).trans (add_le_add (h j List.mem_cons_self) (ih fun k hk => h k (List.mem_cons_of_mem _ hk)))
lemma Dl_bd {δ : W → A → List (ℂ × A)} {ρ : W → ℝ} (hδ : ∀ a (N : A → ℝ), (∀ b, 0 ≤ N b) → ∃ K, 0 ≤ K ∧ ∀ w, ((δ w a).map fun t => ‖t.1‖ * N t.2).sum ≤ K * ρ w) :
    ∀ (L : List A) (N : List A → ℝ), (∀ M, 0 ≤ N M) → ∃ K, 0 ≤ K ∧ ∀ w, ((Dl (δ w) L).map fun t => ‖t.1‖ * N t.2).sum ≤ K * ρ w
  | [], N, _ => ⟨0, le_rfl, fun w => by simp [Dl]⟩
  | a :: L, N, hN => by
    obtain ⟨K, hK, h1⟩ := hδ a (fun b => N (b :: L)) fun b => hN _
    obtain ⟨K', hK', h2⟩ := Dl_bd hδ L (fun M => N (a :: M)) fun M => hN _
    refine ⟨K + K', by positivity, fun w => ?_⟩
    rw [Dl, List.map_append, List.sum_append, List.map_map, List.map_map, add_mul]; exact add_le_add (h1 w) (h2 w)
/-- Every replacement of a leg gains one factor of the distance. -/
theorem It_bd {δ : W → A → List (ℂ × A)} {ρ : W → ℝ} (hρ : ∀ w, 0 ≤ ρ w) (hδ : ∀ a (N : A → ℝ), (∀ b, 0 ≤ N b) → ∃ K, 0 ≤ K ∧ ∀ w, ((δ w a).map fun t => ‖t.1‖ * N t.2).sum ≤ K * ρ w)
    (N : List A → ℝ) (hN : ∀ M, 0 ≤ N M) : ∀ n L, ∃ K, 0 ≤ K ∧ ∀ w (F : List A → V), (∀ M, ‖F M‖ ≤ N M) → ‖(Ds (δ w))^[n] F L‖ ≤ K * ρ w ^ n
  | 0, L => ⟨N L, hN L, fun w F h => by simpa using h L⟩
  | n+1, L => by
    choose K hK h1 using fun L => It_bd hρ hδ N hN n L
    obtain ⟨K', hK', h2⟩ := Dl_bd hδ L K hK
    refine ⟨K', hK', fun w F hF => ?_⟩
    rw [Function.iterate_succ_apply']
    refine (ls_norm _ _ (fun t => (‖t.1‖ * K t.2) * ρ w ^ n) fun t _ => ?_).trans ?_
    · rw [norm_smul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h1 t.2 w F hF) (norm_nonneg _)
    · rw [List.sum_map_mul_right, pow_succ', ← mul_assoc]; exact mul_le_mul_of_nonneg_right (h2 w) (pow_nonneg (hρ w) n)
lemma pick_perm : ∀ {L : List A} {t : A × List A}, t ∈ pick L → (t.1 :: t.2).Perm L
  | [], t, h => by cases h
  | a :: L, t, h => by
    rw [pick, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨s, hs, rfl⟩
    · exact List.Perm.refl _
    · exact (List.Perm.swap a s.1 s.2).trans ((pick_perm hs).cons a)
/-- Scaling of a sum over pairings. -/
theorem Haf_bd {g : W → A → A → ℂ} {s : W → ℝ} (hs : ∀ w, 0 ≤ s w) (dg : A → ℕ) (hg : ∀ a b, ∃ K, 0 ≤ K ∧ ∀ w, ‖g w a b‖ ≤ K * s w ^ (dg a + dg b)) : ∀ L, ∃ K, 0 ≤ K ∧ ∀ w, ‖Haf (g w) L‖ ≤ K * s w ^ dgL dg L
  | [] => ⟨1, zero_le_one, fun w => by simp [dgL]⟩
  | a :: L => by
    have key : ∀ J : List (A × List A), (∀ t ∈ J, t ∈ pick L) → ∃ K, 0 ≤ K ∧ ∀ w, ‖(J.map fun t => g w a t.1 * Haf (g w) t.2).sum‖ ≤ K * s w ^ dgL dg (a :: L) := fun J => by
      induction J with
      | nil => exact fun _ => ⟨0, le_rfl, fun w => by simp⟩
      | cons t J ih =>
        intro h
        obtain ⟨K, hK, h1⟩ := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
        have ht := h t List.mem_cons_self
        have hl := (pick_mem ht).2.2
        obtain ⟨K1, hK1, h2⟩ := hg a t.1
        obtain ⟨K2, hK2, h3⟩ := Haf_bd hs dg hg t.2
        have hd : dgL dg (a :: L) = (dg a + dg t.1) + dgL dg t.2 := by
          have := ((pick_perm ht).map dg).sum_eq; unfold dgL at *; simp only [List.map_cons, List.sum_cons] at *; omega
        refine ⟨K1 * K2 + K, by positivity, fun w => ?_⟩
        simp only [List.map_cons, List.sum_cons]
        refine (norm_add_le _ _).trans ?_
        rw [add_mul]; refine add_le_add ?_ (h1 w)
        rw [norm_mul, hd, pow_add]
        calc _ ≤ (K1 * s w ^ (dg a + dg t.1)) * (K2 * s w ^ dgL dg t.2) := mul_le_mul (h2 w) (h3 w) (norm_nonneg _) (mul_nonneg hK1 (pow_nonneg (hs w) _))
          _ = _ := by ring
    obtain ⟨K, hK, h⟩ := key (pick L) fun _ h => h
    exact ⟨K, hK, fun w => by rw [Haf_cons]; exact h w⟩
  termination_by L => L.length
  decreasing_by simp only [List.length_cons]; omega
/-- Taylor's formula with a bound on the last derivative. -/
theorem taylor_bd {u : ℕ → ℝ → ℂ} {K : ℝ} (hu : ∀ n, ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (u n) (u (n+1) t) t) : ∀ N k, (∀ t ∈ Icc (0:ℝ) 1, ‖u (k+N) t‖ ≤ K) →
    ∀ t ∈ Icc (0:ℝ) 1, ‖u k t - ∑ n ∈ Finset.range N, ((t ^ n / (n.factorial : ℝ) : ℝ) : ℂ) * u (k+n) 0‖ ≤ K
  | 0, k, h, t, ht => by simpa using h t ht
  | N+1, k, h, t, ht => by
    have hK : 0 ≤ K := (norm_nonneg _).trans (h t ht)
    have IH := taylor_bd hu N (k+1) fun t ht => by have := h t ht; rwa [show k + 1 + N = k + (N+1) by ring]
    let f : ℝ → ℂ := fun t => u k t - ∑ n ∈ Finset.range (N+1), ((t ^ n / (n.factorial : ℝ) : ℝ) : ℂ) * u (k+n) 0
    have hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (u (k+1) t - ∑ n ∈ Finset.range N, ((t ^ n / (n.factorial : ℝ) : ℝ) : ℂ) * u (k+1+n) 0) t := fun t ht => by
      have e : f = fun t => u k t - (∑ n ∈ Finset.range N, ((t ^ (n+1) / ((n+1).factorial : ℝ) : ℝ) : ℂ) * u (k+1+n) 0 + u k 0) := by
        funext t; simp only [f]; rw [Finset.sum_range_succ']; simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Complex.ofReal_one, one_mul, add_zero]
        congr 2; exact Finset.sum_congr rfl fun n _ => by rw [show k + (n+1) = k + 1 + n by ring]
      rw [e]; refine (hu k t ht).sub (HasDerivAt.add_const _ (HasDerivAt.fun_sum fun n _ => ?_))
      have h1 : HasDerivAt (fun t : ℝ => t ^ (n+1) / ((n+1).factorial : ℝ)) (t ^ n / (n.factorial : ℝ)) t := by
        refine ((hasDerivAt_pow (n+1) t).div_const _).congr_deriv ?_
        rw [Nat.factorial_succ]; push_cast; have : (n.factorial : ℝ) ≠ 0 := by positivity
        have h3 : ((n:ℝ) + 1) ≠ 0 := by positivity
        field_simp
      exact h1.ofReal_comp.mul_const _
    have h2 := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (fun s hs => (hf s hs).hasDerivWithinAt) (fun s hs => IH s hs) (left_mem_Icc.2 zero_le_one) ht
    have h3 : f 0 = 0 := by
      change u k 0 - ∑ n ∈ Finset.range (N+1), (((0:ℝ) ^ n / (n.factorial : ℝ) : ℝ) : ℂ) * u (k+n) 0 = 0
      rw [Finset.sum_range_succ']; simp
    rw [h3, sub_zero, sub_zero, Real.norm_of_nonneg ht.1] at h2
    exact h2.trans (mul_le_of_le_one_right hK ht.2)
end Bd
end OMA.YMFree
end
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal SchwartzMap FourierTransform LineDeriv
noncomputable section
/-! Polynomial kernels: approximation by smeared products, adjoints, commutation. -/
namespace OMA.YMFree
variable {ν : Measure E}

/-! ### An approximate identity -/
lemma ch_sub (y P : E) : ‖ch y P - 1‖ ≤ ‖P‖ * ‖y‖ := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := inner ℝ P y)
  unfold ch; rw [mul_comm]; exact h.trans (abs_real_inner_le_norm P y)
lemma approx_id : ∃ ρ : ℕ → TestFunction, (∀ j, tsupport (ρ j : E → ℂ) ⊆ Metric.closedBall 0 (1 / ((j:ℝ) + 1))) ∧ (∀ j P, ‖hat (-tau) (ρ j) P‖ ≤ 1) ∧
    ∀ P, Tendsto (fun j => hat (-tau) (ρ j) P) atTop (𝓝 1) := by
  have hd : ∀ j : ℕ, (0:ℝ) < 1 / ((j:ℝ) + 1) := fun j => by positivity
  let b : ℕ → ContDiffBump (0 : E) := fun j => ⟨1 / ((j:ℝ) + 1) / 2, 1 / ((j:ℝ) + 1), half_pos (hd j), half_lt_self (hd j)⟩
  have hs : ∀ j, HasCompactSupport fun x => ((b j).normed volume x : ℂ) := fun j => (b j).hasCompactSupport_normed.comp_left Complex.ofReal_zero
  let ρ : ℕ → TestFunction := fun j => (hs j).toSchwartzMap (Complex.ofRealCLM.contDiff.comp (b j).contDiff_normed)
  have e : ∀ j x, ρ j x = ((b j).normed volume x : ℂ) := fun _ _ => rfl
  have h1 : ∀ j, ∫ x, ρ j x = 1 := fun j => by simp only [e]; rw [integral_complex_ofReal, (b j).integral_normed, Complex.ofReal_one]
  have hn : ∀ j x, ‖ρ j x‖ = (b j).normed volume x := fun j x => by rw [e, Complex.norm_real, Real.norm_of_nonneg ((b j).nonneg_normed _)]
  have h2 : ∀ j, ∫ x, ‖ρ j x‖ = 1 := fun j => by simp only [hn]; exact (b j).integral_normed
  have hsp : ∀ (j : ℕ) x, 1 / ((j:ℝ) + 1) ≤ ‖x‖ → ρ j x = 0 := fun j x hx => by
    by_contra h
    have h3 : x ∈ Function.support ((b j).normed volume) := fun h' => h (by rw [e, h', Complex.ofReal_zero])
    rw [(b j).support_normed_eq] at h3
    have : ‖x‖ < 1 / ((j:ℝ) + 1) := mem_ball_zero_iff.1 h3
    linarith
  refine ⟨ρ, fun j => closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall, fun j P => ?_, fun P => ?_⟩
  · rw [mem_closedBall_zero_iff]; by_contra h; exact hx (hsp j x (not_le.1 h).le)
  · rw [hat_ch]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    rw [← h2 j]; congr 1; funext y; rw [norm_mul, ch_norm, mul_one]
  · have hc : Continuous fun y => ch y P := ch_cont.comp (continuous_id.prodMk continuous_const)
    have hi : ∀ j, Integrable (fun y => ρ j y * ch y P) := fun j => (ρ j).integrable.norm.mono' (((ρ j).continuous.mul hc).aestronglyMeasurable) (Eventually.of_forall fun y => by rw [norm_mul, ch_norm, mul_one])
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hl : Tendsto (fun j : ℕ => ‖P‖ * (1 / ((j:ℝ) + 1))) atTop (𝓝 0) := by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ‖P‖
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hl
    rw [hat_ch, ← h1 j, ← integral_sub (hi j) (ρ j).integrable]
    refine (norm_integral_le_of_norm_le ((ρ j).integrable.norm.mul_const (‖P‖ * (1 / ((j:ℝ) + 1)))) (Eventually.of_forall fun y => ?_)).trans (le_of_eq ?_)
    · by_cases hy : 1 / ((j:ℝ) + 1) ≤ ‖y‖
      · rw [hsp j y hy]; simp
      · have : ρ j y * ch y P - ρ j y = ρ j y * (ch y P - 1) := by ring
        rw [this, norm_mul]
        exact mul_le_mul_of_nonneg_left ((ch_sub y P).trans (mul_le_mul_of_nonneg_left (not_le.1 hy).le (norm_nonneg _))) (norm_nonneg _)
    · rw [integral_mul_const, h2, one_mul]

/-! ### Polynomials in one momentum -/
def co (a : Axis) : E → ℂ := fun P => ((P a : ℝ) : ℂ)
def P1 : Subalgebra ℂ (E → ℂ) := Algebra.adjoin ℂ (range co)
def LocK (q : E → ℂ) : Prop := ∀ ρ : TestFunction, ∃ ρ' : TestFunction, tsupport (ρ' : E → ℂ) ⊆ tsupport (ρ : E → ℂ) ∧ ∀ P, hat (-tau) ρ' P = q P * hat (-tau) ρ P
lemma co_loc (a : Axis) : LocK (co a) := fun ρ => by
  refine ⟨Complex.I • ∂_{EuclideanSpace.single a (1:ℝ)} ρ, ?_, fun P => ?_⟩
  · refine closure_minimal (fun x hx => ?_) (isClosed_tsupport _)
    have h1 : fderiv ℝ (ρ : E → ℂ) x ≠ 0 := fun h => hx (by
      change Complex.I * (∂_{EuclideanSpace.single a (1:ℝ)} ρ : TestFunction) x = 0
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, h]; simp)
    exact support_fderiv_subset ℝ h1
  · rw [hat_smul]; unfold hat
    rw [SchwartzMap.fourier_lineDerivOp_eq]
    have ht : (inner ℝ · (EuclideanSpace.single a (1:ℝ)) : E → ℝ).HasTemperateGrowth := by fun_prop
    change Complex.I * ((2 * Real.pi * Complex.I) * (SchwartzMap.smulLeftCLM ℂ (inner ℝ · (EuclideanSpace.single a (1:ℝ)) : E → ℝ) (𝓕 ρ : 𝓢(E, ℂ))) (-tau • P)) = _
    rw [SchwartzMap.smulLeftCLM_apply_apply ht]
    have h1 : inner ℝ (-tau • P) (EuclideanSpace.single a (1:ℝ)) = -tau * P a := by rw [real_inner_smul_left, EuclideanSpace.inner_single_right]; simp
    rw [h1]; unfold co
    have h2 : (2 * (Real.pi : ℂ) * (tau : ℂ)) = 1 := by exact_mod_cast tau_id
    rw [Complex.real_smul]; push_cast
    linear_combination (-(P a : ℂ) * (𝓕 ρ : 𝓢(E, ℂ)) (-tau • P)) * (Complex.I ^ 2 * h2) - (P a : ℂ) * (𝓕 ρ : 𝓢(E, ℂ)) (-tau • P) * Complex.I_sq
lemma P1_loc {q : E → ℂ} (hq : q ∈ P1) : LocK q := by
  induction hq using Algebra.adjoin_induction with
  | mem q h => obtain ⟨a, rfl⟩ := h; exact co_loc a
  | algebraMap c => exact fun ρ => ⟨c • ρ, closure_mono fun x hx h => hx (by change c * ρ x = 0; rw [h, mul_zero]), fun P => hat_smul _ c ρ P⟩
  | add p q _ _ h1 h2 =>
      intro ρ
      obtain ⟨a, a1, a2⟩ := h1 ρ; obtain ⟨b, b1, b2⟩ := h2 ρ
      refine ⟨a + b, (tsupport_add (a : E → ℂ) (b : E → ℂ)).trans (union_subset a1 b1), fun P => ?_⟩
      rw [hat_add, a2, b2]; exact (add_mul _ _ _).symm
  | mul p q _ _ h1 h2 =>
      intro ρ
      obtain ⟨b, b1, b2⟩ := h2 ρ; obtain ⟨a, a1, a2⟩ := h1 b
      exact ⟨a, a1.trans b1, fun P => by rw [a2, b2]; exact (mul_assoc _ _ _).symm⟩
lemma P1_PG {q : E → ℂ} (hq : q ∈ P1) : ∃ B M, PG q B M := by
  induction hq using Algebra.adjoin_induction with
  | mem q h =>
    obtain ⟨a, rfl⟩ := h
    refine ⟨1, 1, ?_, le_rfl, fun P => ?_⟩
    · unfold co; exact (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ a)).measurable
    · unfold co; rw [Complex.norm_real, one_mul, pow_one]; linarith [PiLp.norm_apply_le P a]
  | algebraMap c => exact ⟨1 + ‖c‖, 0, measurable_const, by linarith [norm_nonneg c], fun P => by change ‖c‖ ≤ _; rw [pow_zero]; linarith⟩
  | add p q _ _ h1 h2 =>
    obtain ⟨B, M, h⟩ := h1; obtain ⟨B', M', h'⟩ := h2
    have a := h.up le_rfl (le_max_left M M'); have b := h'.up le_rfl (le_max_right M M')
    exact ⟨B + B', max M M', a.meas.add b.meas, by linarith [a.one, b.one], fun P => (norm_add_le _ _).trans (by rw [add_mul]; exact add_le_add (a.bd P) (b.bd P))⟩
  | mul p q _ _ h1 h2 =>
    obtain ⟨B, M, h⟩ := h1; obtain ⟨B', M', h'⟩ := h2
    exact ⟨B * B', M + M', h.meas.mul h'.meas, one_le_mul_of_one_le_of_one_le h.one h'.one, fun P => by
      change ‖p P * q P‖ ≤ _
      rw [norm_mul, pow_add]
      have h1 := h.one
      calc _ ≤ (B * (1 + ‖P‖) ^ M) * (B' * (1 + ‖P‖) ^ M') := mul_le_mul (h.bd P) (h'.bd P) (norm_nonneg _) (by positivity)
        _ = _ := by ring⟩

/-! ### Kernels in several momenta -/
def Kp (m : ℕ) : Submodule ℂ (Ker m) := Submodule.span ℂ {p | ∃ q : Fin m → E → ℂ, (∀ i, q i ∈ P1) ∧ p = prd q}
lemma prd_P1 {m : ℕ} {q : Fin m → E → ℂ} (h : ∀ i, q i ∈ P1) : KG (prd q) := by
  obtain ⟨B, M, hB⟩ := PG_all fun i => P1_PG (h i); exact prd_KG hB
lemma Kp_KG {m : ℕ} {p : Ker m} (hp : p ∈ Kp m) : KG p := by
  induction hp using Submodule.span_induction with
  | mem p h => obtain ⟨q, hq, rfl⟩ := h; exact prd_P1 hq
  | zero => exact ⟨measurable_const, 0, 0, fun z => by simp⟩
  | add p q _ _ h1 h2 => exact h1.add h2
  | smul c p _ h => exact h.smul c

def shf (y : E) (f : TestFunction) : TestFunction := tst (pone.1, y) f
lemma shf_apply (y : E) (f : TestFunction) (x : E) : shf y f x = f (x - y) := by
  change f (((1 : (E →L[ℝ] E)ˣ)⁻¹).val (x - y)) = _; rw [inv_one]; rfl
lemma hat_shf (y : E) (f : TestFunction) (P : E) : hat (-tau) (shf y f) P = ch y P * hat (-tau) f P := by
  unfold shf; rw [hat_tst, tr_one]; congr 2
  have : -2 * Real.pi * -tau * inner ℝ P y = inner ℝ P y := by linear_combination (inner ℝ P y) * tau_id
  change (((-2 * Real.pi * -tau * inner ℝ P y : ℝ)) : ℂ) * _ = _; rw [this]
lemma shf_ts (y : E) (f : TestFunction) {δ : ℝ} (h : tsupport (f : E → ℂ) ⊆ Metric.closedBall 0 δ) : tsupport (shf y f : E → ℂ) ⊆ Metric.closedBall y δ :=
  closure_minimal (fun x hx => by
    have := h (subset_tsupport f (show f (x - y) ≠ 0 by rw [← shf_apply]; exact hx))
    rwa [mem_closedBall_zero_iff, ← dist_eq_norm] at this) Metric.isClosed_closedBall
lemma prd_ch {m : ℕ} (y : E) (q : Fin m → E → ℂ) (z : Fin m → E) : ∏ i, ch y (z i) * q i (z i) = ch y (sm z) * prd q z := by
  rw [Finset.prod_mul_distrib]; congr 1
  unfold ch sm; rw [← Complex.exp_sum, sum_inner]; congr 1; push_cast; rw [Finset.sum_mul]
abbrev hts {m : ℕ} (h : Fin m → TestFunction) : Ker m := prd fun i => hat (-tau) (h i)
lemma hts_shf {m : ℕ} (y : E) (h : Fin m → TestFunction) : hts (fun i => shf y (h i)) = fun z => ch y (sm z) * hts h z := by
  funext z; rw [← prd_ch]; exact Finset.prod_congr rfl fun i _ => hat_shf y (h i) (z i)
lemma hts_KG {m : ℕ} (h : Fin m → TestFunction) : KG (hts h) := by obtain ⟨B, hB⟩ := hats_PG h 0; exact prd_KG hB
/-- The averaging formula for products of smeared fields. -/
lemma hts_inner (hν : Good ν) {m : ℕ} (h : Fin m → TestFunction) (f : TestFunction) (χ ψ : D0) :
    inner ℂ (emb hν χ) (emb hν (Wp hν (hts h) (hts_KG h) f ψ)) = ∫ y, f y * inner ℂ (emb hν χ) (emb hν (WN hν m (fun i => shf y (h i)) ψ)) :=
  Wp_inner hν _ f χ ψ (fun y => WN hν m (fun i => shf y (h i)) ψ) fun y n x hx => by rw [WN_eq hν m _ ψ n x hx, ← hts_shf]

lemma approx {m : ℕ} {q : Fin m → E → ℂ} (hq : ∀ i, q i ∈ P1) : ∃ h : ℕ → Fin m → TestFunction, (∀ j i, tsupport (h j i : E → ℂ) ⊆ Metric.closedBall 0 (1 / ((j:ℝ) + 1))) ∧
    (∃ B M, ∀ j, PB B M (hts (h j))) ∧ ∀ z, Tendsto (fun j => hts (h j) z) atTop (𝓝 (prd q z)) := by
  obtain ⟨ρ, h1, h2, h3⟩ := approx_id
  choose h a b using fun (j : ℕ) (i : Fin m) => P1_loc (hq i) (ρ j)
  obtain ⟨B, M, hB⟩ := PG_all fun i => P1_PG (hq i)
  refine ⟨h, fun j i => (a j i).trans (h1 j), ⟨B ^ m, M, fun j z => ?_⟩, fun z => ?_⟩
  · refine le_trans ?_ (prd_PB hB z)
    unfold hts prd; rw [norm_prod, norm_prod]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
    beta_reduce; rw [b, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (h2 _ _)
  · refine tendsto_finset_prod _ fun i _ => ?_
    simp only [b]; simpa using (h3 (z i)).const_mul (q i (z i))

/-! ### Adjoints -/
def stk {m : ℕ} (p : Ker m) : Ker m := fun z => (starRingEnd ℂ) (p (-z))
lemma stk_PB {m M : ℕ} {B : ℝ} {p : Ker m} (h : PB B M p) : PB B M (stk p) := fun z => by
  unfold stk; rw [RCLike.norm_conj]; refine (h (-z)).trans (le_of_eq ?_); simp
lemma stk_KG {m : ℕ} {p : Ker m} (h : KG p) : KG (stk p) := by
  obtain ⟨B, M, hB⟩ := h.bd
  exact ⟨Complex.continuous_conj.measurable.comp (h.meas.comp measurable_neg), B, M, stk_PB hB⟩
lemma sm_neg {m : ℕ} (z : Fin m → E) : sm (-z) = -sm z := Finset.sum_neg_distrib _
lemma stk_hts {m : ℕ} (h : Fin m → TestFunction) : hts (fun i => conjugateTest (h i)) = stk (hts h) := by
  funext z; unfold stk hts prd; rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 := congrFun (hat_conj tau (h i)) (z i)
  change hat (-tau) (conjugateTest (h i)) (z i) = (starRingEnd ℂ) (hat (-tau) (h i) (-(z i)))
  rw [← h1]; congr 1; unfold hat; congr 1; change _ = -tau • (-(z i)); rw [smul_neg, neg_smul, neg_neg]
lemma ch_star (y P : E) : (starRingEnd ℂ) (ch y (-P)) = ch y P := by
  unfold ch; rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, inner_neg_left]; congr 1; push_cast; ring
lemma Wp_A0 (hν : Good ν) {m : ℕ} (h : Fin m → TestFunction) (f : TestFunction) : Adj hν (Wp hν (hts h) (hts_KG h) f) (Wp hν (stk (hts h)) (stk_KG (hts_KG h)) (conjugateTest f)) := fun φ ψ => by
  rw [← inner_conj_symm, hts_inner, ← integral_conj, Wp_inner hν (stk_KG (hts_KG h)) (conjugateTest f) φ ψ (fun y => WN hν m (fun i => conjugateTest (shf y (h i))) ψ) fun y n x hx => ?_]
  · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    beta_reduce
    rw [map_mul, inner_conj_symm, WN_A]; rfl
  · rw [WN_eq hν m _ ψ n x hx]; congr 1
    change hts (fun i => conjugateTest (shf y (h i))) = _
    rw [stk_hts, hts_shf]; funext z; unfold stk
    rw [map_mul, sm_neg, ch_star]
theorem Wp_A (hν : Good ν) {m : ℕ} {p : Ker m} (hp : p ∈ Kp m) (f : TestFunction) : ∀ (h1 : KG p) (h2 : KG (stk p)), Adj hν (Wp hν p h1 f) (Wp hν (stk p) h2 (conjugateTest f)) := by
  induction hp using Submodule.span_induction with
  | mem p h =>
    obtain ⟨q, hq, rfl⟩ := h
    intro h1 h2 φ ψ
    obtain ⟨h, _, ⟨B, M, hB⟩, hl⟩ := approx hq
    have l1 := (Complex.continuous_conj.tendsto _).comp (Wp_lim hν (fun j => hts_KG (h j)) h1 hB hl f ψ φ)
    have l2 := Wp_lim hν (fun j => stk_KG (hts_KG (h j))) h2 (fun j => stk_PB (hB j)) (fun z => (Complex.continuous_conj.tendsto _).comp (hl (-z))) (conjugateTest f) φ ψ
    rw [inner_conj_symm] at l1
    refine tendsto_nhds_unique l1 (l2.congr fun j => ?_)
    rw [← Wp_A0 hν (h j) f φ ψ]; exact (inner_conj_symm _ _).symm
  | zero =>
    intro h1 h2 φ ψ
    rw [Wp_smulp hν h1 h1 0 (fun z => by simp), Wp_smulp hν h2 h2 0 (fun z => by simp [stk])]; simp
  | add p q hp hq i1 i2 =>
    intro h1 h2 φ ψ
    have a1 := Kp_KG hp; have a2 := Kp_KG hq
    rw [Wp_addp hν a1 a2 h1 (fun z => rfl), Wp_addp hν (stk_KG a1) (stk_KG a2) h2 (fun z => map_add _ _ _), map_add, map_add, inner_add_left, inner_add_right, i1 a1 (stk_KG a1), i2 a2 (stk_KG a2)]
  | smul c p hp i1 =>
    intro h1 h2 φ ψ
    have a1 := Kp_KG hp
    rw [Wp_smulp hν a1 h1 c (fun z => rfl), Wp_smulp hν (stk_KG a1) h2 ((starRingEnd ℂ) c) (fun z => map_mul _ _ _), map_smul, map_smul, inner_smul_left, inner_smul_right, i1 a1 (stk_KG a1)]

/-! ### Commutation -/
theorem Wp_com (hν : Good ν) {T T' : D0 →ₗ[ℂ] D0} (hT : Adj hν T T') {m : ℕ} {p : Ker m} (hp : p ∈ Kp m) (f : TestFunction) {δ : ℝ} (hδ : 0 < δ)
    (hc : ∀ y, f y ≠ 0 → ∀ h : TestFunction, tsupport (h : E → ℂ) ⊆ Metric.closedBall y δ → Com hν T (Fld hν h)) : ∀ h1 : KG p, Com hν T (Wp hν p h1 f) := by
  induction hp using Submodule.span_induction with
  | mem p h =>
    obtain ⟨q, hq, rfl⟩ := h
    intro h1 ψ
    obtain ⟨h, hs, ⟨B, M, hB⟩, hl⟩ := approx hq
    have key : ∀ χ, inner ℂ (emb hν χ) (emb hν (T (Wp hν (prd q) h1 f ψ))) = inner ℂ (emb hν χ) (emb hν (Wp hν (prd q) h1 f (T ψ))) := fun χ => by
      rw [← hT.symm]
      have l1 := Wp_lim hν (fun j => hts_KG (h j)) h1 hB hl f (T' χ) ψ
      have l2 := Wp_lim hν (fun j => hts_KG (h j)) h1 hB hl f χ (T ψ)
      refine tendsto_nhds_unique l1 (l2.congr' ?_)
      have hj : ∀ᶠ j : ℕ in atTop, 1 / ((j:ℝ) + 1) ≤ δ := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const hδ
      filter_upwards [hj] with j hj
      rw [hts_inner, hts_inner]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      beta_reduce
      by_cases hy : f y = 0
      · rw [hy, zero_mul, zero_mul]
      congr 1
      rw [hT.symm]
      have := com_WN hν {g | tsupport (g : E → ℂ) ⊆ Metric.closedBall y δ} hT (fun g hg => hc y hy g hg) m (fun i => shf y (h j i)) (fun i => (shf_ts y _ (hs j i)).trans (Metric.closedBall_subset_closedBall hj)) ψ
      rw [this]
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ)]
    nth_rw 1 [← map_sub]
    rw [inner_sub_right, key, sub_self]
  | zero =>
    intro h1 ψ
    have e : ∀ φ, Wp hν (0 : Ker m) h1 f φ = 0 := fun φ => by rw [Wp_smulp hν h1 h1 0 (fun z => by simp), zero_smul]
    rw [e, e, map_zero]
  | add p q hp hq i1 i2 =>
    intro h1 ψ
    have a1 := Kp_KG hp; have a2 := Kp_KG hq
    rw [Wp_addp hν a1 a2 h1 (fun z => rfl), Wp_addp hν a1 a2 h1 (fun z => rfl), map_add, map_add, map_add, i1 a1, i2 a2]
  | smul c p hp i1 =>
    intro h1 ψ
    have a1 := Kp_KG hp
    rw [Wp_smulp hν a1 h1 c (fun z => rfl), Wp_smulp hν a1 h1 c (fun z => rfl), map_smul, map_smul, map_smul, i1 a1]
end OMA.YMFree
end
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal SchwartzMap FourierTransform
noncomputable section
/-! Covariance of the smeared normal-ordered products. -/
namespace OMA.YMFree
variable {ν : Measure E}
lemma tr_neg (g : ProperLorentz) (v : E) : tr g (-v) = -tr g v := map_neg (trg g).val.val v
lemma tr_sub (g : ProperLorentz) (v w : E) : tr g (v - w) = tr g v - tr g w := map_sub (trg g).val.val v w
lemma tr_cons (g : ProperLorentz) {m : ℕ} (P : E) (z : Fin m → E) : tr g ∘ (Fin.cons P z : Fin (m+1) → E) = Fin.cons (tr g P) (tr g ∘ z) := by
  funext i; refine Fin.cases rfl (fun j => rfl) i
def ptr (g : ProperLorentz) {m : ℕ} (p : Ker m) : Ker m := fun z => p (tr g ∘ z)
lemma hd_ptr (g : ProperLorentz) {m : ℕ} (p : Ker (m+1)) (P : E) : hd P (ptr g p) = ptr g (hd (tr g P) p) := by
  funext z; change p (tr g ∘ (Fin.cons P z : Fin (m+1) → E)) = _; rw [tr_cons]; rfl
theorem Nk_tr (hi : Inv ν) (g : ProperLorentz) : ∀ (m : ℕ) (p : Ker m) (ψ : Raw) (n) (x : Fin n → E), Nk ν m p ψ n (tr g ∘ x) = Nk ν m (ptr g p) (fun k w => ψ k (tr g ∘ w)) n x
  | 0, p, ψ, n, x => by change p _ * _ = p _ * _; congr 2; exact Subsingleton.elim _ _
  | m+1, p, ψ, n, x => by
    refine congrArg₂ _ ?_ ?_
    · match n, x with
      | 0, x => rfl
      | n+1, x =>
        refine Finset.sum_congr rfl fun i _ => ?_
        beta_reduce; rw [hd_ptr]; exact Nk_tr hi g m _ ψ n (rem i x)
    · have hemb : MeasurableEmbedding (tr g) := (ContinuousLinearEquiv.unitsEquiv ℝ E (trg g).val).toHomeomorph.measurableEmbedding
      rw [← (tr_mp hi g).integral_comp hemb]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      beta_reduce
      rw [hd_ptr, tr_neg, Nk_tr hi g m]
      congr 1; funext k w
      change ψ (k+1) (Fin.cons (tr g y) (tr g ∘ w)) = ψ (k+1) (tr g ∘ (Fin.cons y w : Fin (k+1) → E)); rw [tr_cons]
theorem Wp_cov (hν : Good ν) (hi : Inv ν) (s : PoincareCoordinates) {m : ℕ} (p : Ker m) (hp : KG p) (hp' : KG (ptr s.1 p)) (f : TestFunction) (ψ : D0) :
    Rn s (Wp hν p hp f ψ) = Wp hν (ptr s.1 p) hp' (tst s f) (Rn s ψ) := D0_ext fun n x => by
  change phase (fun x : Fin n → E => ∑ i, x i) s.2 x * (Wp hν p hp f ψ).1 n (tr s.1 ∘ x) = _
  by_cases hx : Cn x
  · rw [Wp_on _ _ _ _ _ hx, Wp_on _ _ _ _ _ ((cn_tr s.1).2 hx), Nk_tr hi, ← Nk_sf]
    congr 1; funext k w
    have e1 : ∀ {k : ℕ} (w : Fin k → E), sm (tr s.1 ∘ w) = tr s.1 (sm w) := fun w => tr_sum s.1 w
    change Complex.exp (((inner ℝ (sm x) s.2 : ℝ) : ℂ) * Complex.I) * (hat (-tau) f (sm (tr s.1 ∘ x) - sm (tr s.1 ∘ w)) * ψ.1 k (tr s.1 ∘ w)) =
      hat (-tau) (tst s f) (sm x - sm w) * (Complex.exp (((inner ℝ (sm w) s.2 : ℝ) : ℂ) * Complex.I) * ψ.1 k (tr s.1 ∘ w))
    have e2 : -2 * Real.pi * -tau * inner ℝ (sm x - sm w) s.2 = inner ℝ (sm x) s.2 - inner ℝ (sm w) s.2 := by rw [inner_sub_left]; linear_combination (inner ℝ (sm x) s.2 - inner ℝ (sm w) s.2) * tau_id
    have e3 : Complex.exp (((inner ℝ (sm x) s.2 : ℝ) : ℂ) * Complex.I) = Complex.exp (((inner ℝ (sm x) s.2 - inner ℝ (sm w) s.2 : ℝ) : ℂ) * Complex.I) * Complex.exp (((inner ℝ (sm w) s.2 : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hat_tst, e1, e1, ← tr_sub, e2, e3]; ring
  · rw [Wp_off _ _ _ _ _ hx, Wp_off _ _ _ _ _ fun h => hx ((cn_tr s.1).1 h), mul_zero]
end OMA.YMFree
end
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal
noncomputable section
/-! Positive energy, unique vacuum and covariance of the scalar theory. -/
namespace OMA.YMFree
variable {ν : Measure E}

lemma fock_ae {s : Set (BConf E)} (hs : MeasurableSet s) (h : ∀ n, ∀ᵐ x ∂(Measure.pi fun _ : Fin n => ν), pt n x ∈ s) : ∀ᵐ ω ∂fock ν, ω ∈ s := by
  rw [ae_iff]; change fock ν sᶜ = 0
  rw [← lintegral_indicator_one hs.compl, fock_lint ν (measurable_one.indicator hs.compl), ENNReal.tsum_eq_zero]
  intro n
  rw [lintegral_congr_ae (g := fun _ => 0), lintegral_zero, mul_zero]
  filter_upwards [h n] with x hx
  exact indicator_of_notMem (fun h' : pt n x ∈ sᶜ => h' hx) _
lemma fock_one : fock ν (bempties (M := E)) = 1 := by
  rw [← lintegral_indicator_one bempties_meas, fock_lint ν (measurable_one.indicator bempties_meas), tsum_eq_single 0]
  · have : ∀ x : Fin 0 → E, (bempties (M := E)).indicator (1 : BConf E → ℝ≥0∞) (pt 0 x) = 1 := fun x => indicator_of_mem (show pt 0 x ∈ bempties from rfl) _
    simp [this]
  · intro n hn
    have : ∀ x : Fin n → E, (bempties (M := E)).indicator (1 : BConf E → ℝ≥0∞) (pt n x) = 0 := fun x => indicator_of_notMem (show pt n x ∉ bempties from hn) _
    simp [this]
lemma om_vac (hν : Good ν) : emb hν om = vac (fock ν) bempties bempties_meas fock_one := by
  apply Lp.ext
  filter_upwards [(D0_mem hν om).coeFn_toLp, indicatorConstLp_coeFn (p := 2) (μ := fock ν) (hs := bempties_meas (M := E)) (hμs := by rw [fock_one]; exact ENNReal.one_ne_top) (c := (1:ℂ))] with ω h1 h2
  change ((D0_mem hν om).toLp _ : L2 (fock ν)) ω = (indicatorConstLp 2 _ _ _ : L2 (fock ν)) ω
  rw [h1, h2]
  obtain ⟨n, x⟩ := ω
  match n, x with
  | 0, x => exact (indicator_of_mem (show (⟨0, x⟩ : BConf E) ∈ bempties from rfl) _).symm
  | n+1, x => exact (indicator_of_notMem (show (⟨n+1, x⟩ : BConf E) ∉ bempties from Nat.succ_ne_zero n) _).symm
lemma tot_cone (hν : Good ν) : ∀ᵐ ω ∂fock ν, tot ω ∈ forwardCone := by
  refine fock_ae (tot_meas cone_closed.measurableSet) fun n => ?_
  filter_upwards [cn_ae hν n] with x hx
  change ∑ i, x i ∈ forwardCone
  exact Finset.sum_induction _ (fun x => x ∈ forwardCone) (fun _ _ => cone_add) (by change ‖spatial 0‖ ≤ time 0; simp [spatial, time, EuclideanSpace.norm_eq]) fun i _ => hx i
lemma tot_ne (hν : Good ν) (hp : ∀ᵐ P ∂ν, 0 < time P) : ∀ᵐ ω ∂fock ν, ω ∉ bempties → tot ω ≠ 0 := by
  haveI := hν.sf
  have hs : MeasurableSet ((bempties (M := E)) ∪ tot ⁻¹' {0}ᶜ) := bempties_meas.union (tot_meas (measurableSet_singleton 0).compl)
  have h := fock_ae (ν := ν) hs fun n => ?_
  · filter_upwards [h] with ω hω h1; exact hω.resolve_left h1
  · have ha : ∀ᵐ x ∂(Measure.pi fun _ : Fin n => ν), ∀ i, 0 < time (x i) := ae_all_iff.2 fun i => (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => ν) i).ae hp
    filter_upwards [ha] with x hx
    by_cases hn : n = 0
    · exact Or.inl hn
    · refine Or.inr fun h0 => ?_
      have h0' : ∑ i, x i = 0 := h0
      have h1 : time (∑ i, x i) = ∑ i, time (x i) := map_sum (EuclideanSpace.proj timeAxis : Spacetime →L[ℝ] ℝ) _ _
      rw [h0'] at h1
      haveI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      have h2 := Finset.sum_pos (fun i (_ : i ∈ Finset.univ) => hx i) Finset.univ_nonempty
      have h3 : time (0 : E) = 0 := rfl
      linarith

/-- The Wightman data of the scalar field. -/
def theory (hν : Good ν) (hi : Inv ν) : WightmanTheory (space (fock ν)) one where
  fields := (fields hν).system
  adjointLabel := (starLinearEquiv ℂ : ℂ ≃ₗ⋆[ℂ] ℂ).toLinearMap
  translations := translations (fock ν) tot tot_meas
  energyMomentum := energyMomentum (fock ν) tot tot_meas
  poincare := action hν hi
  translationCompatibility := Un_one hν hi

/-- **W0.** -/
theorem scalar_W0 (hν : Good ν) (hi : Inv ν) (hp : ∀ᵐ P ∂ν, 0 < time P) : (theory hν hi).W0 where
  spectralRepresentation := fun f x => char_eq (fock ν) tot tot_meas f x
  positiveEnergy := positive (fock ν) tot tot_meas cone_closed.measurableSet (tot_cone hν)
  uniqueVacuum := fun u hu => by
    obtain ⟨c, hc⟩ := vac_unique (fock ν) tot tot_meas _ bempties_meas fock_one bempties_sub (tot_ne hν hp) (f := u) hu
    exact ⟨c, by rw [← hc, ← om_vac hν]; rfl⟩

lemma cov_op (hν : Good ν) (hi : Inv ν) (s : PoincareCoordinates) (l : ℂ) (f : TestFunction) (v : D0) :
    Un hν hi s (emb hν (l • Fld hν f v)) = emb hν (l • Fld hν (tst s f) (Rn s v)) := by
  rw [map_smul, map_smul, map_smul, Un_emb, cov hν hi]
lemma cov_word (hν : Good ν) (hi : Inv ν) (s : PoincareCoordinates) : ∀ w : List (one.carrier × TestFunction),
    Un hν hi s ((fields hν).emb ((fields hν).word w)) = (fields hν).emb ((fields hν).word (w.map fun p => (p.1, tst s p.2)))
  | [] => by
    change Un hν hi s (emb hν om) = emb hν om
    rw [Un_emb, Rn_om]
  | p :: w => by
    refine (cov_op hν hi s p.1 p.2 ((fields hν).word w)).trans ?_
    refine (fields hν).op_congr p.1 (tst s p.2) (v := Rn s ((fields hν).word w)) ?_
    exact (Un_emb hν hi s _).symm.trans (cov_word hν hi s w)
lemma dom_inv (hν : Good ν) (hi : Inv ν) (s : PoincareCoordinates) {u : L2 (fock ν)} (hu : u ∈ (fields hν).dom) : Un hν hi s u ∈ (fields hν).dom := by
  obtain ⟨v, hv, rfl⟩ := hu
  refine Submodule.span_induction (p := fun (v : D0) _ => Un hν hi s (emb hν v) ∈ (fields hν).dom) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨w, rfl⟩
    exact (congrArg (· ∈ (fields hν).dom) (cov_word hν hi s w)).mpr (Submodule.mem_map_of_mem (Submodule.subset_span ⟨_, rfl⟩))
  · rw [map_zero, map_zero]; exact (fields hν).dom.zero_mem
  · intro a b _ _ ha hb
    have e : Un hν hi s (emb hν (a + b)) = Un hν hi s (emb hν a) + Un hν hi s (emb hν b) := by rw [map_add, map_add]
    exact (congrArg (· ∈ (fields hν).dom) e).mpr ((fields hν).dom.add_mem ha hb)
  · intro c a _ ha
    have e : Un hν hi s (emb hν (c • a)) = c • Un hν hi s (emb hν a) := by rw [map_smul, map_smul]
    exact (congrArg (· ∈ (fields hν).dom) e).mpr ((fields hν).dom.smul_mem c ha)

/-- **W2: Poincaré covariance.** -/
theorem scalar_W2 (hν : Good ν) (hi : Inv ν) : (theory hν hi).W2 where
  labelIdentity := fun _ => rfl
  labelComposition := fun _ _ _ => rfl
  domainInvariant := fun s _ hu => dom_inv hν hi s hu
  vacuumInvariant := fun (s : PoincareCoordinates) => by
    change Un hν hi s (emb hν om) = emb hν om
    rw [Un_emb, Rn_om]
  fieldCovariance := fun (s : PoincareCoordinates) l f d => by
    let ψ : D0 := (fields hν).pre d
    have hψ : emb hν ψ = d.1 := (fields hν).pre_emb d
    have h2 := (fields hν).field_val l (tst s f) ⟨Un hν hi s d.1, dom_inv hν hi s d.2⟩ (v := Rn s ψ) (by
      change emb hν (Rn s ψ) = Un hν hi s d.1; rw [← hψ, Un_emb])
    refine Eq.trans ?_ h2.symm
    have h1 := (fields hν).field_val l f d (v := ψ) hψ
    change Un hν hi s ((fields hν).system.field l f d).1 = _
    rw [h1]; exact cov_op hν hi s l f ψ
end OMA.YMFree
end
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills YangMills.FieldSystem
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal SchwartzMap FourierTransform
noncomputable section
/-! All normal-ordered products of derivatives of the field, as one system of local fields. -/
namespace OMA.YMFree
variable {ν : Measure E}

/-! ### Closure of the kernels -/
lemma P1_stk {q : E → ℂ} (hq : q ∈ P1) : (fun P => (starRingEnd ℂ) (q (-P))) ∈ P1 := by
  induction hq using Algebra.adjoin_induction with
  | mem q h =>
    obtain ⟨a, rfl⟩ := h
    have : (fun P => (starRingEnd ℂ) (co a (-P))) = (-1 : ℂ) • co a := by funext P; change (starRingEnd ℂ) (((-(P a) : ℝ)) : ℂ) = -1 * ((P a : ℝ) : ℂ); rw [Complex.conj_ofReal]; push_cast; ring
    rw [this]; exact P1.smul_mem (Algebra.subset_adjoin ⟨a, rfl⟩) _
  | algebraMap c => exact P1.algebraMap_mem ((starRingEnd ℂ) c)
  | add p q _ _ h1 h2 =>
    have : (fun P => (starRingEnd ℂ) ((p + q) (-P))) = (fun P => (starRingEnd ℂ) (p (-P))) + fun P => (starRingEnd ℂ) (q (-P)) := funext fun P => map_add _ _ _
    rw [this]; exact P1.add_mem h1 h2
  | mul p q _ _ h1 h2 =>
    have : (fun P => (starRingEnd ℂ) ((p * q) (-P))) = (fun P => (starRingEnd ℂ) (p (-P))) * fun P => (starRingEnd ℂ) (q (-P)) := funext fun P => map_mul _ _ _
    rw [this]; exact P1.mul_mem h1 h2
lemma P1_tr (g : ProperLorentz) {q : E → ℂ} (hq : q ∈ P1) : (fun P => q (tr g P)) ∈ P1 := by
  induction hq using Algebra.adjoin_induction with
  | mem q h =>
    obtain ⟨a, rfl⟩ := h
    have : (fun P => co a (tr g P)) = ∑ b, ((tr g (EuclideanSpace.single b (1:ℝ)) a : ℝ) : ℂ) • co b := by
      funext P
      have h1 : P = ∑ b, P b • EuclideanSpace.single b (1:ℝ) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      have h2 : tr g P = ∑ b, P b • tr g (EuclideanSpace.single b (1:ℝ)) := by
        conv_lhs => rw [h1]
        change (trg g).val.val _ = _
        rw [map_sum]; simp only [map_smul]; rfl
      have h3 : tr g P a = ∑ b, P b * tr g (EuclideanSpace.single b (1:ℝ)) a := by rw [h2]; simp
      rw [Finset.sum_apply]
      change ((tr g P a : ℝ) : ℂ) = ∑ b, ((tr g (EuclideanSpace.single b (1:ℝ)) a : ℝ) : ℂ) * ((P b : ℝ) : ℂ)
      rw [h3]; push_cast; exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    rw [this]; exact P1.sum_mem fun b _ => P1.smul_mem (Algebra.subset_adjoin ⟨b, rfl⟩) _
  | algebraMap c => exact P1.algebraMap_mem c
  | add p q _ _ h1 h2 => exact P1.add_mem h1 h2
  | mul p q _ _ h1 h2 => exact P1.mul_mem h1 h2
lemma Kp_stk {m : ℕ} {p : Ker m} (hp : p ∈ Kp m) : stk p ∈ Kp m := by
  induction hp using Submodule.span_induction with
  | mem p h =>
    obtain ⟨q, hq, rfl⟩ := h
    refine Submodule.subset_span ⟨fun i P => (starRingEnd ℂ) (q i (-P)), fun i => P1_stk (hq i), funext fun z => ?_⟩
    exact map_prod _ _ _
  | zero => have : stk (0 : Ker m) = 0 := funext fun z => map_zero _
            rw [this]; exact Submodule.zero_mem _
  | add p q _ _ h1 h2 => have : stk (p + q) = stk p + stk q := funext fun z => map_add _ _ _
                         rw [this]; exact Submodule.add_mem _ h1 h2
  | smul c p _ h => have : stk (c • p) = (starRingEnd ℂ) c • stk p := funext fun z => map_mul _ _ _
                    rw [this]; exact Submodule.smul_mem _ _ h
lemma Kp_ptr (g : ProperLorentz) {m : ℕ} {p : Ker m} (hp : p ∈ Kp m) : ptr g p ∈ Kp m := by
  induction hp using Submodule.span_induction with
  | mem p h => obtain ⟨q, hq, rfl⟩ := h; exact Submodule.subset_span ⟨fun i P => q i (tr g P), fun i => P1_tr g (hq i), rfl⟩
  | zero => exact Submodule.zero_mem _
  | add p q _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
  | smul c p _ h => exact Submodule.smul_mem _ c h

/-! ### Labels -/
/-- Symmetric polynomials in m momenta: the products of m derivatives of the field. -/
def Lm (m : ℕ) : Submodule ℂ (Ker m) where
  carrier := {p | p ∈ Kp m ∧ ∀ (σ : Equiv.Perm (Fin m)) z, p (z ∘ σ) = p z}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ => rfl⟩
  add_mem' := fun {a b} h1 h2 => ⟨Submodule.add_mem _ h1.1 h2.1, fun σ z => by change a (z ∘ σ) + b (z ∘ σ) = a z + b z; rw [h1.2, h2.2]⟩
  smul_mem' := fun c a h => ⟨Submodule.smul_mem _ c h.1, fun σ z => by change c * a (z ∘ σ) = c * a z; rw [h.2]⟩
abbrev Lb := Π₀ m, Lm m
lemma lb_ind {P : Lb → Prop} (l : Lb) (zero : P 0) (add : ∀ l k, P l → P k → P (l + k)) (single : ∀ m p, P (DFinsupp.single m p)) : P l :=
  DFinsupp.induction l zero fun m p _ _ _ h => add _ _ (single m p) h
def wlab : FieldLabels := ⟨Lb⟩
def opm (hν : Good ν) (m : ℕ) : Lm m →ₗ[ℂ] TestFunction →ₗ[ℂ] D0 →ₗ[ℂ] D0 where
  toFun p :=
    { toFun := fun f => Wp hν p.1 (Kp_KG p.2.1) f
      map_add' := fun f g => LinearMap.ext fun ψ => Wp_addf hν _ _ f g ψ
      map_smul' := fun c f => LinearMap.ext fun ψ => Wp_smulf hν _ _ c f ψ }
  map_add' p q := LinearMap.ext fun f => LinearMap.ext fun ψ => Wp_addp hν (Kp_KG p.2.1) (Kp_KG q.2.1) (Kp_KG (p + q).2.1) (fun z => rfl) f ψ
  map_smul' c p := LinearMap.ext fun f => LinearMap.ext fun ψ => Wp_smulp hν (Kp_KG p.2.1) (Kp_KG (c • p).2.1) c (fun z => rfl) f ψ
def wop (hν : Good ν) : Lb →ₗ[ℂ] TestFunction →ₗ[ℂ] D0 →ₗ[ℂ] D0 := DFinsupp.lsum ℕ fun m => opm hν m
lemma wop_single (hν : Good ν) (m : ℕ) (p : Lm m) (f : TestFunction) (ψ : D0) : wop hν (DFinsupp.single m p) f ψ = Wp hν p.1 (Kp_KG p.2.1) f ψ := by
  unfold wop; rw [DFinsupp.lsum_single]; rfl

def stL (m : ℕ) (p : Lm m) : Lm m := ⟨stk p.1, Kp_stk p.2.1, fun σ z => congrArg (starRingEnd ℂ) (p.2.2 σ (-z))⟩
def adjL : Lb →ₛₗ[starRingEnd ℂ] Lb where
  toFun l := l.mapRange stL fun m => Subtype.ext (funext fun z => map_zero _)
  map_add' l k := by ext m z; simp only [DFinsupp.mapRange_apply, DFinsupp.add_apply]; exact map_add _ _ _
  map_smul' c l := by ext m z; simp only [DFinsupp.mapRange_apply, DFinsupp.smul_apply]; exact map_mul _ _ _
lemma adjL_single (m : ℕ) (p : Lm m) : adjL (DFinsupp.single m p) = DFinsupp.single m (stL m p) := DFinsupp.mapRange_single (hf := fun m => Subtype.ext (funext fun z => map_zero _))
lemma wop_A (hν : Good ν) (l : Lb) (f : TestFunction) : Adj hν (wop hν l f) (wop hν (adjL l) (conjugateTest f)) := by
  induction l using lb_ind with
  | zero => intro φ ψ; simp
  | add l k h1 h2 => intro φ ψ; simp only [map_add, LinearMap.add_apply, inner_add_left, inner_add_right]; rw [h1, h2]
  | single m p => intro φ ψ; rw [adjL_single, wop_single, wop_single]; exact Wp_A hν p.2.1 f _ (Kp_KG (stL m p).2.1) φ ψ
lemma wop_cont (hν : Good ν) (l : Lb) (ψ : D0) : Continuous fun f => emb hν (wop hν l f ψ) := by
  induction l using lb_ind with
  | zero => simp only [map_zero, LinearMap.zero_apply]; exact continuous_const
  | add l k h1 h2 => simp only [map_add, LinearMap.add_apply]; exact h1.add h2
  | single m p => simp only [wop_single]; exact Wp_cont hν p.1 _ ψ

/-- **The system of all products of derivatives.** -/
def wfields (hν : Good ν) : PreFields (space (fock ν)) wlab where
  V := D0
  emb := emb hν
  vac := om
  op := wop hν
  adj := adjL
  adjoint := fun l f φ ψ => wop_A hν l f φ ψ
  tempered := fun l ψ => wop_cont hν l ψ

/-! ### The field itself is one of them -/
def phi : Lm 1 := ⟨fun _ => 1, Submodule.subset_span ⟨fun _ _ => 1, fun _ => P1.one_mem, funext fun z => by simp [prd]⟩, fun _ _ => rfl⟩
lemma phi_op (hν : Good ν) (f : TestFunction) (ψ : D0) : emb hν (wop hν (DFinsupp.single 1 phi) f ψ) = emb hν (Fld hν f ψ) := by
  rw [wop_single]
  refine emb_congr hν fun n x hx => ?_
  rw [Wp_on _ _ _ _ _ hx]
  change crp _ n x + _ = crR (hat (-tau) f) ψ.1 n x + anR ν (hat tau f) ψ.1 n x
  rw [an_on hx]
  refine congrArg₂ _ ?_ (integral_congr_ae (Eventually.of_forall fun y => ?_))
  · match n, x with
    | 0, x => rfl
    | n+1, x =>
      refine Finset.sum_congr rfl fun i _ => ?_
      change 1 * (hat (-tau) f (sm x - sm (rem i x)) * _) = _
      have : sm x = x i + sm (rem i x) := Fin.sum_univ_succAbove _ i
      rw [this, add_sub_cancel_right, one_mul]
  · change 1 * (hat (-tau) f (sm x - sm (ins y x)) * _) = _
    have : sm (ins y x) = y + sm x := by unfold sm ins; rw [Fin.sum_univ_succ]; simp
    have h2 : sm x - (y + sm x) = -y := by abel
    rw [this, h2, one_mul]; congr 1; unfold hat; rw [smul_neg, neg_smul, neg_neg]
lemma phi_z (hν : Good ν) (z : ℂ) : ∃ l : Lb, ∀ f ψ, emb hν (wop hν l f ψ) = emb hν (z • Fld hν f ψ) :=
  ⟨z • DFinsupp.single 1 phi, fun f ψ => by rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul, phi_op]⟩
theorem wdense (hν : Good ν) : Dense ((wfields hν).dom : Set (space (fock ν)).carrier) := by
  refine (dense_dom hν).mono ?_
  have hw : ∀ w, ∃ v ∈ (wfields hν).R0, (wfields hν).emb v = (fields hν).emb ((fields hν).word w) := fun w => by
    induction w with
    | nil => exact ⟨om, Submodule.subset_span ⟨[], rfl⟩, rfl⟩
    | cons p w ih =>
      obtain ⟨v, hv, e⟩ := ih
      let z : ℂ := p.1
      obtain ⟨l, hl⟩ := phi_z hν z
      let w0 : D0 := (fields hν).word w
      let v0 : D0 := v
      have e1 : emb hν (Fld hν p.2 v0) = emb hν (Fld hν p.2 w0) := (Fld_A hν p.2).congr e
      have e2 : emb hν (wop hν l p.2 v0) = emb hν (z • Fld hν p.2 w0) := (hl p.2 v0).trans (by rw [map_smul, map_smul, e1])
      exact ⟨wop hν l p.2 v0, (wfields hν).op_R0 l p.2 hv, e2⟩
  rintro _ ⟨v, hv, rfl⟩
  refine Submodule.span_induction (p := fun (v : D0) _ => emb hν v ∈ (wfields hν).dom) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨w, rfl⟩; obtain ⟨u, hu, e⟩ := hw w; exact ⟨u, hu, e⟩
  · rw [map_zero]; exact (wfields hν).dom.zero_mem
  · intro a b _ _ ha hb; rw [map_add]; exact (wfields hν).dom.add_mem ha hb
  · intro c a _ ha; rw [map_smul]; exact (wfields hν).dom.smul_mem c ha

/-! ### Action of the Lorentz group on labels -/
def linv (g : ProperLorentz) : ProperLorentz := ⟨g.val⁻¹, by
    have h2 : (g.val⁻¹).val.toLinearMap * g.val.val.toLinearMap = 1 := LinearMap.ext (lor_inv g)
    have h4 := congrArg LinearMap.det h2
    rwa [map_mul, map_one, g.2.1, mul_one] at h4,
  fun v => by rw [← g.2.2.1, lor_inv'], fun v => by rw [← g.2.2.2, lor_inv']⟩
lemma tr_i1 (g : ProperLorentz) (v : E) : tr (linv g) (tr g v) = v := by
  rw [← tr_mul]; have : lmul g (linv g) = pone.1 := Subtype.ext (mul_inv_cancel _)
  rw [this, tr_one]
lemma tr_i2 (g : ProperLorentz) (v : E) : tr g (tr (linv g) v) = v := by
  rw [← tr_mul]; have : lmul (linv g) g = pone.1 := Subtype.ext (inv_mul_cancel _)
  rw [this, tr_one]
def trL (g : ProperLorentz) (m : ℕ) : Lm m ≃ₗ[ℂ] Lm m where
  toFun p := ⟨ptr g p.1, Kp_ptr g p.2.1, fun σ z => p.2.2 σ (tr g ∘ z)⟩
  invFun p := ⟨ptr (linv g) p.1, Kp_ptr _ p.2.1, fun σ z => p.2.2 σ (tr (linv g) ∘ z)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv p := Subtype.ext (funext fun z => congrArg p.1 (funext fun i => tr_i2 g (z i)))
  right_inv p := Subtype.ext (funext fun z => congrArg p.1 (funext fun i => tr_i1 g (z i)))
def onL (g : ProperLorentz) : Lb ≃ₗ[ℂ] Lb := DFinsupp.mapRange.linearEquiv fun m => trL g m
lemma onL_apply (g : ProperLorentz) (l : Lb) (m : ℕ) : onL g l m = trL g m (l m) := rfl
lemma onL_single (g : ProperLorentz) (m : ℕ) (p : Lm m) : onL g (DFinsupp.single m p) = DFinsupp.single m (trL g m p) := DFinsupp.mapRange_single (hf := fun m => (trL g m).map_zero)
def waction (hν : Good ν) (hi : Inv ν) : PoincareAction (space (fock ν)) wlab where
  Symmetry := PoincareCoordinates
  one := ⟨pone⟩
  mul := ⟨pmul⟩
  topology := inferInstance
  onStates := Un hν hi
  onLabels := fun s => onL s.1
  onTests := tst
  pureTranslation := fun a => (pone.1, a)
  identity := (Un_one hν hi 0).trans (transOp_zero (fock ν) tot tot_meas)
  composition := Un_mul hν hi
  unitary := Un_norm hν hi
  stronglyContinuous := Un_cont hν hi
  coordinates := Homeomorph.refl _
  identityCoordinates := ⟨rfl, rfl⟩
  productCoordinates := fun _ _ => ⟨rfl, rfl⟩
  translationCoordinates := fun _ => ⟨rfl, rfl⟩
  pullback := fun _ _ _ => rfl
  translationZero := rfl
  translationAdd := fun x y => by
    refine Prod.ext (Subtype.ext (one_mul _).symm) ?_
    change x + y = y + x; exact add_comm _ _
def wtheory (hν : Good ν) (hi : Inv ν) : WightmanTheory (space (fock ν)) wlab where
  fields := (wfields hν).system
  adjointLabel := adjL
  translations := translations (fock ν) tot tot_meas
  energyMomentum := energyMomentum (fock ν) tot tot_meas
  poincare := waction hν hi
  translationCompatibility := Un_one hν hi
lemma wcov (hν : Good ν) (hi : Inv ν) (s : PoincareCoordinates) (l : Lb) (f : TestFunction) (ψ : D0) :
    Un hν hi s (emb hν (wop hν l f ψ)) = emb hν (wop hν (onL s.1 l) (tst s f) (Rn s ψ)) := by
  induction l using lb_ind with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add l k h1 h2 => simp only [map_add, LinearMap.add_apply]; rw [h1, h2]
  | single m p => rw [onL_single, wop_single, wop_single, Un_emb, Wp_cov hν hi s p.1 _ (Kp_KG (Kp_ptr s.1 p.2.1))]; rfl
lemma wcov_word (hν : Good ν) (hi : Inv ν) (s : PoincareCoordinates) : ∀ w : List (wlab.carrier × TestFunction), ∃ w',
    Un hν hi s ((wfields hν).emb ((wfields hν).word w)) = (wfields hν).emb ((wfields hν).word w')
  | [] => ⟨[], by change Un hν hi s (emb hν om) = emb hν om; rw [Un_emb, Rn_om]⟩
  | p :: w => by
    obtain ⟨w', h⟩ := wcov_word hν hi s w
    refine ⟨(onL s.1 p.1, tst s p.2) :: w', (wcov hν hi s p.1 p.2 ((wfields hν).word w)).trans ?_⟩
    exact (wfields hν).op_congr (onL s.1 p.1) (tst s p.2) (v := Rn s ((wfields hν).word w)) ((Un_emb hν hi s _).symm.trans h)
lemma wdom_inv (hν : Good ν) (hi : Inv ν) (s : PoincareCoordinates) {u : L2 (fock ν)} (hu : u ∈ (wfields hν).dom) : Un hν hi s u ∈ (wfields hν).dom := by
  obtain ⟨v, hv, rfl⟩ := hu
  refine Submodule.span_induction (p := fun (v : D0) _ => Un hν hi s (emb hν v) ∈ (wfields hν).dom) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨w, rfl⟩
    obtain ⟨w', h⟩ := wcov_word hν hi s w
    exact (congrArg (· ∈ (wfields hν).dom) h).mpr (Submodule.mem_map_of_mem (Submodule.subset_span ⟨_, rfl⟩))
  · rw [map_zero, map_zero]; exact (wfields hν).dom.zero_mem
  · intro a b _ _ ha hb
    have e : Un hν hi s (emb hν (a + b)) = Un hν hi s (emb hν a) + Un hν hi s (emb hν b) := by rw [map_add, map_add]
    exact (congrArg (· ∈ (wfields hν).dom) e).mpr ((wfields hν).dom.add_mem ha hb)
  · intro c a _ ha
    have e : Un hν hi s (emb hν (c • a)) = c • Un hν hi s (emb hν a) := by rw [map_smul, map_smul]
    exact (congrArg (· ∈ (wfields hν).dom) e).mpr ((wfields hν).dom.smul_mem c ha)
theorem wick_W2 (hν : Good ν) (hi : Inv ν) : (wtheory hν hi).W2 where
  labelIdentity := fun (l : Lb) => by
    change onL pone.1 l = l
    ext m z; rw [onL_apply]; exact congrArg (l m).1 (funext fun i => tr_one (z i))
  labelComposition := fun (g h : PoincareCoordinates) (l : Lb) => by
    change onL (lmul g.1 h.1) l = onL g.1 (onL h.1 l)
    ext m z; rw [onL_apply, onL_apply, onL_apply]; exact congrArg (l m).1 (funext fun i => tr_mul g.1 h.1 (z i))
  domainInvariant := fun s _ hu => wdom_inv hν hi s hu
  vacuumInvariant := fun (s : PoincareCoordinates) => by
    change Un hν hi s (emb hν om) = emb hν om
    rw [Un_emb, Rn_om]
  fieldCovariance := fun (s : PoincareCoordinates) l f d => by
    let ψ : D0 := (wfields hν).pre d
    have hψ : emb hν ψ = d.1 := (wfields hν).pre_emb d
    have h2 := (wfields hν).field_val (onL s.1 l) (tst s f) ⟨Un hν hi s d.1, wdom_inv hν hi s d.2⟩ (v := Rn s ψ) (by
      change emb hν (Rn s ψ) = Un hν hi s d.1; rw [← hψ, Un_emb])
    refine Eq.trans ?_ h2.symm
    have h1 := (wfields hν).field_val l f d (v := ψ) hψ
    change Un hν hi s ((wfields hν).system.field l f d).1 = _
    rw [h1]; exact wcov hν hi s l f ψ

/-! ### Locality -/
lemma gap_lip (u v : E) : gap u ≤ gap v + 2 * ‖u - v‖ := by
  have hs : ∀ w : E, ‖spatial w‖ ≤ ‖w‖ := fun w => by
    have := norm_split w; exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by nlinarith [sq_nonneg (time w)])
  have ht : ∀ w : E, |time w| ≤ ‖w‖ := fun w => PiLp.norm_apply_le w timeAxis
  have h1 : spatial u = spatial v + spatial (u - v) := by rw [← spatial_add']; congr 1; abel
  have h2 : time v = time u - time (u - v) := by change v _ = u _ - (u _ - v _); ring
  have h3 := norm_add_le (spatial v) (spatial (u - v)); rw [← h1] at h3
  have h4 := abs_sub (time u) (time (u - v)); rw [← h2] at h4
  unfold gap; linarith [hs (u - v), ht (u - v)]
lemma sl_of_gap {z : E} (h : 0 < gap z) : z ∈ spacelike := by
  unfold gap at h
  change time z ^ 2 - ‖spatial z‖ ^ 2 < 0
  have : |time z| ^ 2 < ‖spatial z‖ ^ 2 := pow_lt_pow_left₀ (by linarith) (abs_nonneg _) two_ne_zero
  rw [sq_abs] at this; linarith
lemma Fld_com (hν : Good ν) (hi : Inv ν) (f g : TestFunction) (h : SpacelikeSeparated f g) : Com hν (Fld hν f) (Fld hν g) := fun ψ => by
  rw [commutator hν f g ψ, Cm_zero hν hi f g h, zero_smul, add_zero]
lemma Wp_com_cpt (hν : Good ν) (hi : Inv ν) {m k : ℕ} {p : Ker m} {q : Ker k} (hp : p ∈ Kp m) (hq : q ∈ Kp k) (f g : TestFunction) (hf : HasCompactSupport (f : E → ℂ)) (hg : HasCompactSupport (g : E → ℂ))
    (h : SpacelikeSeparated f g) : Com hν (Wp hν p (Kp_KG hp) f) (Wp hν q (Kp_KG hq) g) := by
  obtain ⟨δ, hδ, hgap⟩ := gap_min hf hg h
  have hδ' : 0 < δ / 8 := by positivity
  refine Wp_com hν (Wp_A hν hp f _ (stk_KG (Kp_KG hp))) hq g hδ' (fun z hz a ha => ?_) _
  refine (Wp_com hν (Fld_A hν a) hp f hδ' (fun y hy b hb => Fld_com hν hi a b fun u hu v hv => ?_) _).symm
  have hu' := ha hu; have hv' := hb hv
  rw [Metric.mem_closedBall, dist_eq_norm] at hu' hv'
  have h1 := hgap y (subset_tsupport f hy) z (subset_tsupport g hz)
  have h2 := gap_lip (y - z) (v - u)
  have h3 : ‖(y - z) - (v - u)‖ ≤ ‖u - z‖ + ‖v - y‖ := by
    have : (y - z) - (v - u) = (u - z) - (v - y) := by abel
    rw [this]; exact norm_sub_le _ _
  have h4 : 0 < gap (v - u) := by linarith
  rw [← neg_sub]; exact sl_neg (sl_of_gap h4)
theorem Wp_com_all (hν : Good ν) (hi : Inv ν) {m k : ℕ} {p : Ker m} {q : Ker k} (hp : p ∈ Kp m) (hq : q ∈ Kp k) (f g : TestFunction)
    (h : SpacelikeSeparated f g) : Com hν (Wp hν p (Kp_KG hp) f) (Wp hν q (Kp_KG hq) g) := fun ψ => by
  let V : D0 → TestFunction → TestFunction → ℂ := fun χ f g => inner ℂ (emb hν χ) (emb hν (Wp hν p (Kp_KG hp) f (Wp hν q (Kp_KG hq) g ψ))) - inner ℂ (emb hν χ) (emb hν (Wp hν q (Kp_KG hq) g (Wp hν p (Kp_KG hp) f ψ)))
  have a1 := fun f => Wp_A hν hp f (Kp_KG hp) (stk_KG (Kp_KG hp)); have a2 := fun g => Wp_A hν hq g (Kp_KG hq) (stk_KG (Kp_KG hq))
  have cl : ∀ χ g, Continuous fun f => V χ f g := fun χ g => by
    simp only [V, ← (a2 g).symm χ]
    exact (continuous_const.inner (Wp_cont hν p _ _)).sub (continuous_const.inner (Wp_cont hν p _ _))
  have cr' : ∀ χ f, Continuous fun g => V χ f g := fun χ f => by
    simp only [V, ← (a1 f).symm χ]
    exact (continuous_const.inner (Wp_cont hν q _ _)).sub (continuous_const.inner (Wp_cont hν q _ _))
  obtain ⟨u, uc, us, ul⟩ := cutoff f; obtain ⟨v, vc, vs, vl⟩ := cutoff g
  have ts : ∀ {a b : TestFunction}, (∀ x, b x = 0 → a x = 0) → tsupport (a : E → ℂ) ⊆ tsupport (b : E → ℂ) := fun hab => closure_mono fun x hx h0 => hx (hab x h0)
  have h0 : ∀ χ i j, V χ (u i) (v j) = 0 := fun χ i j => by
    simp only [V]; rw [Wp_com_cpt hν hi hp hq _ _ (uc i) (vc j) (fun x hx y hy => h x (ts (us i) hx) y (ts (vs j) hy)) ψ, sub_self]
  have h1 : ∀ χ j, V χ f (v j) = 0 := fun χ j => by
    refine tendsto_nhds_unique (((cl χ (v j)).tendsto f).comp ul) ?_
    simp only [Function.comp_def, h0]; exact tendsto_const_nhds
  have h2 : ∀ χ, V χ f g = 0 := fun χ => by
    refine tendsto_nhds_unique (((cr' χ f).tendsto g).comp vl) ?_
    simp only [Function.comp_def, h1]; exact tendsto_const_nhds
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ)]
  nth_rw 1 [← map_sub]
  rw [inner_sub_right]; exact h2 _
lemma wop_com (hν : Good ν) (hi : Inv ν) (l k : Lb) (f g : TestFunction) (h : SpacelikeSeparated f g) : Com hν (wop hν l f) (wop hν k g) := by
  induction l using lb_ind with
  | zero => intro ψ; simp
  | add l l' h1 h2 => intro ψ; simp only [map_add, LinearMap.add_apply]; rw [h1, h2]
  | single m p =>
    induction k using lb_ind with
    | zero => intro ψ; simp
    | add l l' h1 h2 => intro ψ; simp only [map_add, LinearMap.add_apply]; rw [h1, h2]
    | single k q => intro ψ; simp only [wop_single]; exact Wp_com_all hν hi p.2.1 q.2.1 f g h ψ
theorem wick_W3 (hν : Good ν) (hi : Inv ν) : (wfields hν).system.LocalCommutativity := by
  intro l m f g h d
  apply Subtype.ext
  let ψ : D0 := (wfields hν).pre d
  have hψ : (wfields hν).emb ψ = d.1 := (wfields hν).pre_emb d
  rw [(wfields hν).field_val l f _ (v := (wfields hν).op m g ψ) ((wfields hν).field_val m g d hψ).symm,
    (wfields hν).field_val m g _ (v := (wfields hν).op l f ψ) ((wfields hν).field_val l f d hψ).symm]
  exact wop_com hν hi l m f g h ψ

/-- **All products of derivatives of the scalar field satisfy the four Wightman axioms.** -/
theorem wick_axioms (hν : Good ν) (hi : Inv ν) (hp : ∀ᵐ P ∂ν, 0 < time P) : (wtheory hν hi).Axioms where
  w0 := ⟨(scalar_W0 hν hi hp).1, (scalar_W0 hν hi hp).2, (scalar_W0 hν hi hp).3⟩
  w1 := ⟨(wfields hν).domain_axioms (om_norm hν) (wdense hν), (wfields hν).adjoint_axiom adjL fun _ => rfl⟩
  w2 := wick_W2 hν hi
  w3 := ⟨wick_W3 hν hi⟩
theorem wick_scalar {c : ℝ} (hc : 0 ≤ c) : (wtheory (nu_good hc) (nu_lorentz c)).Axioms := wick_axioms _ _ (nu_pos c)
end OMA.YMFree
end
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Complex
open scoped Topology InnerProductSpace ContDiff
noncomputable section
/-! Two-point functions with polynomials: analytic in time, rotation invariant, smooth away from zero. -/
namespace OMA.YMFree
variable {ν : Measure E}
section Rot
variable {u : Space} (hu : ‖u‖ = 1)
include hu
/-- Complex boosts, as long as the point stays in the tube. -/
lemma Ph_all (hν : Good ν) (hi : Inv ν) {U V : ℂ} (h1 : 0 < U.im) (h2 : 0 < V.im) {l1 : ℂ} (h3 : 0 < (l1 * U).im) (h4 : 0 < ((starRingEnd ℂ) l1 * V).im) :
    Ph u ν (l1 * U) (l1⁻¹ * V) = Ph u ν U V := by
  let O : Set ℂ := {l | 0 < (l * U).im} ∩ {l | 0 < ((starRingEnd ℂ) l * V).im}
  have hO : IsOpen O := (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt continuous_const (by fun_prop))
  have hconv : Convex ℝ O := by
    refine Convex.inter ?_ ?_
    · exact convex_halfSpace_gt ⟨fun a b => by (simp [add_mul]; try ring), fun c a => by (simp; try ring)⟩ 0
    · exact convex_halfSpace_gt ⟨fun a b => by (simp [add_mul]; try ring), fun c a => by (simp; try ring)⟩ 0
  have hO0 : ∀ l ∈ O, l ≠ 0 := by rintro l ⟨h, _⟩ rfl; simp at h
  have him : ∀ l : ℂ, l ≠ 0 → (l⁻¹ * V).im = ((starRingEnd ℂ) l * V).im / normSq l := fun l hl => by
    rw [Complex.inv_def]
    have : (starRingEnd ℂ) l * (((normSq l)⁻¹ : ℝ) : ℂ) * V = (((normSq l)⁻¹ : ℝ) : ℂ) * ((starRingEnd ℂ) l * V) := by ring
    rw [this, Complex.im_ofReal_mul]; ring
  have hd : DifferentiableOn ℂ (fun l => Ph u ν (l * U) (l⁻¹ * V)) O := by
    intro l0 hl0
    have n0 := hO0 l0 hl0
    have p2 : 0 < (l0⁻¹ * V).im := by rw [him l0 n0]; exact div_pos hl0.2 (normSq_pos.2 n0)
    have p1 : 0 < (l0 * U).im := hl0.1
    obtain ⟨δ, hδ, d1, d2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < (l0 * U).im ∧ δ < (l0⁻¹ * V).im :=
      ⟨min (l0 * U).im (l0⁻¹ * V).im / 2, by positivity, by have := min_le_left (l0 * U).im (l0⁻¹ * V).im; have := lt_min p1 p2; linarith,
        by have := min_le_right (l0 * U).im (l0⁻¹ * V).im; have := lt_min p1 p2; linarith⟩
    let M : ℝ := ‖(l0^2)⁻¹ * V‖ + 1
    have e1 : ∀ᶠ l in 𝓝 l0, δ < (l * U).im := (Continuous.tendsto (by fun_prop) l0).eventually_const_lt d1
    have ci : ContinuousAt (fun l : ℂ => (l⁻¹ * V).im) l0 := Complex.continuous_im.continuousAt.comp ((continuousAt_inv₀ n0).mul continuousAt_const)
    have cj : ContinuousAt (fun l : ℂ => ‖(l^2)⁻¹ * V‖) l0 := (((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 n0)).mul continuousAt_const).norm
    have e2 : ∀ᶠ l in 𝓝 l0, δ < (l⁻¹ * V).im := ci.eventually_const_lt d2
    have e3 : ∀ᶠ l in 𝓝 l0, ‖(l^2)⁻¹ * V‖ < M := cj.eventually_lt_const (by simp [M])
    have e4 : ∀ᶠ l in 𝓝 l0, l ≠ 0 := isOpen_ne.mem_nhds n0
    let F' : ℂ → E → ℂ := fun l P => cexp (ex u (l * U) (l⁻¹ * V) P) * ex u U (-((l^2)⁻¹ * V)) P
    have hF' : Continuous (F' l0) := (Complex.continuous_exp.comp (ex_cont _ _)).mul (ex_cont _ _)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := ν) (F := fun l P => cexp (ex u (l * U) (l⁻¹ * V) P)) (F' := F')
      (bound := fun P => (‖U‖ + M) * (Real.exp (-δ * time P) * (1 + time P))) (((e1.and e2).and e3).and e4) (Eventually.of_forall fun l => (Complex.continuous_exp.comp (ex_cont _ _)).aestronglyMeasurable)
      ?_ hF'.aestronglyMeasurable ?_ ((exp1_int hν hδ).const_mul _) ?_).2.differentiableAt.differentiableWithinAt
    · refine (exp_int hν hδ).mono' (Complex.continuous_exp.comp (ex_cont _ _)).aestronglyMeasurable ?_
      filter_upwards [hν.cone] with P hP
      exact ex_bd hu d1.le d2.le hP
    · filter_upwards [hν.cone] with P hP
      rintro l ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩
      obtain ⟨b1, b2⟩ := al_bd hu hP
      have ht := cone_time hP
      have h5 := ex_bd hu a1.le a2.le hP
      have h6 : ‖ex u U (-((l^2)⁻¹ * V)) P‖ ≤ (‖U‖ + M) * (1 + time P) := by
        unfold ex
        rw [norm_div, norm_mul, Complex.norm_I, one_mul]
        have n1 : ‖((time P + al u P : ℝ) : ℂ) * U + ((time P - al u P : ℝ) : ℂ) * (-((l^2)⁻¹ * V))‖ ≤ (time P + al u P) * ‖U‖ + (time P - al u P) * M := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg b1]
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg b2, norm_neg]; exact mul_le_mul_of_nonneg_left a3.le b2
        have hM : 0 ≤ M := by positivity
        have hU := norm_nonneg U
        have : ‖(2:ℂ)‖ = 2 := by simp
        rw [this, div_le_iff₀ two_pos]
        nlinarith [mul_nonneg b1 hM, mul_nonneg b2 hU]
      change ‖cexp _ * ex u U _ P‖ ≤ _
      rw [norm_mul]
      calc _ ≤ Real.exp (-δ * time P) * ((‖U‖ + M) * (1 + time P)) := mul_le_mul h5 h6 (norm_nonneg _) (Real.exp_pos _).le
        _ = _ := by ring
    · refine Eventually.of_forall fun P => ?_
      rintro l ⟨_, a4⟩
      have h7 : HasDerivAt (fun l : ℂ => ex u (l * U) (l⁻¹ * V) P) (ex u U (-((l^2)⁻¹ * V)) P) l := by
        have k1 : HasDerivAt (fun l : ℂ => l * U) U l := by simpa using (hasDerivAt_id l).mul_const U
        have k2 : HasDerivAt (fun l : ℂ => l⁻¹ * V) (-((l^2)⁻¹ * V)) l := by simpa using (hasDerivAt_inv a4).mul_const V
        exact (((k1.const_mul _).add (k2.const_mul _)).const_mul I).div_const 2
      exact h7.cexp
  have h1O : (1:ℂ) ∈ O := ⟨by simpa using h1, by simpa using h2⟩
  have hIO : l1 ∈ O := ⟨h3, h4⟩
  have hfr : ∃ᶠ l in 𝓝[≠] (1:ℂ), Ph u ν (l * U) (l⁻¹ * V) = Ph u ν U V := by
    have ht : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] 1) (𝓝[≠] (1:ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x hx h
      have : x = 1 := Complex.ofReal_injective (by simpa using h)
      exact (ne_of_gt hx) this
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact Ph_real hu hi U V (one_pos.trans hx)
  exact (hd.analyticOnNhd hO).eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const hconv.isPreconnected h1O hfr hIO
end Rot

/-! ### Exponentials with complex time -/
def ez (z : ℂ) (s : Space) (P : E) : ℂ := cexp (((time P : ℝ) : ℂ) * z * I + ((inner ℝ (spatial P) s : ℝ) : ℂ) * I)
lemma ez_add (z w : ℂ) (s u : Space) (P : E) : ez (z + w) (s + u) P = ez z s P * ez w u P := by
  unfold ez; rw [← Complex.exp_add, inner_add_right]; congr 1; push_cast; ring
lemma ez_norm (z : ℂ) (s : Space) (P : E) : ‖ez z s P‖ = Real.exp (-z.im * time P) := by
  unfold ez; rw [Complex.norm_exp]; congr 1; simp; ring
lemma ch_ez (y P : E) : ch y P = ez (time y) (spatial y) P := by
  unfold ch ez; rw [inner_split]; congr 1; push_cast; ring
lemma ez_cont : Continuous fun v : (ℂ × Space) × E => ez v.1.1 v.1.2 v.2 := by
  have h1 := time_cont; have h2 := spatial_cont; unfold ez
  have h3 : Continuous fun v : (ℂ × Space) × E => (inner ℝ (spatial v.2) v.1.2 : ℝ) := (h2.comp continuous_snd).inner (continuous_snd.comp continuous_fst)
  have h4 : Continuous fun v : (ℂ × Space) × E => time v.2 := h1.comp continuous_snd
  fun_prop
def Pol (Q : E → ℂ) : Prop := ∃ B M, PG Q B M
lemma Pol.mul {p q : E → ℂ} (h1 : Pol p) (h2 : Pol q) : Pol fun P => p P * q P := by
  obtain ⟨B, M, h⟩ := h1; obtain ⟨B', M', h'⟩ := h2
  exact ⟨B * B', M + M', h.meas.mul h'.meas, one_le_mul_of_one_le_of_one_le h.one h'.one, fun P => by
    rw [norm_mul, pow_add]
    have h1 := h.one
    calc _ ≤ (B * (1 + ‖P‖) ^ M) * (B' * (1 + ‖P‖) ^ M') := mul_le_mul (h.bd P) (h'.bd P) (norm_nonneg _) (by positivity)
      _ = _ := by ring⟩
lemma Pol.neg {p : E → ℂ} (h1 : Pol p) : Pol fun P => p (-P) := by
  obtain ⟨B, M, h⟩ := h1; exact ⟨B, M, h.meas.comp measurable_neg, h.one, fun P => by have := h.bd (-P); rwa [norm_neg] at this⟩
lemma Pol.meas {p : E → ℂ} (h1 : Pol p) : Measurable p := by obtain ⟨B, M, h⟩ := h1; exact h.meas
lemma exp_poly (M : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ C, 0 ≤ C ∧ ∀ t, 0 ≤ t → Real.exp (-δ * t) * (1 + t) ^ M ≤ C * ((1 + t) ^ 10)⁻¹ := by
  refine ⟨(Nat.factorial (M+10) : ℝ) * (δ ^ (M+10))⁻¹ * Real.exp δ, by positivity, fun t ht => ?_⟩
  have h := Real.pow_div_factorial_le_exp (δ * (1 + t)) (by positivity) (M+10)
  rw [div_le_iff₀ (by positivity), mul_pow] at h
  have e : Real.exp (δ * (1 + t)) * Real.exp (-δ * t) = Real.exp δ := by rw [← Real.exp_add]; congr 1; ring
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h2 : (1+t)^(M+10) ≤ (δ^(M+10))⁻¹ * (Real.exp (δ * (1 + t)) * (Nat.factorial (M+10) : ℝ)) := by
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]; linarith
  calc _ = (1+t)^(M+10) * Real.exp (-δ * t) := by rw [pow_add]; ring
    _ ≤ ((δ^(M+10))⁻¹ * (Real.exp (δ * (1 + t)) * (Nat.factorial (M+10) : ℝ))) * Real.exp (-δ * t) := by gcongr
    _ = (Nat.factorial (M+10) : ℝ) * (δ^(M+10))⁻¹ * (Real.exp (δ * (1 + t)) * Real.exp (-δ * t)) := by ring
    _ = _ := by rw [e]
/-- A polynomial times a decaying exponential is integrable. -/
lemma pol_int (hν : Good ν) {Q : E → ℂ} (hQ : Pol Q) {δ : ℝ} (hδ : 0 < δ) : Integrable (fun P => ‖Q P‖ * Real.exp (-δ * time P)) ν := by
  obtain ⟨B, M, h⟩ := hQ
  obtain ⟨C, hC, hC'⟩ := exp_poly M hδ
  have ht := time_cont
  refine (hν.int.const_mul (B * 2 ^ M * C)).mono' ((h.meas.norm.mul (by fun_prop : Continuous fun P => Real.exp (-δ * time P)).measurable).aestronglyMeasurable) ?_
  filter_upwards [hν.cone] with P hP
  have h1 := cone_time hP; have h2 := h.one
  rw [Real.norm_of_nonneg (by positivity)]
  have h3 : (1 + ‖P‖) ^ M ≤ 2 ^ M * (1 + time P) ^ M := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (cone_two hP) M
  calc _ ≤ B * (2 ^ M * (1 + time P) ^ M) * Real.exp (-δ * time P) := by gcongr; exact (h.bd P).trans (by gcongr)
    _ = B * 2 ^ M * (Real.exp (-δ * time P) * (1 + time P) ^ M) := by ring
    _ ≤ B * 2 ^ M * (C * ((1 + time P) ^ 10)⁻¹) := mul_le_mul_of_nonneg_left (hC' _ h1) (by positivity)
    _ = _ := by ring
lemma ez_meas (z : ℂ) (s : Space) : Measurable (ez z s) := by
  have h : Continuous fun P : E => (((z, s), P) : (ℂ × Space) × E) := by fun_prop
  exact (ez_cont.comp h).measurable
lemma ez_int (hν : Good ν) {Q : E → ℂ} (hQ : Pol Q) {z : ℂ} (hz : 0 < z.im) (s : Space) : Integrable (fun P => Q P * ez z s P) ν :=
  (pol_int hν hQ hz).mono' (hQ.meas.mul (ez_meas z s)).aestronglyMeasurable (Eventually.of_forall fun P => by rw [norm_mul, ez_norm])

/-- The two-point function with a polynomial, at complex time. -/
def IQ (ν : Measure E) (Q : E → ℂ) (z : ℂ) (s : Space) : ℂ := ∫ P, Q P * ez z s P ∂ν
lemma IQ_bd (hν : Good ν) {Q : E → ℂ} (z : ℂ) (s : Space) : ‖IQ ν Q z s‖ ≤ ∫ P, ‖Q P‖ * Real.exp (-z.im * time P) ∂ν := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_); congr 1; funext P; rw [norm_mul, ez_norm]
lemma IQ_meas (hν : Good ν) {Q : E → ℂ} (hQ : Pol Q) : Measurable fun v : ℂ × Space => IQ ν Q v.1 v.2 := by
  haveI := hν.sf
  have h : Measurable fun v : (ℂ × Space) × E => Q v.2 * ez v.1.1 v.1.2 v.2 := (hQ.meas.comp measurable_snd).mul ez_cont.measurable
  exact (h.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
def tC (P : E) : ℂ := ((time P : ℝ) : ℂ)
lemma pol_lin (f : E → ℂ) (hc : Continuous f) (B : ℝ) (h : ∀ P, ‖f P‖ ≤ B * ‖P‖) (hB : 0 ≤ B) : Pol f :=
  ⟨1 + B, 1, hc.measurable, by linarith, fun P => (h P).trans (by have := norm_nonneg P; rw [pow_one]; nlinarith)⟩
lemma time_le (P : E) : |time P| ≤ ‖P‖ := PiLp.norm_apply_le P timeAxis
lemma spatial_le (P : E) : ‖spatial P‖ ≤ ‖P‖ := by
  have := norm_split P; exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by nlinarith [sq_nonneg (time P)])
theorem IQ_diff (hν : Good ν) {Q : E → ℂ} (hQ : Pol Q) (s : Space) : DifferentiableOn ℂ (fun z => IQ ν Q z s) {z | 0 < z.im} := by
  intro z0 hz0
  have hz0' : 0 < z0.im := hz0
  have ht : Pol fun P => tC P * I := pol_lin _ ((Complex.continuous_ofReal.comp time_cont).mul continuous_const) 1 (fun P => by
    unfold tC; rw [norm_mul, Complex.norm_I, Complex.norm_real, mul_one, one_mul]; exact time_le P) zero_le_one
  have hU : {z : ℂ | z0.im / 2 < z.im} ∈ 𝓝 z0 := (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by change z0.im / 2 < z0.im; linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := ν) (F := fun z P => Q P * ez z s P) (F' := fun z P => Q P * (tC P * I) * ez z s P)
    (bound := fun P => ‖Q P * (tC P * I)‖ * Real.exp (-(z0.im / 2) * time P)) hU (Eventually.of_forall fun z => (hQ.meas.mul (ez_meas z s)).aestronglyMeasurable)
    (ez_int hν hQ hz0' s) ((hQ.mul ht).meas.mul (ez_meas z0 s)).aestronglyMeasurable ?_ (pol_int hν (hQ.mul ht) (by linarith)) ?_).2.differentiableAt.differentiableWithinAt
  · filter_upwards [hν.cone] with P hP
    intro z hz
    rw [norm_mul, ez_norm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    have := cone_time hP; have hz' : z0.im / 2 < z.im := hz; nlinarith
  · refine Eventually.of_forall fun P z _ => ?_
    have h1 : HasDerivAt (fun z : ℂ => ((time P : ℝ) : ℂ) * z * I + ((inner ℝ (spatial P) s : ℝ) : ℂ) * I) (((time P : ℝ) : ℂ) * I) z := by
      simpa using (((hasDerivAt_id z).const_mul ((time P : ℝ) : ℂ)).mul_const I).add_const (((inner ℝ (spatial P) s : ℝ) : ℂ) * I)
    have h2 := (h1.cexp).const_mul (Q P)
    refine h2.congr_deriv ?_
    unfold tC ez; ring

/-! ### Euclidean points -/
def eu (ν : Measure E) (Q : E → ℂ) (x : E) : ℂ := IQ ν Q (((time x : ℝ) : ℂ) * I) (spatial x)
lemma imI (t : ℝ) : ((t : ℂ) * I).im = t := by simp
/-- Rotation invariance for the constant polynomial. -/
lemma eu_rot (hν : Good ν) (hi : Inv ν) {x : E} (hx : 0 < time x) : eu ν (fun _ => 1) x = IQ ν (fun _ => 1) (((‖x‖ : ℝ) : ℂ) * I) 0 := by
  have hn := norm_split x
  by_cases hs : spatial x = 0
  · rw [hs, norm_zero] at hn
    have : ‖x‖ = time x := (pow_left_inj₀ (norm_nonneg _) hx.le two_ne_zero).1 (by linarith)
    unfold eu; rw [this, hs]
  have hσ : 0 < ‖spatial x‖ := norm_pos_iff.2 hs
  have hρ : 0 < ‖x‖ := by by_contra h; have : ‖x‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _); rw [this] at hn; nlinarith
  let u : Space := ‖spatial x‖⁻¹ • spatial x
  have hu : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hσ.ne']
  have hal : ∀ P, al u P * ‖spatial x‖ = inner ℝ (spatial P) (spatial x) := fun P => by rw [al, real_inner_smul_right]; field_simp
  let U : ℂ := ((‖spatial x‖ : ℝ) : ℂ) + ((time x : ℝ) : ℂ) * I
  let V : ℂ := -((‖spatial x‖ : ℝ) : ℂ) + ((time x : ℝ) : ℂ) * I
  let l : ℂ := (((time x : ℝ) : ℂ) + ((‖spatial x‖ : ℝ) : ℂ) * I) / ((‖x‖ : ℝ) : ℂ)
  have hρ' : ((‖x‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hn' : ((‖x‖ : ℝ) : ℂ) ^ 2 = ((‖spatial x‖ : ℝ) : ℂ) ^ 2 + ((time x : ℝ) : ℂ) ^ 2 := by exact_mod_cast hn
  have h1 : l * U = ((‖x‖ : ℝ) : ℂ) * I := by
    simp only [l, U]; rw [div_mul_eq_mul_div, div_eq_iff hρ']
    linear_combination (-I) * hn' + ((‖spatial x‖ : ℝ) : ℂ) * ((time x : ℝ) : ℂ) * Complex.I_sq
  have h2' : (starRingEnd ℂ) l * V = ((‖x‖ : ℝ) : ℂ) * I := by
    simp only [l, V]; rw [map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, div_mul_eq_mul_div, div_eq_iff hρ']
    linear_combination (-I) * hn' - ((‖spatial x‖ : ℝ) : ℂ) * ((time x : ℝ) : ℂ) * Complex.I_sq
  have hl1 : (starRingEnd ℂ) l * l = 1 := by
    simp only [l]; rw [map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero hρ' hρ')]
    linear_combination -hn' - ((‖spatial x‖ : ℝ) : ℂ) ^ 2 * Complex.I_sq
  have h2 : l⁻¹ * V = ((‖x‖ : ℝ) : ℂ) * I := by rw [← eq_inv_of_mul_eq_one_left hl1]; exact h2'
  have h := Ph_all hu hν hi (U := U) (V := V) (l1 := l) (by simpa [U] using hx) (by simpa [V] using hx) (by rw [h1, imI]; exact hρ) (by rw [h2', imI]; exact hρ)
  rw [h1, h2] at h
  have e1 : eu ν (fun _ => 1) x = Ph u ν U V := by
    refine integral_congr_ae (Eventually.of_forall fun P => ?_)
    beta_reduce; rw [one_mul]; unfold ez ex; congr 1; rw [← hal]; simp only [U, V]; push_cast; ring
  have e2 : IQ ν (fun _ => 1) (((‖x‖ : ℝ) : ℂ) * I) 0 = Ph u ν (((‖x‖ : ℝ) : ℂ) * I) (((‖x‖ : ℝ) : ℂ) * I) := by
    refine integral_congr_ae (Eventually.of_forall fun P => ?_)
    beta_reduce; rw [one_mul]; unfold ez ex; congr 1; rw [inner_zero_right]; push_cast; ring
  rw [e1, e2, h]
/-- A smooth function off zero which is the two-point function on both sides of time zero. -/
def Ext (ν : Measure E) (Q : E → ℂ) : Prop := ∃ Γ : E → ℂ, ContDiffOn ℝ ∞ Γ {0}ᶜ ∧ (∀ x, 0 < time x → Γ x = eu ν Q x) ∧ ∀ x, time x < 0 → Γ x = eu ν (fun P => Q (-P)) (-x)
lemma time_neg' (x : E) : time (-x) = -time x := rfl
lemma ext_one (hν : Good ν) (hi : Inv ν) : Ext ν fun _ => 1 := by
  refine ⟨fun x => IQ ν (fun _ => 1) (((‖x‖ : ℝ) : ℂ) * I) 0, ?_, fun x hx => (eu_rot hν hi hx).symm, fun x hx => ?_⟩
  · have hp : Pol fun _ : E => (1:ℂ) := ⟨1, 0, measurable_const, le_rfl, fun P => by simp⟩
    have h1 : ContDiffOn ℂ ∞ (fun z => IQ ν (fun _ => 1) z 0) {z | 0 < z.im} := (IQ_diff hν hp 0).contDiffOn (isOpen_lt continuous_const Complex.continuous_im)
    have h2 : ContDiffOn ℝ ∞ (fun x : E => ((‖x‖ : ℝ) : ℂ) * I) {0}ᶜ := by
      have h3 : ContDiffOn ℝ ∞ (fun x : E => ‖x‖) {0}ᶜ := fun x hx => (contDiffAt_norm ℝ hx).contDiffWithinAt
      exact (Complex.ofRealCLM.contDiff.comp_contDiffOn h3).mul contDiffOn_const
    exact (h1.restrict_scalars ℝ).comp h2 fun x hx => by
      show (0:ℝ) < (((‖x‖ : ℝ) : ℂ) * I).im
      rw [imI]; exact norm_pos_iff.2 hx
  · rw [eu_rot hν hi (by rw [time_neg']; linarith), norm_neg]
lemma Ext.add {Q R : E → ℂ} (hν : Good ν) (h1 : Pol Q) (h2 : Pol R) (a : Ext ν Q) (b : Ext ν R) : Ext ν fun P => Q P + R P := by
  obtain ⟨Γ, a1, a2, a3⟩ := a; obtain ⟨Δ, b1, b2, b3⟩ := b
  have key : ∀ {Q R : E → ℂ}, Pol Q → Pol R → ∀ x, 0 < time x → eu ν Q x + eu ν R x = eu ν (fun P => Q P + R P) x := fun {Q R} h1 h2 x hx => by
    unfold eu IQ; rw [← integral_add (ez_int hν h1 (by rw [imI]; exact hx) _) (ez_int hν h2 (by rw [imI]; exact hx) _)]
    congr 1; funext P; ring
  exact ⟨fun x => Γ x + Δ x, a1.add b1, fun x hx => by beta_reduce; rw [a2 x hx, b2 x hx, key h1 h2 x hx], fun x hx => by
    beta_reduce; rw [a3 x hx, b3 x hx, key h1.neg h2.neg (-x) (by rw [time_neg']; linarith)]⟩
lemma Ext.smul {Q : E → ℂ} (r : ℂ) (a : Ext ν Q) : Ext ν fun P => r * Q P := by
  obtain ⟨Γ, a1, a2, a3⟩ := a
  have key : ∀ (Q : E → ℂ) x, r * eu ν Q x = eu ν (fun P => r * Q P) x := fun Q x => by
    unfold eu IQ; rw [← integral_const_mul]; congr 1; funext P; ring
  exact ⟨fun x => r * Γ x, contDiffOn_const.mul a1, fun x hx => by beta_reduce; rw [a2 x hx, key], fun x hx => by beta_reduce; rw [a3 x hx, key]⟩
def Lv (v P : E) : ℂ := -(((time P * time v : ℝ)) : ℂ) + ((inner ℝ (spatial P) (spatial v) : ℝ) : ℂ) * I
lemma Lv_pol (v : E) : Pol (Lv v) := by
  refine pol_lin _ ?_ (2 * ‖v‖) (fun P => ?_) (by positivity)
  · have := time_cont; have h2 := spatial_cont.inner (𝕜 := ℝ) (continuous_const (y := spatial v)); unfold Lv; fun_prop
  · refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    have h1 := mul_le_mul (time_le P) (time_le v) (abs_nonneg _) (norm_nonneg P)
    have h2 := (abs_real_inner_le_norm (spatial P) (spatial v)).trans (mul_le_mul (spatial_le P) (spatial_le v) (norm_nonneg _) (norm_nonneg P))
    linarith
lemma eu_der (hν : Good ν) {Q : E → ℂ} (hQ : Pol Q) {x : E} (hx : 0 < time x) (v : E) :
    HasDerivAt (fun r : ℝ => eu ν Q (x + r • v)) (eu ν (fun P => Q P * Lv v P) x) 0 := by
  have hc : Continuous fun r : ℝ => time (x + r • v) := time_cont.comp (by fun_prop)
  have hU : {r : ℝ | time x / 2 < time (x + r • v)} ∈ 𝓝 (0:ℝ) := (isOpen_lt continuous_const hc).mem_nhds (by change _ < time (x + (0:ℝ) • v); rw [zero_smul, add_zero]; linarith)
  have hm : ∀ {R : E → ℂ} (y : E), Pol R → AEStronglyMeasurable (fun P => R P * ez (((time y : ℝ) : ℂ) * I) (spatial y) P) ν := fun y h => (h.meas.mul (ez_meas _ _)).aestronglyMeasurable
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := ν) (x₀ := (0:ℝ)) (F := fun r P => Q P * ez (((time (x + r • v) : ℝ) : ℂ) * I) (spatial (x + r • v)) P)
    (F' := fun r P => Q P * Lv v P * ez (((time (x + r • v) : ℝ) : ℂ) * I) (spatial (x + r • v)) P)
    (bound := fun P => ‖Q P * Lv v P‖ * Real.exp (-(time x / 2) * time P)) hU (Eventually.of_forall fun r => hm _ hQ)
    (ez_int hν hQ (by rw [imI, zero_smul, add_zero]; exact hx) _) (hm _ (hQ.mul (Lv_pol v))) ?_ (pol_int hν (hQ.mul (Lv_pol v)) (by linarith)) ?_).2
  · refine h.congr_deriv ?_; rw [zero_smul, add_zero]; rfl
  · filter_upwards [hν.cone] with P hP
    intro r hr
    rw [norm_mul, ez_norm, imI]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    have := cone_time hP; have hr' : time x / 2 < time (x + r • v) := hr; nlinarith
  · refine Eventually.of_forall fun P r _ => ?_
    have e : ∀ r : ℝ, ez (((time (x + r • v) : ℝ) : ℂ) * I) (spatial (x + r • v)) P = ez (((time x : ℝ) : ℂ) * I) (spatial x) P * cexp ((r : ℂ) * Lv v P) := fun r => by
      unfold ez Lv; rw [← Complex.exp_add, time_add', time_smul', spatial_add', spatial_smul', inner_add_right, real_inner_smul_right]
      congr 1; push_cast; linear_combination (((time P : ℝ) : ℂ) * r * time v) * Complex.I_sq
    simp only [e]
    have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) * Lv v P) (Lv v P) r := by simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (Lv v P)
    refine ((h1.cexp.const_mul _).const_mul (Q P)).congr_deriv ?_
    ring
/-- Differentiating multiplies by the direction. -/
lemma Ext.der (hν : Good ν) {Q : E → ℂ} (hQ : Pol Q) (a : Ext ν Q) (v : E) : Ext ν fun P => Q P * Lv v P := by
  obtain ⟨Γ, a1, a2, a3⟩ := a
  have ho : IsOpen ({0}ᶜ : Set E) := isOpen_compl_singleton
  have hd : ∀ x : E, x ≠ 0 → HasDerivAt (fun r : ℝ => Γ (x + r • v)) (fderiv ℝ Γ x v) 0 := fun x hx => by
    have h1 : DifferentiableAt ℝ Γ x := (a1.differentiableOn (by simp)).differentiableAt (ho.mem_nhds hx)
    have h2 : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
    have h3 : HasFDerivAt Γ (fderiv ℝ Γ x) (x + (0:ℝ) • v) := by rw [zero_smul, add_zero]; exact h1.hasFDerivAt
    exact h3.comp_hasDerivAt (0:ℝ) h2
  have hc : ∀ x : E, Continuous fun r : ℝ => time (x + r • v) := fun x => time_cont.comp (by fun_prop)
  refine ⟨fun x => fderiv ℝ Γ x v, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · exact (a1.fderiv_of_isOpen ho (by simp)).clm_apply contDiffOn_const
  · refine (hd x fun h => by rw [h] at hx; exact lt_irrefl _ hx).unique ((eu_der hν hQ hx v).congr_of_eventuallyEq ?_)
    filter_upwards [(isOpen_lt continuous_const (hc x)).mem_nhds (by change 0 < time (x + (0:ℝ) • v); rw [zero_smul, add_zero]; exact hx)] with r hr
    exact a2 _ hr
  · have hx' : 0 < time (-x) := by rw [time_neg']; linarith
    have h1 := eu_der hν hQ.neg hx' (-v)
    refine ((hd x fun h => by rw [h] at hx; exact lt_irrefl _ hx).unique (h1.congr_of_eventuallyEq ?_)).trans ?_
    · filter_upwards [(isOpen_lt (hc x) continuous_const).mem_nhds (by change time (x + (0:ℝ) • v) < 0; rw [zero_smul, add_zero]; exact hx)] with r hr
      rw [a3 _ hr]; congr 1; rw [neg_add, smul_neg]
    · congr 1; funext P
      have : Lv (-v) P = Lv v (-P) := by
        unfold Lv
        have s1 : spatial (-v) = -spatial v := by ext i; rfl
        have s2 : spatial (-P) = -spatial P := by ext i; rfl
        rw [s1, s2, inner_neg_right, inner_neg_left, time_neg', time_neg']; push_cast; ring
      rw [this]
lemma co_Lv (a : Axis) : ∃ (v : E) (κ : ℂ), ∀ P, co a P = κ * Lv v P := by
  refine Fin.lastCases ⟨mk 0 1, -1, fun P => ?_⟩ (fun j => ⟨mk (EuclideanSpace.single j (1:ℝ)) 0, -I, fun P => ?_⟩) a
  · unfold Lv; rw [time_mk, spatial_mk, inner_zero_right]; change ((time P : ℝ) : ℂ) = _; push_cast; ring
  · unfold Lv; rw [time_mk, spatial_mk, EuclideanSpace.inner_single_right]; change ((P j.castSucc : ℝ) : ℂ) = _
    simp only [mul_zero, Complex.ofReal_zero, neg_zero, zero_add, one_mul]
    change _ = -I * (((P j.castSucc : ℝ) : ℂ) * I); linear_combination (((P j.castSucc : ℝ) : ℂ)) * Complex.I_sq
lemma P1_pol {q : E → ℂ} (hq : q ∈ P1) : Pol q := P1_PG hq
theorem ext_P1 (hν : Good ν) (hi : Inv ν) {q : E → ℂ} (hq : q ∈ P1) : Ext ν q := by
  have key : ∀ Q, Pol Q → Ext ν Q → Ext ν fun P => q P * Q P := by
    induction hq using Algebra.adjoin_induction with
    | mem q h =>
      obtain ⟨a, rfl⟩ := h
      intro Q h1 h2
      obtain ⟨v, κ, hv⟩ := co_Lv a
      have : (fun P => co a P * Q P) = fun P => κ * (Q P * Lv v P) := by funext P; rw [hv]; ring
      rw [this]; exact (h2.der hν h1 v).smul κ
    | algebraMap c => exact fun Q _ h2 => h2.smul c
    | add p q hp hq h1 h2 =>
      intro Q h3 h4
      have : (fun P => (p + q) P * Q P) = fun P => p P * Q P + q P * Q P := by funext P; exact add_mul _ _ _
      rw [this]; exact Ext.add hν ((P1_pol hp).mul h3) ((P1_pol hq).mul h3) (h1 Q h3 h4) (h2 Q h3 h4)
    | mul p q hp hq h1 h2 =>
      intro Q h3 h4
      have : (fun P => (p * q) P * Q P) = fun P => p P * (q P * Q P) := by funext P; exact mul_assoc _ _ _
      rw [this]; exact h1 _ ((P1_pol hq).mul h3) (h2 Q h3 h4)
  have := key (fun _ => 1) ⟨1, 0, measurable_const, le_rfl, fun P => by simp⟩ (ext_one hν hi)
  simpa using this

/-! ### The Euclidean pair function -/
open Classical in
def Ga (ν : Measure E) (Q : E → ℂ) : E → ℂ := if h : Ext ν Q then h.choose else 0
def GE (ν : Measure E) (Q : E → ℂ) (x : E) : ℂ := (Ga ν Q x + Ga ν (fun P => Q (-P)) (-x)) / 2
lemma P1_neg {q : E → ℂ} (hq : q ∈ P1) : (fun P => q (-P)) ∈ P1 := by
  induction hq using Algebra.adjoin_induction with
  | mem q h =>
    obtain ⟨a, rfl⟩ := h
    have : (fun P => co a (-P)) = (-1 : ℂ) • co a := by funext P; change (((-(P a) : ℝ)) : ℂ) = -1 * ((P a : ℝ) : ℂ); push_cast; ring
    rw [this]; exact P1.smul_mem (Algebra.subset_adjoin ⟨a, rfl⟩) _
  | algebraMap c => exact P1.algebraMap_mem c
  | add p q _ _ h1 h2 => exact P1.add_mem h1 h2
  | mul p q _ _ h1 h2 => exact P1.mul_mem h1 h2
lemma Ga_spec (hν : Good ν) (hi : Inv ν) {q : E → ℂ} (hq : q ∈ P1) : ContDiffOn ℝ ∞ (Ga ν q) {0}ᶜ ∧ (∀ x, 0 < time x → Ga ν q x = eu ν q x) ∧ ∀ x, time x < 0 → Ga ν q x = eu ν (fun P => q (-P)) (-x) := by
  have h := ext_P1 hν hi hq
  unfold Ga; rw [dif_pos h]; exact h.choose_spec
theorem GE_smooth (hν : Good ν) (hi : Inv ν) {q : E → ℂ} (hq : q ∈ P1) : ContDiffOn ℝ ∞ (GE ν q) {0}ᶜ := by
  have h1 := (Ga_spec hν hi hq).1; have h2 := (Ga_spec hν hi (P1_neg hq)).1
  have h3 : ContDiffOn ℝ ∞ (fun x => Ga ν (fun P => q (-P)) (-x)) {0}ᶜ := h2.comp contDiff_neg.contDiffOn fun x hx => by simpa using hx
  exact (h1.add h3).div_const 2
theorem GE_pos (hν : Good ν) (hi : Inv ν) {q : E → ℂ} (hq : q ∈ P1) {x : E} (hx : 0 < time x) : GE ν q x = eu ν q x := by
  unfold GE; rw [(Ga_spec hν hi hq).2.1 x hx, (Ga_spec hν hi (P1_neg hq)).2.2 (-x) (by rw [time_neg']; linarith)]
  simp only [neg_neg]; ring
theorem GE_neg (q : E → ℂ) (x : E) : GE ν q (-x) = GE ν (fun P => q (-P)) x := by
  unfold GE; simp only [neg_neg]; ring
end OMA.YMFree
end
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Complex
open scoped Topology InnerProductSpace ContDiff
noncomputable section
/-! All correlations of the products of derivatives, as sums over pairings. -/
namespace OMA.YMFree
variable {ν : Measure E}

/-! ### Labels as finite sums of products of one-momentum polynomials -/
abbrev Tm := (m : ℕ) × (Fin m → P1)
def tk (t : Tm) : Kp t.1 := ⟨prd fun i => (t.2 i).1, Submodule.subset_span ⟨fun i => (t.2 i).1, fun i => (t.2 i).2, rfl⟩⟩
abbrev Kb := Π₀ m, Kp m
def Rk : (Tm →₀ ℂ) →ₗ[ℂ] Kb := Finsupp.lsum ℂ fun t => (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (DFinsupp.single t.1 (tk t) : Kb)
lemma Rk_single (t : Tm) (r : ℂ) : Rk (Finsupp.single t r) = r • (DFinsupp.single t.1 (tk t) : Kb) := by
  unfold Rk; rw [Finsupp.lsum_single]; rfl
lemma Rk_surj : Function.Surjective Rk := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  intro l hl
  clear hl
  induction l using DFinsupp.induction with
  | h0 => exact Submodule.zero_mem _
  | ha m p l h1 h2 h =>
    refine Submodule.add_mem _ ?_ h
    clear h1 h2 h
    obtain ⟨p, hp⟩ := p
    induction hp using Submodule.span_induction with
    | mem p h' =>
      obtain ⟨q, hq, rfl⟩ := h'
      exact ⟨Finsupp.single ⟨m, fun i => ⟨q i, hq i⟩⟩ 1, by rw [Rk_single, one_smul]; rfl⟩
    | zero =>
      have : (DFinsupp.single m ⟨0, Submodule.zero_mem _⟩ : Kb) = 0 := DFinsupp.single_zero m
      rw [this]; exact Submodule.zero_mem _
    | add p q hp hq h1 h2 =>
      have : (DFinsupp.single m ⟨p + q, Submodule.add_mem _ hp hq⟩ : Kb) = DFinsupp.single m ⟨p, hp⟩ + DFinsupp.single m ⟨q, hq⟩ := (DFinsupp.lsingle (R := ℂ) (M := fun m => Kp m) m).map_add (⟨p, hp⟩ : Kp m) (⟨q, hq⟩ : Kp m)
      rw [this]; exact Submodule.add_mem _ h1 h2
    | smul r p hp h1 =>
      have : (DFinsupp.single m ⟨r • p, Submodule.smul_mem _ r hp⟩ : Kb) = r • DFinsupp.single m ⟨p, hp⟩ := (DFinsupp.lsingle (R := ℂ) (M := fun m => Kp m) m).map_smul r (⟨p, hp⟩ : Kp m)
      rw [this]; exact Submodule.smul_mem _ r h1
def sec : Kb →ₗ[ℂ] (Tm →₀ ℂ) := (LinearMap.exists_rightInverse_of_surjective Rk (LinearMap.range_eq_top.2 Rk_surj)).choose
lemma sec_spec (l : Kb) : Rk (sec l) = l := LinearMap.congr_fun (LinearMap.exists_rightInverse_of_surjective Rk (LinearMap.range_eq_top.2 Rk_surj)).choose_spec l
def inK : Lb →ₗ[ℂ] Kb := DFinsupp.mapRange.linearMap fun m => (⟨⟨fun p => ⟨p.1, p.2.1⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : Lm m →ₗ[ℂ] Kp m)
/-- A label as a list of coefficients and products, depending linearly on the label. -/
def rep (l : Lb) : List (ℂ × Tm) := (sec (inK l)).support.toList.map fun t => (sec (inK l) t, t)
lemma rep_sum (l : Lb) {V : Type} [AddCommMonoid V] [Module ℂ V] (F : Tm → V) : ((rep l).map fun r => r.1 • F r.2).sum = (sec (inK l)).sum fun t r => r • F t := by
  unfold rep; rw [List.map_map]; exact Finset.sum_map_toList _ _
def opK (hν : Good ν) (m : ℕ) : Kp m →ₗ[ℂ] TestFunction →ₗ[ℂ] D0 →ₗ[ℂ] D0 where
  toFun p :=
    { toFun := fun f => Wp hν p.1 (Kp_KG p.2) f
      map_add' := fun f g => LinearMap.ext fun ψ => Wp_addf hν _ _ f g ψ
      map_smul' := fun c f => LinearMap.ext fun ψ => Wp_smulf hν _ _ c f ψ }
  map_add' p q := LinearMap.ext fun f => LinearMap.ext fun ψ => Wp_addp hν (Kp_KG p.2) (Kp_KG q.2) (Kp_KG (p + q).2) (fun z => rfl) f ψ
  map_smul' c p := LinearMap.ext fun f => LinearMap.ext fun ψ => Wp_smulp hν (Kp_KG p.2) (Kp_KG (c • p).2) c (fun z => rfl) f ψ
def wopK (hν : Good ν) : Kb →ₗ[ℂ] TestFunction →ₗ[ℂ] D0 →ₗ[ℂ] D0 := DFinsupp.lsum ℕ fun m => opK hν m
/-- The field of a label is the same finite sum of products. -/
theorem wop_rep (hν : Good ν) (l : Lb) (f : TestFunction) (ψ : D0) : wop hν l f ψ = ((rep l).map fun r => r.1 • Wp hν (tk r.2).1 (Kp_KG (tk r.2).2) f ψ).sum := by
  have h1 : wop hν l = wopK hν (inK l) := by
    induction l using lb_ind with
    | zero => rw [map_zero, map_zero, map_zero]
    | add l k h1 h2 => rw [map_add, map_add, map_add, h1, h2]
    | single m p =>
      have : inK (DFinsupp.single m p) = DFinsupp.single m ⟨p.1, p.2.1⟩ := DFinsupp.mapRange_single (hf := fun m => rfl)
      rw [this]; unfold wop wopK; rw [DFinsupp.lsum_single, DFinsupp.lsum_single]; rfl
  have h2 : ∀ s : Tm →₀ ℂ, wopK hν (Rk s) f ψ = s.sum fun t r => r • Wp hν (tk t).1 (Kp_KG (tk t).2) f ψ := fun s => by
    induction s using Finsupp.induction_linear with
    | zero => simp
    | add s t h1 h2 =>
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h1, h2]
      exact (Finsupp.sum_add_index' (h := fun (t : Tm) (r : ℂ) => r • Wp hν (tk t).1 (Kp_KG (tk t).2) f ψ) (fun t => zero_smul ℂ _) (fun t r s => add_smul r s _)).symm
    | single t r =>
      rw [Rk_single, Finsupp.sum_single_index (h := fun (t : Tm) (r : ℂ) => r • Wp hν (tk t).1 (Kp_KG (tk t).2) f ψ) (zero_smul ℂ _), map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
      unfold wopK; rw [DFinsupp.lsum_single]; rfl
  rw [rep_sum l fun t => Wp hν (tk t).1 (Kp_KG (tk t).2) f ψ, ← h2, sec_spec, h1]

/-! ### Choosing one product for each label -/
section Jl
variable {ι κ : Type}
abbrev Leg (ι : Type) := ι × P1
def vt (i : ι) (t : Tm) : List (Leg ι) := List.ofFn fun k => (i, t.2 k)
def Jl : List (ι × Lb) → List (ℂ × List (Leg ι))
  | [] => [(1, [])]
  | v :: vs => (rep v.2).flatMap fun r => (Jl vs).map fun j => (r.1 * j.1, vt v.1 r.2 ++ j.2)
def cor (g : Leg ι → Leg ι → ℂ) (vs : List (ι × Lb)) : ℂ := ((Jl vs).map fun j => j.1 * Haf g j.2).sum
def corA (g : Leg ι → Leg ι → ℂ) (vs : List (ι × Lb)) (L : List (Leg ι)) : ℂ := ((Jl vs).map fun j => j.1 * Haf g (L ++ j.2)).sum
lemma corA_nil (g : Leg ι → Leg ι → ℂ) (vs) : corA g vs [] = cor g vs := rfl
lemma corA_cons (g : Leg ι → Leg ι → ℂ) (v vs L) : corA g (v :: vs) L = ((rep v.2).map fun r => r.1 * corA g vs (L ++ vt v.1 r.2)).sum := by
  unfold corA; rw [Jl, sum_flat]; congr 1; refine List.map_congr_left fun r _ => ?_
  rw [List.map_map, ← List.sum_map_mul_left]; congr 1; refine List.map_congr_left fun j _ => ?_
  change r.1 * j.1 * _ = _; rw [List.append_assoc]; ring
lemma list_swap {α β : Type} (J : List α) (K : List β) (F : α → β → ℂ) : (J.map fun a => (K.map fun b => F a b).sum).sum = (K.map fun b => (J.map fun a => F a b).sum).sum := by
  induction J with
  | nil => simp
  | cons a J ih => simp only [List.map_cons, List.sum_cons]; rw [ih, List.sum_map_add]
lemma corA_perm {g : Leg ι → Leg ι → ℂ} (hg : ∀ a b, g a b = g b a) {vs vs' : List (ι × Lb)} (h : vs.Perm vs') : ∀ L, corA g vs L = corA g vs' L := by
  have hL : ∀ (vs : List (ι × Lb)) {L L' : List (Leg ι)}, L.Perm L' → corA g vs L = corA g vs L' := fun vs L L' h => by
    unfold corA; congr 1; exact List.map_congr_left fun j _ => by rw [Haf_perm g hg (h.append_right j.2)]
  induction h with
  | nil => exact fun _ => rfl
  | cons v _ ih => intro L; rw [corA_cons, corA_cons]; congr 1; exact List.map_congr_left fun r _ => by rw [ih]
  | swap v w vs =>
    intro L; rw [corA_cons, corA_cons]
    simp only [corA_cons, ← List.sum_map_mul_left]
    rw [list_swap]; congr 1; refine List.map_congr_left fun r _ => ?_
    congr 1; refine List.map_congr_left fun s _ => ?_
    rw [hL vs (L := L ++ vt w.1 s.2 ++ vt v.1 r.2) (L' := L ++ vt v.1 r.2 ++ vt w.1 s.2) (by rw [List.append_assoc, List.append_assoc]; exact List.perm_append_comm.append_left L)]; ring
  | trans _ _ ih ih' => exact fun L => (ih L).trans (ih' L)
def rl (φ : ι → κ) : Leg ι → Leg κ := fun a => (φ a.1, a.2)
lemma Jl_map (φ : ι → κ) : ∀ vs : List (ι × Lb), Jl (vs.map fun v => (φ v.1, v.2)) = (Jl vs).map fun j => (j.1, j.2.map (rl φ))
  | [] => rfl
  | v :: vs => by
    rw [List.map_cons, Jl, Jl_map φ vs, Jl, List.map_flatMap]
    congr 1; funext r; rw [List.map_map, List.map_map]; refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_def, List.map_append, vt, List.map_ofFn]; rfl
lemma cor_map (g : Leg κ → Leg κ → ℂ) (φ : ι → κ) (vs : List (ι × Lb)) : cor g (vs.map fun v => (φ v.1, v.2)) = cor (fun a b => g (rl φ a) (rl φ b)) vs := by
  unfold cor; rw [Jl_map, List.map_map]; congr 1; exact List.map_congr_left fun j _ => by change j.1 * Haf g (j.2.map (rl φ)) = _; rw [Haf_map]
lemma Jl_ord [Preorder ι] : ∀ vs : List (ι × Lb), vs.Pairwise (fun v w => v.1 ≤ w.1) → ∀ j ∈ Jl vs, j.2.Pairwise (fun a b => a.1 ≤ b.1) ∧ ∀ b ∈ j.2, ∃ v ∈ vs, v.1 = b.1
  | [], _, j, hj => by rw [Jl, List.mem_singleton] at hj; subst hj; exact ⟨List.Pairwise.nil, fun b hb => by cases hb⟩
  | v :: vs, h, j, hj => by
    rw [List.pairwise_cons] at h
    rw [Jl, List.mem_flatMap] at hj; obtain ⟨r, _, hj⟩ := hj
    rw [List.mem_map] at hj; obtain ⟨j', hj', rfl⟩ := hj
    obtain ⟨h1, h2⟩ := Jl_ord vs h.2 j' hj'
    have hv : ∀ b ∈ vt v.1 r.2, b.1 = v.1 := fun b hb => by obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hb; rfl
    refine ⟨List.pairwise_append.2 ⟨List.pairwise_of_forall_mem_list fun a ha b hb => by rw [hv a ha, hv b hb], h1, fun a ha b hb => ?_⟩, fun b hb => ?_⟩
    · obtain ⟨w, hw, e⟩ := h2 b hb; rw [hv a ha, ← e]; exact h.1 w hw
    · rcases List.mem_append.1 hb with hb | hb
      · exact ⟨v, List.mem_cons_self, (hv b hb).symm⟩
      · obtain ⟨w, hw, e⟩ := h2 b hb; exact ⟨w, List.mem_cons_of_mem _ hw, e⟩
/-- Any property kept by constants, sums and products passes from the pair functions to the correlations. -/
lemma Haf_ind {A X : Type} {p : (X → ℂ) → Prop} (h0 : ∀ r, p fun _ => r) (ha : ∀ F G, p F → p G → p fun x => F x + G x) (hm : ∀ F G, p F → p G → p fun x => F x * G x)
    {g : X → A → A → ℂ} (hg : ∀ a b, p fun x => g x a b) : ∀ L, p fun x => Haf (g x) L
  | [] => h0 1
  | a :: L => by
    simp only [Haf_cons]
    have : ∀ K : List (A × List A), (∀ t ∈ K, p fun x => g x a t.1 * Haf (g x) t.2) → p fun x => (K.map fun t => g x a t.1 * Haf (g x) t.2).sum := fun K => by
      induction K with
      | nil => exact fun _ => h0 0
      | cons t K ih => intro h; simp only [List.map_cons, List.sum_cons]; exact ha _ _ (h t List.mem_cons_self) (ih fun s hs => h s (List.mem_cons_of_mem _ hs))
    exact this _ fun t ht => hm _ _ (hg _ _) (by have := (pick_mem ht).2.2; exact Haf_ind h0 ha hm hg t.2)
  termination_by L => L.length
  decreasing_by simp only [List.length_cons]; omega
lemma cor_ind {X : Type} {p : (X → ℂ) → Prop} (h0 : ∀ r, p fun _ => r) (ha : ∀ F G, p F → p G → p fun x => F x + G x) (hm : ∀ F G, p F → p G → p fun x => F x * G x)
    {g : X → Leg ι → Leg ι → ℂ} (hg : ∀ a b, p fun x => g x a b) (vs) : p fun x => cor (g x) vs := by
  unfold cor; induction Jl vs with
  | nil => exact h0 0
  | cons j J ih => simp only [List.map_cons, List.sum_cons]; exact ha _ _ (hm _ _ (h0 _) (Haf_ind h0 ha hm hg _)) ih
end Jl

/-! ### The correlations and their continuation -/
def Qp (p q : P1) : E → ℂ := fun P => p.1 (-P) * q.1 P
lemma Qp_P1 (p q : P1) : Qp p q ∈ P1 := P1.mul_mem (P1_neg p.2) q.2
lemma Qp_swap (p q : P1) : Qp q p = fun P => Qp p q (-P) := by funext P; unfold Qp; rw [neg_neg, mul_comm]
section Cor
variable {n : ℕ}
def gE (ν : Measure E) (x : Fin n → E) (a b : Leg (Fin n)) : ℂ := if a.1 = b.1 then 0 else GE ν (Qp a.2 b.2) (x b.1 - x a.1)
def gC (ν : Measure E) (z : Fin n → ℂ) (s : Fin n → Space) (a b : Leg (Fin n)) : ℂ := if a.1 < b.1 then IQ ν (Qp a.2 b.2) (z b.1 - z a.1) (s b.1 - s a.1) else 0
def vl (a : Fin n → Lb) : List (Fin n × Lb) := List.ofFn fun i => (i, a i)
/-- The Euclidean correlation. -/
def Corr (ν : Measure E) (a : Fin n → Lb) (x : Fin n → E) : ℂ := cor (gE ν x) (vl a)
/-- The correlation at complex times. -/
def Cont (ν : Measure E) (a : Fin n → Lb) (z : Fin n → ℂ) (s : Fin n → Space) : ℂ := cor (gC ν z s) (vl a)
lemma gE_symm (x : Fin n → E) (a b) : gE ν x a b = gE ν x b a := by
  unfold gE; by_cases h : a.1 = b.1
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg fun h' => h h'.symm, Qp_swap b.2 a.2, ← GE_neg, neg_sub]
/-- **Exchange symmetry.** -/
theorem Corr_perm (a : Fin n → Lb) (x : Fin n → E) (π : Equiv.Perm (Fin n)) : Corr ν (a ∘ π) (x ∘ π) = Corr ν a x := by
  have h1 : gE ν (x ∘ π) = fun a b => gE ν x (rl π a) (rl π b) := by
    funext a b; unfold gE rl; simp only [Function.comp_def, EmbeddingLike.apply_eq_iff_eq]
  have h2 : ((vl (a ∘ π)).map fun v => (π v.1, v.2)) = List.ofFn ((fun i => (i, a i)) ∘ π) := by unfold vl; rw [List.map_ofFn]; rfl
  unfold Corr
  rw [h1, ← cor_map, h2, ← corA_nil, ← corA_nil]
  exact corA_perm (gE_symm x) (Equiv.Perm.ofFn_comp_perm π _) []
/-- **Smoothness at separated points.** -/
theorem Corr_smooth (hν : Good ν) (hi : Inv ν) (a : Fin n → Lb) : ContDiffOn ℝ ∞ (Corr ν a) {x | Function.Injective x} := by
  refine cor_ind (p := fun F => ContDiffOn ℝ ∞ F {x : Fin n → E | Function.Injective x}) (fun r => contDiffOn_const) (fun F G h1 h2 => h1.add h2) (fun F G h1 h2 => h1.mul h2) (fun u v => ?_) _
  by_cases h : u.1 = v.1
  · simp only [gE, if_pos h]; exact contDiffOn_const
  · simp only [gE, if_neg h]
    refine (GE_smooth hν hi (Qp_P1 u.2 v.2)).comp (contDiff_apply ℝ E v.1 |>.sub (contDiff_apply ℝ E u.1)).contDiffOn fun x hx => ?_
    exact fun h' => h (hx (sub_eq_zero.1 h')).symm
/-- **Analyticity in the ordered tube.** -/
theorem Cont_diff (hν : Good ν) (a : Fin n → Lb) (s : Fin n → Space) : DifferentiableOn ℂ (fun z => Cont ν a z s) {z | StrictMono fun i => (z i).im} := by
  refine cor_ind (p := fun F => DifferentiableOn ℂ F {z : Fin n → ℂ | StrictMono fun i => (z i).im}) (fun r => differentiableOn_const r) (fun F G h1 h2 => h1.add h2) (fun F G h1 h2 => h1.mul h2) (fun u v => ?_) _
  by_cases h : u.1 < v.1
  · simp only [gC, if_pos h]
    refine (IQ_diff hν (P1_pol (Qp_P1 u.2 v.2)) (s v.1 - s u.1)).comp (t := {z : ℂ | 0 < z.im}) (f := fun z : Fin n → ℂ => z v.1 - z u.1) (by fun_prop) fun z hz => ?_
    show 0 < (z v.1 - z u.1).im
    rw [Complex.sub_im]; exact sub_pos.2 (hz h)
  · simp only [gC, if_neg h]; exact differentiableOn_const _
lemma vl_ord (a : Fin n → Lb) : (vl a).Pairwise fun v w => v.1 ≤ w.1 := by
  unfold vl; rw [List.pairwise_ofFn]; exact fun i j h => h.le
/-- **At imaginary times the continuation is the Euclidean correlation.** -/
theorem Cont_root (hν : Good ν) (hi : Inv ν) (a : Fin n → Lb) (x : Fin n → E) (h : StrictMono fun i => time (x i)) :
    Cont ν a (fun i => ((time (x i) : ℝ) : ℂ) * I) (fun i => spatial (x i)) = Corr ν a x := by
  unfold Cont Corr cor; congr 1; refine List.map_congr_left fun j hj => ?_
  rw [Haf_congr (R := fun u v => u.1 ≤ v.1) (fun u v huv => ?_) j.2 (Jl_ord _ (vl_ord a) j hj).1]
  unfold gC gE
  rcases huv.lt_or_eq with h1 | h1
  · have h2 : 0 < time (x v.1 - x u.1) := sub_pos.2 (h h1)
    rw [if_pos h1, if_neg h1.ne, GE_pos hν hi (Qp_P1 _ _) h2]
    unfold eu; congr 1
    · change _ = (((time (x v.1) - time (x u.1) : ℝ)) : ℂ) * I; push_cast; ring
  · rw [if_neg (by rw [h1]; exact lt_irrefl _), if_pos h1]
end Cor
end OMA.YMFree
end
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
/-! Finite-dimensional levels of labels: `m` factors with a polynomial of degree `e` have dimension `4 m + e`. -/
namespace OMA.YMFree
section Deg
variable {m : ℕ}
def mono (α : Fin m × Axis → ℕ) : Ker m := fun z => ∏ i, ((z i.1 i.2 : ℝ) : ℂ) ^ α i
/-- Polynomials of degree at most `e`. -/
def Kd (m e : ℕ) : Submodule ℂ (Ker m) := Submodule.span ℂ (mono '' {α | ∑ i, α i ≤ e})
instance (m e : ℕ) : FiniteDimensional ℂ (Kd m e) := by
  have h : ({α : Fin m × Axis → ℕ | ∑ i, α i ≤ e}).Finite := (Set.Finite.pi fun _ : Fin m × Axis => finite_Iic e).subset fun α hα i _ =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hα
  exact FiniteDimensional.span_of_finite ℂ (h.image _)
lemma Kd_mono {e e' : ℕ} (h : e ≤ e') : Kd m e ≤ Kd m e' := Submodule.span_mono (image_mono fun _ hα => le_trans hα h)
lemma Kd_mul {e e' : ℕ} {p q : Ker m} (hp : p ∈ Kd m e) (hq : q ∈ Kd m e') : p * q ∈ Kd m (e + e') := by
  induction hp using Submodule.span_induction with
  | mem p h =>
    obtain ⟨α, hα, rfl⟩ := h
    induction hq using Submodule.span_induction with
    | mem q h =>
      obtain ⟨β, hβ, rfl⟩ := h
      refine Submodule.subset_span ⟨α + β, ?_, ?_⟩
      · change ∑ i, (α i + β i) ≤ e + e'; rw [Finset.sum_add_distrib]; exact add_le_add hα hβ
      · funext z; change ∏ i : Fin m × Axis, ((z i.1 i.2 : ℝ) : ℂ) ^ (α i + β i) = (∏ i : Fin m × Axis, ((z i.1 i.2 : ℝ) : ℂ) ^ α i) * ∏ i : Fin m × Axis, ((z i.1 i.2 : ℝ) : ℂ) ^ β i; rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => pow_add _ _ _
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add p q _ _ h1 h2 => rw [mul_add]; exact Submodule.add_mem _ h1 h2
    | smul c p _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add p q _ _ h1 h2 => rw [add_mul]; exact Submodule.add_mem _ h1 h2
  | smul c p _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h
lemma Kd_one : (fun _ => 1 : Ker m) ∈ Kd m 0 := Submodule.subset_span ⟨0, by simp, by funext z; simp [mono]⟩
lemma Kd_co (i : Fin m) (a : Axis) : (fun z => co a (z i) : Ker m) ∈ Kd m 1 := by
  classical
  refine Submodule.subset_span ⟨Pi.single (i, a) 1, ?_, ?_⟩
  · change ∑ j, (Pi.single (i, a) 1 : Fin m × Axis → ℕ) j ≤ 1; rw [Finset.sum_pi_single']; simp
  · funext z; unfold mono
    rw [Finset.prod_eq_single (i, a) (fun j _ hj => by rw [Pi.single_eq_of_ne hj, pow_zero]) (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, pow_one]; rfl
lemma Kd_P1 (i : Fin m) {q : E → ℂ} (hq : q ∈ P1) : ∃ e, (fun z => q (z i) : Ker m) ∈ Kd m e := by
  induction hq using Algebra.adjoin_induction with
  | mem q h => obtain ⟨a, rfl⟩ := h; exact ⟨1, Kd_co i a⟩
  | algebraMap c => exact ⟨0, by have := Submodule.smul_mem (Kd m 0) c Kd_one; convert this using 1; funext z; change c = c * 1; rw [mul_one]⟩
  | add p q _ _ h1 h2 =>
    obtain ⟨e, h⟩ := h1; obtain ⟨e', h'⟩ := h2
    exact ⟨e + e', Submodule.add_mem _ (Kd_mono (Nat.le_add_right _ _) h) (Kd_mono (Nat.le_add_left _ _) h')⟩
  | mul p q _ _ h1 h2 => obtain ⟨e, h⟩ := h1; obtain ⟨e', h'⟩ := h2; exact ⟨e + e', Kd_mul h h'⟩
theorem Kd_all {p : Ker m} (hp : p ∈ Kp m) : ∃ e, p ∈ Kd m e := by
  induction hp using Submodule.span_induction with
  | mem p h =>
    obtain ⟨q, hq, rfl⟩ := h
    have key : ∀ s : Finset (Fin m), ∃ e, (fun z => ∏ i ∈ s, q i (z i) : Ker m) ∈ Kd m e := fun s => by
      classical
      induction s using Finset.induction_on with
      | empty => exact ⟨0, by simpa using Kd_one⟩
      | insert i s hi ih =>
        obtain ⟨e, h⟩ := Kd_P1 i (hq i); obtain ⟨e', h'⟩ := ih
        refine ⟨e + e', ?_⟩
        have := Kd_mul h h'; convert this using 1; funext z; exact Finset.prod_insert hi
    exact key Finset.univ
  | zero => exact ⟨0, Submodule.zero_mem _⟩
  | add p q _ _ h1 h2 =>
    obtain ⟨e, h⟩ := h1; obtain ⟨e', h'⟩ := h2
    exact ⟨e + e', Submodule.add_mem _ (Kd_mono (Nat.le_add_right _ _) h) (Kd_mono (Nat.le_add_left _ _) h')⟩
  | smul c p _ h => obtain ⟨e, h⟩ := h; exact ⟨e, Submodule.smul_mem _ c h⟩
end Deg

/-! ### The levels -/
def Kw (d m : ℕ) : Submodule ℂ (Ker m) := if 4 * m ≤ d then Kd m (d - 4 * m) else ⊥
instance (d m : ℕ) : FiniteDimensional ℂ (Kw d m) := by
  by_cases h : 4 * m ≤ d
  · rw [show Kw d m = Kd m (d - 4 * m) from if_pos h]; infer_instance
  · rw [show Kw d m = ⊥ from if_neg h]; infer_instance
/-- Labels of dimension at most `d`. -/
def Fl (d : ℕ) : Submodule ℂ Lb where
  carrier := {l | ∀ m, (l m).1 ∈ Kw d m}
  zero_mem' := fun m => Submodule.zero_mem _
  add_mem' := fun h1 h2 m => Submodule.add_mem _ (h1 m) (h2 m)
  smul_mem' := fun c _ h m => Submodule.smul_mem _ c (h m)
instance (d : ℕ) : Module.Free ℂ (Fl d) := @Module.Free.of_divisionRing ℂ (Fl d) _ (Submodule.addCommGroup (R := ℂ) (M := Lb) (Fl d)) _
instance (d : ℕ) : Module.Finite ℂ (Fl d) := by
  let f : Fl d →ₗ[ℂ] ((m : Fin (d+1)) → Kw d m) :=
    { toFun := fun l m => ⟨(l.1 m).1, l.2 m⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_injective f fun a b h => Subtype.ext (DFinsupp.ext fun m => Subtype.ext ?_)
  by_cases hm : m < d + 1
  · have h3 : f a ⟨m, hm⟩ = f b ⟨m, hm⟩ := congrFun h ⟨m, hm⟩
    have h4 := congrArg Subtype.val h3
    exact h4
  · have e : Kw d m = ⊥ := if_neg (by omega)
    have h1 := a.2 m; have h2 := b.2 m
    rw [e, Submodule.mem_bot] at h1 h2; rw [h1, h2]
theorem Fl_all (l : Lb) : ∃ d, l ∈ Fl d := by
  classical
  choose e he using fun m => Kd_all (l m).2.1
  refine ⟨∑ m ∈ l.support, (4 * m + e m), fun m => ?_⟩
  by_cases hm : m ∈ l.support
  · have h1 : 4 * m + e m ≤ ∑ m ∈ l.support, (4 * m + e m) := Finset.single_le_sum (f := fun m => 4 * m + e m) (fun _ _ => Nat.zero_le _) hm
    unfold Kw; rw [if_pos (by omega)]; exact Kd_mono (by omega) (he m)
  · have : l m = 0 := by simpa using hm
    rw [this]; exact Submodule.zero_mem _
abbrev Fd (d : ℕ) := EuclideanSpace ℂ (Fin (Module.finrank ℂ (Fl d)))
def eqF (d : ℕ) : Fd d ≃ₗ[ℂ] Fl d := (WithLp.linearEquiv 2 ℂ _).trans (Module.finBasis ℂ (Fl d)).equivFun.symm
def toL (d : ℕ) : Fd d →ₗ[ℂ] Lb := (Fl d).subtype ∘ₗ (eqF d).toLinearMap
lemma toL_inj (d : ℕ) : Function.Injective (toL d) := Subtype.val_injective.comp (eqF d).injective
def ofL {d : ℕ} (l : Lb) (h : l ∈ Fl d) : Fd d := (eqF d).symm ⟨l, h⟩
lemma toL_ofL {d : ℕ} (l : Lb) (h : l ∈ Fl d) : toL d (ofL l h) = l := by
  change ((eqF d) ((eqF d).symm ⟨l, h⟩)).1 = l; rw [LinearEquiv.apply_symm_apply]
theorem toL_cover : Function.Surjective fun a : Σ d, Fd d => toL a.1 a.2 := fun l => by
  obtain ⟨d, h⟩ := Fl_all l; exact ⟨⟨d, ofL l h⟩, toL_ofL l h⟩
/-- The unit. -/
def one0 : Lm 0 := ⟨fun _ => 1, Submodule.subset_span ⟨fun _ _ => 1, fun _ => P1.one_mem, funext fun z => by simp [prd]⟩, fun _ _ => rfl⟩
lemma single_Fl {d m : ℕ} (p : Lm m) (h : p.1 ∈ Kw d m) : (DFinsupp.single m p : Lb) ∈ Fl d := fun k => by
  by_cases hk : k = m
  · subst hk; rw [DFinsupp.single_eq_same]; exact h
  · rw [DFinsupp.single_eq_of_ne hk]; exact Submodule.zero_mem _
lemma unit_Fl : (DFinsupp.single 0 one0 : Lb) ∈ Fl 0 := single_Fl one0 (by unfold Kw; rw [if_pos (by omega)]; exact Kd_one)
lemma phi_Fl : (DFinsupp.single 1 phi : Lb) ∈ Fl 4 := single_Fl phi (by unfold Kw; rw [if_pos (by omega)]; exact Kd_one)
lemma unit_ne : (DFinsupp.single 0 one0 : Lb) ≠ 0 := fun h => by
  have h1 := congrFun (congrArg Subtype.val (congrArg (fun l : Lb => l 0) h)) 0
  rw [DFinsupp.single_eq_same] at h1; exact one_ne_zero h1
end OMA.YMFree
end
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Complex
open scoped Topology InnerProductSpace ContDiff
noncomputable section
/-! Two-point functions off zero: linear in the polynomial, derivatives, rotations, and size. -/
namespace OMA.YMFree
variable {ν : Measure E}
lemma GE_npos (hν : Good ν) (hi : Inv ν) {q : E → ℂ} (hq : q ∈ P1) {x : E} (hx : time x < 0) : GE ν q x = eu ν (fun P => q (-P)) (-x) := by
  have h := GE_neg (ν := ν) q (-x); rw [neg_neg] at h
  rw [h]; exact GE_pos hν hi (P1_neg hq) (by rw [time_neg']; linarith)
def te : E := mk 0 1
lemma time_te : time te = 1 := time_mk _ _
lemma spatial_te : spatial te = 0 := spatial_mk _ _
lemma ne_of_time {x : E} (h : time x ≠ 0) : x ≠ 0 := fun e => h (by rw [e]; rfl)
/-- Continuous functions off zero are fixed by their values off time zero. -/
lemma dnz {f g : E → ℂ} (hf : ContinuousOn f {0}ᶜ) (hg : ContinuousOn g {0}ᶜ) (h1 : ∀ x, 0 < time x → f x = g x) (h2 : ∀ x, time x < 0 → f x = g x) {x : E} (hx : x ≠ 0) : f x = g x := by
  rcases lt_trichotomy (time x) 0 with h | h | h
  · exact h2 x h
  · have hc : Tendsto (fun s : ℝ => x + s • te) (𝓝[>] 0) (𝓝 x) := by
      have : Continuous fun s : ℝ => x + s • te := by fun_prop
      have h3 := this.tendsto 0; simp only [zero_smul, add_zero] at h3; exact h3.mono_left nhdsWithin_le_nhds
    have ho : ({0}ᶜ : Set E) ∈ 𝓝 x := isOpen_compl_singleton.mem_nhds hx
    refine tendsto_nhds_unique ((hf.continuousAt ho).tendsto.comp hc) (((hg.continuousAt ho).tendsto.comp hc).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : (0:ℝ) < s := hs
    refine (h1 _ ?_).symm; rw [time_add', time_smul', h, time_te]; linarith
  · exact h1 x h
lemma GE_co (hν : Good ν) (hi : Inv ν) {q : E → ℂ} (hq : q ∈ P1) : ContinuousOn (GE ν q) {0}ᶜ := (GE_smooth hν hi hq).continuousOn
lemma eu_add (hν : Good ν) {Q R : E → ℂ} (h1 : Pol Q) (h2 : Pol R) {x : E} (hx : 0 < time x) : eu ν (fun P => Q P + R P) x = eu ν Q x + eu ν R x := by
  unfold eu IQ; rw [← integral_add (ez_int hν h1 (by rw [imI]; exact hx) _) (ez_int hν h2 (by rw [imI]; exact hx) _)]
  congr 1; funext P; ring
lemma eu_smul (r : ℂ) (Q : E → ℂ) (x : E) : eu ν (fun P => r * Q P) x = r * eu ν Q x := by
  unfold eu IQ; rw [← integral_const_mul]; congr 1; funext P; ring
theorem GE_add (hν : Good ν) (hi : Inv ν) {p q : E → ℂ} (hp : p ∈ P1) (hq : q ∈ P1) {x : E} (hx : x ≠ 0) : GE ν (fun P => p P + q P) x = GE ν p x + GE ν q x := by
  have hs : (fun P => p P + q P) ∈ P1 := P1.add_mem hp hq
  refine dnz (g := fun x => GE ν p x + GE ν q x) (GE_co hν hi hs) ((GE_co hν hi hp).add (GE_co hν hi hq)) (fun x h => ?_) (fun x h => ?_) hx
  · rw [GE_pos hν hi hs h, GE_pos hν hi hp h, GE_pos hν hi hq h, eu_add hν (P1_pol hp) (P1_pol hq) h]
  · rw [GE_npos hν hi hs h, GE_npos hν hi hp h, GE_npos hν hi hq h, eu_add hν (P1_pol hp).neg (P1_pol hq).neg (by rw [time_neg']; linarith)]
theorem GE_smul (hν : Good ν) (hi : Inv ν) (r : ℂ) {q : E → ℂ} (hq : q ∈ P1) {x : E} (hx : x ≠ 0) : GE ν (fun P => r * q P) x = r * GE ν q x := by
  have hs : (fun P => r * q P) ∈ P1 := P1.smul_mem hq r
  refine dnz (g := fun x => r * GE ν q x) (GE_co hν hi hs) (continuousOn_const.mul (GE_co hν hi hq)) (fun x h => ?_) (fun x h => ?_) hx
  · rw [GE_pos hν hi hs h, GE_pos hν hi hq h, eu_smul]
  · rw [GE_npos hν hi hs h, GE_npos hν hi hq h, eu_smul r fun P => q (-P)]

/-! ### Directions as polynomials -/
lemma Lv_add (v w P : E) : Lv (v + w) P = Lv v P + Lv w P := by unfold Lv; rw [time_add', spatial_add', inner_add_right]; push_cast; ring
lemma Lv_smul (r : ℝ) (v P : E) : Lv (r • v) P = r * Lv v P := by unfold Lv; rw [time_smul', spatial_smul', real_inner_smul_right]; push_cast; ring
lemma Lv_odd (v P : E) : Lv v (-P) = -Lv v P := by
  unfold Lv; have s2 : spatial (-P) = -spatial P := by ext i; rfl
  rw [s2, inner_neg_left, time_neg']; push_cast; ring
lemma Lv_neg (v P : E) : Lv (-v) P = -Lv v P := by have := Lv_smul (-1) v P; rw [neg_one_smul] at this; rw [this]; push_cast; ring
def ea (a : Axis) : E := EuclideanSpace.single a (1:ℝ)
lemma ea_sum (v : E) : ∑ a, v a • ea a = v := by
  ext b; rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single b]
  · simp [ea]
  · intro a _ h; simp [ea, h.symm]
  · intro h; exact absurd (Finset.mem_univ _) h
lemma Lv_sum (v P : E) : Lv v P = ∑ a, ((v a : ℝ) : ℂ) * Lv (ea a) P := by
  let φ : E →ₗ[ℝ] ℂ := { toFun := fun v => Lv v P, map_add' := fun v w => Lv_add v w P, map_smul' := fun r v => by rw [Lv_smul]; simp }
  have h := congrArg φ (ea_sum v); rw [map_sum] at h
  exact h.symm.trans (Finset.sum_congr rfl fun a _ => Lv_smul (v a) (ea a) P)
lemma Lv_last : (Lv (ea (Fin.last 3)) : E → ℂ) = (-1 : ℂ) • co (Fin.last 3) := by
  funext P; unfold Lv
  have h1 : time (ea (Fin.last 3)) = 1 := by change (EuclideanSpace.single (Fin.last 3) (1:ℝ) : E) (Fin.last 3) = 1; simp
  have h2 : spatial (ea (Fin.last 3)) = 0 := by ext i; change (EuclideanSpace.single (Fin.last 3) (1:ℝ) : E) i.castSucc = 0; simp; exact (Fin.castSucc_lt_last i).ne
  rw [h1, h2, inner_zero_right]; change _ = -1 * ((P (Fin.last 3) : ℝ) : ℂ); change -((P (Fin.last 3) * 1 : ℝ) : ℂ) + _ = _; push_cast; ring
lemma Lv_cast (j : Fin 3) : (Lv (ea j.castSucc) : E → ℂ) = I • co j.castSucc := by
  funext P; unfold Lv
  have h1 : time (ea j.castSucc) = 0 := by change (EuclideanSpace.single j.castSucc (1:ℝ) : E) (Fin.last 3) = 0; simp; exact (Fin.castSucc_lt_last j).ne'
  have h2 : spatial (ea j.castSucc) = EuclideanSpace.single j (1:ℝ) := by
    ext i; change (EuclideanSpace.single j.castSucc (1:ℝ) : E) i.castSucc = _; simp [Pi.single_apply]
  rw [h1, h2, EuclideanSpace.inner_single_right]; change _ = I * ((P j.castSucc : ℝ) : ℂ); change -((_ * 0 : ℝ) : ℂ) + ((1 * (P j.castSucc) : ℝ) : ℂ) * I = _; push_cast; ring
lemma Lv_ea (a : Axis) : (Lv (ea a) : E → ℂ) ∈ P1 := by
  refine Fin.lastCases ?_ (fun j => ?_) a
  · rw [Lv_last]; exact P1.smul_mem (Algebra.subset_adjoin ⟨_, rfl⟩) _
  · rw [Lv_cast]; exact P1.smul_mem (Algebra.subset_adjoin ⟨_, rfl⟩) _
lemma Lv_P1 (v : E) : (Lv v : E → ℂ) ∈ P1 := by
  have : (Lv v : E → ℂ) = ∑ a, ((v a : ℝ) : ℂ) • (Lv (ea a) : E → ℂ) := by funext P; rw [Lv_sum, Finset.sum_apply]; rfl
  rw [this]; exact P1.sum_mem fun a _ => P1.smul_mem (Lv_ea a) _
/-- A product of directions. -/
def LL : List E → P1
  | [] => 1
  | v :: vs => ⟨Lv v, Lv_P1 v⟩ * LL vs
lemma LL_cons (v vs P) : (LL (v :: vs)).1 P = Lv v P * (LL vs).1 P := rfl
lemma LL_nil (P : E) : (LL []).1 P = 1 := rfl
lemma LL_app : ∀ us ws P, (LL (us ++ ws)).1 P = (LL us).1 P * (LL ws).1 P
  | [], ws, P => by rw [List.nil_append, LL_nil, one_mul]
  | u :: us, ws, P => by rw [List.cons_append, LL_cons, LL_cons, LL_app us ws P]; ring
lemma LL_odd : ∀ us P, (LL us).1 (-P) = (-1) ^ us.length * (LL us).1 P
  | [], P => by rw [LL_nil, LL_nil]; simp
  | u :: us, P => by rw [LL_cons, LL_cons, LL_odd us P, Lv_odd, List.length_cons, pow_succ]; ring
def nn (us : List E) : ℝ := (us.map fun u => 2 * ‖u‖).prod
lemma nn_nn (us : List E) : 0 ≤ nn us := List.prod_nonneg fun a ha => by obtain ⟨u, _, rfl⟩ := List.mem_map.1 ha; positivity
lemma Lv_bd (v P : E) : ‖Lv v P‖ ≤ 2 * ‖v‖ * ‖P‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  have h1 := mul_le_mul (time_le P) (time_le v) (abs_nonneg _) (norm_nonneg P)
  have h2 := (abs_real_inner_le_norm (spatial P) (spatial v)).trans (mul_le_mul (spatial_le P) (spatial_le v) (norm_nonneg _) (norm_nonneg P))
  linarith
lemma LL_bd : ∀ us P, ‖(LL us).1 P‖ ≤ nn us * (1 + ‖P‖) ^ us.length
  | [], P => by rw [LL_nil]; simp [nn]
  | u :: us, P => by
    rw [LL_cons, norm_mul, List.length_cons, pow_succ]
    have h1 := LL_bd us P; have h2 := Lv_bd u P; have h3 := norm_nonneg P; have h4 := nn_nn us
    have h5 : 2 * ‖u‖ * ‖P‖ ≤ 2 * ‖u‖ * (1 + ‖P‖) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc _ ≤ (2 * ‖u‖ * (1 + ‖P‖)) * (nn us * (1 + ‖P‖) ^ us.length) := mul_le_mul (h2.trans h5) h1 (norm_nonneg _) (by positivity)
      _ = _ := by unfold nn; rw [List.map_cons, List.prod_cons]; ring

/-! ### Derivatives everywhere off zero -/
theorem GE_fd (hν : Good ν) (hi : Inv ν) {q : E → ℂ} (hq : q ∈ P1) (v : E) {x : E} (hx : x ≠ 0) : fderiv ℝ (GE ν q) x v = GE ν (fun P => q P * Lv v P) x := by
  have ho : IsOpen ({0}ᶜ : Set E) := isOpen_compl_singleton
  have a1 := GE_smooth hν hi hq
  have hQ := P1_pol hq
  have hqv : (fun P => q P * Lv v P) ∈ P1 := P1.mul_mem hq (Lv_P1 v)
  have hd : ∀ x : E, x ≠ 0 → HasDerivAt (fun r : ℝ => GE ν q (x + r • v)) (fderiv ℝ (GE ν q) x v) 0 := fun x hx => by
    have h1 : DifferentiableAt ℝ (GE ν q) x := (a1.differentiableOn (by simp)).differentiableAt (ho.mem_nhds hx)
    have h2 : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
    have h3 : HasFDerivAt (GE ν q) (fderiv ℝ (GE ν q) x) (x + (0:ℝ) • v) := by rw [zero_smul, add_zero]; exact h1.hasFDerivAt
    exact h3.comp_hasDerivAt (0:ℝ) h2
  have hc : ∀ x : E, Continuous fun r : ℝ => time (x + r • v) := fun x => time_cont.comp (by fun_prop)
  refine dnz (f := fun x => fderiv ℝ (GE ν q) x v) ((a1.fderiv_of_isOpen (m := ∞) ho (by simp)).clm_apply contDiffOn_const).continuousOn (GE_co hν hi hqv) (fun x hx => ?_) (fun x hx => ?_) hx
  · beta_reduce; rw [GE_pos hν hi hqv hx]
    refine (hd x (ne_of_time hx.ne')).unique ((eu_der hν hQ hx v).congr_of_eventuallyEq ?_)
    filter_upwards [(isOpen_lt continuous_const (hc x)).mem_nhds (by change 0 < time (x + (0:ℝ) • v); rw [zero_smul, add_zero]; exact hx)] with r hr
    exact GE_pos hν hi hq hr
  · beta_reduce; rw [GE_npos hν hi hqv hx]
    have hx' : 0 < time (-x) := by rw [time_neg']; linarith
    have h1 := eu_der hν hQ.neg hx' (-v)
    refine ((hd x (ne_of_time hx.ne)).unique (h1.congr_of_eventuallyEq ?_)).trans ?_
    · filter_upwards [(isOpen_lt (hc x) continuous_const).mem_nhds (by change time (x + (0:ℝ) • v) < 0; rw [zero_smul, add_zero]; exact hx)] with r hr
      rw [GE_npos hν hi hq hr]; congr 1; rw [neg_add, smul_neg]
    · congr 1; funext P; rw [Lv_odd, Lv_neg]
theorem GE_line (hν : Good ν) (hi : Inv ν) {q : E → ℂ} (hq : q ∈ P1) (v : E) (z : ℝ → E) (t : ℝ) (hz : HasDerivAt z v t) (hx : z t ≠ 0) : HasDerivAt (fun r => GE ν q (z r)) (GE ν (fun P => q P * Lv v P) (z t)) t := by
  have h1 : DifferentiableAt ℝ (GE ν q) (z t) := ((GE_smooth hν hi hq).differentiableOn (by simp)).differentiableAt (isOpen_compl_singleton.mem_nhds hx)
  rw [← GE_fd hν hi hq v hx]; exact h1.hasFDerivAt.comp_hasDerivAt t hz

/-! ### Rotations and size -/
lemma GE_one (hν : Good ν) (hi : Inv ν) {x : E} (hx : x ≠ 0) : GE ν (LL []).1 x = IQ ν (fun _ => 1) (((‖x‖ : ℝ) : ℂ) * I) 0 := by
  have e : (LL []).1 = fun _ => 1 := rfl
  have hp : Pol fun _ : E => (1:ℂ) := ⟨1, 0, measurable_const, le_rfl, fun P => by simp⟩
  refine dnz (g := fun x => IQ ν (fun _ => 1) (((‖x‖ : ℝ) : ℂ) * I) 0) (GE_co hν hi (LL []).2) ?_ (fun x h => ?_) (fun x h => ?_) hx
  · refine (IQ_diff hν hp 0).continuousOn.comp (f := fun x : E => ((‖x‖ : ℝ) : ℂ) * I) (by fun_prop) fun x hx => ?_
    show (0:ℝ) < (((‖x‖ : ℝ) : ℂ) * I).im
    rw [imI]; exact norm_pos_iff.2 hx
  · rw [GE_pos hν hi (LL []).2 h]; exact eu_rot hν hi h
  · rw [GE_npos hν hi (LL []).2 h]; beta_reduce; rw [← norm_neg x]; exact eu_rot hν hi (by rw [time_neg']; linarith)
theorem GE_rot (hν : Good ν) (hi : Inv ν) (R : E ≃ₗᵢ[ℝ] E) : ∀ vs {x : E}, x ≠ 0 → GE ν (LL vs).1 (R x) = GE ν (LL (vs.map R.symm)).1 x
  | [], x, hx => by
    have : R x ≠ 0 := fun h => hx (by simpa using h)
    rw [List.map_nil, GE_one hν hi this, GE_one hν hi hx, R.norm_map]
  | v :: vs, x, hx => by
    have hR : R x ≠ 0 := fun h => hx (by simpa using h)
    have e : ∀ v vs, (LL (v :: vs)).1 = fun P => (LL vs).1 P * Lv v P := fun v vs => by funext P; rw [LL_cons, mul_comm]
    have hl : ∀ y w : E, HasDerivAt (fun r : ℝ => y + r • w) w 0 := fun y w => by simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add y
    have h1 := GE_line hν hi (LL vs).2 v (fun r => R x + r • v) 0 (hl _ _) (by simpa using hR)
    have h2 := GE_line hν hi (LL (vs.map R.symm)).2 (R.symm v) (fun r => x + r • R.symm v) 0 (hl _ _) (by simpa using hx)
    simp only [zero_smul, add_zero] at h1 h2
    rw [List.map_cons, e, e]
    refine h1.unique (h2.congr_of_eventuallyEq ?_)
    have hc : Continuous fun r : ℝ => x + r • R.symm v := by fun_prop
    filter_upwards [(isOpen_compl_singleton.preimage hc).mem_nhds (by simpa using hx : (0:ℝ) ∈ (fun r : ℝ => x + r • R.symm v) ⁻¹' {0}ᶜ)] with r hr
    rw [← GE_rot hν hi R vs hr]; congr 1; rw [map_add, map_smul, R.apply_symm_apply]
/-- Moments of the measure with a decaying exponential. -/
def JJ (ν : Measure E) (e : ℕ) (t : ℝ) : ℝ := ∫ P, (1 + ‖P‖) ^ e * Real.exp (-t * time P) ∂ν
lemma JJ_int (hν : Good ν) (e : ℕ) {t : ℝ} (ht : 0 < t) : Integrable (fun P => (1 + ‖P‖) ^ e * Real.exp (-t * time P)) ν := by
  have h : Pol fun P : E => (((1 + ‖P‖) ^ e : ℝ) : ℂ) := ⟨1, e, by fun_prop, le_rfl, fun P => by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), one_mul]⟩
  refine (pol_int hν h ht).congr (Eventually.of_forall fun P => ?_)
  beta_reduce; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
lemma JJ_nn (e : ℕ) (t : ℝ) : 0 ≤ JJ ν e t := integral_nonneg fun P => by positivity
lemma JJ_anti (hν : Good ν) (e : ℕ) {s t : ℝ} (hs : 0 < s) (h : s ≤ t) : JJ ν e t ≤ JJ ν e s := by
  refine integral_mono_ae (JJ_int hν e (hs.trans_le h)) (JJ_int hν e hs) ?_
  filter_upwards [hν.cone] with P hP
  have := cone_time hP
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (by positivity)
theorem GE_bd (hν : Good ν) (hi : Inv ν) (vs : List E) {x : E} (hx : x ≠ 0) : ‖GE ν (LL vs).1 x‖ ≤ nn vs * JJ ν vs.length ‖x‖ := by
  have hρ : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hte : ‖te‖ = 1 := by
    have := norm_split te; rw [time_te, spatial_te, norm_zero] at this
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by linarith)
  let w : E := ‖x‖ • te
  have hw : ‖w‖ = ‖x‖ := by rw [norm_smul, norm_norm, hte, mul_one]
  have hwt : time w = ‖x‖ := by rw [time_smul', time_te, mul_one]
  let R : E ≃ₗᵢ[ℝ] E := (Submodule.span ℝ {w - x})ᗮ.reflection
  have hR : R w = x := Submodule.reflection_sub hw
  have hw0 : 0 < time w := by rw [hwt]; exact hρ
  have hn : nn (vs.map R.symm) = nn vs := by unfold nn; rw [List.map_map]; congr 1; exact List.map_congr_left fun v _ => by simp only [Function.comp_apply]; rw [R.symm.norm_map]
  have h1 := GE_rot hν hi R vs (x := w) (ne_of_time hw0.ne')
  rw [hR] at h1
  rw [h1, GE_pos hν hi (LL _).2 hw0]
  refine (IQ_bd hν _ _).trans ?_
  rw [imI, hwt, ← hn, JJ, ← integral_const_mul]
  refine integral_mono (pol_int hν (P1_pol (LL _).2) hρ) ((JJ_int hν _ hρ).const_mul _) fun P => ?_
  have := LL_bd (vs.map R.symm) P; rw [List.length_map] at this
  beta_reduce; rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
/-- The measure has the short-distance size of a field of dimension four. -/
def Sd (ν : Measure E) : Prop := ∃ K, 0 ≤ K ∧ ∀ t, 0 < t → t ≤ 1 → ∫ P, Real.exp (-t * time P) ∂ν ≤ K * (t⁻¹) ^ 8
lemma JJ_small (hν : Good ν) (h : Sd ν) (e : ℕ) : ∃ K, 0 ≤ K ∧ ∀ t, 0 < t → t ≤ 1 → JJ ν e t ≤ K * (t⁻¹) ^ (8 + e) := by
  obtain ⟨K, hK, h⟩ := h
  refine ⟨2 ^ e * ((e.factorial : ℝ) * 2 ^ e * Real.exp 1) * (K * 2 ^ 8), by positivity, fun t h0 h1 => ?_⟩
  have h2 := h (t/2) (by linarith) (by linarith)
  have hi1 : Integrable (fun P => Real.exp (-(t/2) * time P)) ν := by have := JJ_int hν 0 (t := t/2) (by linarith); simpa using this
  have h3 : JJ ν e t ≤ ∫ P, (2 ^ e * ((e.factorial : ℝ) * 2 ^ e * Real.exp 1) * (t⁻¹) ^ e) * Real.exp (-(t/2) * time P) ∂ν := by
    refine integral_mono_ae (JJ_int hν e h0) (hi1.const_mul _) ?_
    filter_upwards [hν.cone] with P hP
    have ht := cone_time hP
    have a1 : (1 + ‖P‖) ^ e ≤ 2 ^ e * (1 + time P) ^ e := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (cone_two hP) e
    have a2 := Real.pow_div_factorial_le_exp (t/2 * (1 + time P)) (by positivity) e
    rw [div_le_iff₀ (by positivity), mul_pow] at a2
    have a3 : Real.exp (t/2 * (1 + time P)) ≤ Real.exp 1 * Real.exp (t/2 * time P) := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
    have a4 : (1 + time P) ^ e ≤ (e.factorial : ℝ) * 2 ^ e * Real.exp 1 * (t⁻¹) ^ e * Real.exp (t/2 * time P) := by
      have a5 : (1 + time P) ^ e = (2 ^ e * (t⁻¹) ^ e) * ((t/2) ^ e * (1 + time P) ^ e) := by
        rw [← mul_pow, ← mul_pow, ← mul_pow]; congr 1; field_simp
      rw [a5]
      calc _ ≤ (2 ^ e * (t⁻¹) ^ e) * (Real.exp 1 * Real.exp (t/2 * time P) * (e.factorial : ℝ)) := mul_le_mul_of_nonneg_left (a2.trans (mul_le_mul_of_nonneg_right a3 (by positivity))) (by positivity)
        _ = _ := by ring
    have a6 : Real.exp (-t * time P) = Real.exp (-(t/2) * time P) * Real.exp (-(t/2) * time P) := by rw [← Real.exp_add]; congr 1; ring
    have a7 : Real.exp (t/2 * time P) * Real.exp (-(t/2) * time P) = 1 := by rw [← Real.exp_add]; simp
    beta_reduce
    calc _ ≤ (2 ^ e * ((e.factorial : ℝ) * 2 ^ e * Real.exp 1 * (t⁻¹) ^ e * Real.exp (t/2 * time P))) * (Real.exp (-(t/2) * time P) * Real.exp (-(t/2) * time P)) := by
          rw [a6]; exact mul_le_mul_of_nonneg_right (a1.trans (mul_le_mul_of_nonneg_left a4 (by positivity))) (by positivity)
      _ = 2 ^ e * ((e.factorial : ℝ) * 2 ^ e * Real.exp 1) * (t⁻¹) ^ e * (Real.exp (t/2 * time P) * Real.exp (-(t/2) * time P)) * Real.exp (-(t/2) * time P) := by ring
      _ = _ := by rw [a7]; ring
  rw [integral_const_mul] at h3
  refine h3.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_))
  have : (t/2)⁻¹ = 2 * t⁻¹ := by field_simp
  rw [this, mul_pow, pow_add]; ring
/-- The size from the logarithmic law. -/
lemma Sd_of_lim (hν : Good ν) {A : ℝ} (h : Tendsto (fun r : ℝ => r ^ 8 * (Real.log r⁻¹) ^ 2 * ∫ P, Real.exp (-r * time P) ∂ν) (𝓝[>] 0) (𝓝 A)) : Sd ν := by
  have h1 := h.eventually_lt_const (lt_add_one A)
  obtain ⟨s, hs, h2⟩ := (mem_nhdsGT_iff_exists_Ioc_subset (a := (0:ℝ))).1 h1
  have hs0 : (0:ℝ) < s := hs
  have e0 : ∀ t, (∫ P, Real.exp (-t * time P) ∂ν) = JJ ν 0 t := fun t => by simp [JJ]
  let b := min s (Real.exp (-1))
  have hb : 0 < b := lt_min hs0 (Real.exp_pos _)
  refine ⟨max (A+1) 0 + JJ ν 0 b, add_nonneg (le_max_right _ _) (JJ_nn _ _), fun t h0 h3 => ?_⟩
  have hp : 0 < (t⁻¹) ^ 8 := by positivity
  rw [e0]
  rcases le_total t b with h4 | h4
  · have h5 : t ^ 8 * (Real.log t⁻¹) ^ 2 * ∫ P, Real.exp (-t * time P) ∂ν < A + 1 := h2 ⟨h0, h4.trans (min_le_left _ _)⟩
    rw [e0] at h5
    have h6 : 1 ≤ Real.log t⁻¹ := by
      rw [Real.log_inv]; have := Real.log_le_log h0 (h4.trans (min_le_right _ _)); rw [Real.log_exp] at this; linarith
    have h7 : 1 ≤ (Real.log t⁻¹) ^ 2 := one_le_pow₀ h6
    have h8 : t ^ 8 * JJ ν 0 t ≤ max (A+1) 0 := by
      have := mul_le_mul_of_nonneg_left h7 (mul_nonneg (pow_nonneg h0.le 8) (JJ_nn (ν := ν) 0 t))
      have h9 := le_max_left (A+1) 0; nlinarith
    have h10 : JJ ν 0 t = (t ^ 8 * JJ ν 0 t) * (t⁻¹) ^ 8 := by rw [inv_pow]; field_simp
    rw [h10]; exact mul_le_mul_of_nonneg_right (h8.trans (le_add_of_nonneg_right (JJ_nn _ _))) hp.le
  · have h5 := JJ_anti hν 0 hb h4
    have h6 : 1 ≤ (t⁻¹) ^ 8 := one_le_pow₀ ((one_le_inv₀ h0).2 h3)
    have h7 := JJ_nn (ν := ν) 0 b; have h8 := le_max_right (A+1) (0:ℝ)
    nlinarith
end OMA.YMFree
end
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
/-! Correlations depend on a label only through its kernel; labels as sums of products of directions, with their degree. -/
namespace OMA.YMFree
section WD
variable {ι : Type}
/-- A function of lists of legs that is linear in each leg at the vertex `i`. -/
def Sl (i : ι) (H : List (Leg ι) → ℂ) : Prop := ∀ A B, ∃ l : P1 →ₗ[ℂ] ℂ, ∀ q, H (A ++ (i, q) :: B) = l q
lemma wd (i : ι) {H : List (Leg ι) → ℂ} (hH : Sl i H) : ∀ (m : ℕ) (A : List (Leg ι)) {T : Type} (s : Finset T) (c : T → ℂ) (t : T → Fin m → P1),
    (∀ z : Fin m → E, ∑ r ∈ s, c r * ∏ k, (t r k).1 (z k) = 0) → ∑ r ∈ s, c r * H (A ++ vt i ⟨m, t r⟩) = 0
  | 0, A, T, s, c, t, h => by
    have h1 := h Fin.elim0
    have e : ∀ r, vt i ⟨0, t r⟩ = [] := fun r => by simp [vt]
    simp only [e, ← Finset.sum_mul]; simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h1; rw [h1, zero_mul]
  | m+1, A, T, s, c, t, h => by
    classical
    let b := Module.Basis.ofVectorSpace ℂ P1
    let F := s.biUnion fun r => (b.repr (t r 0)).support
    have hs : ∀ r, vt i ⟨m+1, t r⟩ = (i, t r 0) :: vt i ⟨m, fun k => t r k.succ⟩ := fun r => by unfold vt; exact List.ofFn_succ
    have e1 : ∀ r ∈ s, H (A ++ vt i ⟨m+1, t r⟩) = ∑ k ∈ F, b.repr (t r 0) k * H ((A ++ [(i, b k)]) ++ vt i ⟨m, fun k => t r k.succ⟩) := fun r hr => by
      obtain ⟨l, hl⟩ := hH A (vt i ⟨m, fun k => t r k.succ⟩)
      have e2 : t r 0 = ∑ k ∈ F, b.repr (t r 0) k • b k := by
        have h1 := b.linearCombination_repr (t r 0)
        rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun r => (b.repr (t r 0)).support) hr) (fun k a => a • b k) fun k _ => zero_smul ℂ _] at h1
        exact h1.symm
      rw [hs, hl]; conv_lhs => rw [e2]
      rw [map_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, List.append_assoc, List.singleton_append, hl]; rfl
    rw [Finset.sum_congr rfl fun r hr => by rw [e1 r hr, Finset.mul_sum], Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    have h2 := wd i hH m (A ++ [(i, b k)]) s (fun r => c r * b.repr (t r 0) k) (fun r k => t r k.succ) fun z => by
      have h3 : ∑ r ∈ s, (c r * ∏ k, (t r (Fin.succ k)).1 (z k)) • t r 0 = 0 := by
        refine Subtype.ext (funext fun z0 => ?_)
        have h4 := h (Fin.cons z0 z)
        have h5 : (∑ r ∈ s, (c r * ∏ k, (t r (Fin.succ k)).1 (z k)) • t r 0 : P1).1 z0 = ∑ r ∈ s, (c r * ∏ k, (t r (Fin.succ k)).1 (z k)) * (t r 0).1 z0 := by
          have := map_sum ((LinearMap.proj z0 : (E → ℂ) →ₗ[ℂ] ℂ) ∘ₗ P1.val.toLinearMap) (fun r => (c r * ∏ k, (t r (Fin.succ k)).1 (z k)) • t r 0) s
          exact this
        rw [h5]; refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) h4
        rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; ring
      have h6 := congrArg (fun q => b.repr q k) h3
      simp only [map_sum, map_smul, map_zero, Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h6
      rw [← h6]; exact Finset.sum_congr rfl fun r _ => by ring
    rw [← h2]; exact Finset.sum_congr rfl fun r _ => by ring
def Lc (m : ℕ) : ((Fin m → P1) →₀ ℂ) →ₗ[ℂ] Kp m := Finsupp.linearCombination ℂ fun t => tk ⟨m, t⟩
lemma Lc_surj (m : ℕ) : Function.Surjective (Lc m) := by
  have key : ∀ p : Ker m, p ∈ Kp m → ∃ hp : p ∈ Kp m, (⟨p, hp⟩ : Kp m) ∈ LinearMap.range (Lc m) := fun p hp => by
    induction hp using Submodule.span_induction with
    | mem p h =>
      obtain ⟨q, hq, rfl⟩ := h
      exact ⟨(tk ⟨m, fun i => ⟨q i, hq i⟩⟩).2, Finsupp.single (fun i => ⟨q i, hq i⟩) 1, by unfold Lc; rw [Finsupp.linearCombination_single, one_smul]; rfl⟩
    | zero => exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
    | add p q _ _ h1 h2 => obtain ⟨a, h1⟩ := h1; obtain ⟨b, h2⟩ := h2; exact ⟨Submodule.add_mem _ a b, Submodule.add_mem _ h1 h2⟩
    | smul c p _ h => obtain ⟨a, h⟩ := h; exact ⟨Submodule.smul_mem _ c a, Submodule.smul_mem _ c h⟩
  exact fun p => (key p.1 p.2).choose_spec
/-- **A multilinear function of products is a linear function of the kernel.** -/
theorem factor (i : ι) {H : List (Leg ι) → ℂ} (hH : Sl i H) : ∃ Ψ : Kb →ₗ[ℂ] ℂ, ∀ t : Tm, Ψ (DFinsupp.single t.1 (tk t)) = H (vt i t) := by
  choose S hS using fun m => LinearMap.exists_rightInverse_of_surjective (Lc m) (LinearMap.range_eq_top.2 (Lc_surj m))
  let G := fun m => (Finsupp.linearCombination ℂ fun t : Fin m → P1 => H (vt i ⟨m, t⟩) : ((Fin m → P1) →₀ ℂ) →ₗ[ℂ] ℂ)
  have hG : ∀ m x, Lc m x = 0 → G m x = 0 := fun m x hx => by
    have h := wd i hH m [] x.support (fun t => x t) (fun t => t) fun z => by
      have h1 := congrFun (congrArg Subtype.val hx) z
      have h2 := map_sum ((LinearMap.proj z : (Ker m) →ₗ[ℂ] ℂ) ∘ₗ (Kp m).subtype) (fun t => x t • tk ⟨m, t⟩) x.support
      exact h2.symm.trans h1
    exact h
  refine ⟨DFinsupp.lsum ℕ fun m => G m ∘ₗ S m, fun t => ?_⟩
  obtain ⟨m, t⟩ := t
  rw [DFinsupp.lsum_single]
  have h1 : Lc m (S m (tk ⟨m, t⟩) - Finsupp.single t 1) = 0 := by
    rw [map_sub, show Lc m (S m (tk ⟨m, t⟩)) = tk ⟨m, t⟩ from LinearMap.congr_fun (hS m) _]
    unfold Lc; rw [Finsupp.linearCombination_single, one_smul, sub_self]
  have h2 := hG m _ h1
  rw [map_sub, sub_eq_zero] at h2
  refine (show (G m ∘ₗ S m) (tk ⟨m, t⟩) = _ from h2).trans ?_
  simp only [G]; rw [Finsupp.linearCombination_single, one_smul]
/-- Linear functions of the kernel evaluated through the chosen products. -/
lemma rep_fun (Ψ : Kb →ₗ[ℂ] ℂ) (l : Lb) : ((rep l).map fun r => r.1 * Ψ (DFinsupp.single r.2.1 (tk r.2))).sum = Ψ (inK l) := by
  have h2 : ∀ s : Tm →₀ ℂ, Ψ (Rk s) = s.sum fun t r => r • Ψ (DFinsupp.single t.1 (tk t)) := fun s => by
    unfold Rk; rw [Finsupp.lsum_apply, Finsupp.sum, map_sum]; refine Finset.sum_congr rfl fun t _ => ?_
    exact map_smul Ψ _ _
  have h3 := h2 (sec (inK l)); rw [sec_spec] at h3; rw [h3]
  exact rep_sum l fun t => Ψ (DFinsupp.single t.1 (tk t))
end WD

/-! ### Products of directions -/
abbrev Gt := (m : ℕ) × (Fin m → List E)
abbrev gq (t : Gt) : Fin t.1 → P1 := fun i => LL (t.2 i)
abbrev gt (t : Gt) : Tm := ⟨t.1, gq t⟩
def dgt (t : Gt) : ℕ := 4 * t.1 + ∑ i, (t.2 i).length
def GS (d : ℕ) : Submodule ℂ Kb := Submodule.span ℂ {k | ∃ t : Gt, dgt t ≤ d ∧ k = DFinsupp.single t.1 (tk (gt t))}
lemma LL_rep (v : E) (P : E) : ∀ n, (LL (List.replicate n v)).1 P = Lv v P ^ n
  | 0 => by simp [LL_nil]
  | n+1 => by rw [List.replicate_succ, LL_cons, LL_rep v P n, pow_succ]; ring
lemma LL_flat (P : E) (F : Axis → List E) : ∀ L : List Axis, (LL (L.flatMap F)).1 P = (L.map fun a => (LL (F a)).1 P).prod
  | [] => rfl
  | a :: L => by rw [List.flatMap_cons, LL_app, LL_flat P F L, List.map_cons, List.prod_cons]
lemma mono_GS {m : ℕ} (α : Fin m × Axis → ℕ) {d : ℕ} (h : 4 * m + ∑ i, α i ≤ d) : ∃ hp : mono α ∈ Kp m, (DFinsupp.single m ⟨mono α, hp⟩ : Kb) ∈ GS d := by
  choose v κ hv using co_Lv
  let t : Gt := ⟨m, fun i => (Finset.univ : Finset Axis).toList.flatMap fun a => List.replicate (α (i, a)) (v a)⟩
  have h1 : mono α = (∏ j : Fin m × Axis, κ j.2 ^ α j) • (tk (gt t)).1 := by
    funext z
    change ∏ j, co j.2 (z j.1) ^ α j = (∏ j : Fin m × Axis, κ j.2 ^ α j) * ∏ i, (LL (t.2 i)).1 (z i)
    have h2 : ∀ i, (LL ((Finset.univ : Finset Axis).toList.flatMap fun a => List.replicate (α (i, a)) (v a))).1 (z i) = ∏ a, Lv (v a) (z i) ^ α (i, a) := fun i => by
      rw [LL_flat]; simp only [LL_rep]; exact Finset.prod_map_toList _ _
    have h5 : ∏ i, (LL (t.2 i)).1 (z i) = ∏ i, ∏ a, Lv (v a) (z i) ^ α (i, a) := Finset.prod_congr rfl fun i _ => h2 i
    rw [h5, ← Fintype.prod_prod_type' fun i a => Lv (v a) (z i) ^ α (i, a), ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by rw [hv, mul_pow]
  have h3 : dgt t ≤ d := by
    refine le_trans (le_of_eq ?_) h
    change 4 * m + ∑ i, _ = _; congr 1; rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ((Finset.univ : Finset Axis).toList.flatMap fun a => List.replicate (α (i, a)) (v a)).length = _
    rw [List.length_flatMap]; simp only [List.length_replicate]; exact Finset.sum_map_toList _ _
  have hp : mono α ∈ Kp m := by rw [h1]; exact Submodule.smul_mem _ _ (tk (gt t)).2
  refine ⟨hp, ?_⟩
  have h4 : (DFinsupp.single m ⟨mono α, hp⟩ : Kb) = (∏ j : Fin m × Axis, κ j.2 ^ α j) • DFinsupp.single m (tk (gt t)) := by
    have key : ∀ (c : ℂ) (q : Kp m), mono α = c • q.1 → (DFinsupp.single m ⟨mono α, hp⟩ : Kb) = c • DFinsupp.single m q := fun c q h => by
      rw [← DFinsupp.single_smul]; congr 1; exact Subtype.ext h
    exact key _ (tk (gt t)) h1
  rw [h4]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, h3, rfl⟩)
lemma Kd_GS {m e d : ℕ} (h : 4 * m + e ≤ d) {p : Ker m} (hp : p ∈ Kd m e) : ∃ hp : p ∈ Kp m, (DFinsupp.single m ⟨p, hp⟩ : Kb) ∈ GS d := by
  induction hp using Submodule.span_induction with
  | mem p hq => obtain ⟨α, hα, rfl⟩ := hq; exact mono_GS α (le_trans (Nat.add_le_add_left hα _) h)
  | zero => exact ⟨Submodule.zero_mem _, by have : (DFinsupp.single m ⟨0, Submodule.zero_mem _⟩ : Kb) = 0 := DFinsupp.single_zero m
                                            rw [this]; exact Submodule.zero_mem _⟩
  | add p q _ _ h1 h2 =>
    obtain ⟨a, h1⟩ := h1; obtain ⟨b, h2⟩ := h2
    refine ⟨Submodule.add_mem _ a b, ?_⟩
    have : (DFinsupp.single m ⟨p + q, Submodule.add_mem _ a b⟩ : Kb) = DFinsupp.single m ⟨p, a⟩ + DFinsupp.single m ⟨q, b⟩ := by rw [← DFinsupp.single_add]; rfl
    rw [this]; exact Submodule.add_mem _ h1 h2
  | smul c p _ h =>
    obtain ⟨a, h⟩ := h
    refine ⟨Submodule.smul_mem _ c a, ?_⟩
    have : (DFinsupp.single m ⟨c • p, Submodule.smul_mem _ c a⟩ : Kb) = c • DFinsupp.single m ⟨p, a⟩ := by rw [← DFinsupp.single_smul]; rfl
    rw [this]; exact Submodule.smul_mem _ c h
lemma inK_GS {l : Lb} {d : ℕ} (h : l ∈ Fl d) : inK l ∈ GS d := by
  classical
  rw [← DFinsupp.sum_single (f := inK l)]
  refine Submodule.sum_mem _ fun m _ => ?_
  have h1 := h m; unfold Kw at h1
  have e : inK l m = ⟨(l m).1, (l m).2.1⟩ := rfl
  split_ifs at h1 with hm
  · obtain ⟨_, h2⟩ := Kd_GS (d := d) (by omega) h1; rw [e]; exact h2
  · have : inK l m = 0 := by rw [e]; exact Subtype.ext ((Submodule.mem_bot ℂ).1 h1)
    beta_reduce; rw [this, DFinsupp.single_zero]; exact Submodule.zero_mem _
/-- **Every label of dimension `d` is a finite sum of products of directions of dimension at most `d`.** -/
theorem good_rep {l : Lb} {d : ℕ} (h : l ∈ Fl d) : ∃ R : List (ℂ × Gt), (∀ r ∈ R, dgt r.2 ≤ d) ∧ inK l = (R.map fun r => r.1 • (DFinsupp.single r.2.1 (tk (gt r.2)) : Kb)).sum := by
  have key : ∀ k ∈ GS d, ∃ R : List (ℂ × Gt), (∀ r ∈ R, dgt r.2 ≤ d) ∧ k = (R.map fun r => r.1 • (DFinsupp.single r.2.1 (tk (gt r.2)) : Kb)).sum := fun k hk => by
    induction hk using Submodule.span_induction with
    | mem k h => obtain ⟨t, ht, rfl⟩ := h; exact ⟨[(1, t)], fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact ht, by simp [gt]⟩
    | zero => exact ⟨[], fun r hr => (by cases hr), rfl⟩
    | add p q _ _ h1 h2 =>
      obtain ⟨R, a, h1⟩ := h1; obtain ⟨R', b, h2⟩ := h2
      exact ⟨R ++ R', fun r hr => (List.mem_append.1 hr).elim (a r) (b r), by rw [List.map_append, List.sum_append, ← h1, ← h2]⟩
    | smul c p _ h =>
      obtain ⟨R, a, h⟩ := h
      refine ⟨R.map fun r => (c * r.1, r.2), fun r hr => by obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr; exact a s hs, ?_⟩
      rw [h, List.smul_sum, List.map_map, List.map_map]; congr 1; exact List.map_congr_left fun r _ => (mul_smul c r.1 _).symm
  exact key _ (inK_GS h)

/-! ### The symmetric label of a product -/
def tkm (m : ℕ) (q : Fin m → P1) : Kp m := tk ⟨m, q⟩
def slab (t : Gt) : Lb := DFinsupp.single t.1 ⟨((t.1.factorial : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin t.1), (tkm t.1 (gq t ∘ σ)).1,
  Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ _ => (tkm t.1 (gq t ∘ σ)).2), fun τ z => by
    rw [Pi.smul_apply, Pi.smul_apply, Finset.sum_apply, Finset.sum_apply]; congr 1
    refine Fintype.sum_equiv (Equiv.mulRight τ⁻¹) _ _ fun σ => ?_
    change ∏ i, (gq t (σ i)).1 (z (τ i)) = ∏ i, (gq t ((σ * τ⁻¹) i)).1 (z i)
    refine Fintype.prod_equiv τ _ _ fun i => ?_
    have e : τ⁻¹ (τ i) = i := τ.symm_apply_apply i
    rw [Equiv.Perm.mul_apply, e]⟩
lemma Lv_Kd {m : ℕ} (i : Fin m) (v : E) : (fun z => Lv v (z i) : Ker m) ∈ Kd m 1 := by
  have h : ∀ a, (fun z => Lv (ea a) (z i) : Ker m) ∈ Kd m 1 := fun a => by
    refine Fin.lastCases ?_ (fun j => ?_) a
    · have : (fun z => Lv (ea (Fin.last 3)) (z i) : Ker m) = (-1:ℂ) • fun z => co (Fin.last 3) (z i) := by funext z; exact congrFun Lv_last (z i)
      rw [this]; exact Submodule.smul_mem _ _ (Kd_co i _)
    · have : (fun z => Lv (ea j.castSucc) (z i) : Ker m) = Complex.I • fun z => co j.castSucc (z i) := by funext z; exact congrFun (Lv_cast j) (z i)
      rw [this]; exact Submodule.smul_mem _ _ (Kd_co i _)
  have : (fun z => Lv v (z i) : Ker m) = ∑ a, ((v a : ℝ) : ℂ) • (fun z => Lv (ea a) (z i) : Ker m) := by funext z; rw [Lv_sum, Finset.sum_apply]; rfl
  rw [this]; exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (h a)
lemma LL_Kd {m : ℕ} (i : Fin m) : ∀ us, (fun z => (LL us).1 (z i) : Ker m) ∈ Kd m us.length
  | [] => Kd_one
  | u :: us => by have := Kd_mul (Lv_Kd i u) (LL_Kd i us); rw [add_comm] at this; exact this
lemma tk_Kd (t : Gt) (σ : Equiv.Perm (Fin t.1)) : (tkm t.1 (gq t ∘ σ)).1 ∈ Kd t.1 (∑ i, (t.2 i).length) := by
  classical
  have key : ∀ s : Finset (Fin t.1), (fun z => ∏ i ∈ s, (LL (t.2 (σ i))).1 (z i) : Ker t.1) ∈ Kd t.1 (∑ i ∈ s, (t.2 (σ i)).length) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using Kd_one
    | insert i s hi ih =>
      have := Kd_mul (LL_Kd i (t.2 (σ i))) ih
      rw [Finset.sum_insert hi]; convert this using 1; funext z; exact Finset.prod_insert hi
  have h := key Finset.univ
  rw [Equiv.sum_comp σ fun i => (t.2 i).length] at h; exact h
theorem slab_Fl {t : Gt} {d : ℕ} (h : dgt t ≤ d) : slab t ∈ Fl d := by
  unfold dgt at h
  refine single_Fl _ ?_
  unfold Kw; rw [if_pos (by omega)]
  exact Kd_mono (by omega) (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ _ => tk_Kd t σ))
lemma slab_inK (t : Gt) : inK (slab t) = ((t.1.factorial : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin t.1), (DFinsupp.single t.1 (tkm t.1 (gq t ∘ σ)) : Kb) := by
  have h : ∀ (s : Finset (Equiv.Perm (Fin t.1))), ∑ σ ∈ s, (DFinsupp.single t.1 (tkm t.1 (gq t ∘ σ)) : Kb) = DFinsupp.single t.1 (∑ σ ∈ s, tkm t.1 (gq t ∘ σ)) := fun s =>
    (map_sum (DFinsupp.singleAddHom (fun m => Kp m) t.1) _ s).symm
  rw [h, ← DFinsupp.single_smul]; unfold slab
  refine (DFinsupp.mapRange_single (hf := fun m => rfl)).trans ?_
  congr 1; refine Subtype.ext ?_
  change _ • _ = _ • _; congr 1
  exact (map_sum (Kp t.1).subtype (fun σ : Equiv.Perm (Fin t.1) => tkm t.1 (gq t ∘ σ)) Finset.univ).symm
/-- A function of legs that ignores their order takes the value of the product on its symmetric label. -/
theorem slab_fun {ι : Type} (i : ι) {H : List (Leg ι) → ℂ} (hp : ∀ L L', L.Perm L' → H L = H L') {Ψ : Kb →ₗ[ℂ] ℂ} (h : ∀ t : Tm, Ψ (DFinsupp.single t.1 (tk t)) = H (vt i t)) (t : Gt) :
    Ψ (inK (slab t)) = H (vt i (gt t)) := by
  have h1 : ∀ σ : Equiv.Perm (Fin t.1), Ψ (DFinsupp.single t.1 (tkm t.1 (gq t ∘ σ))) = H (vt i (gt t)) := fun σ => by
    refine (h ⟨t.1, gq t ∘ σ⟩).trans ?_; exact hp _ _ (Equiv.Perm.ofFn_comp_perm σ fun k => (i, gq t k))
  rw [slab_inK, map_smul, map_sum, Finset.sum_congr rfl fun σ _ => h1 σ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast t.1.factorial_ne_zero), one_mul]
end OMA.YMFree
end
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
/-! The expansion for correlations over a general set of points. -/
namespace OMA.YMFree
variable {ν : Measure E}
open Classical in
/-- The pair function for points indexed by any type. -/
def gG {ι : Type} (ν : Measure E) (X : ι → E) (a b : Leg ι) : ℂ := if a.1 = b.1 then 0 else GE ν (Qp a.2 b.2) (X b.1 - X a.1)
section Gen
variable {ι : Type} (X : ι → E)
lemma gG_symm (a b : Leg ι) : gG ν X a b = gG ν X b a := by
  unfold gG; by_cases h : a.1 = b.1
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg fun h' => h h'.symm, Qp_swap b.2 a.2, ← GE_neg, neg_sub]
lemma lin_list {β : Type} (J : List β) (F : β → P1 → ℂ) (h : ∀ j ∈ J, ∃ l : P1 →ₗ[ℂ] ℂ, ∀ q, F j q = l q) : ∃ l : P1 →ₗ[ℂ] ℂ, ∀ q, (J.map fun j => F j q).sum = l q := by
  induction J with
  | nil => exact ⟨0, fun q => rfl⟩
  | cons j J ih =>
    obtain ⟨l, hl⟩ := h j List.mem_cons_self
    obtain ⟨l', hl'⟩ := ih fun k hk => h k (List.mem_cons_of_mem _ hk)
    exact ⟨l + l', fun q => by simp only [List.map_cons, List.sum_cons]; rw [hl, hl']; rfl⟩
variable {X}
lemma gG_lin (hν : Good ν) (hi : Inv ν) (hX : Function.Injective X) (i : ι) (b : Leg ι) : ∃ l : P1 →ₗ[ℂ] ℂ, ∀ q, gG ν X (i, q) b = l q := by
  by_cases h : i = b.1
  · exact ⟨0, fun q => by unfold gG; rw [if_pos h]; rfl⟩
  · have hz : X b.1 - X i ≠ 0 := fun h' => h (hX (sub_eq_zero.1 h')).symm
    refine ⟨{ toFun := fun q => GE ν (Qp q b.2) (X b.1 - X i), map_add' := fun p q => ?_, map_smul' := fun c q => ?_ }, fun q => by unfold gG; rw [if_neg h]; rfl⟩
    · rw [← GE_add hν hi (Qp_P1 _ _) (Qp_P1 _ _) hz]; congr 1; funext P; unfold Qp; change (p.1 (-P) + q.1 (-P)) * _ = _; ring
    · rw [RingHom.id_apply, smul_eq_mul, ← GE_smul hν hi c (Qp_P1 _ _) hz]; congr 1; funext P; unfold Qp; change (c * q.1 (-P)) * _ = _; ring
lemma Haf_Sl (hν : Good ν) (hi : Inv ν) (hX : Function.Injective X) (i : ι) : Sl i (Haf (gG ν X)) := fun A B => by
  obtain ⟨l, hl⟩ := lin_list (pick (A ++ B)) (fun t q => gG ν X (i, q) t.1 * Haf (gG ν X) t.2) fun t _ => by
    obtain ⟨l, hl⟩ := gG_lin hν hi hX i t.1
    exact ⟨(Haf (gG ν X) t.2) • l, fun q => by rw [hl]; exact mul_comm _ _⟩
  exact ⟨l, fun q => by rw [Haf_perm _ (gG_symm X) List.perm_middle, Haf_cons]; exact hl q⟩
/-- A correlation is a linear function of the kernel of its first label. -/
theorem corA_head (hν : Good ν) (hi : Inv ν) (hX : Function.Injective X) (i : ι) (vs : List (ι × Lb)) (L : List (Leg ι)) :
    ∃ Ψ : Kb →ₗ[ℂ] ℂ, (∀ t : Tm, Ψ (DFinsupp.single t.1 (tk t)) = corA (gG ν X) vs (L ++ vt i t)) ∧ ∀ l, corA (gG ν X) ((i, l) :: vs) L = Ψ (inK l) := by
  obtain ⟨Ψ, h⟩ := factor i (H := fun Y => corA (gG ν X) vs (L ++ Y)) fun A B => by
    refine lin_list (Jl vs) (fun j q => j.1 * Haf (gG ν X) ((L ++ (A ++ (i, q) :: B)) ++ j.2)) fun j _ => ?_
    obtain ⟨l, hl⟩ := Haf_Sl hν hi hX i (L ++ A) (B ++ j.2)
    refine ⟨j.1 • l, fun q => ?_⟩
    have := hl q; simp only [List.append_assoc, List.cons_append] at this ⊢; rw [this]; rfl
  refine ⟨Ψ, h, fun l => ?_⟩
  rw [corA_cons, ← rep_fun]; congr 1; exact List.map_congr_left fun r _ => by rw [h]

/-! ### Legs written with directions -/
abbrev Lg (ι : Type) := ι × List E
def dl (a : Lg ι) : ℕ := 4 + a.2.length
def tf {κ : Type} (φ : ι → κ) (a : Lg ι) : Leg κ := (φ a.1, LL a.2)
def vg (i : ι) (t : Gt) : List (Lg ι) := List.ofFn fun k => (i, t.2 k)
lemma vg_tf {κ : Type} (φ : ι → κ) (i : ι) (t : Gt) : (vg i t).map (tf φ) = vt (φ i) (gt t) := by unfold vg vt; rw [List.map_ofFn]; rfl
lemma vg_dg (i : ι) (t : Gt) : dgL dl (vg i t) = dgt t := by
  unfold dgL vg dgt; rw [List.map_ofFn, List.sum_ofFn]; simp only [Function.comp_def, dl]; rw [Finset.sum_add_distrib]; simp [mul_comm]
/-- The first labels as a fixed list of products. -/
theorem good_list (hν : Good ν) (hi : Inv ν) (d : ι × Lb → ℕ) : ∀ va : List (ι × Lb), (∀ v ∈ va, v.2 ∈ Fl (d v)) →
    ∃ J : List (ℂ × List (Lg ι)), (∀ j ∈ J, dgL dl j.2 ≤ (va.map d).sum) ∧ ∀ (κ : Type) (φ : ι → κ) (X : κ → E), Function.Injective X → ∀ vb L,
      corA (gG ν X) (va.map (fun v => (φ v.1, v.2)) ++ vb) L = (J.map fun j => j.1 * corA (gG ν X) vb (L ++ j.2.map (tf φ))).sum
  | [], _ => ⟨[(1, [])], fun j hj => by rw [List.mem_singleton] at hj; subst hj; simp [dgL], fun κ φ X _ vb L => by simp⟩
  | v :: va, h => by
    obtain ⟨J, h1, h2⟩ := good_list hν hi d va fun w hw => h w (List.mem_cons_of_mem _ hw)
    obtain ⟨R, h3, h4⟩ := good_rep (h v List.mem_cons_self)
    refine ⟨R.flatMap fun r => J.map fun j => (r.1 * j.1, vg v.1 r.2 ++ j.2), fun j hj => ?_, fun κ φ X hX vb L => ?_⟩
    · rw [List.mem_flatMap] at hj; obtain ⟨r, hr, hj⟩ := hj
      rw [List.mem_map] at hj; obtain ⟨j', hj', rfl⟩ := hj
      have a1 := h3 r hr; have a2 := h1 j' hj'; have a3 := vg_dg v.1 r.2
      unfold dgL at *; rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons]; omega
    · obtain ⟨Ψ, a1, a2⟩ := corA_head hν hi hX (φ v.1) (va.map (fun v => (φ v.1, v.2)) ++ vb) L
      rw [List.map_cons, List.cons_append, a2, h4, map_list_sum, List.map_map, sum_flat]
      congr 1; refine List.map_congr_left fun r _ => ?_
      rw [Function.comp_apply, map_smul]
      have e := a1 (gt r.2); change Ψ (DFinsupp.single r.2.1 (tk (gt r.2))) = _ at e
      rw [e, h2 κ φ X hX, List.map_map, smul_eq_mul, ← List.sum_map_mul_left]
      congr 1; refine List.map_congr_left fun j _ => ?_
      change r.1 * (j.1 * _) = (r.1 * j.1) * _; rw [List.map_append, vg_tf, List.append_assoc]; ring
/-- Sums over pairings for legs with directions, with some points identified. -/
def pf {κ : Type} (ν : Measure E) (cl : ι → κ) (X : ι → E) (a b : Lg ι) : ℂ :=
  open Classical in if cl a.1 = cl b.1 then 0 else GE ν (Qp (LL a.2) (LL b.2)) (X b.1 - X a.1)
end Gen
lemma Qp_LL (us ws : List E) : Qp (LL us) (LL ws) = fun P => (-1) ^ us.length * (LL (us ++ ws)).1 P := by funext P; unfold Qp; rw [LL_odd, LL_app]; ring
lemma GQ_bd (hν : Good ν) (hi : Inv ν) (us ws : List E) {x : E} (hx : x ≠ 0) : ‖GE ν (Qp (LL us) (LL ws)) x‖ ≤ nn (us ++ ws) * JJ ν (us.length + ws.length) ‖x‖ := by
  rw [Qp_LL, GE_smul hν hi _ (LL _).2 hx, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, ← List.length_append]; exact GE_bd hν hi _ hx
lemma GE_sum (hν : Good ν) (hi : Inv ν) {β : Type} (s : Finset β) (c : β → ℂ) (q : β → E → ℂ) (hq : ∀ a, q a ∈ P1) {x : E} (hx : x ≠ 0) :
    GE ν (fun P => ∑ a ∈ s, c a * q a P) x = ∑ a ∈ s, c a * GE ν (q a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => have := GE_smul hν hi 0 (LL []).2 hx; simpa using this
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have h1 : (fun P => c a * q a P) ∈ P1 := P1.smul_mem (hq a) _
    have h2 : (fun P => ∑ a ∈ s, c a * q a P) ∈ P1 := by
      have : (fun P => ∑ a ∈ s, c a * q a P) = ∑ a ∈ s, c a • q a := by funext P; rw [Finset.sum_apply]; rfl
      rw [this]; exact P1.sum_mem fun a _ => P1.smul_mem (hq a) _
    rw [GE_add hν hi h1 h2 hx, GE_smul hν hi _ (hq a) hx, ih]

/-! ### Two groups of points -/
section Two
variable {I J : Type}
def il (a : Lg I) : Lg (I ⊕ J) := (Sum.inl a.1, a.2)
def ir (a : Lg J) : Lg (I ⊕ J) := (Sum.inr a.1, a.2)
def cl : I ⊕ J → Option J := Sum.elim (fun _ => none) some
def axes : List Axis := (Finset.univ : Finset Axis).toList
def dI (v : I → E) (a : Lg I) : List (ℂ × Lg I) := axes.map fun k => (((v a.1 k : ℝ) : ℂ), (a.1, ea k :: a.2))
def dT (v : I → E) (a : Lg (I ⊕ J)) : List (ℂ × Lg (I ⊕ J)) := match a.1 with
  | Sum.inl i => axes.map fun k => (((v i k : ℝ) : ℂ), (Sum.inl i, ea k :: a.2))
  | Sum.inr _ => []
lemma dI_dg (v : I → E) (a : Lg I) : ∀ t ∈ dI v a, dl t.2 = dl a + 1 := fun t ht => by
  unfold dI at ht; obtain ⟨k, _, rfl⟩ := List.mem_map.1 ht; unfold dl; simp only [List.length_cons]; ring
/-- The points of the first group on the way to `o`. -/
def Xt (o : E) (v : I → E) (y : J → E) (t : ℝ) : I ⊕ J → E := Sum.elim (fun i => o + t • v i) y
lemma pf_deriv (hν : Good ν) (hi : Inv ν) (o : E) (v : I → E) (y : J → E) (t : ℝ) (hz : ∀ i j, y j - (o + t • v i) ≠ 0) (a b : Lg (I ⊕ J)) :
    HasDerivAt (fun t => pf ν cl (Xt o v y t) a b) (((dT v a).map fun s => s.1 * pf ν cl (Xt o v y t) s.2 b).sum + ((dT v b).map fun s => s.1 * pf ν cl (Xt o v y t) a s.2).sum) t := by
  have hl : ∀ i, HasDerivAt (fun t : ℝ => o + t • v i) (v i) t := fun i => by
    have h := (HasDerivAt.smul_const (𝕜 := ℝ) (𝕜' := ℝ) (F := E) (hasDerivAt_id t) (v i)).const_add o
    rw [one_smul] at h; exact h
  have hs : ∀ (f : Axis → ℂ), (axes.map f).sum = ∑ k, f k := fun f => Finset.sum_map_toList _ _
  obtain ⟨a1, us⟩ := a; obtain ⟨b1, ws⟩ := b
  rcases a1 with i | j <;> rcases b1 with i' | j'
  · have h0 : ∀ t us ws, pf ν cl (Xt o v y t) ((Sum.inl i : I ⊕ J), us) (Sum.inl i', ws) = 0 := fun t us ws => if_pos rfl
    simp only [dT, List.map_map, Function.comp_def, h0, mul_zero]; simp only [List.map_const', List.sum_replicate, smul_zero, add_zero]; exact hasDerivAt_const t 0
  · have h0 : ∀ t us, pf ν cl (Xt o v y t) ((Sum.inl i : I ⊕ J), us) (Sum.inr j', ws) = GE ν (Qp (LL us) (LL ws)) (y j' - (o + t • v i)) := fun t us => if_neg (Option.some_ne_none _).symm
    simp only [dT, List.map_map, Function.comp_def, h0]; rw [hs, List.map_nil, List.sum_nil, add_zero]
    have h9 : HasDerivAt (fun t : ℝ => y j' - (o + t • v i)) (-v i) t := (hl i).const_sub (y j')
    have h1 := GE_line hν hi (Qp_P1 (LL us) (LL ws)) (-v i) (fun t => y j' - (o + t • v i)) t h9 (hz i j')
    refine h1.congr_deriv ?_
    rw [← GE_sum hν hi Finset.univ (fun k => ((v i k : ℝ) : ℂ)) (fun k => Qp (LL (ea k :: us)) (LL ws)) (fun k => Qp_P1 _ _) (hz i j')]
    congr 1; funext P; unfold Qp
    rw [Lv_neg, ← Lv_odd, Lv_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [LL_cons]; ring
  · have h0 : ∀ t us, pf ν cl (Xt o v y t) ((Sum.inr j : I ⊕ J), ws) (Sum.inl i', us) = GE ν (Qp (LL ws) (LL us)) ((o + t • v i') - y j) := fun t us => if_neg (Option.some_ne_none _)
    have h0' : ∀ t us ws, pf ν cl (Xt o v y t) ((Sum.inr j : I ⊕ J), us) (Sum.inl i', ws) = GE ν (Qp (LL us) (LL ws)) ((o + t • v i') - y j) := fun t us ws => if_neg (Option.some_ne_none _)
    have hz' : (o + t • v i') - y j ≠ 0 := fun h => hz i' j (by rw [← neg_sub, h, neg_zero])
    simp only [dT, List.map_map, Function.comp_def, h0']; rw [hs, List.map_nil, List.sum_nil, zero_add]
    have h9 : HasDerivAt (fun t : ℝ => (o + t • v i') - y j) (v i') t := (hl i').sub_const (y j)
    have h1 := GE_line hν hi (Qp_P1 (LL us) (LL ws)) (v i') (fun t => (o + t • v i') - y j) t h9 hz'
    refine h1.congr_deriv ?_
    rw [← GE_sum hν hi Finset.univ (fun k => ((v i' k : ℝ) : ℂ)) (fun k => Qp (LL us) (LL (ea k :: ws))) (fun k => Qp_P1 _ _) hz']
    congr 1; funext P; unfold Qp
    rw [Lv_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [LL_cons]; ring
  · simp only [dT, List.map_nil, List.sum_nil, add_zero]; exact hasDerivAt_const (𝕜 := ℝ) (F := ℂ) t (pf ν cl (Xt o v y t) ((Sum.inr j : I ⊕ J), us) (Sum.inr j', ws))
/-- The outgoing legs `S` paired with the legs of the second group. -/
def Ph2 (ν : Measure E) (JB : List (ℂ × List (Lg J))) (X : I ⊕ J → E) (S : List (Lg I)) : ℂ := (JB.map fun j => j.1 * Haf (pf ν cl X) (S.map il ++ j.2.map ir)).sum
lemma Ph2_deriv (hν : Good ν) (hi : Inv ν) (JB : List (ℂ × List (Lg J))) (o : E) (v : I → E) (y : J → E) (t : ℝ) (hz : ∀ i j, y j - (o + t • v i) ≠ 0) (S : List (Lg I)) :
    HasDerivAt (fun t => Ph2 ν JB (Xt o v y t) S) (Ds (dI v) (Ph2 ν JB (Xt o v y t)) S) t := by
  refine (hd_sum JB (fun j t => j.1 * Haf (pf ν cl (Xt o v y t)) (S.map il ++ j.2.map ir)) _ fun j _ => (Haf_deriv (dT v) (fun t => pf ν cl (Xt o v y t)) t (pf_deriv hν hi o v y t hz) _).const_mul j.1).congr_deriv ?_
  unfold Ph2; rw [Ds_sum]; congr 1; refine List.map_congr_left fun j _ => ?_
  rw [Ds_mul, Ds_fix (dI v) (dT v) il (fun a => by unfold dT dI; rw [List.map_map]; rfl) _ fun b hb => by obtain ⟨c, _, rfl⟩ := List.mem_map.1 hb; rfl]
lemma It_deriv {A : Type} (δ : A → List (ℂ × A)) (F : ℝ → List A → ℂ) (F' : List A → ℂ) (t : ℝ) (h : ∀ M, HasDerivAt (fun t => F t M) (F' M) t) : ∀ n L, HasDerivAt (fun t => (Ds δ)^[n] (F t) L) ((Ds δ)^[n] F' L) t
  | 0, L => h L
  | n+1, L => by
    simp only [Function.iterate_succ_apply']
    exact hd_sum (Dl δ L) (fun s t => s.1 • (Ds δ)^[n] (F t) s.2) _ fun s _ => (It_deriv δ F F' t h n s.2).const_mul s.1
def fc (n : ℕ) : ℂ := (((1:ℝ) ^ n / (n.factorial : ℝ) : ℝ) : ℂ)
/-- **Taylor expansion of the outgoing part.** -/
theorem Ph2_taylor (hν : Good ν) (hi : Inv ν) (JB : List (ℂ × List (Lg J))) (o : E) (v : I → E) (y : J → E) (hz : ∀ t ∈ Icc (0:ℝ) 1, ∀ i j, y j - (o + t • v i) ≠ 0) (S : List (Lg I)) (N : ℕ) {K : ℝ}
    (hK : ∀ t ∈ Icc (0:ℝ) 1, ‖(Ds (dI v))^[N] (Ph2 ν JB (Xt o v y t)) S‖ ≤ K) :
    ‖Ph2 ν JB (Xt o v y 1) S - ∑ n ∈ Finset.range N, fc n * (Ds (dI v))^[n] (Ph2 ν JB (Xt o v y 0)) S‖ ≤ K := by
  have h := taylor_bd (u := fun n t => (Ds (dI v))^[n] (Ph2 ν JB (Xt o v y t)) S) (K := K) (fun n t ht => by
    rw [Function.iterate_succ_apply]; exact It_deriv _ _ _ t (fun M => Ph2_deriv hν hi JB o v y t (hz t ht) M) n S) N 0 (by simpa using hK) 1 (right_mem_Icc.2 zero_le_one)
  simpa [fc] using h

/-! ### Sizes -/
lemma inner_bd (hν : Good ν) (hi : Inv ν) (hS : Sd ν) {η : ℝ} (hη : 0 < η) (R : List (Lg I)) : ∃ K, 0 ≤ K ∧ ∀ (r : ℝ) (x : I → E), 0 < r → η * r ≤ 1 → (∀ i j, i ≠ j → η * r ≤ ‖x i - x j‖) →
    ‖Haf (pf ν id x) R‖ ≤ K * (r⁻¹) ^ dgL dl R := by
  let W := {w : ℝ × (I → E) // 0 < w.1 ∧ η * w.1 ≤ 1 ∧ ∀ i j, i ≠ j → η * w.1 ≤ ‖w.2 i - w.2 j‖}
  obtain ⟨K, hK, h⟩ := Haf_bd (W := W) (g := fun w => pf ν id w.1.2) (s := fun w => (w.1.1)⁻¹) (fun w => inv_nonneg.2 w.2.1.le) dl (fun a b => by
    obtain ⟨K, hK, h⟩ := JJ_small hν hS (a.2.length + b.2.length)
    refine ⟨nn (a.2 ++ b.2) * (K * (η⁻¹) ^ (8 + (a.2.length + b.2.length))), mul_nonneg (nn_nn _) (by positivity), fun w => ?_⟩
    obtain ⟨⟨r, x⟩, h0, h1, h2⟩ := w
    have hηr : 0 < η * r := mul_pos hη h0
    unfold pf; split_ifs with hab
    · rw [norm_zero]; exact mul_nonneg (mul_nonneg (nn_nn _) (by positivity)) (pow_nonneg (inv_nonneg.2 h0.le) _)
    · have h3 := h2 b.1 a.1 fun h => hab h.symm
      have h4 : x b.1 - x a.1 ≠ 0 := norm_pos_iff.1 (hηr.trans_le h3)
      have e : dl a + dl b = 8 + (a.2.length + b.2.length) := by unfold dl; ring
      calc _ ≤ _ := GQ_bd hν hi _ _ h4
        _ ≤ nn (a.2 ++ b.2) * (K * ((η * r)⁻¹) ^ (8 + (a.2.length + b.2.length))) := mul_le_mul_of_nonneg_left ((JJ_anti hν _ hηr h3).trans (h _ hηr h1)) (nn_nn _)
        _ = _ := by rw [e, mul_inv, mul_pow]; ring) R
  exact ⟨K, hK, fun r x h0 h1 h2 => h ⟨(r, x), h0, h1, h2⟩⟩
def Far (c : ℝ) (X : I ⊕ J → E) : Prop := (∀ i j, c ≤ ‖X (Sum.inr j) - X (Sum.inl i)‖) ∧ ∀ j j', j ≠ j' → c ≤ ‖X (Sum.inr j) - X (Sum.inr j')‖
lemma outer_bd (hν : Good ν) (hi : Inv ν) {c : ℝ} (hc : 0 < c) (JB : List (ℂ × List (Lg J))) (S : List (Lg I)) : ∃ K, 0 ≤ K ∧ ∀ X : I ⊕ J → E, Far c X → ‖Ph2 ν JB X S‖ ≤ K := by
  have h1 : ∀ L, ∃ K, 0 ≤ K ∧ ∀ X : {X : I ⊕ J → E // Far c X}, ‖Haf (pf ν cl X.1) L‖ ≤ K := fun L => by
    obtain ⟨K, hK, h⟩ := Haf_bd (W := {X : I ⊕ J → E // Far c X}) (g := fun X => pf ν cl X.1) (s := fun _ => 1) (fun _ => zero_le_one) (fun _ => 0) (fun a b => by
      refine ⟨nn (a.2 ++ b.2) * JJ ν (a.2.length + b.2.length) c, mul_nonneg (nn_nn _) (JJ_nn _ _), fun X => ?_⟩
      rw [one_pow, mul_one]; unfold pf; split_ifs with hab
      · rw [norm_zero]; exact mul_nonneg (nn_nn _) (JJ_nn _ _)
      · have h3 : c ≤ ‖X.1 b.1 - X.1 a.1‖ := by
          obtain ⟨X, f1, f2⟩ := X
          obtain ⟨a, us⟩ := a; obtain ⟨b, ws⟩ := b
          rcases a with i | j <;> rcases b with i' | j'
          · exact absurd rfl hab
          · exact f1 i j'
          · change c ≤ ‖X (Sum.inl i') - X (Sum.inr j)‖; rw [norm_sub_rev]; exact f1 i' j
          · exact f2 j' j fun h => hab (by rw [h])
        exact (GQ_bd hν hi _ _ (norm_pos_iff.1 (hc.trans_le h3))).trans (mul_le_mul_of_nonneg_left (JJ_anti hν _ hc h3) (nn_nn _))) L
    exact ⟨K, hK, fun X => by simpa using h X⟩
  choose K hK h using h1
  refine ⟨(JB.map fun j => ‖j.1‖ * K (S.map il ++ j.2.map ir)).sum, List.sum_nonneg fun z hz => by obtain ⟨j, _, rfl⟩ := List.mem_map.1 hz; exact mul_nonneg (norm_nonneg _) (hK _), fun X hX => ?_⟩
  exact ls_norm _ _ _ fun j _ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h _ ⟨X, hX⟩) (norm_nonneg _)
/-- Each step of the expansion gains a factor of the distance. -/
lemma step_bd {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (N : List (Lg I) → ℝ) (hN : ∀ M, 0 ≤ N M) (n : ℕ) (S : List (Lg I)) : ∃ K, 0 ≤ K ∧ ∀ (v : I → E) (ρ : ℝ), 0 ≤ ρ → (∀ i, ‖v i‖ ≤ ρ) → ∀ F : List (Lg I) → V, (∀ M, ‖F M‖ ≤ N M) →
    ‖(Ds (dI v))^[n] F S‖ ≤ K * ρ ^ n := by
  let W := {w : (I → E) × ℝ // 0 ≤ w.2 ∧ ∀ i, ‖w.1 i‖ ≤ w.2}
  obtain ⟨K, hK, h⟩ := It_bd (V := V) (W := W) (δ := fun w => dI w.1.1) (ρ := fun w => w.1.2) (fun w => w.2.1) (fun a N hN => by
    refine ⟨(axes.map fun k => N (a.1, ea k :: a.2)).sum, List.sum_nonneg fun z hz => by obtain ⟨j, _, rfl⟩ := List.mem_map.1 hz; exact hN _, fun w => ?_⟩
    unfold dI; rw [List.map_map, ← List.sum_map_mul_right]
    refine List.sum_le_sum fun k _ => ?_
    simp only [Function.comp_apply]; rw [mul_comm]; refine mul_le_mul_of_nonneg_left ?_ (hN _)
    rw [Complex.norm_real]; exact (PiLp.norm_apply_le (w.1.1 a.1) k).trans (w.2.2 a.1)) N hN n S
  exact ⟨K, hK, fun v ρ h0 h1 F hF => h ⟨(v, ρ), h0, h1⟩ F hF⟩
end Two
end OMA.YMFree
end
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal
noncomputable section
/-! Uniform bounds, measurability and limits of states. -/
namespace OMA.YMFree
variable {ν : Measure E}
section
variable {A : Type}
lemma sp_norm (L : List A) (F : A → List A → ℂ) : ‖sp L F‖ ≤ ((pick L).map fun t => ‖F t.1 t.2‖).sum := by
  unfold sp; induction pick L with
  | nil => simp
  | cons t K ih => simp only [List.map_cons, List.sum_cons]; exact (norm_add_le _ _).trans (by linarith)
/-! ### Relabelling and rescaling -/
lemma PH_map {B : Type} (g : A → A → ℂ) (c : A → E → ℂ) (φ : B → A) : ∀ (L : List B) (n) (x : Fin n → E), PH g c (L.map φ) n x = PH (fun a b => g (φ a) (φ b)) (fun a => c (φ a)) L n x
  | [], n, x => rfl
  | a :: L, n, x => by
    rw [List.map_cons, PH_cons, PH_cons, sp_map]
    congr 1
    · match n, x with
      | 0, x => rfl
      | n+1, x => exact Finset.sum_congr rfl fun i _ => by rw [PH_map g c φ L]
    · exact sp_congr fun b M _ _ hl => by rw [PH_map g c φ M]
  termination_by L => L.length
  decreasing_by all_goals simp only [List.length_cons]; omega
lemma PH_scale (g : A → A → ℂ) (c : A → E → ℂ) (χ : E → ℂ) : ∀ (L : List A) (n) (x : Fin n → E), PH g (fun a P => c a P * χ P) L n x = Xi χ x * PH g c L n x
  | [], n, x => by
    match n, x with
    | 0, x => change (1:ℂ) = (∏ i : Fin 0, _) * 1; simp
    | n+1, x => exact (mul_zero _).symm
  | a :: L, n, x => by
    rw [PH_cons, PH_cons, mul_add, ← sp_mul]
    congr 1
    · match n, x with
      | 0, x => exact (mul_zero _).symm
      | n+1, x =>
        change ∑ i, _ = _ * ∑ i, _
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [PH_scale g c χ L, Xi_rem χ x i]; ring
    · exact sp_congr fun b M _ _ hl => by rw [PH_scale g c χ M]; ring
  termination_by L => L.length
  decreasing_by all_goals simp only [List.length_cons]; omega

/-! ### Bounds and measurability, uniform in a parameter -/
lemma PH_big (g : A → A → ℂ) (c : A → E → ℂ) : ∀ (L : List A) (n), L.length < n → PH g c L n = 0
  | [], n+1, _ => rfl
  | a :: L, n+1, h => by
    simp only [List.length_cons] at h
    funext x
    rw [PH_cons]
    have h1 : crR (c a) (PH g c L) (n+1) x = 0 := Finset.sum_eq_zero fun i _ => by rw [PH_big g c L n (by omega)]; exact mul_zero _
    have h2 : sp L (fun b M => g a b * PH g c M (n+1) x) = 0 := by
      rw [← sp_zero L]; exact sp_congr fun b M _ _ hl => by rw [PH_big g c M (n+1) (by omega)]; exact mul_zero _
    rw [h1, h2, add_zero]; rfl
  termination_by L => L.length
  decreasing_by all_goals simp only [List.length_cons]; omega
variable {Y : Type} {g : Y → A → A → ℂ} {c : Y → A → E → ℂ}
lemma list_bd {α : Type} (K : List α) (F : α → Y → ℝ) (h : ∀ t ∈ K, ∃ C, ∀ y, F t y ≤ C) : ∃ C, ∀ y, (K.map fun t => F t y).sum ≤ C := by
  induction K with
  | nil => exact ⟨0, fun y => le_rfl⟩
  | cons t K ih =>
    obtain ⟨C, hC⟩ := h t List.mem_cons_self; obtain ⟨D, hD⟩ := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
    exact ⟨C + D, fun y => by simp only [List.map_cons, List.sum_cons]; exact add_le_add (hC y) (hD y)⟩
lemma sum_mul_norm {α : Type} (K : List α) (F : α → ℂ) {w : ℝ} : (K.map fun t => ‖F t‖).sum * w = (K.map fun t => ‖F t‖ * w).sum := (List.sum_map_mul_right _ _ _).symm
theorem PH_bd (k : ℕ) (hg : ∀ a b, ∃ G, ∀ y, ‖g y a b‖ ≤ G) (hc : ∀ a, ∃ B, ∀ y, ∀ P ∈ forwardCone, ‖c y a P‖ * (1 + time P) ^ k ≤ B) :
    ∀ L : List A, ∃ C, 0 ≤ C ∧ ∀ y n (x : Fin n → E), Cn x → ‖PH (g y) (c y) L n x‖ * W x ^ k ≤ C
  | [] => ⟨1, zero_le_one, fun y n x hx => by
      match n, x with
      | 0, x => change ‖(1:ℂ)‖ * W x ^ k ≤ 1; simp [W]
      | n+1, x => change ‖(0:ℂ)‖ * _ ≤ 1; simp⟩
  | a :: L => by
    obtain ⟨C, hC0, hC⟩ := PH_bd k hg hc L
    obtain ⟨B, hB⟩ := hc a
    have hs : ∃ D, ∀ z : Y × (Σ n, {x : Fin n → E // Cn x}), ((pick L).map fun t => ‖g z.1 a t.1 * PH (g z.1) (c z.1) t.2 z.2.1 z.2.2.1‖ * W z.2.2.1 ^ k).sum ≤ D := by
      refine list_bd (pick L) (fun t (z : Y × (Σ n, {x : Fin n → E // Cn x})) => ‖g z.1 a t.1 * PH (g z.1) (c z.1) t.2 z.2.1 z.2.2.1‖ * W z.2.2.1 ^ k) fun t ht => ?_
      have hl := (pick_mem ht).2.2
      obtain ⟨G, hG⟩ := hg a t.1; obtain ⟨C', hC0', hC'⟩ := PH_bd k hg hc t.2
      refine ⟨|G| * C', fun z => ?_⟩
      have hW := W_one z.2.2.2
      rw [norm_mul, mul_assoc]
      exact mul_le_mul ((hG z.1).trans (le_abs_self G)) (hC' z.1 _ _ z.2.2.2) (by positivity) (abs_nonneg _)
    obtain ⟨D, hD⟩ := hs
    refine ⟨((L.length:ℝ) + 1) * (|B| * C) + |D|, by positivity, fun y n x hx => ?_⟩
    have hW := W_one hx
    rw [PH_cons]
    have h1 : ‖crR (c y a) (PH (g y) (c y) L) n x‖ * W x ^ k ≤ ((L.length:ℝ) + 1) * (|B| * C) := by
      match n, x, hx, hW with
      | 0, x, hx, hW => change ‖(0:ℂ)‖ * _ ≤ _; rw [norm_zero, zero_mul]; positivity
      | n+1, x, hx, hW =>
        by_cases hn : L.length < n
        · have : crR (c y a) (PH (g y) (c y) L) (n+1) x = 0 := Finset.sum_eq_zero fun i _ => by rw [PH_big _ _ L n hn]; exact mul_zero _
          rw [this, norm_zero, zero_mul]; positivity
        change ‖∑ i, c y a (x i) * PH (g y) (c y) L n (rem i x)‖ * _ ≤ _
        have ht : ∀ i, ‖c y a (x i) * PH (g y) (c y) L n (rem i x)‖ * W x ^ k ≤ |B| * C := fun i => by
          have h3 : Cn (rem i x) := fun j => hx _
          have h4 := W_one h3; have h5 := cone_time (hx i)
          have h6 : W x = time (x i) + W (rem i x) := by unfold W; rw [Fin.sum_univ_succAbove _ i]; ring
          have h7 : W x ^ k ≤ (1 + time (x i)) ^ k * W (rem i x) ^ k := by rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by rw [h6]; nlinarith) k
          rw [norm_mul]
          calc _ ≤ ‖c y a (x i)‖ * ‖PH (g y) (c y) L n (rem i x)‖ * ((1 + time (x i)) ^ k * W (rem i x) ^ k) := by gcongr
            _ = (‖c y a (x i)‖ * (1 + time (x i)) ^ k) * (‖PH (g y) (c y) L n (rem i x)‖ * W (rem i x) ^ k) := by ring
            _ ≤ |B| * C := mul_le_mul ((hB y _ (hx i)).trans (le_abs_self B)) (hC y n _ h3) (by positivity) (abs_nonneg _)
        calc _ ≤ (∑ i, ‖c y a (x i) * PH (g y) (c y) L n (rem i x)‖) * W x ^ k := by gcongr; exact norm_sum_le _ _
          _ = ∑ i, ‖c y a (x i) * PH (g y) (c y) L n (rem i x)‖ * W x ^ k := Finset.sum_mul _ _ _
          _ ≤ ∑ i : Fin (n+1), |B| * C := Finset.sum_le_sum fun i _ => ht i
          _ = ((n:ℝ) + 1) * (|B| * C) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
          _ ≤ _ := by have : (n:ℝ) ≤ L.length := by exact_mod_cast not_lt.1 hn
                      gcongr
    have h2 : ‖sp L fun b M => g y a b * PH (g y) (c y) M n x‖ * W x ^ k ≤ |D| := by
      refine (mul_le_mul_of_nonneg_right (sp_norm _ _) (by positivity)).trans ?_
      rw [sum_mul_norm (pick L) fun t => g y a t.1 * PH (g y) (c y) t.2 n x]
      exact (hD ⟨y, ⟨n, ⟨x, hx⟩⟩⟩).trans (le_abs_self D)
    calc _ ≤ (‖crR (c y a) (PH (g y) (c y) L) n x‖ + ‖sp L fun b M => g y a b * PH (g y) (c y) M n x‖) * W x ^ k := by gcongr; exact norm_add_le _ _
      _ ≤ _ := by rw [add_mul]; exact add_le_add h1 h2
  termination_by L => L.length
  decreasing_by all_goals simp only [List.length_cons]; omega
lemma list_meas {α X : Type} [MeasurableSpace X] (K : List α) (F : α → X → ℂ) (h : ∀ t ∈ K, Measurable (F t)) : Measurable fun y => (K.map fun t => F t y).sum := by
  induction K with
  | nil => exact measurable_const
  | cons t K ih => simp only [List.map_cons, List.sum_cons]; exact (h t List.mem_cons_self).add (ih fun s hs => h s (List.mem_cons_of_mem _ hs))
theorem PH_meas [MeasurableSpace Y] (hg : ∀ a b, Measurable fun y => g y a b) (hc : ∀ a, Measurable fun z : Y × E => c z.1 a z.2) :
    ∀ (L : List A) (n), Measurable fun z : Y × (Fin n → E) => PH (g z.1) (c z.1) L n z.2
  | [], n => by match n with
                | 0 => exact measurable_const
                | n+1 => exact measurable_const
  | a :: L, n => by
    simp only [PH_cons]
    refine Measurable.add ?_ ?_
    · match n with
      | 0 => exact measurable_const
      | n+1 =>
        refine Finset.measurable_sum _ fun i _ => ?_
        exact ((hc a).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).mul ((PH_meas hg hc L n).comp (measurable_fst.prodMk ((rem_meas i).comp measurable_snd)))
    · refine list_meas (pick L) (fun t (z : Y × (Fin n → E)) => g z.1 a t.1 * PH (g z.1) (c z.1) t.2 n z.2) fun t ht => ?_
      have hl := (pick_mem ht).2.2
      exact ((hg a t.1).comp measurable_fst).mul (PH_meas hg hc t.2 n)
  termination_by L => L.length
  decreasing_by all_goals simp only [List.length_cons]; omega
end

/-! ### Limits of states -/
theorem Nk_limf (hν : Good ν) (M : ℕ) {l : Filter ℝ} [l.IsCountablyGenerated] : ∀ (m : ℕ) {B C : ℝ} {p : Ker m} {ψ : ℝ → Raw} {φ : Raw}, Measurable p → PB B M p →
    (∀ r n, Measurable (ψ r n)) → (∀ r, RB C (m * (M+10)) (ψ r)) → (∀ n x, Cn x → Tendsto (fun r => ψ r n x) l (𝓝 (φ n x))) →
    ∀ n (x : Fin n → E), Cn x → Tendsto (fun r => Nk ν m p (ψ r) n x) l (𝓝 (Nk ν m p φ n x))
  | 0, B, C, p, ψ, φ, _, _, _, _, hl, n, x, hx => (hl n x hx).const_mul _
  | m+1, B, C, p, ψ, φ, hpm, hp, hm, hb, hl, n, x, hx => by
    haveI := hν.sf
    have hk : m * (M+10) ≤ (m+1) * (M+10) := Nat.mul_le_mul_right _ (Nat.le_succ m)
    have hc : ∀ P, Measurable (hd P p) := fun P => hpm.comp (cons_meas measurable_const measurable_id)
    refine Tendsto.add ?_ ?_
    · match n, x, hx with
      | 0, x, hx => exact tendsto_const_nhds
      | n+1, x, hx => exact tendsto_finset_sum _ fun i _ => Nk_limf hν M m (hc _) (PB_hd hp _) hm (fun r => RB_low hk (hb r)) hl n _ fun j => hx _
    · refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun r => (Nk_int hν M m hpm hp (hm r) (hb r) hx).aestronglyMeasurable)
        (Eventually.of_forall fun r => by filter_upwards [hν.cone] with y hy; exact absorb_ae hν M m hp (hb r) hx hy) (hν.int.const_mul _) ?_
      filter_upwards [hν.cone] with y hy
      refine Nk_limf hν M m (C := C * ((1 + time y) ^ (M+10))⁻¹) (hc _) (PB_hd hp _) (fun r k => (hm r (k+1)).comp (cons_meas measurable_const measurable_id)) (fun r => ?_) (fun k w hw => hl _ _ (cn_ins hy hw)) n x hx
      have h := hb r; rw [show (m+1) * (M+10) = m * (M+10) + (M+10) by ring] at h; exact RB_sh h hy
/-- Convergence of nice functions: pointwise on the cone, with all bounds uniform. -/
structure Cv (l : Filter ℝ) (ψ : ℝ → D0) (φ : D0) : Prop where
  num : ∃ N, ∀ r n, N ≤ n → (ψ r).1 n = 0
  bd : ∀ k, ∃ C, ∀ r, RB C k (ψ r).1
  lim : ∀ n x, Cn x → Tendsto (fun r => (ψ r).1 n x) l (𝓝 (φ.1 n x))
variable {l : Filter ℝ}
lemma Cv.const (φ : D0) : Cv l (fun _ => φ) φ := by
  obtain ⟨N, hN⟩ := φ.2.2.2.1
  exact ⟨⟨N, fun _ => hN⟩, fun k => by obtain ⟨C, hC⟩ := φ.2.2.2.2 k; exact ⟨C, fun _ => hC⟩, fun n x _ => tendsto_const_nhds⟩
lemma Cv.add {ψ ψ' : ℝ → D0} {φ φ' : D0} (h : Cv l ψ φ) (h' : Cv l ψ' φ') : Cv l (fun r => ψ r + ψ' r) (φ + φ') := by
  obtain ⟨N, hN⟩ := h.num; obtain ⟨N', hN'⟩ := h'.num
  refine ⟨⟨N + N', fun r n hn => ?_⟩, fun k => ?_, fun n x hx => (h.lim n x hx).add (h'.lim n x hx)⟩
  · change (ψ r).1 n + (ψ' r).1 n = 0; rw [hN r n (by omega), hN' r n (by omega), add_zero]
  · obtain ⟨C, hC⟩ := h.bd k; obtain ⟨C', hC'⟩ := h'.bd k
    refine ⟨C + C', fun r n x hx => ?_⟩
    have hW := W_one hx
    calc _ ≤ (‖(ψ r).1 n x‖ + ‖(ψ' r).1 n x‖) * W x ^ k := by gcongr; exact norm_add_le _ _
      _ ≤ _ := by rw [add_mul]; exact add_le_add (hC r n x hx) (hC' r n x hx)
theorem Cv.Wp (hν : Good ν) [l.IsCountablyGenerated] {ψ : ℝ → D0} {φ : D0} (h : Cv l ψ φ) {m : ℕ} (p : Ker m) (hp : KG p) (f : TestFunction) : Cv l (fun r => YMFree.Wp hν p hp f (ψ r)) (YMFree.Wp hν p hp f φ) := by
  obtain ⟨N, hN⟩ := h.num; obtain ⟨B, M, hB⟩ := hp.bd
  refine ⟨⟨N + m, fun r => Wk_zero p f (hN r)⟩, fun k => ?_, fun n x hx => ?_⟩
  · obtain ⟨C, hC⟩ := h.bd ((k + m * M) + m * (M + 10)); exact ⟨_, fun r => Wk_bd hν hB f (hN r) (hC r)⟩
  · simp only [Wp_on hν p hp f _ hx]
    obtain ⟨C, hC⟩ := h.bd (0 + m * (M + 10))
    exact Nk_limf hν M m hp.meas hB (fun r => Th_m1 f (ψ r) _) (fun r => Th_bd (hC r) (sm x)) (fun k w hw => (h.lim k w hw).const_mul _) n x hx
theorem Cv.wop (hν : Good ν) [l.IsCountablyGenerated] {ψ : ℝ → D0} {φ : D0} (h : Cv l ψ φ) (a : Lb) (f : TestFunction) : Cv l (fun r => YMFree.wop hν a f (ψ r)) (YMFree.wop hν a f φ) := by
  induction a using lb_ind with
  | zero => simp only [map_zero, LinearMap.zero_apply]; exact Cv.const 0
  | add a b h1 h2 => simp only [map_add, LinearMap.add_apply]; exact h1.add h2
  | single m p => simp only [wop_single]; exact h.Wp hν p.1 _ f

/-! ### Damping in the energy -/
lemma sm_time {n : ℕ} (x : Fin n → E) : time (sm x) = ∑ i, time (x i) := map_sum (EuclideanSpace.proj timeAxis : Spacetime →L[ℝ] ℝ) _ _
lemma sm_nn {n : ℕ} {x : Fin n → E} (hx : Cn x) : 0 ≤ time (sm x) := by rw [sm_time]; exact Finset.sum_nonneg fun i _ => cone_time (hx i)
def dm (η : ℝ) (ψ : D0) : D0 := ⟨fun n x => ((Real.exp (-max η 0 * time (sm x)) : ℝ) : ℂ) * ψ.1 n x, by
  have hb : ∀ (n) (x : Fin n → E), Cn x → ‖((Real.exp (-max η 0 * time (sm x)) : ℝ) : ℂ) * ψ.1 n x‖ ≤ ‖ψ.1 n x‖ := fun n x hx => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
    have := mul_nonneg (le_max_right η 0) (sm_nn hx); linarith
  refine ⟨fun n => ?_, fun n σ x => ?_, ?_, fun k => ?_⟩
  · exact (Complex.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul (time_cont.measurable.comp (sm_meas n))))).mul (ψ.2.1 n)
  · beta_reduce; rw [ψ.2.2.1 n σ x]; congr 4; unfold sm; exact congrArg time (Equiv.sum_comp σ x)
  · obtain ⟨N, hN⟩ := ψ.2.2.2.1; exact ⟨N, fun n hn => by funext x; beta_reduce; rw [hN n hn]; exact mul_zero _⟩
  · obtain ⟨C, hC⟩ := ψ.2.2.2.2 k
    exact ⟨C, fun n x hx => le_trans (mul_le_mul_of_nonneg_right (hb n x hx) (pow_nonneg (by linarith [W_one hx]) k)) (hC n x hx)⟩⟩
lemma dm_apply {η : ℝ} (hη : 0 ≤ η) (ψ : D0) (n) (x : Fin n → E) : (dm η ψ).1 n x = ((Real.exp (-η * time (sm x)) : ℝ) : ℂ) * ψ.1 n x := by
  change ((Real.exp (-max η 0 * time (sm x)) : ℝ) : ℂ) * _ = _; rw [max_eq_left hη]
lemma dm_zero (η : ℝ) (ψ : D0) (x : Fin 0 → E) : (dm η ψ).1 0 x = ψ.1 0 x := by
  change ((Real.exp (-max η 0 * time (sm x)) : ℝ) : ℂ) * _ = _
  have : time (sm x) = 0 := by rw [sm_time]; simp
  rw [this]; simp
theorem Cv.dm {ψ : ℝ → D0} {φ : D0} (h : Cv l ψ φ) {η : ℝ → ℝ} (hη : Tendsto η l (𝓝 0)) : Cv l (fun r => YMFree.dm (η r) (ψ r)) φ := by
  obtain ⟨N, hN⟩ := h.num
  refine ⟨⟨N, fun r n hn => by funext x; change _ * (ψ r).1 n x = 0; rw [hN r n hn]; exact mul_zero _⟩, fun k => ?_, fun n x hx => ?_⟩
  · obtain ⟨C, hC⟩ := h.bd k
    refine ⟨C, fun r n x hx => le_trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith [W_one hx]) k)) (hC r n x hx)⟩
    change ‖((Real.exp (-max (η r) 0 * time (sm x)) : ℝ) : ℂ) * _‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
    have := mul_nonneg (le_max_right (η r) 0) (sm_nn hx); linarith
  · have h1 : Tendsto (fun r => ((Real.exp (-max (η r) 0 * time (sm x)) : ℝ) : ℂ)) l (𝓝 1) := by
      have h2 : Continuous fun t : ℝ => ((Real.exp (-max t 0 * time (sm x)) : ℝ) : ℂ) := by fun_prop
      have h3 := (h2.tendsto 0).comp hη
      simpa [Function.comp_def] using h3
    have h4 := h1.mul (h.lim n x hx)
    rw [one_mul] at h4; exact h4
end OMA.YMFree
end
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills YangMills.FieldSystem
open MeasureTheory Set Filter Complex
open scoped Topology InnerProductSpace ContDiff
noncomputable section
/-! Boundary values: the continuation tends to the vacuum expectations of the smeared fields. -/
namespace OMA.YMFree
variable {ν : Measure E}

section
variable {n : ℕ}
def zt (y : Fin n → E) (h : Fin n → ℝ) : Fin n → ℂ := fun i => ((time (y i) : ℝ) : ℂ) + ((h i : ℝ) : ℂ) * I
def cL (y : Fin n → E) (h : Fin n → ℝ) (a : Leg (Fin n)) (P : E) : ℂ := a.2.1 P * ez (zt y h a.1) (spatial (y a.1)) P
abbrev gL (ν : Measure E) (y : Fin n → E) (h : Fin n → ℝ) := gC ν (zt y h) fun i => spatial (y i)
/-- The state made by the fields at the points `y`, with imaginary times `h`. -/
def Sta (ν : Measure E) (y : Fin n → E) (h : Fin n → ℝ) (J : List (ℂ × List (Leg (Fin n)))) : Raw := St (gL ν y h) (cL y h) J
lemma zt_im (y : Fin n → E) (h : Fin n → ℝ) (i) : (zt y h i).im = h i := by unfold zt; simp
lemma cL_meas (h : Fin n → ℝ) (a : Leg (Fin n)) : Measurable fun z : (Fin n → E) × E => cL z.1 h a z.2 := by
  have h1 : Continuous fun z : (Fin n → E) × E => (((zt z.1 h a.1, spatial (z.1 a.1)), z.2) : (ℂ × Space) × E) := by
    have := time_cont; have := spatial_cont; unfold zt; fun_prop
  exact ((P1_pol a.2.2).meas.comp measurable_snd).mul (ez_cont.comp h1).measurable
lemma gL_meas (hν : Good ν) (h : Fin n → ℝ) (a b : Leg (Fin n)) : Measurable fun y : Fin n → E => gL ν y h a b := by
  by_cases hab : a.1 < b.1
  · have h1 : Continuous fun y : Fin n → E => ((zt y h b.1 - zt y h a.1, spatial (y b.1) - spatial (y a.1)) : ℂ × Space) := by
      have := time_cont; have := spatial_cont; unfold zt; fun_prop
    have h2 := Measurable.comp (g := fun v : ℂ × Space => IQ ν (Qp a.2 b.2) v.1 v.2) (f := fun y : Fin n → E => ((zt y h b.1 - zt y h a.1, spatial (y b.1) - spatial (y a.1)) : ℂ × Space)) (IQ_meas hν (P1_pol (Qp_P1 a.2 b.2))) h1.measurable
    have e : (fun y : Fin n → E => gL ν y h a b) = (fun v : ℂ × Space => IQ ν (Qp a.2 b.2) v.1 v.2) ∘ fun y : Fin n → E => ((zt y h b.1 - zt y h a.1, spatial (y b.1) - spatial (y a.1)) : ℂ × Space) := by
      funext y; simp only [gL, gC, if_pos hab, Function.comp_apply]
    rw [e]; exact h2
  · have e : (fun y : Fin n → E => gL ν y h a b) = fun _ => 0 := by funext y; simp only [gL, gC, if_neg hab]
    rw [e]; exact measurable_const
lemma Sta_meas (hν : Good ν) (h : Fin n → ℝ) (J) (k : ℕ) : Measurable fun z : (Fin n → E) × (Fin k → E) => Sta ν z.1 h J k z.2 := by
  have h1 := fun L => PH_meas (Y := Fin n → E) (g := fun y => gL ν y h) (c := fun y => cL y h) (gL_meas hν h) (cL_meas h) L k
  have h2 := list_meas (X := (Fin n → E) × (Fin k → E)) J (fun j z => j.1 * PH (gL ν z.1 h) (cL z.1 h) j.2 k z.2) fun j _ => (h1 j.2).const_mul j.1
  unfold Sta St; exact h2
lemma Sta_bd (hν : Good ν) {h : Fin n → ℝ} (h0 : ∀ i, 0 < h i) (hm : StrictMono h) (K : ℕ) : ∀ J, ∃ C, 0 ≤ C ∧ ∀ y, RB C K (Sta ν y h J)
  | [] => ⟨0, le_rfl, fun y k x hx => by change ‖(0:ℂ)‖ * _ ≤ 0; simp⟩
  | j :: J => by
    obtain ⟨C, hC0, hC⟩ := Sta_bd hν h0 hm K J
    obtain ⟨D, hD0, hD⟩ := PH_bd (Y := Fin n → E) (g := fun y => gL ν y h) (c := fun y => cL y h) K (fun a b => by
        by_cases hab : a.1 < b.1
        · refine ⟨∫ P, ‖Qp a.2 b.2 P‖ * Real.exp (-(h b.1 - h a.1) * time P) ∂ν, fun y => ?_⟩
          simp only [gL, gC, if_pos hab]
          have := IQ_bd hν (Q := Qp a.2 b.2) (zt y h b.1 - zt y h a.1) (spatial (y b.1) - spatial (y a.1))
          rwa [Complex.sub_im, zt_im, zt_im] at this
        · exact ⟨0, fun y => by simp only [gL, gC, if_neg hab]; simp⟩)
      (fun a => by
        obtain ⟨B, M, hB⟩ := P1_pol a.2.2
        obtain ⟨C, hC, hC'⟩ := exp_poly (M + K) (h0 a.1)
        refine ⟨B * 2 ^ M * C, fun y P hP => ?_⟩
        have ht := cone_time hP; have h1 := hB.one
        have h3 : (1 + ‖P‖) ^ M ≤ 2 ^ M * (1 + time P) ^ M := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (cone_two hP) M
        unfold cL; rw [norm_mul, ez_norm, zt_im]
        have h4 : ((1 + time P) ^ 10)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
        calc _ ≤ B * (2 ^ M * (1 + time P) ^ M) * Real.exp (-h a.1 * time P) * (1 + time P) ^ K := by gcongr; exact (hB.bd P).trans (by gcongr)
          _ = B * 2 ^ M * (Real.exp (-h a.1 * time P) * (1 + time P) ^ (M + K)) := by rw [pow_add]; ring
          _ ≤ B * 2 ^ M * (C * ((1 + time P) ^ 10)⁻¹) := mul_le_mul_of_nonneg_left (hC' _ ht) (by positivity)
          _ ≤ B * 2 ^ M * (C * 1) := by gcongr
          _ = _ := by ring) j.2
    refine ⟨‖j.1‖ * D + C, by positivity, fun y k x hx => ?_⟩
    have hW := W_one hx
    change ‖j.1 * PH _ _ j.2 k x + Sta ν y h J k x‖ * _ ≤ _
    calc _ ≤ (‖j.1‖ * ‖PH (gL ν y h) (cL y h) j.2 k x‖ + ‖Sta ν y h J k x‖) * W x ^ K := by gcongr; exact (norm_add_le _ _).trans (by rw [norm_mul])
      _ = ‖j.1‖ * (‖PH (gL ν y h) (cL y h) j.2 k x‖ * W x ^ K) + ‖Sta ν y h J k x‖ * W x ^ K := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hD y k x hx) (norm_nonneg _)) (hC y k x hx)
def tn (f : Fin n → TestFunction) (y : Fin n → E) : ℂ := ∏ i, f i (y i)
lemma tn_meas (f : Fin n → TestFunction) : Measurable (tn f) := Finset.measurable_prod _ fun i _ => (f i).continuous.measurable.comp (measurable_pi_apply i)
lemma tn_int (f : Fin n → TestFunction) : Integrable fun y => ‖tn f y‖ := by
  have h : Integrable (tn f) := Integrable.fintype_prod (f := fun i => (f i : E → ℂ)) fun i => (f i).integrable
  exact h.norm
lemma Sta_int (hν : Good ν) {h : Fin n → ℝ} (h0 : ∀ i, 0 < h i) (hm : StrictMono h) (f : Fin n → TestFunction) (J) {k : ℕ} {x : Fin k → E} (hx : Cn x) : Integrable fun y => tn f y * Sta ν y h J k x := by
  obtain ⟨C, hC0, hC⟩ := Sta_bd hν h0 hm 0 J
  refine ((tn_int f).mul_const C).mono' ((tn_meas f).mul ((Sta_meas hν h J k).comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  have := hC y k x hx
  rw [pow_zero, mul_one] at this
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
lemma vl_succ (a : Fin (n+1) → Lb) : vl a = (0, a 0) :: (vl fun i => a i.succ).map fun v => (v.1.succ, v.2) := by
  unfold vl; rw [List.ofFn_succ, List.map_ofFn]; rfl

/-! ### One more vertex -/
def ext0 (h : Fin n → ℝ) : Fin (n+1) → ℝ := Fin.cons 0 h
lemma Sta_tail (y : Fin (n+1) → E) (h : Fin n → ℝ) (J) : Sta ν (fun i => y i.succ) h J = Sta ν y (ext0 h) (J.map fun j => (j.1, j.2.map (rl Fin.succ))) := by
  funext k w
  unfold Sta St; rw [List.map_map]; congr 1; refine List.map_congr_left fun j _ => ?_
  change _ = j.1 * PH _ _ (j.2.map (rl Fin.succ)) k w
  rw [PH_map]
  have e1 : (fun a b => gL ν y (ext0 h) (rl Fin.succ a) (rl Fin.succ b)) = gL ν (fun i => y i.succ) h := by
    funext a b; unfold gL gC rl; simp only [Fin.succ_lt_succ_iff]; rfl
  rw [e1]; rfl
lemma ez_zero (P : E) : ez 0 0 P = 1 := by unfold ez; simp
theorem vertex (hν : Good ν) (t : Tm) (y : Fin (n+1) → E) {h : Fin n → ℝ} (h0 : ∀ i, 0 < h i) (J : List (ℂ × List (Leg (Fin n)))) (k) (x : Fin k → E) :
    Nk ν t.1 (tk t).1 (fun k w => Xi (ez (-((time (y 0) : ℝ) : ℂ)) (-spatial (y 0))) w * Sta ν (fun i => y i.succ) h J k w) k x =
      Xi (ez (-((time (y 0) : ℝ) : ℂ)) (-spatial (y 0))) x * Sta ν y (ext0 h) (J.map fun j => (j.1, vt 0 t ++ j.2.map (rl Fin.succ))) k x := by
  rw [Sta_tail]
  have hz : zt y (ext0 h) 0 = ((time (y 0) : ℝ) : ℂ) := by unfold zt ext0; simp
  have H := Nk_St (ν := ν) (gL ν y (ext0 h)) (cL y (ext0 h)) (ez (-((time (y 0) : ℝ) : ℂ)) (-spatial (y 0))) t.1 (fun i => (t.2 i).1) (fun i => ((0 : Fin (n+1)), t.2 i))
    (J.map fun j => (j.1, j.2.map (rl Fin.succ))) (fun i P => ?_) (fun i j => ?_) (fun i j hj b hb => ?_) k x
  · refine H.trans ?_; unfold Sta; rw [List.map_map]; rfl
  · unfold cL; rw [hz, mul_left_comm, ← ez_add, neg_add_cancel, neg_add_cancel, ez_zero, mul_one]
  · unfold gL gC; rw [if_neg (lt_irrefl _)]
  · obtain ⟨j', _, rfl⟩ := List.mem_map.1 hj
    obtain ⟨b', _, rfl⟩ := List.mem_map.1 hb
    have e : (fun P => (t.2 i).1 (-P) * (ez (-((time (y 0) : ℝ) : ℂ)) (-spatial (y 0)) P * cL y (ext0 h) (rl Fin.succ b') P)) =
        fun P => Qp (t.2 i) b'.2 P * ez (zt y (ext0 h) b'.1.succ - zt y (ext0 h) 0) (spatial (y b'.1.succ) - spatial (y 0)) P := by
      funext P
      have : ez (zt y (ext0 h) b'.1.succ - zt y (ext0 h) 0) (spatial (y b'.1.succ) - spatial (y 0)) P = ez (-((time (y 0) : ℝ) : ℂ)) (-spatial (y 0)) P * ez (zt y (ext0 h) b'.1.succ) (spatial (y b'.1.succ)) P := by
        rw [← ez_add, hz]; congr 1 <;> abel
      rw [this]; unfold cL rl Qp; ring
    rw [e]
    refine ⟨ez_int hν (P1_pol (Qp_P1 _ _)) ?_ _, ?_⟩
    · rw [Complex.sub_im, zt_im, zt_im]; change 0 < h b'.1 - 0; rw [sub_zero]; exact h0 _
    · change (if (0 : Fin (n+1)) < b'.1.succ then _ else _) = _
      rw [if_pos (Fin.succ_pos _)]; rfl
lemma Xi_ch (y : E) {k : ℕ} (w : Fin k → E) : ch y (-sm w) = Xi (ez (-((time y : ℝ) : ℂ)) (-spatial y)) w := by
  have h1 : ∀ P, ez (-((time y : ℝ) : ℂ)) (-spatial y) P = ch y (-P) := fun P => by
    unfold ez ch; rw [inner_neg_right, inner_neg_left, inner_split]; congr 1; push_cast; ring
  unfold Xi; simp only [h1]
  unfold sm ch; rw [← Complex.exp_sum, inner_neg_left, sum_inner]; congr 1; push_cast; rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [inner_neg_left]; push_cast; ring
lemma Sta_shift (y : Fin n → E) (h : Fin n → ℝ) (s : ℝ) (J) (k) (x : Fin k → E) : Sta ν y (fun i => h i + s) J k x = ((Real.exp (-s * time (sm x)) : ℝ) : ℂ) * Sta ν y h J k x := by
  have e1 : gL ν y (fun i => h i + s) = gL ν y h := by
    have : ∀ a b : Fin n, zt y (fun i => h i + s) b - zt y (fun i => h i + s) a = zt y h b - zt y h a := fun a b => by unfold zt; push_cast; ring
    funext a b; unfold gL gC; rw [this]
  have e2 : cL y (fun i => h i + s) = fun a P => cL y h a P * ez (((s : ℝ) : ℂ) * I) 0 P := by
    funext a P; unfold cL; rw [mul_assoc, ← ez_add, add_zero]; congr 2; unfold zt; push_cast; ring
  have e3 : Xi (ez (((s : ℝ) : ℂ) * I) 0) x = ((Real.exp (-s * time (sm x)) : ℝ) : ℂ) := by
    unfold Xi ez; rw [← Complex.exp_sum, sm_time, Complex.ofReal_exp]; congr 1
    rw [Finset.mul_sum]; push_cast
    exact Finset.sum_congr rfl fun i _ => by rw [inner_zero_right]; push_cast; linear_combination (((time (x i) : ℝ) : ℂ) * s) * Complex.I_sq
  unfold Sta St; rw [e1, e2, ← e3, ← List.sum_map_mul_left]; congr 1
  exact List.map_congr_left fun j _ => by rw [PH_scale]; ring
end

/-! ### The smeared words -/
def Sn (hν : Good ν) : (n : ℕ) → (Fin n → Lb) → (Fin n → TestFunction) → (Fin n → ℝ) → D0
  | 0, _, _, _ => om
  | n+1, a, f, h => dm (h 0) (wop hν (a 0) (f 0) (Sn hν n (fun i => a i.succ) (fun i => f i.succ) fun i => h i.succ - h 0))
def Wn (hν : Good ν) : (n : ℕ) → (Fin n → Lb) → (Fin n → TestFunction) → D0
  | 0, _, _ => om
  | n+1, a, f => wop hν (a 0) (f 0) (Wn hν n (fun i => a i.succ) fun i => f i.succ)
lemma Sn_lim (hν : Good ν) : ∀ (n) (a : Fin n → Lb) (f : Fin n → TestFunction) (h : Fin n → ℝ), Cv (𝓝[>] (0:ℝ)) (fun r => Sn hν n a f fun i => r * h i) (Wn hν n a f)
  | 0, a, f, h => Cv.const om
  | n+1, a, f, h => by
    have IH := Sn_lim hν n (fun i => a i.succ) (fun i => f i.succ) fun i => h i.succ - h 0
    simp only [mul_sub] at IH
    refine (IH.wop hν (a 0) (f 0)).dm (η := fun r => r * h 0) ?_
    have : Tendsto (fun r : ℝ => r * h 0) (𝓝 0) (𝓝 (0 * h 0)) := tendsto_id.mul_const _
    rw [zero_mul] at this; exact this.mono_left nhdsWithin_le_nhds
lemma list_D0 {α : Type} (L : List α) (F : α → D0) (k) (x : Fin k → E) : ((L.map F).sum : D0).1 k x = (L.map fun a => (F a).1 k x).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ← ih]; rfl
lemma list_int {α X : Type} [MeasurableSpace X] {μ : Measure X} (J : List α) (F : α → X → ℂ) (h : ∀ a ∈ J, Integrable (F a) μ) : Integrable (fun y => (J.map fun a => F a y).sum) μ ∧ ∫ y, (J.map fun a => F a y).sum ∂μ = (J.map fun a => ∫ y, F a y ∂μ).sum := by
  induction J with
  | nil => simp
  | cons a J ih =>
    obtain ⟨h1, h2⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have h3 := h a List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]
    exact ⟨h3.add h1, by rw [integral_add h3 h1, h2]⟩
lemma pi_split {n : ℕ} (F : E → ℂ) (G : (Fin n → E) → ℂ) : (∫ y, F y) * ∫ y, G y = ∫ y : Fin (n+1) → E, F (y 0) * G fun i => y i.succ := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => E) 0).integral_comp' (g := fun z : E × (Fin n → E) => F z.1 * G z.2)
  rw [← integral_prod_mul]; exact h.symm
/-- The smeared state one vertex further. -/
lemma one_prod (hν : Good ν) {n : ℕ} (f : Fin (n+1) → TestFunction) {h' : Fin n → ℝ} (hp : ∀ i, 0 < h' i) (hm' : StrictMono h') (J : List (ℂ × List (Leg (Fin n)))) (S : D0)
    (IH : ∀ k (x : Fin k → E), Cn x → S.1 k x = ∫ y, tn (fun i => f i.succ) y * Sta ν y h' J k x) (t : Tm) {k : ℕ} {x : Fin k → E} (hx : Cn x) :
    (Wp hν (tk t).1 (Kp_KG (tk t).2) (f 0) S).1 k x = ∫ y, tn f y * Sta ν y (ext0 h') (J.map fun j => (j.1, vt (0 : Fin (n+1)) t ++ j.2.map (rl Fin.succ))) k x := by
  haveI := hν.sf
  obtain ⟨B, M, hB⟩ := (Kp_KG (tk t).2).bd
  obtain ⟨C, hC0, hC⟩ := Sta_bd hν hp hm' (t.1 * (M+10)) J
  let Ψ : (Fin (n+1) → E) → Raw := fun y k w => (f 0 (y 0) * ch (y 0) (sm x - sm w)) * (tn (fun i => f i.succ) (fun i => y i.succ) * Sta ν (fun i => y i.succ) h' J k w)
  have e0 : ∀ y : Fin (n+1) → E, tn f y = f 0 (y 0) * tn (fun i => f i.succ) fun i => y i.succ := fun y => Fin.prod_univ_succ _
  have hsucc : Measurable fun y : Fin (n+1) → E => fun i : Fin n => y i.succ := measurable_pi_lambda _ fun i => measurable_pi_apply _
  have hΨ : ∀ k, Measurable fun z : (Fin (n+1) → E) × (Fin k → E) => Ψ z.1 k z.2 := fun k => by
    have m1 : Measurable fun z : (Fin (n+1) → E) × (Fin k → E) => f 0 (z.1 0) := (f 0).continuous.measurable.comp ((measurable_pi_apply 0).comp measurable_fst)
    have m2 : Measurable fun z : (Fin (n+1) → E) × (Fin k → E) => ch (z.1 0) (sm x - sm z.2) :=
      Measurable.comp (g := fun v : E × E => ch v.1 v.2) (f := fun z : (Fin (n+1) → E) × (Fin k → E) => (z.1 0, sm x - sm z.2)) ch_cont.measurable (((measurable_pi_apply 0).comp measurable_fst).prodMk (measurable_const.sub ((sm_meas k).comp measurable_snd)))
    have m3 : Measurable fun z : (Fin (n+1) → E) × (Fin k → E) => tn (fun i => f i.succ) fun i => z.1 i.succ := (tn_meas _).comp (hsucc.comp measurable_fst)
    have m4 : Measurable fun z : (Fin (n+1) → E) × (Fin k → E) => Sta ν (fun i => z.1 i.succ) h' J k z.2 :=
      Measurable.comp (g := fun v : (Fin n → E) × (Fin k → E) => Sta ν v.1 h' J k v.2) (f := fun z : (Fin (n+1) → E) × (Fin k → E) => (fun i : Fin n => z.1 i.succ, z.2)) (Sta_meas hν h' J k) ((hsucc.comp measurable_fst).prodMk measurable_snd)
    exact (m1.mul m2).mul (m3.mul m4)
  have hbd : ∀ y, RB (‖tn f y‖ * C) (t.1 * (M+10)) (Ψ y) := fun y k w hw => by
    have h3 := hC (fun i => y i.succ) k w hw
    change ‖(_ * _) * (_ * _)‖ * _ ≤ _
    rw [norm_mul, norm_mul, norm_mul, ch_norm, mul_one, e0, norm_mul]
    calc _ = ‖f 0 (y 0)‖ * ‖tn (fun i => f i.succ) fun i => y i.succ‖ * (‖Sta ν (fun i => y i.succ) h' J k w‖ * W w ^ (t.1 * (M+10))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  rw [Wp_on hν _ _ _ _ hx, Nk_congr hν t.1 (tk t).1 (Th (f 0) S.1 (sm x)) (fun k w => ∫ y, Ψ y k w) (fun k w hw => by
    unfold Th; rw [IH k w hw, hat_ch]; exact pi_split (fun y => f 0 y * ch y (sm x - sm w)) fun y => tn (fun i => f i.succ) y * Sta ν y h' J k w) k x hx]
  refine (Nk_integral hν M volume t.1 Ψ (fun y => ‖tn f y‖ * C) (Kp_KG (tk t).2).meas hB hΨ ((tn_int f).mul_const C) hbd k x hx).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  beta_reduce
  have e1 : Ψ y = fun k w => (tn f y * ch (y 0) (sm x)) * (Xi (ez (-((time (y 0) : ℝ) : ℂ)) (-spatial (y 0))) w * Sta ν (fun i => y i.succ) h' J k w) := by
    funext k w; change (_ * ch (y 0) (sm x - sm w)) * _ = _
    rw [sub_eq_add_neg, ch_add, Xi_ch, e0]; ring
  rw [e1, Nk_sf, vertex hν t y hp J k x, ← Xi_ch]
  have := ch_neg (y 0) (sm x)
  linear_combination (tn f y * Sta ν y (ext0 h') (J.map fun j => (j.1, vt (0 : Fin (n+1)) t ++ j.2.map (rl Fin.succ))) k x) * this
theorem Sn_eq (hν : Good ν) : ∀ (n) (a : Fin n → Lb) (f : Fin n → TestFunction) (h : Fin n → ℝ), (∀ i, 0 < h i) → StrictMono h → ∀ k (x : Fin k → E), Cn x →
    (Sn hν n a f h).1 k x = ∫ y, tn f y * Sta ν y h (Jl (vl a)) k x
  | 0, a, f, h, _, _, k, x, _ => by
    have e : ∀ y : Fin 0 → E, tn f y * Sta ν y h (Jl (vl a)) k x = om0 k x := fun y => by
      change (∏ i : Fin 0, _) * (1 * om0 k x + 0) = _; simp
    simp only [e, integral_const]; change om0 k x = _; simp [Measure.real, volume_pi]
  | n+1, a, f, h, h0, hm, k, x, hx => by
    haveI := hν.sf
    let h' : Fin n → ℝ := fun i => h i.succ - h 0
    have hp : ∀ i, 0 < h' i := fun i => sub_pos.2 (hm (Fin.succ_pos i))
    have hm' : StrictMono h' := fun i j hij => sub_lt_sub_right (hm (Fin.succ_lt_succ_iff.2 hij)) _
    let J := Jl (vl fun i => a i.succ)
    let S := Sn hν n (fun i => a i.succ) (fun i => f i.succ) h'
    have IH : ∀ k (x : Fin k → E), Cn x → S.1 k x = ∫ y, tn (fun i => f i.succ) y * Sta ν y h' J k x := Sn_eq hν n _ _ h' hp hm'
    let Jt := fun t : Tm => J.map fun j => (j.1, vt (0 : Fin (n+1)) t ++ j.2.map (rl Fin.succ))
    have hh : (fun i => ext0 h' i + h 0) = h := by
      funext i; refine Fin.cases ?_ (fun j => ?_) i
      · change 0 + h 0 = h 0; rw [zero_add]
      · change h j.succ - h 0 + h 0 = _; ring
    -- one product
    have key : ∀ t : Tm, (Wp hν (tk t).1 (Kp_KG (tk t).2) (f 0) S).1 k x = ∫ y, tn f y * Sta ν y (ext0 h') (Jt t) k x := fun t => one_prod hν f hp hm' J S IH t hx
    have hd : (Sn hν (n+1) a f h).1 k x = ((Real.exp (-h 0 * time (sm x)) : ℝ) : ℂ) * (wop hν (a 0) (f 0) S).1 k x := dm_apply (h0 0).le _ _ _
    have hs : ∀ (t : Tm) y, ((Real.exp (-h 0 * time (sm x)) : ℝ) : ℂ) * Sta ν y (ext0 h') (Jt t) k x = Sta ν y h (Jt t) k x := fun t y => by
      rw [← Sta_shift, hh]
    have hJ : ∀ y, Sta ν y h (Jl (vl a)) k x = ((rep (a 0)).map fun r => r.1 * Sta ν y h (Jt r.2) k x).sum := fun y => by
      rw [vl_succ, Jl, Jl_map]
      unfold Sta St; rw [sum_flat]; congr 1; refine List.map_congr_left fun r _ => ?_
      rw [List.map_map, List.map_map, ← List.sum_map_mul_left]; simp only [Jt, List.map_map]; congr 1
      refine List.map_congr_left fun j _ => ?_
      change r.1 * j.1 * _ = r.1 * (j.1 * _); rw [mul_assoc]
    rw [hd, wop_rep, list_D0, ← List.sum_map_mul_left]
    have h5 := (list_int (μ := volume) (rep (a 0)) (fun r y => r.1 * (tn f y * Sta ν y h (Jt r.2) k x)) fun r _ => (Sta_int hν h0 hm f (Jt r.2) hx).const_mul _).2
    have h6 : ∀ y, tn f y * Sta ν y h (Jl (vl a)) k x = ((rep (a 0)).map fun r => r.1 * (tn f y * Sta ν y h (Jt r.2) k x)).sum := fun y => by
      rw [hJ, ← List.sum_map_mul_left]; congr 1; exact List.map_congr_left fun r _ => by ring
    simp only [h6]; rw [h5]; congr 1; refine List.map_congr_left fun r _ => ?_
    change _ * (r.1 * (Wp hν _ _ _ S).1 k x) = _
    rw [key, integral_const_mul, mul_left_comm, ← integral_const_mul]; congr 2; funext y
    rw [mul_left_comm, hs]
lemma om_inner (hν : Good ν) (ψ : D0) : inner ℂ (emb hν om) (emb hν ψ) = ψ.1 0 Fin.elim0 := by
  rw [emb_sum hν om ψ (N := 1) fun n hn => by match n, hn with | n+1, _ => rfl]
  have : ∀ x : Fin 0 → E, (starRingEnd ℂ) (om.1 0 x) * ψ.1 0 x = ψ.1 0 Fin.elim0 := fun x => by
    rw [Subsingleton.elim x Fin.elim0]; change (starRingEnd ℂ) 1 * _ = _; simp
  simp [this, Measure.real]
lemma Wn_word (hν : Good ν) : ∀ (n) (a : Fin n → Lb) (f : Fin n → TestFunction), (wfields hν).word (List.ofFn fun i => (a i, f i)) = Wn hν n a f
  | 0, a, f => rfl
  | n+1, a, f => by rw [List.ofFn_succ]; exact congrArg (wop hν (a 0) (f 0)) (Wn_word hν n _ _)
/-- **Boundary values.** -/
theorem Cont_boundary (hν : Good ν) {n : ℕ} (a : Fin n → Lb) (h : Fin n → ℝ) (hm : StrictMono h) (f : Fin n → TestFunction) :
    Tendsto (fun r : ℝ => ∫ y : Fin n → E, Cont ν a (fun i => ((time (y i) : ℝ) : ℂ) + ((r * h i : ℝ) : ℂ) * I) (fun i => spatial (y i)) * ∏ i, f i (y i)) (𝓝[>] 0)
      (𝓝 ((wfields hν).system.vacuumExpectation (Labels := wlab) a f)) := by
  obtain ⟨m, hm0⟩ := (Set.finite_range h).bddBelow
  let h' : Fin n → ℝ := fun i => h i - (m - 1)
  have hp : ∀ i, 0 < h' i := fun i => by have := hm0 (mem_range_self i); change 0 < h i - (m - 1); linarith
  have hv : (wfields hν).system.vacuumExpectation (Labels := wlab) a f = (Wn hν n a f).1 0 Fin.elim0 := by
    unfold vacuumExpectation; rw [PreFields.vector_eq, Wn_word]; exact om_inner hν _
  rw [hv]
  refine ((Sn_lim hν n a f h').lim 0 Fin.elim0 fun i => i.elim0).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  rw [Sn_eq hν n a f _ (fun i => mul_pos hr' (hp i)) (fun i j hij => mul_lt_mul_of_pos_left (sub_lt_sub_right (hm hij) _) hr') 0 _ fun i => i.elim0]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  beta_reduce; rw [mul_comm]; congr 1
  have e : gL ν y (fun i => r * h' i) = gC ν (fun i => ((time (y i) : ℝ) : ℂ) + ((r * h i : ℝ) : ℂ) * I) fun i => spatial (y i) := by
    funext u v; unfold gL gC
    have : zt y (fun i => r * h' i) v.1 - zt y (fun i => r * h' i) u.1 = (((time (y v.1) : ℝ) : ℂ) + ((r * h v.1 : ℝ) : ℂ) * I) - (((time (y u.1) : ℝ) : ℂ) + ((r * h u.1 : ℝ) : ℂ) * I) := by
      unfold zt; simp only [h']; push_cast; ring
    rw [this]
  unfold Sta St Cont cor; rw [e]; congr 1; exact List.map_congr_left fun j _ => by rw [PH_zero]
end OMA.YMFree
end
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills YangMills.FieldSystem
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal SchwartzMap FourierTransform
noncomputable section
/-! Every nonzero product of derivatives acts nontrivially. -/
namespace OMA.YMFree
variable {ν : Measure E}

/-! ### Action on the vacuum -/
lemma Nk_vac0 {ψ : Raw} (h : ∀ n, ψ (n+1) = 0) : ∀ (m : ℕ) (p : Ker m) (n) (x : Fin n → E), n ≠ m → Nk ν m p ψ n x = 0
  | 0, p, n, x, hn => by
    match n, x, hn with
    | n+1, x, hn => change _ * ψ (n+1) x = 0; rw [h n]; exact mul_zero _
  | m+1, p, n, x, hn => by
    have e : ∀ y, Nk ν m (hd (-y) p) (sh y ψ) n x = 0 := fun y => by
      have hz : sh y ψ = fun k w => 0 * sh y ψ k w := by funext k w; change ψ (k+1) _ = 0 * ψ (k+1) _; rw [h k]; simp
      rw [hz, Nk_sf, zero_mul]
    change crp _ n x + ∫ y, Nk ν m (hd (-y) p) (sh y ψ) n x ∂ν = 0
    simp only [e, integral_zero, add_zero]
    match n, x, hn with
    | 0, x, hn => rfl
    | n+1, x, hn => exact Finset.sum_eq_zero fun i _ => Nk_vac0 h m _ n _ (by omega)
lemma Nk_vac {ψ : Raw} {c : ℂ} (h : ∀ n, ψ (n+1) = 0) (h0 : ∀ x, ψ 0 x = c) : ∀ (m : ℕ) (p : Ker m), (∀ (σ : Equiv.Perm (Fin m)) z, p (z ∘ σ) = p z) → ∀ x : Fin m → E, Nk ν m p ψ m x = (m.factorial : ℂ) * p x * c
  | 0, p, _, x => by change p _ * ψ 0 x = _; rw [h0, Subsingleton.elim (Fin.elim0 : Fin 0 → E) x]; simp
  | m+1, p, hp, x => by
    have e : ∀ y, Nk ν m (hd (-y) p) (sh y ψ) (m+1) x = 0 := fun y => by
      have hz : sh y ψ = fun k w => 0 * sh y ψ k w := by funext k w; change ψ (k+1) _ = 0 * ψ (k+1) _; rw [h k]; simp
      rw [hz, Nk_sf, zero_mul]
    change (∑ i, Nk ν m (hd (x i) p) ψ m (rem i x)) + ∫ y, Nk ν m (hd (-y) p) (sh y ψ) (m+1) x ∂ν = _
    simp only [e, integral_zero, add_zero]
    have h1 : ∀ i, Nk ν m (hd (x i) p) ψ m (rem i x) = (m.factorial : ℂ) * p x * c := fun i => by
      rw [Nk_vac h h0 m (hd (x i) p) (fun σ z => ?_)]
      · congr 2
        obtain ⟨τ, hτ⟩ := perm_insert i
        have h2 : (i.insertNth (x i) (rem i x) : Fin (m+1) → E) = x := Fin.insertNth_self_removeNth i x
        have h3 := hp τ (ins (x i) (rem i x))
        rw [← hτ, h2] at h3; exact h3.symm
      · obtain ⟨τ, hτ⟩ := perm_ins σ
        exact (congrArg p (hτ (x i) z)).trans (hp τ _)
    simp only [h1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.factorial_succ]; push_cast; ring
lemma wop_vac (hν : Good ν) (l : Lb) (f : TestFunction) {n : ℕ} {x : Fin n → E} (hx : Cn x) : (wop hν l f om).1 n x = (n.factorial : ℂ) * (l n).1 x * hat (-tau) f (sm x) := by
  induction l using lb_ind with
  | zero => simp
  | add l k h1 h2 => 
    have : (wop hν (l + k) f om).1 n x = (wop hν l f om).1 n x + (wop hν k f om).1 n x := by rw [map_add]; rfl
    rw [this, h1, h2, DFinsupp.add_apply]; change _ = _ * ((l n).1 x + (k n).1 x) * _; ring
  | single m p =>
    rw [wop_single, Wp_on _ _ _ _ _ hx]
    have h : ∀ k, Th f om.1 (sm x) (k+1) = 0 := fun k => funext fun w => mul_zero _
    by_cases hn : n = m
    · subst hn
      rw [DFinsupp.single_eq_same, Nk_vac h (c := hat (-tau) f (sm x)) (fun w => ?_) _ p.1 p.2.2]
      change hat (-tau) f (sm x - sm w) * 1 = _
      have : sm w = 0 := by simp [sm]
      rw [this, sub_zero, mul_one]
    · rw [Nk_vac0 h _ _ _ _ hn, DFinsupp.single_eq_of_ne hn]; change 0 = _ * (0:ℂ) * _; ring

/-! ### Polynomials which vanish on an open set -/
def LP {V : Type} [AddCommGroup V] [Module ℝ V] (p : V → ℂ) : Prop := ∀ a b : V, ∃ Q : Polynomial ℂ, ∀ t : ℝ, p (a + t • b) = Q.eval (t:ℂ)
lemma P1_LP {q : E → ℂ} (hq : q ∈ P1) : LP q := by
  induction hq using Algebra.adjoin_induction with
  | mem q h =>
    obtain ⟨i, rfl⟩ := h
    exact fun a b => ⟨Polynomial.C (a i : ℂ) + Polynomial.X * Polynomial.C (b i : ℂ), fun t => by simp [co]; try ring⟩
  | algebraMap c => exact fun a b => ⟨Polynomial.C c, fun t => by simp⟩
  | add p q _ _ h1 h2 => intro a b; obtain ⟨P, hP⟩ := h1 a b; obtain ⟨Q, hQ⟩ := h2 a b; exact ⟨P + Q, fun t => by rw [Polynomial.eval_add, ← hP, ← hQ]; rfl⟩
  | mul p q _ _ h1 h2 => intro a b; obtain ⟨P, hP⟩ := h1 a b; obtain ⟨Q, hQ⟩ := h2 a b; exact ⟨P * Q, fun t => by rw [Polynomial.eval_mul, ← hP, ← hQ]; rfl⟩
lemma Kp_LP {m : ℕ} {p : Ker m} (hp : p ∈ Kp m) : LP p := by
  induction hp using Submodule.span_induction with
  | mem p h =>
    obtain ⟨q, hq, rfl⟩ := h
    intro a b
    choose Q hQ using fun i => P1_LP (hq i) (a i) (b i)
    exact ⟨∏ i, Q i, fun t => by rw [Polynomial.eval_prod]; exact Finset.prod_congr rfl fun i _ => hQ i t⟩
  | zero => exact fun a b => ⟨0, fun t => by simp⟩
  | add p q _ _ h1 h2 => intro a b; obtain ⟨P, hP⟩ := h1 a b; obtain ⟨Q, hQ⟩ := h2 a b; exact ⟨P + Q, fun t => by rw [Polynomial.eval_add, ← hP, ← hQ]; rfl⟩
  | smul c p _ h => intro a b; obtain ⟨P, hP⟩ := h a b; exact ⟨Polynomial.C c * P, fun t => by rw [Polynomial.eval_mul, Polynomial.eval_C, ← hP]; rfl⟩
lemma Kp_cont {m : ℕ} {p : Ker m} (hp : p ∈ Kp m) : Continuous p := by
  have h1 : ∀ q ∈ P1, Continuous q := fun q hq => by
    induction hq using Algebra.adjoin_induction with
    | mem q h => obtain ⟨a, rfl⟩ := h; unfold co; exact Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ a)
    | algebraMap c => exact continuous_const
    | add p q _ _ h1 h2 => exact h1.add h2
    | mul p q _ _ h1 h2 => exact h1.mul h2
  induction hp using Submodule.span_induction with
  | mem p h => obtain ⟨q, hq, rfl⟩ := h; exact continuous_finset_prod _ fun i _ => (h1 _ (hq i)).comp (continuous_apply i)
  | zero => exact continuous_const
  | add p q _ _ h1 h2 => exact h1.add h2
  | smul c p _ h => exact continuous_const.mul h
lemma LP_zero {m : ℕ} {p : Ker m} (hp : LP p) {U : Set (Fin m → E)} (hU : IsOpen U) {a : Fin m → E} (ha : a ∈ U) (h : ∀ z ∈ U, p z = 0) : p = 0 := by
  funext z
  obtain ⟨Q, hQ⟩ := hp a (z - a)
  have hc : Continuous fun t : ℝ => a + t • (z - a) := by fun_prop
  have hn : ∀ᶠ t : ℝ in 𝓝 0, a + t • (z - a) ∈ U := hc.continuousAt.eventually_mem (hU.mem_nhds (by simpa using ha))
  have h0 : Q = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot Q ?_
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hn
    have hinf : (Ioo (0:ℝ) ε).Infinite := Ioo_infinite hε
    refine (hinf.image (f := fun t : ℝ => (t:ℂ)) (Complex.ofReal_injective.injOn)).mono ?_
    rintro _ ⟨t, ht, rfl⟩
    change Q.eval (t:ℂ) = 0
    rw [← hQ]; exact h _ (hb (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2))
  have := hQ 1
  rw [h0, one_smul, add_sub_cancel] at this; rw [this]; simp

/-! ### The momentum measure charges open sets inside the cone -/
def Ic : Set E := {P | ‖spatial P‖ < time P}
lemma Ic_open : IsOpen Ic := isOpen_lt spatial_cont.norm time_cont
def Full (ν : Measure E) : Prop := ∀ O : Set E, IsOpen O → O ⊆ Ic → O.Nonempty → 0 < ν O
lemma nu_full {c : ℝ} (hc : 0 < c) : Full (nu c) := fun O hO hs hne => by
  by_contra h
  have h0 : nu c O = 0 := le_antisymm (not_lt.1 h) bot_le
  rw [nu, withDensity_apply_eq_zero (wt_meas c).ennreal_ofReal] at h0
  have h1 : {P | ENNReal.ofReal (wt c P) ≠ 0} ∩ O = O := inter_eq_right.2 fun P hP => by
    have hP' : ‖spatial P‖ < time P := hs hP
    change ENNReal.ofReal (wt c P) ≠ 0
    rw [Ne, ENNReal.ofReal_eq_zero, not_le, wt, indicator_of_mem (show P ∈ forwardCone from hP'.le)]
    have hq : 0 < q P := by change 0 < time P ^ 2 - ‖spatial P‖ ^ 2; nlinarith [norm_nonneg (spatial P)]
    have hl : 0 < Real.log (Real.exp 1 + q P) := Real.log_pos (by linarith [Real.add_one_le_exp (1:ℝ)])
    unfold F logw; positivity
  rw [h1] at h0
  exact (hO.measure_pos volume hne).ne' h0

lemma emb_zero (hν : Good ν) (ψ : D0) (h : emb hν ψ = 0) (n : ℕ) : ∀ᵐ x ∂(Measure.pi fun _ : Fin n => ν), ψ.1 n x = 0 := by
  have h1 := (D0_mem hν ψ).coeFn_toLp
  have h2 : ((D0_mem hν ψ).toLp _ : L2 (fock ν)) =ᵐ[fock ν] 0 := by
    change (emb hν ψ : L2 (fock ν)) =ᵐ[fock ν] 0
    rw [h]; exact Lp.coeFn_zero ℂ 2 _
  have h3 : ∀ᵐ ω ∂fock ν, fn ψ.1 ω = 0 := by filter_upwards [h1, h2] with ω a b; rw [← a, b]; rfl
  have hs : MeasurableSet {ω | fn ψ.1 ω ≠ 0} := (D0_meas ψ) (measurableSet_singleton 0).compl
  rw [ae_iff] at h3 ⊢
  rw [← lintegral_indicator_one hs, fock_lint ν (measurable_one.indicator hs), ENNReal.tsum_eq_zero] at h3
  have h4 := (mul_eq_zero.1 (h3 n)).resolve_left (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))
  have hm : MeasurableSet {x : Fin n → E | ¬ψ.1 n x = 0} := (ψ.2.1 n) (measurableSet_singleton 0).compl
  rw [← lintegral_indicator_one hm]; exact h4

/-- **Every nonzero label gives a nonzero field.** -/
theorem wick_faithful (hν : Good ν) (hF : Full ν) : (wfields hν).system.Faithful := by
  haveI := hν.sf
  intro (l : Lb) hl
  by_contra hcon
  push_neg at hcon
  have hz : ∀ f, emb hν (wop hν l f om) = 0 := fun f => by
    have h1 := (wfields hν).field_val l f (wfields hν).system.vacuum (v := om) rfl
    rw [hcon f] at h1; exact h1.symm
  apply hl
  refine DFinsupp.ext fun m => Subtype.ext ?_
  let U : Set (Fin m → E) := {z | ∀ i, z i ∈ Ic}
  have hU : IsOpen U := by
    have : U = ⋂ i, (fun z : Fin m → E => z i) ⁻¹' Ic := by ext z; simp [U]
    rw [this]; exact isOpen_iInter_of_finite fun i => Ic_open.preimage (continuous_apply i)
  have ha : (fun _ : Fin m => mk 0 1) ∈ U := fun i => by change ‖spatial (mk 0 1)‖ < time (mk 0 1); rw [spatial_mk, time_mk]; simp
  refine LP_zero (Kp_LP (l m).2.1) hU ha fun z hz0 => ?_
  by_contra hne
  obtain ⟨ρ, _, _, h3⟩ := approx_id
  obtain ⟨j, hj⟩ := ((h3 (sm z)).eventually_ne one_ne_zero).exists
  have hsc : Continuous (sm : (Fin m → E) → E) := continuous_finset_sum _ fun i _ => continuous_apply i
  let V : Set (Fin m → E) := U ∩ ({w | (l m).1 w ≠ 0} ∩ {w | hat (-tau) (ρ j) (sm w) ≠ 0})
  have hV : IsOpen V := hU.inter ((isOpen_ne_fun (Kp_cont (l m).2.1) continuous_const).inter (isOpen_ne_fun ((hat_cont _ _).comp hsc) continuous_const))
  have hzV : z ∈ V := ⟨hz0, hne, hj⟩
  obtain ⟨u, hu, hsub⟩ := isOpen_pi_iff'.1 hV z hzV
  have hbox : (univ.pi fun i => u i ∩ Ic) ⊆ {x : Fin m → E | ¬(wop hν l (ρ j) om).1 m x = 0} := fun x hx => by
    have hxV := hsub fun i _ => (hx i trivial).1
    have hc : Cn x := fun i => (show ‖spatial (x i)‖ < time (x i) from (hx i trivial).2).le
    change ¬ _ = _
    rw [wop_vac hν l _ hc]
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast m.factorial_ne_zero) hxV.2.1) hxV.2.2
  have h0 := measure_mono_null hbox (ae_iff.1 (emb_zero hν _ (hz (ρ j)) m))
  rw [Measure.pi_pi] at h0
  exact (Finset.prod_ne_zero_iff.2 fun i _ => (hF _ ((hu i).1.inter Ic_open) inter_subset_right ⟨z i, (hu i).2, hz0 i⟩).ne') h0

/-- **For every wanted size of the short-distance law there is a system of local fields**, closed under products and derivatives, with the four axioms and no hidden zero field. -/
theorem wick_all (A : ℝ) (hA : 0 < A) : ∃ (c : ℝ) (hc : 0 < c),
    Tendsto (fun r : ℝ => r ^ 8 * (Real.log r⁻¹) ^ 2 * ∫ P, Real.exp (-r * time P) ∂nu c) (𝓝[>] 0) (𝓝 A) ∧
    (wtheory (nu_good hc.le) (nu_lorentz c)).Axioms ∧ (wtheory (nu_good hc.le) (nu_lorentz c)).fields.Faithful := by
  obtain ⟨c, hc, h, _⟩ := scalar A hA
  exact ⟨c, hc, h, wick_scalar hc.le, wick_faithful _ (nu_full hc)⟩
end OMA.YMFree
end
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills YangMills.FieldSystem YangMills.Hierarchy
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ContDiff
noncomputable section
/-! The correlation clauses of the reconstruction, in the form of the statement. -/
namespace OMA.YMFree
variable {ν : Measure E}
/-! ### Volume on configurations of points -/
def spl (m : ℕ) : Points (m+1) ≃ₗᵢ[ℝ] WithLp 2 (E × Points m) where
  toFun X := WithLp.toLp 2 (X 0, WithLp.toLp 2 fun i => X i.succ)
  invFun q := WithLp.toLp 2 (Fin.cons q.fst q.snd.ofLp : Fin (m+1) → E)
  map_add' X Y := rfl
  map_smul' c X := rfl
  left_inv X := by
    ext i : 1
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rfl
  right_inv q := rfl
  norm_map' X := by
    have h : ‖(WithLp.toLp 2 (X 0, WithLp.toLp 2 fun i => X i.succ) : WithLp 2 (E × Points m))‖ ^ 2 = ‖X‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2 _ X, Fin.sum_univ_succ]
      change ‖X 0‖ ^ 2 + ‖(WithLp.toLp 2 fun i => X i.succ : Points m)‖ ^ 2 = _
      rw [PiLp.norm_sq_eq_of_L2 _ (WithLp.toLp 2 fun i => X i.succ : Points m)]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
lemma toLp_mp : ∀ n : ℕ, MeasurePreserving (fun y : Fin n → E => (WithLp.toLp 2 y : Points n)) volume volume
  | 0 => by
    refine ⟨(PiLp.continuous_toLp 2 _).measurable, ?_⟩
    let e : EuclideanSpace ℝ (Fin 0) ≃ₗᵢ[ℝ] Points 0 := ⟨⟨⟨⟨fun _ => 0, fun _ _ => Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _⟩, fun _ => 0, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩, fun x => by
      have : x = 0 := Subsingleton.elim _ _
      rw [this]; simp⟩
    have h1 : (volume : Measure (Points 0)) univ = 1 := by
      rw [← e.measurePreserving.measure_preimage MeasurableSet.univ.nullMeasurableSet, preimage_univ, ← (PiLp.volume_preserving_toLp (Fin 0)).measure_preimage MeasurableSet.univ.nullMeasurableSet, preimage_univ]
      simp [volume_pi]
    refine Measure.ext fun s hs => ?_
    have hc : s = ∅ ∨ s = univ := by
      rcases s.eq_empty_or_nonempty with h | ⟨a, ha⟩
      · exact Or.inl h
      · exact Or.inr (eq_univ_of_forall fun b => by rwa [Subsingleton.elim b a])
    rcases hc with rfl | rfl
    · simp
    · rw [Measure.map_apply (PiLp.continuous_toLp 2 _).measurable hs, preimage_univ, h1]; simp [volume_pi]
  | n+1 => by
    have h1 := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => E) 0
    have h2 := (MeasurePreserving.id (volume : Measure E)).prod (toLp_mp n)
    have h3 := (spl n).symm.measurePreserving.comp (WithLp.volume_preserving_toLp E (Points n))
    have h4 := (h3.comp h2).comp h1
    refine (congrArg (fun F => MeasurePreserving F volume volume) ?_).mp h4
    funext y; ext i : 1
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rfl
lemma pts_int {n : ℕ} (F : Points n → ℂ) : ∫ y : Fin n → E, F (WithLp.toLp 2 y) = ∫ x, F x :=
  (toLp_mp n).integral_comp (MeasurableEquiv.toLp 2 (Fin n → E)).measurableEmbedding F

/-- The clauses on correlations and continuations, for labels `L` and a field system. -/
structure CorrClauses {H : HilbertSpace} {L : FieldLabels} (F : FieldSystem H L) (cor : {n : ℕ} → (Fin n → L.carrier) → Points n → ℂ)
    (con : {n : ℕ} → (Fin n → L.carrier) → (Fin n → ℂ) → (Fin n → Space) → ℂ) : Prop where
  permutation {n : ℕ} (a : Fin n → L.carrier) (x : Points n) (hx : x ∈ WilsonFamily.separated n) (π : Equiv.Perm (Fin n)) :
    cor (a ∘ π) (WithLp.toLp 2 (x.ofLp ∘ π)) = cor a x
  smooth {n : ℕ} (a : Fin n → L.carrier) : ContDiffOn ℝ ∞ (cor a) (WilsonFamily.separated n)
  analytic {n : ℕ} (a : Fin n → L.carrier) (space : OPESpacePoints n) : DifferentiableOn ℂ (fun z => con a z space) (orderedTube n)
  root {n : ℕ} (a : Fin n → L.carrier) (x : Points n) (h : StrictMono fun i => time (x i)) : con a (imaginaryTimes x) (spatialPoints x) = cor a x
  boundary {n : ℕ} (a : Fin n → L.carrier) (height : Fin n → ℝ) (h : StrictMono height) (tests : Fin n → YangMills.TestFunction) :
    Tendsto (fun r => ∫ x : Points n, con a (complexShift r height x) (spatialPoints x) * tensorTest tests x) (𝓝[>] 0) (𝓝 (F.vacuumExpectation a tests))
/-- **All products of derivatives of the scalar field have smooth, symmetric correlations with an analytic continuation and the right boundary values.** -/
theorem wick_corr (hν : Good ν) (hi : Inv ν) : CorrClauses (wtheory hν hi).fields (fun {n} (a : Fin n → Lb) x => Corr ν a x.ofLp) (fun {n} (a : Fin n → Lb) z s => Cont ν a z s) where
  permutation := fun a x _ π => Corr_perm a x.ofLp π
  smooth := fun {n} a => (Corr_smooth hν hi a).comp (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => E).contDiff.contDiffOn fun x hx => hx
  analytic := fun a s => Cont_diff hν a s
  root := fun a x h => Cont_root hν hi a x.ofLp h
  boundary := fun {n} a height h tests => by
    refine (Cont_boundary hν a height h tests).congr fun r => ?_
    exact pts_int fun x => Cont ν a (complexShift r height x) (spatialPoints x) * tensorTest tests x
/-- **Short-distance law, axioms, faithfulness and correlations together.** -/
theorem wick_full (A : ℝ) (hA : 0 < A) : ∃ (c : ℝ) (hc : 0 < c),
    Tendsto (fun r : ℝ => r ^ 8 * (Real.log r⁻¹) ^ 2 * ∫ P, Real.exp (-r * time P) ∂nu c) (𝓝[>] 0) (𝓝 A) ∧
    (wtheory (nu_good hc.le) (nu_lorentz c)).Axioms ∧ (wtheory (nu_good hc.le) (nu_lorentz c)).fields.Faithful ∧
    CorrClauses (wtheory (nu_good hc.le) (nu_lorentz c)).fields (fun {n} (a : Fin n → Lb) x => Corr (nu c) a x.ofLp) (fun {n} (a : Fin n → Lb) z s => Cont (nu c) a z s) := by
  obtain ⟨c, hc, h1, h2, h3⟩ := wick_all A hA
  exact ⟨c, hc, h1, h2, h3, wick_corr _ _⟩
end OMA.YMFree
end
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills YangMills.FieldSystem YangMills.Hierarchy
open MeasureTheory Set Filter Complex
open scoped Topology InnerProductSpace ContDiff
noncomputable section
/-! The correlations in terms of the kernels; linearity in each field; the two-point function on the time axis. -/
namespace OMA.YMFree
variable {ν : Measure E}

/-! ### Linearity in one field -/
section Lin
variable {ι : Type}
lemma rep_smul (c : ℂ) (l : Lb) (F : Tm → ℂ) : ((rep (c • l)).map fun r => r.1 * F r.2).sum = c * ((rep l).map fun r => r.1 * F r.2).sum := by
  have h : ∀ l, ((rep l).map fun r => r.1 * F r.2).sum = Finsupp.lsum ℂ (fun t => (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (F t)) (sec (inK l)) := fun l => (rep_sum l F).trans rfl
  rw [h, h, map_smul, map_smul, map_smul]; rfl
theorem Corr_smul {n : ℕ} (a a' : Fin n → Lb) (i : Fin n) (c : ℂ) (hi : a' i = c • a i) (h : ∀ j, j ≠ i → a' j = a j) (x : Fin n → E) : Corr ν a' x = c * Corr ν a x := by
  match n, a, a', i, hi, h, x with
  | n+1, a, a', i, hi, h, x =>
    let π := Equiv.swap (0 : Fin (n+1)) i
    rw [← Corr_perm a' x π, ← Corr_perm a x π]
    have e1 : (fun j : Fin n => (a' ∘ π) j.succ) = fun j => (a ∘ π) j.succ := funext fun j => h _ fun e => by
      have : π j.succ = π 0 := e.trans (Equiv.swap_apply_left 0 i).symm
      exact Fin.succ_ne_zero j (π.injective this)
    have e2 : (a' ∘ π) 0 = c • (a ∘ π) 0 := by simp only [Function.comp_apply, π, Equiv.swap_apply_left]; exact hi
    unfold Corr
    rw [vl_succ, vl_succ, e1, e2, ← corA_nil, ← corA_nil, corA_cons, corA_cons]
    exact rep_smul c _ fun t => corA _ _ ([] ++ vt 0 t)
end Lin

/-! ### Operators of a general label -/
section NL
variable {ψ : Raw} (hν : Good ν) (hm : ∀ n, Measurable (ψ n)) (hb : ∀ k, ∃ C, RB C k ψ) {n : ℕ} {x : Fin n → E} (hx : Cn x)
def NL : Kb →ₗ[ℂ] ℂ := DFinsupp.lsum ℕ fun m =>
  { toFun := fun p : Kp m => Nk ν m p.1 ψ n x
    map_add' := fun p q => by
      obtain ⟨B, M, h⟩ := (Kp_KG p.2).bd; obtain ⟨B', M', h'⟩ := (Kp_KG q.2).bd
      obtain ⟨C, hC⟩ := hb (m * (max M M' + 10))
      exact Nk_addp hν (max M M') m (Kp_KG p.2).meas (Kp_KG q.2).meas (PB_up h (le_max_left M M')) (PB_up h' (le_max_right M M')) hm hC n x hx
    map_smul' := fun c p => Nk_sp c m p.1 ψ n x }
lemma NL_single (m : ℕ) (p : Kp m) : NL hν hm hb hx (DFinsupp.single m p) = Nk ν m p.1 ψ n x := by unfold NL; rw [DFinsupp.lsum_single]; rfl
theorem NL_rep (l : Lb) : ((rep l).map fun r => r.1 * Nk ν r.2.1 (tk r.2).1 ψ n x).sum = NL hν hm hb hx (inK l) := by
  have h2 : ∀ s : Tm →₀ ℂ, NL hν hm hb hx (Rk s) = s.sum fun t r => r • Nk ν t.1 (tk t).1 ψ n x := fun s => by
    induction s using Finsupp.induction_linear with
    | zero => simp
    | add s t h1 h2 =>
      rw [map_add, map_add, h1, h2]
      exact (Finsupp.sum_add_index' (h := fun (t : Tm) (r : ℂ) => r • Nk ν t.1 (tk t).1 ψ n x) (fun t => zero_smul ℂ _) (fun t r s => add_smul r s _)).symm
    | single t r => rw [Rk_single, Finsupp.sum_single_index (h := fun (t : Tm) (r : ℂ) => r • Nk ν t.1 (tk t).1 ψ n x) (zero_smul ℂ _), map_smul, NL_single]
  have h3 := h2 (sec (inK l)); rw [sec_spec] at h3; rw [h3]; exact rep_sum l fun t => Nk ν t.1 (tk t).1 ψ n x
lemma inK_single (m : ℕ) (p : Lm m) : inK (DFinsupp.single m p) = DFinsupp.single m ⟨p.1, p.2.1⟩ := DFinsupp.mapRange_single (hf := fun m => rfl)
end NL

/-- The state seen by the next field. -/
def Nx (ν : Measure E) {n : ℕ} (y : Fin (n+1) → E) (h : Fin n → ℝ) (J : List (ℂ × List (Leg (Fin n)))) : Raw :=
  fun k w => Xi (ez (-((time (y 0) : ℝ) : ℂ)) (-spatial (y 0))) w * Sta ν (fun i => y i.succ) h J k w
lemma Nx_meas (hν : Good ν) {n : ℕ} (y : Fin (n+1) → E) (h : Fin n → ℝ) (J) (k : ℕ) : Measurable (Nx ν y h J k) := by
  have h1 : Measurable fun w : Fin k → E => Xi (ez (-((time (y 0) : ℝ) : ℂ)) (-spatial (y 0))) w := Finset.measurable_prod _ fun i _ => (ez_meas _ _).comp (measurable_pi_apply i)
  have h2 : Measurable fun w : Fin k → E => Sta ν (fun i => y i.succ) h J k w :=
    Measurable.comp (g := fun v : (Fin n → E) × (Fin k → E) => Sta ν v.1 h J k v.2) (f := fun w : Fin k → E => (fun i : Fin n => y i.succ, w)) (Sta_meas hν h J k) (measurable_const.prodMk measurable_id)
  exact h1.mul h2
lemma Nx_bd (hν : Good ν) {n : ℕ} (y : Fin (n+1) → E) {h : Fin n → ℝ} (h0 : ∀ i, 0 < h i) (hm : StrictMono h) (J) (K : ℕ) : ∃ C, RB C K (Nx ν y h J) := by
  obtain ⟨C, _, hC⟩ := Sta_bd hν h0 hm K J
  refine ⟨C, fun k w hw => ?_⟩
  have : ‖Xi (ez (-((time (y 0) : ℝ) : ℂ)) (-spatial (y 0))) w‖ = 1 := by
    unfold Xi; rw [norm_prod]; refine Finset.prod_eq_one fun i _ => ?_
    rw [ez_norm]; simp
  unfold Nx; rw [norm_mul, this, one_mul]; exact hC _ k w hw
/-- **One more field, in terms of its kernel.** -/
theorem vertexL (hν : Good ν) {n : ℕ} (a : Fin (n+1) → Lb) (y : Fin (n+1) → E) {h : Fin n → ℝ} (h0 : ∀ i, 0 < h i) (hm : StrictMono h) {k : ℕ} {x : Fin k → E} (hx : Cn x) :
    Xi (ez (-((time (y 0) : ℝ) : ℂ)) (-spatial (y 0))) x * Sta ν y (ext0 h) (Jl (vl a)) k x =
      NL hν (Nx_meas hν y h (Jl (vl fun i => a i.succ))) (Nx_bd hν y h0 hm (Jl (vl fun i => a i.succ))) hx (inK (a 0)) := by
  rw [← NL_rep]
  have hJ : Sta ν y (ext0 h) (Jl (vl a)) k x = ((rep (a 0)).map fun r => r.1 * Sta ν y (ext0 h) ((Jl (vl fun i => a i.succ)).map fun j => (j.1, vt 0 r.2 ++ j.2.map (rl Fin.succ))) k x).sum := by
    rw [vl_succ, Jl, Jl_map]
    unfold Sta St; rw [sum_flat]; congr 1; refine List.map_congr_left fun r _ => ?_
    rw [List.map_map, List.map_map, ← List.sum_map_mul_left]; simp only [List.map_map]; congr 1
    refine List.map_congr_left fun j _ => ?_
    change r.1 * j.1 * _ = r.1 * (j.1 * _); rw [mul_assoc]
  rw [hJ, ← List.sum_map_mul_left]; congr 1; refine List.map_congr_left fun r _ => ?_
  have := vertex hν r.2 y h0 (Jl (vl fun i => a i.succ)) k x
  unfold Nx; rw [this]; ring

/-! ### The two-point function of the field on the time axis -/
lemma one_state (hν : Good ν) (a : Fin 1 → Lb) (ha : a 0 = DFinsupp.single 1 phi) {r : ℝ} (hr : 0 < r) {P : E} (hP : P ∈ forwardCone) :
    Sta ν (fun _ : Fin 1 => (0:E)) (fun _ => r) (Jl (vl a)) 1 (fun _ => P) = ((Real.exp (-r * time P) : ℝ) : ℂ) := by
  have hx : Cn (fun _ : Fin 1 => P) := fun _ => hP
  have h0 : ∀ i : Fin 0, 0 < (Fin.elim0 i : ℝ) := fun i => i.elim0
  have hm : StrictMono (fun i : Fin 0 => (Fin.elim0 i : ℝ)) := fun i => i.elim0
  have hv := vertexL hν a (fun _ => 0) h0 hm hx
  have hξ : ez (-((time (0:E) : ℝ) : ℂ)) (-spatial (0:E)) = fun _ => 1 := by
    funext Q; have e1 : time (0:E) = 0 := rfl; have e2 : spatial (0:E) = 0 := by ext i; rfl
    rw [e1, e2, neg_zero, Complex.ofReal_zero, neg_zero, ez_zero]
  have hX : ∀ {k : ℕ} (w : Fin k → E), Xi (ez (-((time (0:E) : ℝ) : ℂ)) (-spatial (0:E))) w = 1 := fun w => by rw [hξ]; exact Finset.prod_const_one
  have hN : Nx ν (fun _ : Fin 1 => (0:E)) (fun i : Fin 0 => (Fin.elim0 i : ℝ)) (Jl (vl fun i : Fin 0 => a i.succ)) = om0 := by
    funext k w; unfold Nx; rw [hX, one_mul]; change 1 * om0 k w + 0 = _; ring
  rw [hX, one_mul, ha, inK_single, NL_single] at hv
  have h2 : Nk ν 1 phi.1 om0 1 (fun _ => P) = 1 := by
    change (∑ i : Fin 1, 1 * (1:ℂ)) + ∫ y, 1 * (0:ℂ) ∂ν = 1; simp
  have h3 : Sta ν (fun _ : Fin 1 => (0:E)) (ext0 fun i : Fin 0 => (Fin.elim0 i : ℝ)) (Jl (vl a)) 1 (fun _ => P) = 1 := by
    rw [hv]; exact (congrArg (fun φ => Nk ν 1 phi.1 φ 1 (fun _ => P)) hN).trans h2
  have h4 : (fun _ : Fin 1 => r) = fun i => ext0 (fun i : Fin 0 => (Fin.elim0 i : ℝ)) i + r := by
    funext i; have : i = 0 := Subsingleton.elim _ _
    subst this; change r = 0 + r; rw [zero_add]
  rw [h4, Sta_shift, h3, mul_one]; congr 3
  rw [sm_time]; simp
/-- **The correlation of two fields on the time axis is the momentum integral.** -/
theorem two_point (hν : Good ν) (hi : Inv ν) (a : Fin 2 → Lb) (ha : ∀ i, a i = DFinsupp.single 1 phi) {r : ℝ} (hr : 0 < r) (x : Fin 2 → E)
    (h0 : time (x 1) - time (x 0) = r) (hs : spatial (x 0) = spatial (x 1)) : Corr ν a x = ((∫ P, Real.exp (-r * time P) ∂ν : ℝ) : ℂ) := by
  have hmono : StrictMono fun i => time (x i) := by
    intro i j hij
    have : i = 0 ∧ j = 1 := by omega
    obtain ⟨rfl, rfl⟩ := this; change time (x 0) < time (x 1); linarith
  rw [← Cont_root hν hi a x hmono]
  let h : Fin 1 → ℝ := fun _ => r
  have hp : ∀ i, 0 < h i := fun _ => hr
  have hm : StrictMono h := fun i j hij => absurd hij (by have := Subsingleton.elim i j; subst this; exact lt_irrefl _)
  have e1 : gC ν (fun i => ((time (x i) : ℝ) : ℂ) * I) (fun i => spatial (x i)) = gL ν (fun _ : Fin 2 => (0:E)) (ext0 h) := by
    funext u v; unfold gL gC
    by_cases huv : u.1 < v.1
    · have : u.1 = 0 ∧ v.1 = 1 := by omega
      rw [if_pos huv, if_pos huv, this.1, this.2]; beta_reduce; rw [hs, sub_self, sub_self]; congr 1
      have e3 : zt (fun _ : Fin 2 => (0:E)) (ext0 h) 1 - zt (fun _ : Fin 2 => (0:E)) (ext0 h) 0 = ((r - 0 : ℝ) : ℂ) * I := by
        unfold zt; change (_ + ((r : ℝ) : ℂ) * I) - (_ + ((0 : ℝ) : ℂ) * I) = _; push_cast; ring
      rw [e3, sub_zero, ← h0]; push_cast; ring
    · rw [if_neg huv, if_neg huv]
  have hx : Cn (Fin.elim0 : Fin 0 → E) := fun i => i.elim0
  have e2 : Cont ν a (fun i => ((time (x i) : ℝ) : ℂ) * I) (fun i => spatial (x i)) = Sta ν (fun _ : Fin 2 => (0:E)) (ext0 h) (Jl (vl a)) 0 Fin.elim0 := by
    unfold Cont cor Sta St; rw [e1]; congr 1; exact List.map_congr_left fun j _ => by rw [PH_zero]
  have hv := vertexL hν a (fun _ => 0) hp hm hx
  have hX0 : Xi (ez (-((time (0:E) : ℝ) : ℂ)) (-spatial (0:E))) (Fin.elim0 : Fin 0 → E) = 1 := by unfold Xi; simp
  rw [hX0, one_mul, ha 0, inK_single, NL_single] at hv
  rw [e2, hv]
  change (0:ℂ) + ∫ y, 1 * Nx ν (fun _ : Fin 2 => (0:E)) h (Jl (vl fun i : Fin 1 => a i.succ)) 1 (ins y Fin.elim0) ∂ν = _
  rw [zero_add, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [hν.cone] with P hP
  have hins : (ins P Fin.elim0 : Fin 1 → E) = fun _ => P := by funext i; have : i = 0 := Fin.fin_one_eq_zero i
                                                               subst this; rfl
  have hξ : Xi (ez (-((time (0:E) : ℝ) : ℂ)) (-spatial (0:E))) (fun _ : Fin 1 => P) = 1 := by
    have e1 : time (0:E) = 0 := rfl; have e2 : spatial (0:E) = 0 := by ext i; rfl
    unfold Xi; rw [e1, e2, neg_zero, Complex.ofReal_zero, neg_zero]; exact Finset.prod_eq_one fun i _ => ez_zero _
  rw [one_mul, hins]; unfold Nx; rw [hξ, one_mul]
  exact one_state hν (fun i => a i.succ) (ha _) hr hP
lemma tp_time (r : ℝ) (i : Fin 2) : time (timePair r i) = Fin.append (fun _ : Fin 1 => -(r/2)) (fun _ : Fin 1 => r/2) i := by
  change (Fin.snoc (fun _ : Fin 3 => (0:ℝ)) _ : Fin 4 → ℝ) (Fin.last 3) = _; exact Fin.snoc_last _ _
lemma tp_spatial (r : ℝ) (i : Fin 2) : spatial (timePair r i) = 0 := by
  ext j; change (Fin.snoc (fun _ : Fin 3 => (0:ℝ)) _ : Fin 4 → ℝ) j.castSucc = 0; exact Fin.snoc_castSucc _ _ _
theorem two_pair (hν : Good ν) (hi : Inv ν) (a : Fin 2 → Lb) (ha : ∀ i, a i = DFinsupp.single 1 phi) {r : ℝ} (hr : 0 < r) :
    Corr ν a (timePair r).ofLp = ((∫ P, Real.exp (-r * time P) ∂ν : ℝ) : ℂ) := by
  refine two_point hν hi a ha hr _ ?_ ((tp_spatial r 0).trans (tp_spatial r 1).symm)
  have h1 := tp_time r 0; have h2 := tp_time r 1
  change time (timePair r 1) - time (timePair r 0) = r
  rw [h1, h2]; change r/2 - -(r/2) = r; ring
/-- The field has vacuum value zero. -/
theorem phi_vev (hν : Good ν) (f : YangMills.TestFunction) : inner ℂ (wfields hν).system.vacuum.1 ((wfields hν).system.field (DFinsupp.single 1 phi : Lb) f (wfields hν).system.vacuum).1 = 0 := by
  rw [(wfields hν).field_val (DFinsupp.single 1 phi : Lb) f (wfields hν).system.vacuum (v := om) rfl]
  refine (om_inner hν _).trans ((wop_vac hν _ f fun i => i.elim0).trans ?_)
  rw [DFinsupp.single_eq_of_ne (by omega)]; change _ * (0:ℂ) * _ = 0; ring
end OMA.YMFree
end
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills YangMills.FieldSystem YangMills.Hierarchy
open MeasureTheory Set Filter Function
open scoped Topology InnerProductSpace ContDiff
noncomputable section
/-! The full object of the open step; the product expansion is its only missing part. -/
namespace OMA.YMFree
abbrev Tg := Σ d, Fd d
/-- The label of a tagged field. -/
def lab (t : Tg) : Lb := toL t.1 t.2
/-- The lattice with zero observables, one for each tag. -/
def zeroFamily {g : GaugeGroup} (C : WilsonFamily g) (Tok : Type) : WilsonFamily g := { C with Token := Tok, insertion := fun _ _ _ _ _ => 0 }
lemma zero_regular {g : GaugeGroup} {C : WilsonFamily g} (h : WilsonRegularity C) (Tok : Type) : WilsonRegularity (zeroFamily C Tok) where
  running := h.running
  continuous _ _ _ _ := continuous_const
  invariant _ _ _ _ _ _ := rfl
  localSupport _ := ⟨∅, fun _ _ _ _ _ _ => rfl⟩
def One : Type := (({0} : Set ℝ) : Type)
instance : MetricSpace One := inferInstanceAs (MetricSpace (({0} : Set ℝ) : Type))
instance : MeasurableSpace One := inferInstanceAs (MeasurableSpace (({0} : Set ℝ) : Type))
instance : BorelSpace One := inferInstanceAs (BorelSpace (({0} : Set ℝ) : Type))
instance : Finite One := inferInstanceAs (Finite (({0} : Set ℝ) : Type))
instance : CompactSpace One := Finite.compactSpace
def pha : One := ⟨0, rfl⟩
lemma one_eq (s : One) : s = pha := (Set.subsingleton_singleton (a := (0:ℝ))).coe_sort.elim s pha
lemma dirac_open : (Measure.dirac pha).IsOpenPosMeasure := ⟨fun U _ hU => by
  obtain ⟨s, hs⟩ := hU
  rw [one_eq s] at hs
  rw [Measure.dirac_apply_of_mem hs]; exact one_ne_zero⟩
/-- A choice of short-distance channels and coefficients. -/
structure Expn where
  Ch : ℕ → Type
  fin (d : ℕ) : Fintype (Ch d)
  ac (d : ℕ) : Ch d → Fd d
  cf {I : Type} [Fintype I] (a : I → Tg) (j : ℕ) : Ch j → (I → Spacetime) → Spacetime → ℂ
variable {g : GaugeGroup} (C : WilsonFamily g) (X : Expn) {ν : Measure E} (hν : Good ν) (hi : Inv ν)
def tr4 : Fd 4 := ofL _ phi_Fl
def u0 : Fd 0 := ofL _ unit_Fl
/-- **The hierarchy of all products of derivatives of the scalar field.** -/
def hier : Hierarchy (zeroFamily C Tg) where
  H := _
  labels := wlab
  theory := wtheory hν hi
  Field := Fd
  toLabel := toL
  project := fun t => t
  Character := One
  phaseMeasure := Measure.dirac pha
  selected := pha
  correlation := fun _ a x => Corr ν (fun i => lab (a i)) x.ofLp
  continuation := fun a z s => Cont ν (fun i => lab (a i)) z s
  Channel := X.Ch
  finiteChannels := X.fin
  actor := X.ac
  coefficient := fun a j => X.cf a j
  centeredTrace := tr4
theorem hier_rec (hf : (wtheory hν hi).fields.Faithful) (ha : (wtheory hν hi).Axioms) : (hier C X hν hi).Reconstructed where
  wightman := ha
  faithful := hf
  injective := toL_inj
  acts := by
    obtain ⟨f, h⟩ := hf (DFinsupp.single 0 one0 : Lb) unit_ne
    refine ⟨⟨0, u0⟩, f, ?_⟩
    change (wtheory hν hi).fields.field (toL 0 u0) f ≠ 0
    unfold u0; rw [toL_ofL]; exact h
  covers := toL_cover
  represents := fun t => ⟨t, rfl⟩
  normalized := Measure.dirac.isProbabilityMeasure
  fullSupport := dirac_open
  permutation := fun _ _ a x hx π => (wick_corr hν hi).permutation (fun i => lab (a i)) x hx π
  smooth := fun _ _ a => (wick_corr hν hi).smooth fun i => lab (a i)
  characterContinuity := fun _ _ _ => continuous_const
  mixture := fun a x _ => by
    change ∫ _, Corr ν (fun i => lab (a i)) x.ofLp ∂(Measure.dirac pha) = Corr ν (fun i => lab (a i)) x.ofLp
    rw [integral_const]; simp
  analytic := fun a s => (wick_corr hν hi).analytic (fun i => lab (a i)) s
  root := fun a x h => (wick_corr hν hi).root (fun i => lab (a i)) x h
  boundary := fun a h hh t => (wick_corr hν hi).boundary (fun i => lab (a i)) h hh t
theorem hier_unit (J : Type) [Fintype J] (b : J → Tg) (o : Spacetime) (y : J → Spacetime) :
    (hier C X hν hi).grouped (some pha) (fun _ : Unit => ⟨0, (2:ℂ) • u0⟩) (fun _ => o) b y = 2 * (hier C X hν hi).grouped (some pha) (fun _ : Unit => ⟨0, u0⟩) (fun _ => o) b y := by
  let e := Fintype.equivFin (Unit ⊕ J)
  refine Corr_smul (ν := ν) (fun i => lab (Sum.elim (fun _ : Unit => (⟨0, u0⟩ : Tg)) b (e.symm i))) (fun i => lab (Sum.elim (fun _ : Unit => (⟨0, (2:ℂ) • u0⟩ : Tg)) b (e.symm i))) (e (Sum.inl ())) 2 ?_ (fun j hj => ?_) _
  · beta_reduce; rw [Equiv.symm_apply_apply]; exact map_smul (toL 0) 2 u0
  · beta_reduce
    rcases h : e.symm j with k | k
    · exact absurd (by rw [← h, Equiv.apply_symm_apply]) hj
    · rfl
theorem hier_centered (f : YangMills.TestFunction) : inner ℂ (hier C X hν hi).theory.fields.vacuum.1
    ((hier C X hν hi).theory.fields.field ((hier C X hν hi).toLabel 4 (hier C X hν hi).centeredTrace) f (hier C X hν hi).theory.fields.vacuum).1 = 0 := by
  have h := phi_vev hν f
  have e : (DFinsupp.single 1 phi : Lb) = toL 4 tr4 := (toL_ofL _ _).symm
  rw [e] at h; exact h
theorem hier_trace {r : ℝ} (hr : 0 < r) : (hier C X hν hi).traceTwo r = ((∫ P, Real.exp (-r * time P) ∂ν : ℝ) : ℂ) :=
  two_pair hν hi (fun _ => lab ⟨4, tr4⟩) (fun _ => toL_ofL _ _) hr
lemma dim_pos (hs : g.IsSimple) : 0 < Module.finrank ℝ g.lieAlgebra := by
  obtain ⟨X, hX, Y, _, h⟩ := hs.1
  haveI : Nontrivial g.lieAlgebra := ⟨⟨⟨X, hX⟩, 0, fun e => h (by rw [show X = 0 from congrArg Subtype.val e, zero_mul, mul_zero, sub_zero])⟩⟩
  exact Module.finrank_pos
/-- **The open step follows from the product expansion of the scalar field alone.** -/
theorem step_of_expansion (hope : ∀ (g : GaugeGroup) (C : WilsonFamily g) (c : ℝ) (hc : 0 < c), ∃ X : Expn, (hier C X (nu_good hc.le) (nu_lorentz c)).OperatorProductExpansion) :
    ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple → (∃ C : WilsonFamily g, WilsonRegularity C) →
    ∃ (C : WilsonFamily g) (T : Hierarchy C) (u : T.Field 0),
      WilsonRegularity C ∧ u ≠ 0 ∧
        (∀ (J : Type) [Fintype J] (b : J → T.Tag) (o : Spacetime) (y : J → Spacetime),
          (∀ i, o ≠ y i) → Injective y →
          T.grouped (some T.selected) (fun _ : Unit => ⟨0, (2:ℂ) • u⟩) (fun _ => o) b y =
            2 * T.grouped (some T.selected) (fun _ : Unit => ⟨0, u⟩) (fun _ => o) b y) ∧
        T.Reconstructed ∧ T.OperatorProductExpansion ∧
        (∀ f : YangMills.TestFunction, inner ℂ T.theory.fields.vacuum.1
          (T.theory.fields.field (T.toLabel 4 T.centeredTrace) f T.theory.fields.vacuum).1 = 0) ∧
        Tendsto (fun r : ℝ => (r^8 * (Real.log r⁻¹)^2) • T.traceTwo r) (𝓝[>] 0)
          (𝓝 ((3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4 : ℝ) : ℂ)) := by
  intro g _ hs hC
  obtain ⟨C, hr⟩ := hC
  have hA : 0 < 3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4 := by
    have : (0:ℝ) < Module.finrank ℝ g.lieAlgebra := by exact_mod_cast dim_pos hs
    have := Real.pi_pos; positivity
  obtain ⟨c, hc, h1, h2, h3, _⟩ := wick_full _ hA
  obtain ⟨X, hX⟩ := hope g C c hc
  refine ⟨zeroFamily C Tg, hier C X (nu_good hc.le) (nu_lorentz c), u0, zero_regular hr Tg, ?_, fun J _ b o y _ _ => hier_unit C X _ _ J b o y, hier_rec C X _ _ h3 h2, hX, hier_centered C X _ _, ?_⟩
  · intro h
    have h5 : toL 0 u0 = 0 := (congrArg (toL 0) h).trans (map_zero _)
    unfold u0 at h5; rw [toL_ofL] at h5; exact unit_ne h5
  · refine ((Complex.continuous_ofReal.tendsto _).comp h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have h6 := hier_trace C X (nu_good hc.le) (nu_lorentz c : Inv (nu c)) hr
    rw [h6, Complex.real_smul]; simp only [Function.comp_apply]; push_cast; ring
end OMA.YMFree
end
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills YangMills.Hierarchy
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
/-! The operator product expansion of the scalar field and its products of derivatives. -/
namespace OMA.YMFree
variable {ν : Measure E}
section Ops
variable {I J : Type}
def gtl (S : List (Lg I)) : Gt := ⟨S.length, fun k => (S.get k).2⟩
lemma gtl_dg (S : List (Lg I)) : dgt (gtl S) = dgL dl S := by
  have h : dgL dl (List.ofFn S.get) = dgt (gtl S) := by
    unfold dgL dgt gtl; rw [List.map_ofFn, List.sum_ofFn]; simp only [Function.comp_def, dl]; rw [Finset.sum_add_distrib]; simp [mul_comm]
  rw [List.ofFn_get] at h; exact h.symm
lemma gtl_vt {κ : Type} (i : κ) (S : List (Lg I)) : vt i (gt (gtl S)) = S.map fun a => (i, LL a.2) := by
  have h : vt i (gt (gtl S)) = (List.ofFn S.get).map fun a => (i, LL a.2) := by rw [List.map_ofFn]; rfl
  rw [h, List.ofFn_get]
/-- The composite field of the outgoing legs. -/
def opF (j : ℕ) (S : List (Lg I)) : Fd j := if h : dgL dl S ≤ j then ofL (slab (gtl S)) (slab_Fl (by rw [gtl_dg]; exact h)) else 0
lemma toL_opF {j : ℕ} {S : List (Lg I)} (h : dgL dl S ≤ j) : toL j (opF j S) = slab (gtl S) := by unfold opF; rw [dif_pos h, toL_ofL]
/-- A list of labels at the points of the second group. -/
def bl {κ : Type} [Fintype J] (φ : J → κ) (lb : J → Lb) : List (κ × Lb) := (Finset.univ : Finset J).toList.map fun k => (φ k, lb k)
def Vl (ν : Measure E) [Fintype J] (lb : J → Lb) (o : E) (y : J → E) (l : Lb) : ℂ := corA (gG ν (Sum.elim (fun _ : Unit => o) y)) ((Sum.inl (), l) :: bl Sum.inr lb) []
lemma corA_Lperm {ι : Type} (X : ι → E) (vs : List (ι × Lb)) {L L' : List (Leg ι)} (h : L.Perm L') : corA (gG ν X) vs L = corA (gG ν X) vs L' := by
  unfold corA; congr 1; exact List.map_congr_left fun j _ => by rw [Haf_perm _ (gG_symm X) (h.append_right j.2)]
lemma corA_end {ι : Type} (g : Leg ι → Leg ι → ℂ) (L : List (Leg ι)) : corA g [] L = Haf g L := by unfold corA; simp [Jl]
/-- `JB` lists the products of the second group. -/
def Lists (ν : Measure E) [Fintype J] (lb : J → Lb) (JB : List (ℂ × List (Lg J))) : Prop := ∀ (κ : Type) (φ : J → κ) (X : κ → E), Function.Injective X → ∀ vb L,
  corA (gG ν X) (bl φ lb ++ vb) L = (JB.map fun j => j.1 * corA (gG ν X) vb (L ++ j.2.map (tf φ))).sum
lemma lists_ex (hν : Good ν) (hi : Inv ν) [Fintype J] (lb : J → Lb) (d : J → ℕ) (h : ∀ k, lb k ∈ Fl (d k)) : ∃ JB : List (ℂ × List (Lg J)), (∀ j ∈ JB, dgL dl j.2 ≤ ∑ k, d k) ∧ Lists ν lb JB := by
  obtain ⟨JB, h1, h2⟩ := good_list hν hi (fun v => d v.1) ((Finset.univ : Finset J).toList.map fun k => (k, lb k)) fun v hv => by obtain ⟨k, _, rfl⟩ := List.mem_map.1 hv; exact h k
  refine ⟨JB, fun j hj => (h1 j hj).trans (le_of_eq ?_), fun κ φ X hX vb L => ?_⟩
  · rw [List.map_map]; exact Finset.sum_map_toList _ _
  · have := h2 κ φ X hX vb L; rw [List.map_map] at this; exact this
/-- Values of the composite fields. -/
theorem Vl_op (hν : Good ν) (hi : Inv ν) [Fintype J] {lb : J → Lb} {JB : List (ℂ × List (Lg J))} (hJ : Lists ν lb JB) (o : E) (v : I → E) (y : J → E) (hX : Function.Injective (Sum.elim (fun _ : Unit => o) y)) (j : ℕ) :
    ∃ θ : Fd j →ₗ[ℂ] ℂ, (∀ f, Vl ν lb o y (toL j f) = θ f) ∧ ∀ S : List (Lg I), dgL dl S ≤ j → θ (opF j S) = Ph2 ν JB (Xt o v y 0) S := by
  obtain ⟨Ψ, h1, h2⟩ := corA_head hν hi hX (Sum.inl ()) (bl Sum.inr lb) []
  refine ⟨Ψ ∘ₗ inK ∘ₗ toL j, fun f => h2 _, fun S hS => ?_⟩
  change Ψ (inK (toL j (opF j S))) = _
  rw [toL_opF hS, slab_fun (Sum.inl () : Unit ⊕ J) (H := fun Y => corA (gG ν (Sum.elim (fun _ : Unit => o) y)) (bl Sum.inr lb) ([] ++ Y)) (fun L L' h => corA_Lperm _ _ (by simpa using h)) h1, gtl_vt]
  have h3 := hJ _ Sum.inr (Sum.elim (fun _ : Unit => o) y) hX [] ([] ++ S.map fun a => ((Sum.inl () : Unit ⊕ J), LL a.2))
  rw [List.append_nil] at h3; rw [h3]
  unfold Ph2; congr 1; refine List.map_congr_left fun q _ => ?_
  rw [corA_end, List.nil_append]; congr 1
  let F : Lg (I ⊕ J) → Leg (Unit ⊕ J) := fun a => (Sum.map (fun _ => ()) id a.1, LL a.2)
  have e : (S.map fun a => ((Sum.inl () : Unit ⊕ J), LL a.2)) ++ q.2.map (tf Sum.inr) = (S.map il ++ q.2.map ir).map F := by
    rw [List.map_append, List.map_map, List.map_map]; rfl
  rw [e, Haf_map]; congr 1; funext a b
  obtain ⟨a, us⟩ := a; obtain ⟨b, ws⟩ := b
  rcases a with i | k <;> rcases b with i' | k'
  · simp [gG, pf, cl, F]
  · simp [gG, pf, cl, Xt, F]
  · simp [gG, pf, cl, Xt, F]
  · by_cases h : k = k'
    · subst h; simp [gG, pf, cl, F]
    · simp [gG, pf, cl, Xt, F, h]
lemma ss_map {A B : Type} (f : A → B) (F : List B → List B → ℂ) : ∀ L : List A, ss (L.map f) F = ss L fun S R => F (S.map f) (R.map f)
  | [] => by rw [List.map_nil, ss_nil, ss_nil]; rfl
  | a :: L => by rw [List.map_cons, ss_cons, ss_cons, ss_map f _ L, ss_map f _ L]; rfl
lemma split_two (x : I → E) (y : J → E) (A : List (Lg I)) (B : List (Lg J)) :
    Haf (gG ν (Sum.elim x y)) (A.map (tf Sum.inl) ++ B.map (tf Sum.inr)) = ss A fun S R => Haf (pf ν id x) R * Haf (pf ν cl (Sum.elim x y)) (S.map il ++ B.map ir) := by
  have e : A.map (tf Sum.inl) ++ B.map (tf Sum.inr) = (A.map il ++ B.map ir).map (tf (id : I ⊕ J → I ⊕ J)) := by rw [List.map_append, List.map_map, List.map_map]; rfl
  have e2 : (fun a b => gG ν (Sum.elim x y) (tf (id : I ⊕ J → I ⊕ J) a) (tf id b)) = pf ν id (Sum.elim x y) := by funext a b; rfl
  rw [e, Haf_map, e2, Haf_split (h := pf ν cl (Sum.elim x y)) (p := fun a => ∃ i, a.1 = Sum.inl i) (q := fun a => ∃ k, a.1 = Sum.inr k) ?_ ?_ ?_ (A.map il) (fun a ha => by obtain ⟨c, _, rfl⟩ := List.mem_map.1 ha; exact ⟨_, rfl⟩) (B.map ir) (fun a ha => by obtain ⟨c, _, rfl⟩ := List.mem_map.1 ha; exact ⟨_, rfl⟩), ss_map]
  · refine ss_congr fun S R _ => ?_
    rw [Haf_map]; congr 2; funext a b
    by_cases h : a.1 = b.1
    · simp [pf, il, h]
    · simp [pf, il, h]
  · rintro ⟨a, us⟩ ⟨b, ws⟩ ⟨i, rfl⟩ ⟨i', rfl⟩; exact if_pos rfl
  · rintro ⟨a, us⟩ ⟨b, ws⟩ ⟨i, rfl⟩ ⟨k, rfl⟩; simp [pf, cl]
  · rintro ⟨a, us⟩ ⟨b, ws⟩ ⟨k, rfl⟩ ⟨k', rfl⟩
    by_cases h : k = k'
    · subst h; simp [pf, cl]
    · simp [pf, cl, h]
abbrev Trm (I : Type) := ℂ × List (Lg I) × List (Lg I)
def tms (JA : List (ℂ × List (Lg I))) : List (Trm I) := JA.flatMap fun j => (spt j.2).map fun t => (j.1, t.1, t.2)
lemma tms_dg {JA : List (ℂ × List (Lg I))} {w : ℕ} (h : ∀ j ∈ JA, dgL dl j.2 ≤ w) : ∀ t ∈ tms JA, dgL dl t.2.1 + dgL dl t.2.2 ≤ w := fun t ht => by
  unfold tms at ht; obtain ⟨j, hj, ht⟩ := List.mem_flatMap.1 ht; obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
  have h1 := ((spt_mem hs).map dl).sum_eq; have h2 := h j hj
  unfold dgL at *; rw [List.map_append, List.sum_append] at h1; simp only; omega
/-- The correlation near coinciding points, before expanding. -/
theorem ope_total [Fintype I] [Fintype J] {la : I → Lb} {lb : J → Lb} {JA : List (ℂ × List (Lg I))} {JB : List (ℂ × List (Lg J))} (hA : Lists ν la JA) (hB : Lists ν lb JB) (x : I → E) (y : J → E) (hX : Function.Injective (Sum.elim x y)) :
    corA (gG ν (Sum.elim x y)) (bl Sum.inl la ++ bl Sum.inr lb) [] = ((tms JA).map fun t => t.1 * Haf (pf ν id x) t.2.2 * Ph2 ν JB (Sum.elim x y) t.2.1).sum := by
  rw [hA _ Sum.inl _ hX]; unfold tms; rw [sum_flat]; congr 1; refine List.map_congr_left fun j _ => ?_
  have h3 := hB _ Sum.inr (Sum.elim x y) hX [] ([] ++ j.2.map (tf Sum.inl))
  rw [List.append_nil] at h3; rw [h3, List.map_map, ← List.sum_map_mul_left]
  have e : ∀ q : ℂ × List (Lg J), j.1 * (q.1 * corA (gG ν (Sum.elim x y)) [] (([] ++ j.2.map (tf Sum.inl)) ++ q.2.map (tf Sum.inr))) =
      ((spt j.2).map fun s => j.1 * Haf (pf ν id x) s.2 * (q.1 * Haf (pf ν cl (Sum.elim x y)) (s.1.map il ++ q.2.map ir))).sum := fun q => by
    rw [corA_end, List.nil_append, split_two]; unfold ss
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]; congr 1; exact List.map_congr_left fun s _ => by ring
  simp only [e]; rw [lsw]; congr 1; refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp_apply]; unfold Ph2; rw [List.sum_map_mul_left]
/-- One term of the operator of dimension `j`. -/
def OPt (ν : Measure E) (t : Trm I) (j : ℕ) (x : I → E) (o : E) : Fd j :=
  if dgL dl t.2.1 ≤ j then (t.1 * Haf (pf ν id x) t.2.2 * fc (j - dgL dl t.2.1)) • (Ds (dI fun i => x i - o))^[j - dgL dl t.2.1] (opF j) t.2.1 else 0
lemma OPt_val (t : Trm I) (JB : List (ℂ × List (Lg J))) (j : ℕ) (x : I → E) (o : E) (y : J → E) {θ : Fd j →ₗ[ℂ] ℂ} (h : ∀ S : List (Lg I), dgL dl S ≤ j → θ (opF j S) = Ph2 ν JB (Xt o (fun i => x i - o) y 0) S) :
    θ (OPt ν t j x o) = if dgL dl t.2.1 ≤ j then t.1 * Haf (pf ν id x) t.2.2 * (fc (j - dgL dl t.2.1) * (Ds (dI fun i => x i - o))^[j - dgL dl t.2.1] (Ph2 ν JB (Xt o (fun i => x i - o) y 0)) t.2.1) else 0 := by
  unfold OPt; split_ifs with hj
  · rw [map_smul, It_lin, It_congr (dI_dg _) _ (Ph2 ν JB (Xt o (fun i => x i - o) y 0)) _ _ fun M hM => h M (by rw [hM]; omega)]
    rw [smul_eq_mul]; ring
  · exact map_zero θ
lemma range_shift (s D : ℕ) (f : ℕ → ℂ) : (∑ j ∈ Finset.range (D+1), if s ≤ j then f (j - s) else 0) = ∑ n ∈ Finset.range (D + 1 - s), f n := by
  rcases le_total s (D+1) with h | h
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h
    rw [hm, Nat.add_sub_cancel_left, Finset.sum_range_add, Finset.sum_eq_zero fun j hj => if_neg (by have := Finset.mem_range.1 hj; omega), zero_add]
    exact Finset.sum_congr rfl fun n _ => by rw [if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  · rw [Nat.sub_eq_zero_of_le h, Finset.range_zero, Finset.sum_empty]
    exact Finset.sum_eq_zero fun j hj => if_neg (by have := Finset.mem_range.1 hj; omega)

/-! ### Bounds in powers of the distance -/
lemma pw {r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) {n q : ℕ} {e : ℝ} (h : e ≤ (n:ℝ) - q) : r ^ n * (r⁻¹) ^ q ≤ r ^ e := by
  have : r ^ n * (r⁻¹) ^ q = r ^ ((n:ℝ) - q) := by rw [Real.rpow_sub h0, Real.rpow_natCast, Real.rpow_natCast, inv_pow, div_eq_mul_inv]
  rw [this]; exact Real.rpow_le_rpow_of_exponent_ge h0 h1 h
/-- The points are at distance about `r` from each other and from `o`. -/
def Near (M η r : ℝ) (x : I → E) (o : E) : Prop := 0 < r ∧ r ≤ 1 ∧ η * r ≤ 1 ∧ (∀ i, ‖x i - o‖ ≤ M * r) ∧ ∀ i j, i ≠ j → η * r ≤ ‖x i - x j‖
theorem OPt_bd (hν : Good ν) (hi : Inv ν) (hS : Sd ν) (t : Trm I) {w : ℕ} (hw : dgL dl t.2.1 + dgL dl t.2.2 ≤ w) (j : ℕ) {M η : ℝ} (hM : 0 ≤ M) (hη : 0 < η) :
    ∃ K, 0 ≤ K ∧ ∀ r x o, Near M η r x o → ‖OPt ν t j x o‖ ≤ K * r ^ ((j:ℝ) - w) := by
  obtain ⟨K1, hK1, h1⟩ := inner_bd (I := I) hν hi hS hη t.2.2
  obtain ⟨K2, hK2, h2⟩ := step_bd (V := Fd j) (fun S : List (Lg I) => ‖opF j S‖) (fun _ => norm_nonneg _) (j - dgL dl t.2.1) t.2.1
  refine ⟨‖t.1‖ * K1 * ‖fc (j - dgL dl t.2.1)‖ * (K2 * M ^ (j - dgL dl t.2.1)), by positivity, fun r x o ⟨a0, a1, a2, a3, a4⟩ => ?_⟩
  unfold OPt; split_ifs with hj
  · have b1 := h1 r x a0 a2 a4
    have b2 := h2 (fun i => x i - o) (M * r) (by positivity) a3 (opF j) fun _ => le_rfl
    have b3 := pw a0 a1 (n := j - dgL dl t.2.1) (q := dgL dl t.2.2) (e := (j:ℝ) - w) (by
      rw [Nat.cast_sub hj]; have : ((dgL dl t.2.1 : ℕ) : ℝ) + (dgL dl t.2.2 : ℕ) ≤ w := by exact_mod_cast hw
      linarith)
    rw [norm_smul, norm_mul, norm_mul]
    calc _ ≤ ‖t.1‖ * (K1 * (r⁻¹) ^ dgL dl t.2.2) * ‖fc (j - dgL dl t.2.1)‖ * (K2 * (M * r) ^ (j - dgL dl t.2.1)) := by gcongr
      _ = ‖t.1‖ * K1 * ‖fc (j - dgL dl t.2.1)‖ * (K2 * M ^ (j - dgL dl t.2.1)) * (r ^ (j - dgL dl t.2.1) * (r⁻¹) ^ dgL dl t.2.2) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left b3 (by positivity)
  · rw [norm_zero]; have := Real.rpow_nonneg a0.le ((j:ℝ) - w); positivity
lemma far_path {c M r : ℝ} (hM : M * r ≤ c / 2) {x : I → E} {o : E} {y : J → E} (h1 : ∀ i, ‖x i - o‖ ≤ M * r) (h2 : ∀ k, c ≤ ‖o - y k‖) (h3 : ∀ k k', k ≠ k' → c ≤ ‖y k - y k'‖) (hc : 0 ≤ c) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Far (c/2) (Xt o (fun i => x i - o) y t) := by
  refine ⟨fun i k => ?_, fun k k' h => (by linarith : c/2 ≤ c).trans (h3 k k' h)⟩
  change c/2 ≤ ‖y k - (o + t • (x i - o))‖
  have a1 : ‖t • (x i - o)‖ ≤ c/2 := by
    rw [norm_smul, Real.norm_of_nonneg ht.1]; exact ((mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (h1 i)).trans hM
  have a2 : o - y k = -(y k - (o + t • (x i - o))) - t • (x i - o) := by abel
  have a3 := h2 k; rw [a2] at a3
  have a4 := norm_sub_le (-(y k - (o + t • (x i - o)))) (t • (x i - o)); rw [norm_neg] at a4
  linarith
theorem rem_bd (hν : Good ν) (hi : Inv ν) (hS : Sd ν) (JB : List (ℂ × List (Lg J))) (t : Trm I) {w : ℕ} (hw : dgL dl t.2.1 + dgL dl t.2.2 ≤ w) (D : ℕ) {M η c : ℝ} (hM : 0 ≤ M) (hη : 0 < η) (hc : 0 < c) :
    ∃ K, 0 ≤ K ∧ ∀ r x o (y : J → E), Near M η r x o → M * r ≤ c / 2 → (∀ k, c ≤ ‖o - y k‖) → (∀ k k', k ≠ k' → c ≤ ‖y k - y k'‖) →
      ‖t.1 * Haf (pf ν id x) t.2.2 * (Ph2 ν JB (Sum.elim x y) t.2.1 - ∑ n ∈ Finset.range (D + 1 - dgL dl t.2.1), fc n * (Ds (dI fun i => x i - o))^[n] (Ph2 ν JB (Xt o (fun i => x i - o) y 0)) t.2.1)‖ ≤ K * r ^ ((D:ℝ) + 1 - w) := by
  obtain ⟨K1, hK1, h1⟩ := inner_bd (I := I) hν hi hS hη t.2.2
  choose N hN hN2 using fun S : List (Lg I) => outer_bd (I := I) hν hi (half_pos hc) JB S
  obtain ⟨K2, hK2, h2⟩ := step_bd (V := ℂ) N hN (D + 1 - dgL dl t.2.1) t.2.1
  refine ⟨‖t.1‖ * K1 * (K2 * M ^ (D + 1 - dgL dl t.2.1)), by positivity, fun r x o y ⟨a0, a1, a2, a3, a4⟩ a5 a6 a7 => ?_⟩
  have hf := fun t (ht : t ∈ Icc (0:ℝ) 1) => far_path a5 a3 a6 a7 hc.le ht
  have e : Xt o (fun i => x i - o) y 1 = Sum.elim x y := by unfold Xt; congr 1; funext i; rw [one_smul]; exact add_sub_cancel o (x i)
  have b2 := Ph2_taylor hν hi JB o (fun i => x i - o) y (fun t ht i k => norm_pos_iff.1 ((half_pos hc).trans_le ((hf t ht).1 i k))) t.2.1 (D + 1 - dgL dl t.2.1)
    (K := K2 * (M * r) ^ (D + 1 - dgL dl t.2.1)) fun t ht => h2 _ (M * r) (by positivity) a3 _ fun S => hN2 S _ (hf t ht)
  rw [e] at b2
  have b1 := h1 r x a0 a2 a4
  have b3 := pw a0 a1 (n := D + 1 - dgL dl t.2.1) (q := dgL dl t.2.2) (e := (D:ℝ) + 1 - w) (by
    have h3 : ((dgL dl t.2.1 : ℕ) : ℝ) + (dgL dl t.2.2 : ℕ) ≤ w := by exact_mod_cast hw
    have h4 : ((D:ℝ) + 1) - (dgL dl t.2.1 : ℕ) ≤ ((D + 1 - dgL dl t.2.1 : ℕ) : ℝ) := by
      have : D + 1 ≤ (D + 1 - dgL dl t.2.1) + dgL dl t.2.1 := by omega
      have h5 : ((D + 1 : ℕ) : ℝ) ≤ (((D + 1 - dgL dl t.2.1) + dgL dl t.2.1 : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h5 ⊢; linarith
    linarith)
  rw [norm_mul, norm_mul]
  calc _ ≤ ‖t.1‖ * (K1 * (r⁻¹) ^ dgL dl t.2.2) * (K2 * (M * r) ^ (D + 1 - dgL dl t.2.1)) := by gcongr
    _ = ‖t.1‖ * K1 * (K2 * M ^ (D + 1 - dgL dl t.2.1)) * (r ^ (D + 1 - dgL dl t.2.1) * (r⁻¹) ^ dgL dl t.2.2) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left b3 (by positivity)
lemma lst_bd {β P V : Type} [NormedAddCommGroup V] (T : List β) (F : β → P → V) (Q : P → Prop) (e : P → ℝ) (h : ∀ t ∈ T, ∃ K, 0 ≤ K ∧ ∀ p, Q p → ‖F t p‖ ≤ K * e p) : ∃ K, 0 ≤ K ∧ ∀ p, Q p → ‖(T.map fun t => F t p).sum‖ ≤ K * e p := by
  induction T with
  | nil => exact ⟨0, le_rfl, fun p _ => by simp⟩
  | cons t T ih =>
    obtain ⟨K, hK, h1⟩ := h t List.mem_cons_self
    obtain ⟨K', hK', h2⟩ := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
    exact ⟨K + K', by positivity, fun p hp => by simp only [List.map_cons, List.sum_cons]; rw [add_mul]; exact (norm_add_le _ _).trans (add_le_add (h1 p hp) (h2 p hp))⟩
lemma ev_pow (K e : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ r : ℝ in 𝓝[>] 0, K * r ^ e ≤ r ^ (e - ε) := by
  have h1 : Tendsto (fun r : ℝ => K * r ^ ε) (𝓝[>] 0) (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 ε (Or.inr hε.le)).tendsto.const_mul K)
    rw [Real.zero_rpow hε.ne', mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [h1.eventually_le_const one_pos, self_mem_nhdsWithin] with r h2 h3
  have h3' : (0:ℝ) < r := h3
  have : K * r ^ e = (K * r ^ ε) * r ^ (e - ε) := by rw [mul_assoc, ← Real.rpow_add h3']; congr 2; ring
  rw [this]; exact mul_le_of_le_one_left (Real.rpow_nonneg h3'.le _) h2
lemma ev_lt (C : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ r : ℝ in 𝓝[>] 0, C * r ≤ b := by
  have : Tendsto (fun r : ℝ => C * r) (𝓝[>] 0) (𝓝 0) := by
    have := (tendsto_id (α := ℝ) (x := 𝓝 0)).const_mul C; rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
  exact this.eventually_le_const hb
end Ops

/-! ### The expansion for given fields -/
lemma lab_Fl (t : Tg) : lab t ∈ Fl t.1 := (eqF t.1 t.2).2
theorem expand (hν : Good ν) (hi : Inv ν) (hS : Sd ν) {I : Type} [Fintype I] (a : I → Tg) : ∃ OP : (j : ℕ) → (I → E) → E → Fd j,
    (∀ (M η ε : ℝ), 0 ≤ M → 0 < η → 0 < ε → ∀ j, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x o, Within r M η x o → ‖OP j x o‖ ≤ r ^ ((j:ℝ) - ∑ i, ((a i).1 : ℝ) - ε)) ∧
    ∀ (J : Type) [Fintype J] (b : J → Tg) (M η c ε : ℝ), 0 ≤ M → 0 < η → 0 < c → 0 < ε → ∀ D : ℕ, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x o y, Within r M η x o → Clear o y c →
      Function.Injective (Sum.elim x y) ∧ Function.Injective (Sum.elim (fun _ : Unit => o) y) ∧
      ‖corA (gG ν (Sum.elim x y)) (bl Sum.inl (fun i => lab (a i)) ++ bl Sum.inr fun k => lab (b k)) [] - ∑ j : Fin (D+1), Vl ν (fun k => lab (b k)) o y (toL j.val (OP j.val x o))‖ ≤ r ^ ((D:ℝ) + 1 - ∑ i, ((a i).1 : ℝ) - ε) := by
  obtain ⟨JA, h1, hA⟩ := lists_ex hν hi (fun i => lab (a i)) (fun i => (a i).1) fun i => lab_Fl (a i)
  have hT := tms_dg h1
  have hw : ((∑ i, (a i).1 : ℕ) : ℝ) = ∑ i, ((a i).1 : ℝ) := Nat.cast_sum _ _
  have near : ∀ M η : ℝ, 0 < η → ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ (x : I → E) o, Within r M η x o → Near M η r x o := fun M η hη => by
    filter_upwards [self_mem_nhdsWithin, ev_lt 1 one_pos, ev_lt η one_pos] with r h2 h3 h4 x o h5
    exact ⟨h2, by simpa using h3, h4, h5.1, h5.2⟩
  refine ⟨fun j x o => ((tms JA).map fun t => OPt ν t j x o).sum, fun M η ε hM hη hε j => ?_, fun J _ b M η c ε hM hη hc hε D => ?_⟩
  · obtain ⟨K, _, h2⟩ := lst_bd (P := ℝ × (I → E) × E) (tms JA) (fun t p => OPt ν t j p.2.1 p.2.2) (fun p => Near M η p.1 p.2.1 p.2.2) (fun p => p.1 ^ ((j:ℝ) - (∑ i, (a i).1 : ℕ))) fun t ht => by
      obtain ⟨K, hK, h⟩ := OPt_bd hν hi hS t (hT t ht) j hM hη
      exact ⟨K, hK, fun p hp => h p.1 p.2.1 p.2.2 hp⟩
    filter_upwards [near M η hη, ev_pow K ((j:ℝ) - (∑ i, (a i).1 : ℕ)) hε] with r h3 h4 x o h5
    rw [← hw]; exact (h2 (r, x, o) (h3 x o h5)).trans h4
  · obtain ⟨JB, _, hB⟩ := lists_ex hν hi (fun k => lab (b k)) (fun k => (b k).1) fun k => lab_Fl (b k)
    obtain ⟨K, _, h2⟩ := lst_bd (P := ℝ × (I → E) × E × (J → E)) (tms JA) (fun t p => t.1 * Haf (pf ν id p.2.1) t.2.2 * (Ph2 ν JB (Sum.elim p.2.1 p.2.2.2) t.2.1 -
        ∑ n ∈ Finset.range (D + 1 - dgL dl t.2.1), fc n * (Ds (dI fun i => p.2.1 i - p.2.2.1))^[n] (Ph2 ν JB (Xt p.2.2.1 (fun i => p.2.1 i - p.2.2.1) p.2.2.2 0)) t.2.1))
      (fun p => Near M η p.1 p.2.1 p.2.2.1 ∧ M * p.1 ≤ c / 2 ∧ (∀ k, c ≤ ‖p.2.2.1 - p.2.2.2 k‖) ∧ ∀ k k', k ≠ k' → c ≤ ‖p.2.2.2 k - p.2.2.2 k'‖) (fun p => p.1 ^ ((D:ℝ) + 1 - (∑ i, (a i).1 : ℕ))) fun t ht => by
      obtain ⟨K, hK, h⟩ := rem_bd hν hi hS JB t (hT t ht) D hM hη hc
      exact ⟨K, hK, fun p hp => h p.1 p.2.1 p.2.2.1 p.2.2.2 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2⟩
    filter_upwards [near M η hη, ev_pow K ((D:ℝ) + 1 - (∑ i, (a i).1 : ℕ)) hε, ev_lt M (half_pos hc)] with r h3 h4 h6 x o y h5 h7
    have hN := h3 x o h5
    have hy : Function.Injective y := fun k k' h => by_contra fun hk => by have := h7.2 k k' hk; rw [h, sub_self, norm_zero] at this; linarith
    have hx : Function.Injective x := fun i i' h => by_contra fun hk => by have := h5.2 i i' hk; rw [h, sub_self, norm_zero] at this; have := mul_pos hη hN.1; linarith
    have hf := far_path h6 h5.1 h7.1 h7.2 hc.le (right_mem_Icc.2 zero_le_one)
    have e : Xt o (fun i => x i - o) y 1 = Sum.elim x y := by unfold Xt; congr 1; funext i; rw [one_smul]; exact add_sub_cancel o (x i)
    rw [e] at hf
    have hX : Function.Injective (Sum.elim x y) := hx.sumElim hy fun i k h => by have := hf.1 i k; change c/2 ≤ ‖y k - x i‖ at this; rw [h, sub_self, norm_zero] at this; linarith
    have hO : Function.Injective (Sum.elim (fun _ : Unit => o) y) := (Function.injective_of_subsingleton _).sumElim hy fun _ k h => by have := h7.1 k; rw [h, sub_self, norm_zero] at this; linarith
    refine ⟨hX, hO, ?_⟩
    rw [← hw]; refine le_trans (le_of_eq ?_) ((h2 (r, x, o, y) ⟨hN, h6, h7.1, h7.2⟩).trans h4)
    congr 1
    have hv : ∀ j, Vl ν (fun k => lab (b k)) o y (toL j ((tms JA).map fun t => OPt ν t j x o).sum) = ((tms JA).map fun t => if dgL dl t.2.1 ≤ j then t.1 * Haf (pf ν id x) t.2.2 *
        (fc (j - dgL dl t.2.1) * (Ds (dI fun i => x i - o))^[j - dgL dl t.2.1] (Ph2 ν JB (Xt o (fun i => x i - o) y 0)) t.2.1) else 0).sum := fun j => by
      obtain ⟨θ, a1, a2⟩ := Vl_op (I := I) hν hi hB o (fun i => x i - o) y hO j
      rw [a1, map_list_sum, List.map_map]; congr 1; exact List.map_congr_left fun t _ => OPt_val t JB j x o y a2
    rw [ope_total hA hB x y hX, Fin.sum_univ_eq_sum_range (fun j => Vl ν (fun k => lab (b k)) o y (toL j ((tms JA).map fun t => OPt ν t j x o).sum)) (D+1), Finset.sum_congr rfl fun j _ => hv j]
    have hsw : ∀ (T : List (Trm I)) (G : ℕ → Trm I → ℂ), ∑ j ∈ Finset.range (D+1), (T.map (G j)).sum = (T.map fun t => ∑ j ∈ Finset.range (D+1), G j t).sum := fun T G => by
      induction T with
      | nil => simp
      | cons t T ih => simp only [List.map_cons, List.sum_cons]; rw [Finset.sum_add_distrib, ih]
    have hsb : ∀ (T : List (Trm I)) (F G : Trm I → ℂ), (T.map F).sum - (T.map G).sum = (T.map fun t => F t - G t).sum := fun T F G => by
      induction T with
      | nil => simp
      | cons t T ih => simp only [List.map_cons, List.sum_cons]; rw [← ih]; ring
    rw [hsw, hsb]; congr 1; refine List.map_congr_left fun t _ => ?_
    rw [range_shift (dgL dl t.2.1) D fun n => t.1 * Haf (pf ν id x) t.2.2 * (fc n * (Ds (dI fun i => x i - o))^[n] (Ph2 ν JB (Xt o (fun i => x i - o) y 0)) t.2.1), ← Finset.mul_sum, mul_sub]
end OMA.YMFree
end
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills YangMills.Hierarchy
open MeasureTheory Set Filter Function
open scoped Topology InnerProductSpace ContDiff
noncomputable section
/-! The product expansion in the form of the statement, and the open step. -/
namespace OMA.YMFree
variable {ν : Measure E}
lemma gE_gG {ι : Type} {n : ℕ} (e : Fin n → ι) (he : Injective e) (X : ι → E) : gE ν (X ∘ e) = fun a b => gG ν X (rl e a) (rl e b) := by
  funext a b; unfold gE gG rl; by_cases h : a.1 = b.1
  · rw [if_pos h, if_pos (congrArg e h)]
  · rw [if_neg h, if_neg fun h' => h (he h')]; rfl
/-- A correlation over any finite set of points, in any order. -/
lemma Corr_any {ι : Type} {n : ℕ} (e : Fin n ≃ ι) (l : ι → Lb) (X : ι → E) (L : List ι) (h1 : L.Nodup) (h2 : ∀ i, i ∈ L) : Corr ν (l ∘ e) (X ∘ e) = corA (gG ν X) (L.map fun i => (i, l i)) [] := by
  classical
  unfold Corr; rw [gE_gG e e.injective, ← cor_map, ← corA_nil]
  refine corA_perm (gG_symm X) ?_ []
  have h3 : (vl (l ∘ e)).map (fun v => (e v.1, v.2)) = (List.ofFn e).map fun i => (i, l i) := by unfold vl; rw [List.map_ofFn, List.map_ofFn]; rfl
  rw [h3]; refine List.Perm.map _ (List.perm_of_nodup_nodup_toFinset_eq (List.nodup_ofFn.2 e.injective) h1 ?_)
  ext i; simp only [List.mem_toFinset]; exact ⟨fun _ => h2 i, fun _ => List.mem_ofFn.2 ⟨e.symm i, e.apply_symm_apply i⟩⟩
variable {g : GaugeGroup} (C : WilsonFamily g) (X : Expn) (hν : Good ν) (hi : Inv ν)
lemma grouped_eq {I J : Type} [Fintype I] [Fintype J] (s) (a : I → Tg) (x : I → E) (b : J → Tg) (y : J → E) :
    (hier C X hν hi).grouped s a x b y = corA (gG ν (Sum.elim x y)) (bl Sum.inl (fun i => lab (a i)) ++ bl Sum.inr fun k => lab (b k)) [] := by
  have h := Corr_any (ν := ν) (Fintype.equivFin (I ⊕ J)).symm (Sum.elim (fun i => lab (a i)) fun k => lab (b k)) (Sum.elim x y)
    ((Finset.univ : Finset I).toList.map Sum.inl ++ (Finset.univ : Finset J).toList.map Sum.inr)
    (List.nodup_append.2 ⟨(Finset.nodup_toList _).map Sum.inl_injective, (Finset.nodup_toList _).map Sum.inr_injective, fun u hu v hv h => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hu; obtain ⟨k, _, rfl⟩ := List.mem_map.1 hv; cases h⟩)
    (fun i => by rcases i with i | k <;> simp)
  rw [List.map_append, List.map_map, List.map_map] at h
  refine Eq.trans ?_ h
  change Corr ν (fun i => lab ((Sum.elim a b) ((Fintype.equivFin (I ⊕ J)).symm i))) ((Sum.elim x y) ∘ (Fintype.equivFin (I ⊕ J)).symm) = _
  congr 1; funext i; simp only [Function.comp_apply]; rcases (Fintype.equivFin (I ⊕ J)).symm i with u | u <;> rfl
lemma grouped_one {J : Type} [Fintype J] (s) (t : Tg) (o : E) (b : J → Tg) (y : J → E) :
    (hier C X hν hi).grouped s (fun _ : Unit => t) (fun _ => o) b y = Vl ν (fun k => lab (b k)) o y (lab t) := by
  rw [grouped_eq]; unfold Vl bl; simp
/-- Channels: a basis of each level; coefficients: the coordinates of the expansion. -/
def xp (hS : Sd ν) : Expn where
  Ch := fun j => Fin (Module.finrank ℂ (Fl j))
  fin := fun _ => inferInstance
  ac := fun j k => EuclideanSpace.single k 1
  cf := fun a j k x o => ((expand hν hi hS a).choose j x o) k
lemma coord {n : ℕ} (θ : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] ℂ) (f : EuclideanSpace ℂ (Fin n)) : ∑ k, f k * θ (EuclideanSpace.single k 1) = θ f := by
  have h : ∑ k, f k • (EuclideanSpace.single k (1:ℂ) : EuclideanSpace ℂ (Fin n)) = f := by
    ext b; rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single b]
    · simp
    · intro a _ h; simp [h.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  conv_rhs => rw [← h, map_sum]
  exact Finset.sum_congr rfl fun k _ => (map_smul θ _ _).symm
/-- **The operator product expansion of the scalar field and all its products of derivatives.** -/
theorem hier_ope (hS : Sd ν) : ∃ X : Expn, (hier C X hν hi).OperatorProductExpansion := by
  refine ⟨xp hν hi hS, ⟨?_, ?_⟩⟩
  · intro I _ a M η ε hM hη hε j k
    filter_upwards [(expand hν hi hS a).choose_spec.1 M η ε hM hη hε j] with r h x o hw
    exact (PiLp.norm_apply_le ((expand hν hi hS a).choose j x o) k).trans (h x o hw)
  · intro I J _ _ a b M η c ε hM hη hc hε D
    filter_upwards [(expand hν hi hS a).choose_spec.2 J b M η c ε hM hη hc hε D] with r h x o y hw hy s
    obtain ⟨_, hO, h3⟩ := h x o y hw hy
    refine le_trans (le_of_eq ?_) h3
    have h0 := grouped_eq C (xp hν hi hS) hν hi s a x b y
    refine congrArg norm (congrArg₂ (· - ·) h0 ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨Ψ, _, h2⟩ := corA_head hν hi hO (Sum.inl ()) (bl Sum.inr fun k => lab (b k)) []
    have h4 := coord (Ψ ∘ₗ inK ∘ₗ toL j.val) ((expand hν hi hS a).choose j.val x o)
    refine Eq.trans ?_ (h4.trans (h2 _).symm)
    refine Finset.sum_congr rfl fun k _ => ?_
    have h5 := grouped_one C (xp hν hi hS) hν hi s ⟨j.val, EuclideanSpace.single k 1⟩ o b y
    exact congrArg (fun z => ((expand hν hi hS a).choose j.val x o) k * z) (h5.trans (h2 _))
/-- **The open step.** -/
theorem open_step :
    ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple → (∃ C : WilsonFamily g, WilsonRegularity C) →
    ∃ (C : WilsonFamily g) (T : Hierarchy C) (u : T.Field 0),
      WilsonRegularity C ∧ u ≠ 0 ∧
        (∀ (J : Type) [Fintype J] (b : J → T.Tag) (o : Spacetime) (y : J → Spacetime),
          (∀ i, o ≠ y i) → Injective y →
          T.grouped (some T.selected) (fun _ : Unit => ⟨0, (2:ℂ) • u⟩) (fun _ => o) b y =
            2 * T.grouped (some T.selected) (fun _ : Unit => ⟨0, u⟩) (fun _ => o) b y) ∧
        T.Reconstructed ∧ T.OperatorProductExpansion ∧
        (∀ f : YangMills.TestFunction, inner ℂ T.theory.fields.vacuum.1
          (T.theory.fields.field (T.toLabel 4 T.centeredTrace) f T.theory.fields.vacuum).1 = 0) ∧
        Tendsto (fun r : ℝ => (r^8 * (Real.log r⁻¹)^2) • T.traceTwo r) (𝓝[>] 0)
          (𝓝 ((3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4 : ℝ) : ℂ)) := by
  intro g _ hs hC
  obtain ⟨C, hr⟩ := hC
  have hA : 0 < 3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4 := by
    have : (0:ℝ) < Module.finrank ℝ g.lieAlgebra := by exact_mod_cast dim_pos hs
    have := Real.pi_pos; positivity
  obtain ⟨c, hc, h1, h2, h3, _⟩ := wick_full _ hA
  obtain ⟨X, hX⟩ := hier_ope C (nu_good hc.le) (nu_lorentz c) (Sd_of_lim (nu_good hc.le) h1)
  refine ⟨zeroFamily C Tg, hier C X (nu_good hc.le) (nu_lorentz c), u0, zero_regular hr Tg, ?_, fun J _ b o y _ _ => hier_unit C X _ _ J b o y, hier_rec C X _ _ h3 h2, hX, hier_centered C X _ _, ?_⟩
  · intro h
    have h5 : toL 0 u0 = 0 := (congrArg (toL 0) h).trans (map_zero _)
    unfold u0 at h5; rw [toL_ofL] at h5; exact unit_ne h5
  · refine ((Complex.continuous_ofReal.tendsto _).comp h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have h6 := hier_trace C X (nu_good hc.le) (nu_lorentz c : Inv (nu c)) hr
    rw [h6, Complex.real_smul]; simp only [Function.comp_apply]; push_cast; ring
end OMA.YMFree
end
end

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H4_R1_H2_R1.H1 := OMA.YMFree.open_step
