import OMAStatements.S_mo_272682_c2

open MeasureTheory ProbabilityTheory OMA.S_mo_272682_c2
open scoped NNReal

namespace BridgeProof

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure P] in
lemma gaussian (h : IsPreBrownianReal W P) : IsGaussianProcess (bridge W) P := by
  apply h.isGaussianProcess.of_isGaussianProcess
  intro t
  let u : ℝ≥0 := ⟨t.val, t.property.1⟩
  let I : Finset ℝ≥0 := {u, 1}
  let a : I := ⟨u, by simp [I]⟩
  let b : I := ⟨1, by simp [I]⟩
  exact ⟨I, ContinuousLinearMap.proj a - t.val • ContinuousLinearMap.proj b, fun _ => rfl⟩

omit [IsProbabilityMeasure P] in
lemma centered (h : IsPreBrownianReal W P) (t : unitInterval) :
    (∫ ω, bridge W t ω ∂P) = 0 := by
  let u : ℝ≥0 := ⟨t.val, t.property.1⟩
  change (∫ ω, W u ω - t.val * W 1 ω ∂P) = 0
  rw [integral_sub (h.integrable_eval u) ((h.integrable_eval 1).const_mul _),
    integral_const_mul, h.integral_eval, h.integral_eval, mul_zero, sub_zero]

lemma kernel (h : IsPreBrownianReal W P) (s t : unitInterval) :
    covariance (bridge W s) (bridge W t) P = min s.val t.val - s.val * t.val := by
  let u : ℝ≥0 := ⟨s.val, s.property.1⟩
  let v : ℝ≥0 := ⟨t.val, t.property.1⟩
  have h2 := fun r => (h.isGaussianProcess.hasGaussianLaw_eval r).memLp_two
  change covariance (W u - fun ω => s.val * W 1 ω) (W v - fun ω => t.val * W 1 ω) P = _
  rw [covariance_sub_sub (h2 u) ((h2 1).const_mul _) (h2 v) ((h2 1).const_mul _)]
  simp only [covariance_const_mul_left, covariance_const_mul_right, h.covariance_eval]
  simp only [NNReal.coe_min, NNReal.coe_one, min_self]
  change min s.val t.val - t.val * min s.val 1 - s.val * min 1 t.val + t.val * (s.val * 1) = _
  rw [min_eq_left s.property.2, min_eq_right t.property.2]
  ring

end BridgeProof

open BridgeProof

theorem OMA.solution : type_of% @OMA.S_mo_272682_c2.main := by
  intro Ω _ P _ m W w hW _ B X
  have hb := fun i => (hW i).toIsPreBrownianReal
  have hg : ∀ i, IsGaussianProcess (B i) P := fun i => gaussian (hb i)
  let Y := fun i t (ω : Ω) => w i t * B i t ω
  have hy : ∀ i, IsGaussianProcess (Y i) P := fun i => (hg i).smul (w i)
  have h2 := fun i t => ((hy i).hasGaussianLaw_eval t).memLp_two
  have hm : ∀ t, (∫ ω, X t ω ∂P) = 0 := by
    intro t
    change (∫ ω, ∑ i, Y i t ω ∂P) = 0
    rw [integral_finsetSum _ (fun i _ => ((hy i).hasGaussianLaw_eval t).integrable)]
    exact Finset.sum_eq_zero fun i _ => by
      change (∫ ω, w i t * bridge (W i) t ω ∂P) = 0
      rw [integral_const_mul, centered (hb i), mul_zero]
  have hc : ∀ s t, covariance (X s) (X t) P =
      ∑ i, ∑ j, w i s * w j t * covariance (B i s) (B j t) P := by
    intro s t
    have he : ∀ r, X r = ∑ i, Y i r := fun r => by ext; simp [X, Y]
    rw [he s, he t, covariance_sum_sum (fun i => h2 i s) (fun j => h2 j t)]
    simp only [Y, covariance_const_mul_left, covariance_const_mul_right, mul_assoc, mul_left_comm]
  refine ⟨hm, hc, ?_⟩
  intro hi
  have gx : IsGaussianProcess X P := by
    constructor
    intro I
    let F := fun i (ω : Ω) => I.restrict (fun t => Y i t ω)
    have hf : iIndepFun F P := by
      exact hi.comp (fun i (b : unitInterval → ℝ) (t : I) => w i t * b t)
        (fun i => measurable_pi_lambda _ fun t => measurable_const.mul (measurable_pi_apply _))
    have he : (fun ω => I.restrict (fun t => X t ω)) = fun ω => ∑ i, F i ω := by
      ext
      simp [F, Finset.restrict_def, X, Y]
    rw [he]
    exact hf.hasGaussianLaw_fun_sum (fun i => (hy i).hasGaussianLaw I)
  have hk : ∀ s t, covariance (X s) (X t) P =
      (min s.val t.val - s.val * t.val) * ∑ i, w i s * w i t := by
    intro s t
    rw [hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [show covariance (B i s) (B i t) P = _ from kernel (hb i) s t, mul_comm]
    · intro j _ hji
      have hij : IndepFun (B i s) (B j t) P :=
        (hi.indepFun hji.symm).comp (measurable_pi_apply s) (measurable_pi_apply t)
      rw [hij.covariance_eq_zero ((hg i).hasGaussianLaw_eval s).memLp_two
        ((hg j).hasGaussianLaw_eval t).memLp_two, mul_zero]
    · simp
  refine ⟨gx, hk, fun t => ?_⟩
  rw [(gx.hasGaussianLaw_eval t).map_eq_gaussianReal, hm t,
    ← covariance_self (gx.aemeasurable t), hk, min_self]
  simp only [sq, mul_sub, mul_one]
