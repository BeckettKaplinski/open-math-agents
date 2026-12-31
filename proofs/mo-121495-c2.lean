import OMAStatements.S_mo_121495_c2

open MeasureTheory ProbabilityTheory Filter OMA.S_mo_121495_c2
open scoped ContDiff Topology

theorem OMA.solution : type_of% @OMA.S_mo_121495_c2.main := by
  classical
  intro d hd
  let i : Fin d := ⟨0, hd⟩
  let : Nonempty (Fin d) := ⟨i⟩
  let P := gaussianReal 0 1
  let : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 1))
  let : NullSingletonClass P := nullSingletonClass_gaussianReal one_ne_zero
  let a : Space d → ℝ := fun x => 1 + Real.smoothTransition (x i)
  let X : Space d → ℝ → ℝ := fun x w => a x * w
  have ha : ContDiff ℝ ∞ a := by
    unfold a
    fun_prop
  have hs (w : ℝ) : ContDiff ℝ ∞ (fun x => X x w) := ha.mul contDiff_const
  have hg : IsGaussianProcess (fun _ : Space d => (id : ℝ → ℝ)) P := by
    constructor
    intro I
    let L : ℝ →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ
    exact (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 1)).map L
  have hx : RegularMarginals P X := by
    refine ⟨hg.smul a, fun x => ?_⟩
    have hp : 0 < a x := add_pos_of_pos_of_nonneg one_pos (Real.smoothTransition.nonneg _)
    constructor
    · unfold X P
      rw [MeasureTheory.integral_const_mul (a x) (fun w : ℝ => w), integral_id_gaussianReal, mul_zero]
    · unfold X P
      rw [variance_const_mul (a x) (fun w => w), variance_fun_id_gaussianReal]
      positivity
  constructor
  · refine ⟨ℝ, inferInstance, P, X, inferInstance, hx, ?_⟩
    filter_upwards [P.ae_ne 0] with w hw
    refine ⟨hs w, fun han => ?_⟩
    have he : (fun x => X x w) = fun _ => w := by
      apply han.eq_of_eventuallyEq analyticOnNhd_const (z₀ := fun _ => -1)
      have ht : ∀ᶠ x : Space d in 𝓝 (fun _ => -1), x i < 0 :=
        (continuous_apply i).continuousAt.eventually (gt_mem_nhds (by norm_num))
      filter_upwards [ht] with x h
      simp [X, a, Real.smoothTransition.zero_of_nonpos h.le]
    have h := congrFun he (fun _ => 1)
    simp [X, a, add_mul] at h
    exact hw h
  · rintro ⟨C, hC⟩
    let p : ℝ → Space d := fun w _ => w
    let Y : Space d → ℝ → ℝ := fun x w => if x = p w then X x w + 1 else X x w
    have he (x : Space d) : X x =ᵐ[P] Y x := by
      filter_upwards [P.ae_ne (x i)] with w hw
      exact (if_neg (show x ≠ p w from fun h => hw (congrFun h.symm i))).symm
    have hy : RegularMarginals P Y := by
      refine ⟨hx.1.congr he, fun x => ?_⟩
      rw [← integral_congr_ae (he x), ← variance_congr (he x)]
      exact hx.2 x
    have hk : (fun x y => covariance (X x) (X y) P) =
        (fun x y => covariance (Y x) (Y y) P) := by
      funext x y
      unfold covariance
      rw [integral_congr_ae (he x), integral_congr_ae (he y)]
      apply integral_congr_ae
      filter_upwards [he x, he y] with w h₁ h₂
      rw [h₁, h₂]
    have hc := (hC ℝ _ P X inferInstance hx).2 (Eventually.of_forall hs)
    rw [hk] at hc
    obtain ⟨w, hw⟩ := ((hC ℝ _ P Y inferInstance hy).1 hc).exists
    have heq : Set.EqOn (fun x => Y x w) (fun x => X x w) {p w}ᶜ :=
      fun x h => if_neg h
    have h := heq.closure hw.continuous (hs w).continuous
    rw [(dense_compl_singleton (p w)).closure_eq] at h
    simpa [Y] using h (Set.mem_univ (p w))
