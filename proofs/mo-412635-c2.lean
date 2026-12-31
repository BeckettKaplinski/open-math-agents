import OMAStatements.S_mo_412635_c2

open OMA.S_mo_412635_c2 MeasureTheory Set Metric
open scoped ContDiff

namespace TransportArgument

variable {n : ℕ}

/-- 沿线段行进，逐时用控制抵消漂移。 -/
private theorem steer (v : Phase n → Phase n) (hv : Continuous v)
    (T : ℝ) (hT : 0 < T) : ODEControllable v T := by
  intro a b
  let d := T⁻¹ • (b - a)
  let x : ℝ → Phase n := fun t => t • d + a
  have hx : Continuous x := (continuous_id.smul continuous_const).add continuous_const
  refine ⟨fun t => d - v (x t), x, (continuous_const.sub (hv.comp hx)).continuousOn,
    hx.continuousOn, ?_, ?_, ?_⟩
  · simp [x]
  · simp [x, d, smul_smul, hT.ne']
  · intro t _
    rw [add_comm (v (x t)), sub_add_cancel]
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const d).add_const a)

private theorem bump_density {c : Phase n} (b : ContDiffBump c) :
    SmoothProbability (b.normed volume) :=
  ⟨b.contDiff_normed, b.hasCompactSupport_normed, b.integrable_normed,
    Filter.Eventually.of_forall b.nonneg_normed, b.integral_normed⟩

/-- 给定空间测试函数，控制向量的作用是一个线性泛函。 -/
private noncomputable def response (Ω : Set (Phase n)) (φ : Phase n → ℝ) :
    Phase n →L[ℝ] ℝ :=
  ∫ x in Ω, fderiv ℝ φ x

/-- 一个到达轨道只产生一个控制积分 z，所有局部测试函数必须共用它。 -/
private theorem reachable_moments {v : Phase n → Phase n} {Ω U : Set (Phase n)}
    (hΩ : MeasurableSet Ω) (hv : ∀ x ∈ U, v x = 0) {f g : Phase n → ℝ}
    (h : TransportReaches v Ω f g) :
    ∃ z : Phase n, ∀ φ : Phase n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
      response Ω φ z = (∫ x, φ x * g x) - (∫ x, φ x * f x) := by
  obtain ⟨T, hT, u, ρ, ⟨hu, _, hw⟩, h0, h1⟩ := h
  refine ⟨∫ s in Ioc 0 T, u s, ?_⟩
  intro φ hφ hc hs
  have hi : Integrable (fderiv ℝ φ) (volume.restrict Ω) :=
    ((hφ.continuous_fderiv (by simp)).integrable_of_hasCompactSupport
      (μ := volume) (hc.fderiv ℝ)).integrableOn
  have hflux : fluxPairing v Ω u ρ φ = fun s => response Ω φ (u s) := by
    funext s
    unfold fluxPairing response
    rw [ContinuousLinearMap.integral_apply hi, ← integral_indicator hΩ]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x => ?_
    have hzero : fderiv ℝ φ x (ρ s x • v x) = 0 := by
      by_cases hx : x ∈ tsupport φ
      · rw [hv x (hs hx), smul_zero, map_zero]
      · rw [fderiv_of_notMem_tsupport ℝ hx]
        rfl
    simp only [map_add, hzero, zero_add]
    by_cases hx : x ∈ Ω
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx, map_zero]
  have he := (hw φ hφ hc).2 T ⟨hT.le, le_rfl⟩
  have hf : (∫ x, φ x * ρ 0 x) = ∫ x, φ x * f x :=
    integral_congr_ae (Filter.EventuallyEq.rfl.fun_mul h0)
  have hg : (∫ x, φ x * ρ T x) = ∫ x, φ x * g x :=
    integral_congr_ae (Filter.EventuallyEq.rfl.fun_mul h1)
  rw [hf, hg, hflux, (response Ω φ).integral_comp_comm hu] at he
  exact he.symm

/-- 在 V 中放置一个概率密度和一个在其支撑上恒为 1 的测试函数。 -/
private theorem local_bumps {V : Set (Phase n)} (ho : IsOpen V) (hne : V.Nonempty) :
    ∃ φ g : Phase n → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ V ∧
      SmoothProbability g ∧ tsupport g ⊆ V ∧ ∀ x ∈ tsupport g, φ x = 1 := by
  obtain ⟨c, hc⟩ := hne
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hc)
  let b : ContDiffBump c := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let a : ContDiffBump c :=
    ⟨b.rIn / 2, b.rIn, half_pos b.rIn_pos, half_lt_self b.rIn_pos⟩
  refine ⟨b, a.normed volume, b.contDiff, b.hasCompactSupport, ?_, bump_density a, ?_, ?_⟩
  · rw [b.tsupport_eq]
    exact hsub
  · rw [a.tsupport_normed_eq]
    exact (closedBall_subset_closedBall b.rIn_lt_rOut.le).trans hsub
  · rw [a.tsupport_normed_eq]
    exact fun _ hx => b.one_of_mem_closedBall hx

/-- 在非空开集内构造可由测试函数逐个区分的一列目标。 -/
private theorem separated_targets [NeZero n] {U : Set (Phase n)}
    (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ φ g : ℕ → Phase n → ℝ,
      (∀ i, ContDiff ℝ ∞ (φ i) ∧ HasCompactSupport (φ i) ∧ tsupport (φ i) ⊆ U) ∧
      (∀ j, SmoothProbability (g j) ∧ tsupport (g j) ⊆ U) ∧
      ∀ i j, (∫ x, φ i x * g j x) = if i = j then 1 else 0 := by
  obtain ⟨c, hc⟩ := hne
  have : Infinite U := (infinite_of_mem_nhds c (ho.mem_nhds hc)).to_subtype
  obtain ⟨W, hi, hw, hd⟩ := exists_seq_infinite_isOpen_pairwise_disjoint U
  let V : ℕ → Set (Phase n) := fun i => Subtype.val '' W i
  have hsub (i : ℕ) : V i ⊆ U := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hopen (i : ℕ) : IsOpen (V i) := ho.isOpenMap_subtype_val _ (hw i)
  have hne (i : ℕ) : (V i).Nonempty := (hi i).nonempty.image _
  choose φ g hφ hcφ hsφ hg hsg hone using fun i => local_bumps (hopen i) (hne i)
  refine ⟨φ, g, fun i => ⟨hφ i, hcφ i, (hsφ i).trans (hsub i)⟩,
    fun j => ⟨hg j, (hsg j).trans (hsub j)⟩, ?_⟩
  intro i j
  split_ifs with hij
  · subst j
    have heq : (fun x => φ i x * g i x) = g i := by
      funext x
      by_cases hx : x ∈ tsupport (g i)
      · rw [hone i x hx, one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
    rw [heq]
    exact (hg i).2.2.2.2
  · have hdij : Disjoint (V i) (V j) :=
      disjoint_image_of_injective Subtype.val_injective (hd hij)
    have heq : (fun x => φ i x * g j x) = fun _ => (0 : ℝ) := by
      funext x
      by_cases hx : x ∈ tsupport (g j)
      · have hn : x ∉ tsupport (φ i) :=
          fun hi => Set.disjoint_left.mp hdij (hsφ i hi) (hsg j hx)
        rw [image_eq_zero_of_notMem_tsupport hn, zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
    rw [heq, integral_zero]

/-- 如果所有这些目标都可达，减去第 0 个目标对应的控制积分，就会得到
一列拥有对偶坐标泛函的向量，与有限维性矛盾。 -/
private theorem obstruction [NeZero n] {v : Phase n → Phase n} {Ω U : Set (Phase n)}
    (hΩ : MeasurableSet Ω) (ho : IsOpen U) (hne : U.Nonempty)
    (hv : ∀ x ∈ U, v x = 0) (f : Phase n → ℝ) :
    ∃ g : Phase n → ℝ, SmoothProbability g ∧ tsupport g ⊆ U ∧
      ¬ TransportReaches v Ω f g := by
  obtain ⟨φ, g, hφ, hg, hm⟩ := separated_targets ho hne
  by_contra h
  have hr (j : ℕ) : TransportReaches v Ω f (g j) := by
    by_contra hn
    exact h ⟨g j, (hg j).1, (hg j).2, hn⟩
  choose z hz using fun j => reachable_moments hΩ hv (hr j)
  let w (j : ℕ) := z (j + 1) - z 0
  let L (i : ℕ) : Module.Dual ℝ (Phase n) := (response Ω (φ (i + 1))).toLinearMap
  have hcoord (i j : ℕ) : L i (w j) = if i = j then 1 else 0 := by
    obtain ⟨hs, hc, hu⟩ := hφ (i + 1)
    change response Ω (φ (i + 1)) (z (j + 1) - z 0) = _
    rw [map_sub, hz (j + 1) _ hs hc hu, hz 0 _ hs hc hu, hm, hm]
    simp
  have hlin : LinearIndependent ℝ w :=
    LinearIndependent.of_pairwise_dual_eq_zero_one w L
      (fun i j hij => (hcoord i j).trans (if_neg hij))
      (fun i => (hcoord i i).trans (if_pos rfl))
  exact Infinite.not_finite hlin.finite

end TransportArgument

open TransportArgument

theorem OMA.solution : type_of% @OMA.S_mo_412635_c2.main := by
  intro n hn Ω hΩ
  have : NeZero n := ⟨hn.ne'⟩
  refine ⟨steer, fun v _ U ho hne hv f _ => obstruction hΩ ho hne hv f, ?_⟩
  intro himp
  let b : ContDiffBump (0 : Phase n) := ⟨1, 2, by norm_num, by norm_num⟩
  have ht := himp (fun _ => 0) continuous_const (steer _ continuous_const)
  obtain ⟨g, hg, _, hng⟩ := obstruction (v := fun _ => 0) hΩ isOpen_univ
    univ_nonempty (fun _ _ => rfl) (b.normed volume)
  exact hng (ht _ g (bump_density b) hg)
