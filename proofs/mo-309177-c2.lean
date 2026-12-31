import OMAStatements.S_mo_309177_c2

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
open OMA.S_mo_309177_c2

namespace WienerItoProof

variable {n : ℕ} {T : ℝ≥0}

instance cubeFinite : IsFiniteMeasure (cube n T) where
  measure_univ_lt_top := by
    rw [cube, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact isCompact_Icc.measure_lt_top

lemma index_meas (n m : ℕ) (T : ℝ≥0) :
    Measurable (fun (x : Fin n → ℝ) i => cell T m (x i)) := by
  have hc : Measurable (cell T m) := by
    let clip (k : ℕ) : Fin (m + 1) :=
      ⟨min k m, Nat.lt_succ_of_le (min_le_right _ _)⟩
    exact (measurable_of_countable clip).comp
      ((measurable_id.div_const (T : ℝ)).mul_const ((m : ℝ) + 1)).nat_floor
  exact measurable_pi_lambda _ fun i => hc.comp (measurable_pi_apply i)

lemma kernel_meas (a : Grid n) (T : ℝ≥0) : Measurable (a.kernel T) :=
  (measurable_of_countable a.weight).comp (index_meas n a.m T)

lemma kernel_mem (a : Grid n) (T : ℝ≥0) : MemLp (a.kernel T) 2 (cube n T) := by
  obtain ⟨C, hC⟩ := (Set.finite_range (fun j => ‖a.weight j‖)).bddAbove
  refine MemLp.of_bound (kernel_meas a T).aestronglyMeasurable C ?_
  exact .of_forall fun x => hC (Set.mem_range_self (fun i => cell T a.m (x i)))

noncomputable def stepLp (T : ℝ≥0) (a : Grid n) : Lp ℝ 2 (cube n T) :=
  (kernel_mem a T).toLp _

def Approximates {n : ℕ} {T : ℝ≥0} (s : ℕ → Grid n) (f : Lp ℝ 2 (cube n T)) : Prop :=
  Tendsto (fun r => eLpNorm ((s r).kernel T - ⇑f) 2 (cube n T)) atTop (𝓝 0)

lemma approx_iff (s : ℕ → Grid n) (f : Lp ℝ 2 (cube n T)) :
    Approximates s f ↔ Tendsto (fun r => stepLp T (s r)) atTop (𝓝 f) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  exact tendsto_congr fun r => eLpNorm_congr_ae
    ((kernel_mem (s r) T).coeFn_toLp.symm.sub EventuallyEq.rfl)

section Law
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {B : ℝ≥0 → Ω → ℝ} {I : Lp ℝ 2 (cube n T) →L[ℝ] Lp ℝ 2 P}

/- 任一等距网格上的增量向量服从高斯乘积律。 -/
lemma increment_law (hB : IsBrownianReal B P) (T : ℝ≥0) (m : ℕ) :
    HasLaw (increments B T m)
      (Measure.pi (fun _ : Fin (m + 1) => gaussianReal 0 (mesh T m))) P := by
  let d := mesh T m
  let τ (i : Fin (m + 1 + 1)) := (i.val : ℝ≥0) * d
  have hτ : Monotone τ := by
    intro i j hij
    exact mul_le_mul_left (Nat.cast_le.mpr (show i.val ≤ j.val from hij)) d
  have hi := hB.toIsPreBrownianReal.hasIndepIncrements (m + 1) τ hτ
  simp only [τ, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one] at hi
  refine hi.hasLaw_pi fun i => ?_
  have hd : nndist (↑(((i.val : ℝ≥0) + 1) * d) : ℝ) (↑((i.val : ℝ≥0) * d) : ℝ) = d := by
    apply NNReal.eq
    rw [coe_nndist, Real.dist_eq]
    simp only [NNReal.coe_mul, NNReal.coe_add, add_mul, one_mul,
      add_sub_cancel_left, abs_of_nonneg d.coe_nonneg]
  have hl := hB.toIsPreBrownianReal.hasLaw_sub (((i.val : ℝ≥0) + 1) * d) ((i.val : ℝ≥0) * d)
  erw [hd] at hl
  exact hl

lemma step_fourier (hB : IsBrownianReal B P) (hI : IsWienerIto B P I)
    (a : Grid n) (t : ℝ) :
    a.fourier T t = charFun (P.map (⇑(I (stepLp T a)))) t := by
  have he := hI a (stepLp T a) (kernel_mem a T).coeFn_toLp
  have hm : Measurable (fun z => Complex.exp ((t : ℂ) * (a.poly z : ℂ) * Complex.I)) := by
    unfold Grid.poly
    fun_prop
  rw [charFun_apply_real, integral_map (Lp.aestronglyMeasurable _).aemeasurable
    (by fun_prop), Grid.fourier, ← (increment_law hB T a.m).integral_comp hm.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [he] with ω hω
  simp only [Function.comp_apply, hω]

lemma law_iff [IsProbabilityMeasure P] (s : ℕ → Grid n) (f : Lp ℝ 2 (cube n T)) (hs : Approximates s f)
    (hB : IsBrownianReal B P) (hI : IsWienerIto B P I)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    HasLaw (⇑(I f)) ν P ↔
      ∀ t : ℝ, Tendsto (fun r => (s r).fourier T t) atTop (𝓝 (charFun ν t)) := by
  have hL := (I.continuous.tendsto f).comp ((approx_iff s f).mp hs)
  have hd := (tendstoInMeasure_of_tendsto_Lp hL).tendstoInDistribution
    (fun _ => (Lp.aestronglyMeasurable _).aemeasurable)
  have hlim (t : ℝ) : Tendsto (fun r => (s r).fourier T t) atTop
      (𝓝 (charFun (P.map (⇑(I f))) t)) := by
    simp only [step_fourier hB hI]
    exact ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hd.tendsto t
  constructor
  · intro h t
    rw [← h.map_eq]
    exact hlim t
  · intro h
    have hm := (Lp.aestronglyMeasurable (I f)).aemeasurable
    have := Measure.isProbabilityMeasure_map hm
    exact ⟨hm, Measure.ext_of_charFun (funext fun t => tendsto_nhds_unique (hlim t) (h t))⟩

end Law

section Density

/- 两坐标相等的对角面是严格线性子空间，故在立方体内也为零测集。 -/
lemma ae_distinct (n : ℕ) (T : ℝ≥0) :
    ∀ᵐ x ∂cube n T, Function.Injective x := by
  apply ae_restrict_of_ae
  have h : ∀ᵐ x : Fin n → ℝ ∂volume, ∀ i j, i ≠ j → x i ≠ x j := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases hij : i = j
    · exact .of_forall fun _ h => (h hij).elim
    let D : Submodule ℝ (Fin n → ℝ) :=
      { carrier := {x | x i = x j}
        add_mem' := by
          intro x y hx hy
          exact congrArg₂ (· + ·) (show x i = x j from hx) (show y i = y j from hy)
        zero_mem' := rfl
        smul_mem' := by
          intro r x hx
          exact congrArg (r • ·) (show x i = x j from hx) }
    have hD : D ≠ ⊤ := by
      intro ht
      let v : Fin n → ℝ := fun k => if k = i then 1 else 0
      have hv : v ∈ D := ht.symm ▸ (Submodule.mem_top : v ∈ (⊤ : Submodule ℝ (Fin n → ℝ)))
      have : v i = v j := hv
      simp [v, Ne.symm hij] at this
    have h0 : ∀ᵐ x : Fin n → ℝ ∂volume, x i ≠ x j :=
      compl_mem_ae_iff.mpr (Measure.addHaar_submodule volume D hD)
    exact h0.mono fun _ hx _ => hx
  filter_upwards [h] with x hx
  exact fun i j he => by_contra fun hij => hx i j hij he

/- 取时间格的左端点。 -/
noncomputable def left (T : ℝ≥0) (m : ℕ) (j : Fin (m + 1)) : ℝ :=
  (j.val : ℝ) / ((m : ℝ) + 1) * T

lemma left_limit {x : ℝ} (hx : 0 ≤ x) (hxT : x < (T : ℝ)) :
    Tendsto (fun m => left T m (cell T m x)) atTop (𝓝 x) := by
  have ht : 0 < (T : ℝ) := hx.trans_lt hxT
  have hu : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h := ((tendsto_nat_floor_mul_div_atTop (div_nonneg hx ht.le)).comp hu).mul_const
    (T : ℝ)
  rw [div_mul_cancel₀ _ ht.ne'] at h
  refine h.congr' (.of_forall fun m => ?_)
  have hfloor : ⌊x / (T : ℝ) * ((m : ℝ) + 1)⌋₊ < m + 1 := by
    rw [Nat.floor_lt (by positivity), Nat.cast_add, Nat.cast_one]
    exact mul_lt_of_lt_one_left (by positivity) ((div_lt_one ht).mpr hxT)
  simp only [left, cell, min_eq_left (Nat.le_of_lt_succ hfloor), Function.comp_apply]

noncomputable def samples (T : ℝ≥0) (g : (Fin n → ℝ) →ᵇ ℝ) (m : ℕ) : Grid n :=
  ⟨m, fun j => g (fun i => left T m (j i))⟩

lemma sample_limit (T : ℝ≥0) (g : (Fin n → ℝ) →ᵇ ℝ) :
    ∀ᵐ x ∂cube n T, Tendsto (fun m => (samples T g m).kernel T x) atTop (𝓝 (g x)) := by
  have htop : ∀ᵐ x ∂cube n T, ∀ i, x i ≠ (T : ℝ) :=
    ae_restrict_of_ae (ae_all_iff.mpr fun i =>
      Measure.ae_eval_ne (fun _ : Fin n => (volume : Measure ℝ)) i (T : ℝ))
  have hmem : ∀ᵐ x ∂cube n T, x ∈ Set.Icc 0 (fun _ => (T : ℝ)) :=
    ae_restrict_mem measurableSet_Icc
  filter_upwards [ae_distinct n T, hmem, htop] with x hx hxmem hxT
  let j (m : ℕ) (i : Fin n) := cell T m (x i)
  let y (m : ℕ) (i : Fin n) := left T m (j m i)
  have hy (i : Fin n) : Tendsto (fun m => y m i) atTop (𝓝 (x i)) :=
    left_limit (hxmem.1 i) (lt_of_le_of_ne (hxmem.2 i) (hxT i))
  have hsep : ∀ᶠ m in atTop, ∀ i k, j m i = j m k → i = k := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
    by_cases hik : i = k
    · exact .of_forall fun _ _ => hik
    have hne := ((hy i).sub (hy k)).eventually_ne (sub_ne_zero.mpr (hx.ne hik))
    filter_upwards [hne] with m hm
    intro he
    exact (hm (sub_eq_zero.mpr (congrArg (left T m) he))).elim
  have hconv : Tendsto y atTop (𝓝 x) := tendsto_pi_nhds.mpr hy
  refine ((g.continuous.tendsto x).comp hconv).congr' ?_
  filter_upwards [hsep] with m hm
  have hj : Function.Injective (j m) := fun i k => hm i k
  change g (y m) = (samples T g m).weight (j m)
  unfold Grid.weight
  split
  · rfl
  · rename_i h
    exact (h hj).elim

lemma sample_bound (T : ℝ≥0) (g : (Fin n → ℝ) →ᵇ ℝ) (m : ℕ) (x : Fin n → ℝ) :
    ‖(samples T g m).kernel T x‖ ≤ ‖g‖ := by
  unfold Grid.kernel Grid.weight
  split
  · exact g.norm_coe_le_norm _
  · simp

/- 对有界连续函数，去掉重复指标不影响几乎处处极限，可用支配收敛。 -/
lemma sample_L2 (T : ℝ≥0) (g : (Fin n → ℝ) →ᵇ ℝ) :
    Tendsto (fun m => eLpNorm ((samples T g m).kernel T - ⇑g) 2 (cube n T)) atTop
      (𝓝 0) := by
  let F (m : ℕ) (x : Fin n → ℝ) := ‖(samples T g m).kernel T x - g x‖ₑ ^ (2 : ℝ)
  have hmeas (m : ℕ) : Measurable (F m) :=
    ((kernel_meas (samples T g m) T).sub g.continuous.measurable).enorm.pow_const _
  have hb (m : ℕ) : F m ≤ᵐ[cube n T] (fun _ => ‖‖g‖ + ‖g‖‖ₑ ^ (2 : ℝ)) := by
    refine .of_forall fun x => ENNReal.rpow_le_rpow (enorm_le_iff_norm_le.mpr ?_) (by norm_num)
    rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg g) (norm_nonneg g))]
    exact (norm_sub_le _ _).trans (add_le_add (sample_bound T g m x) (g.norm_coe_le_norm x))
  have hfin : (∫⁻ _ : Fin n → ℝ, ‖‖g‖ + ‖g‖‖ₑ ^ (2 : ℝ) ∂cube n T) ≠ ∞ := by
    rw [lintegral_const]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) enorm_ne_top)
      (measure_ne_top _ _)
  have hp : ∀ᵐ x ∂cube n T, Tendsto (fun m => F m x) atTop (𝓝 0) := by
    filter_upwards [sample_limit T g] with x hx
    simpa [F] using ((hx.sub_const (g x)).enorm.ennrpow_const (2 : ℝ))
  have hint := tendsto_lintegral_of_dominated_convergence (f := fun _ => 0) _ hmeas hb hfin hp
  simp only [lintegral_zero] at hint
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞), Pi.sub_apply, ENNReal.toReal_ofNat]
  simpa only [F, ENNReal.zero_rpow_of_pos (by norm_num : 0 < (1 : ℝ) / 2)] using
    hint.ennrpow_const (1 / 2 : ℝ)

/- 网格平均值是同一网格上非对角阶梯核空间的正交投影。 -/
lemma mean_orthogonal (f : Lp ℝ 2 (cube n T)) (a : Grid n) :
    ⟪f - stepLp T (meanGrid f a.m), stepLp T a⟫ = 0 := by
  let g := stepLp T (meanGrid f a.m)
  let u := stepLp T a
  let S : (Fin n → Fin (a.m + 1)) → Set (Fin n → ℝ) := block T
  have hm (j) : MeasurableSet (S j) :=
    (index_meas n a.m T) (measurableSet_singleton j)
  have hd : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (Eq.trans (Eq.symm hi) hj)
  have hu : ⋃ j, S j = Set.univ := by
    refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ?_
    exact ⟨fun i => cell T a.m (x i), rfl⟩
  have hsum := integral_iUnion_fintype hm hd
    (fun _ => (L2.integrable_inner (𝕜 := ℝ) (f - g) u).integrableOn)
  rw [hu, setIntegral_univ] at hsum
  change ⟪f - g, u⟫ = 0
  rw [L2.inner_def, hsum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hconst : ∀ᵐ x ∂(cube n T).restrict (S j),
      ⟪(f - g) x, u x⟫ = (f x - (meanGrid f a.m).weight j) * a.weight j := by
    filter_upwards [ae_restrict_mem (hm j), ae_restrict_of_ae (Lp.coeFn_sub f g),
      ae_restrict_of_ae (kernel_mem (meanGrid f a.m) T).coeFn_toLp,
      ae_restrict_of_ae (kernel_mem a T).coeFn_toLp] with x hx hsub hg hu'
    change (fun i => cell T a.m (x i)) = j at hx
    change g x = (meanGrid f a.m).kernel T x at hg
    change u x = a.kernel T x at hu'
    rw [Real.inner_apply, hsub, Pi.sub_apply, hg, hu']
    simp only [Grid.kernel, meanGrid, hx]
  rw [integral_congr_ae hconst, integral_mul_const]
  by_cases hj : Function.Injective j
  · have hmean : (meanGrid f a.m).weight j = ⨍ x in S j, f x ∂cube n T := by
      unfold Grid.weight
      split
      · rfl
      · rename_i h
        exact (h hj).elim
    rw [hmean, setAverage_sub_setAverage (measure_ne_top _ _) (⇑f), zero_mul]
  · have hz : a.weight j = 0 := by simp [Grid.weight, hj]
    rw [hz, mul_zero]

lemma mean_best (f : Lp ℝ 2 (cube n T)) (a : Grid n) :
    dist f (stepLp T (meanGrid f a.m)) ≤ dist f (stepLp T a) := by
  let g := stepLp T (meanGrid f a.m)
  let u := stepLp T a
  have ho : ⟪f - g, g - u⟫ = 0 := by
    rw [inner_sub_right]
    exact sub_eq_zero.mpr ((mean_orthogonal f (meanGrid f a.m)).trans
      (mean_orthogonal f a).symm)
  have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_real ho
  rw [sub_add_sub_cancel] at hsq
  rw [dist_eq_norm, dist_eq_norm]
  simp only [← sq] at hsq
  exact le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg ‖g - u‖)).trans_eq hsq.symm)
    (norm_nonneg _)

lemma mean_approx (f : Lp ℝ 2 (cube n T)) : Approximates (meanGrid f) f := by
  have hd := BoundedContinuousFunction.toLp_denseRange ℝ (cube n T) ℝ
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  rw [approx_iff, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hg⟩ := hd.exists_dist_lt f (half_pos hε)
  let v := BoundedContinuousFunction.toLp 2 (cube n T) ℝ g
  have he := BoundedContinuousFunction.coeFn_toLp 2 (cube n T) ℝ g
  have happrox : Approximates (samples T g) v :=
    (sample_L2 T g).congr' (.of_forall fun _ =>
      eLpNorm_congr_ae (EventuallyEq.rfl.sub he.symm))
  have hlim := (approx_iff _ _).mp happrox
  filter_upwards [Metric.tendsto_nhds.mp hlim (ε / 2) (half_pos hε)] with m hm
  rw [dist_comm]
  refine (mean_best f (samples T g m)).trans_lt ?_
  refine (dist_triangle _ v _).trans_lt ?_
  rw [dist_comm v]
  exact (add_lt_add hg hm).trans_eq (add_halves ε)

end Density
end WienerItoProof

theorem OMA.solution : type_of% @OMA.S_mo_309177_c2.main := by
  intro n T Ω mΩ P hP B hB I hI f ν hν
  exact WienerItoProof.law_iff (meanGrid f) f (WienerItoProof.mean_approx f) hB hI ν
