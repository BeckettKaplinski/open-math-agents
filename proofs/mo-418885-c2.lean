import OMAStatements.S_mo_418885_c2

open Set Filter Topology MeasureTheory InnerProductSpace Laplacian Metric
open scoped ContDiff RealInnerProductSpace
open OMA.S_mo_418885_c2

noncomputable section
namespace GreenVariation

/- 在小圆盘内截断奇点，得到的光滑势在盘外调和，因而其负 Laplacian 支撑在闭圆盘内。 -/
def regular {x : ℂ} (b : ContDiffBump x) (q : ℂ) : ℝ :=
  (1 - b q) * fundamental x q

lemma smooth_regular {x : ℂ} (b : ContDiffBump x) : ContDiff ℝ ∞ (regular b) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases h : q = x
  · subst q
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [b.eventuallyEq_one] with p hp
    change b p = 1 at hp
    simp [regular, hp]
  have hn : q - x ≠ 0 := sub_ne_zero.mpr h
  have hl : ContDiffAt ℝ ∞ (fun p : ℂ => Real.log ‖p - x‖) q :=
    ((contDiffAt_id.sub contDiffAt_const).norm ℝ hn).log (norm_ne_zero_iff.mpr hn)
  exact (contDiffAt_const.sub b.contDiffAt).mul (contDiffAt_const.mul hl)

lemma regular_outside {x q : ℂ} (b : ContDiffBump x) (hq : q ∉ closedBall x b.rOut) :
    regular b q = fundamental x q := by
  simp [regular, b.zero_of_le_dist (lt_of_not_ge (mt mem_closedBall.mpr hq)).le]

lemma laplace_outside {x q : ℂ} (b : ContDiffBump x) (hq : q ∉ closedBall x b.rOut) :
    (Δ (regular b)) q = 0 := by
  have he : regular b =ᶠ[𝓝 q] fundamental x := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hq] with t ht
    exact regular_outside b ht
  have hne : q ≠ x := by
    rintro rfl
    exact hq (mem_closedBall_self b.rOut_pos.le)
  have ha : AnalyticAt ℂ (fun p : ℂ => p - x) q := analyticAt_id.sub analyticAt_const
  have hh : HarmonicAt (fundamental x) q :=
    (ha.harmonicAt_log_norm (sub_ne_zero.mpr hne)).const_smul
  exact ((harmonicAt_congr_nhds he).mpr hh).2.eq_of_nhds

lemma poisson_off {D : Set ℂ} {G : ℂ → ℂ → ℝ} (ho : IsOpen D)
    (hg : ClassicalGreen D G) {x : ℂ} (b : ContDiffBump x)
    (hb : closedBall x b.rOut ⊆ D) {p : ℂ} (hp : p ∈ D)
    (hpo : p ∉ closedBall x b.rOut) :
    poisson D G (regular b) p = G x p := by
  obtain ⟨h, hh, hbd, hv, _⟩ := hg.1 x (hb (mem_closedBall_self b.rOut_pos.le))
  have eq : EqOn (regular b) h (frontier D) := by
    intro t ht
    have ht' : t ∉ D := by
      rw [frontier, ho.interior_eq] at ht
      exact ht.2
    exact (regular_outside b (mt (@hb t) ht')).trans (hbd ht).symm
  have hpx : p ≠ x := by
    rintro rfl
    exact hpo (mem_closedBall_self b.rOut_pos.le)
  rw [hg.2 _ (smooth_regular b) h hh eq p hp, regular_outside b hpo, hv p hp hpx]

/-- 两个截断圆盘不交。先在第二个源的支撑上还原第一个势，再用一次 Green 表示公式。 -/
lemma point_from_kernel {D : Set ℂ} {G : ℂ → ℂ → ℝ} (ho : IsOpen D)
    (hg : ClassicalGreen D G) {x y : ℂ} (a : ContDiffBump x) (b : ContDiffBump y)
    (ha : closedBall x a.rOut ⊆ D) (hb : closedBall y b.rOut ⊆ D)
    (hd : Disjoint (closedBall x a.rOut) (closedBall y b.rOut)) :
    (∫ p in D, poisson D G (regular b) p * (-(Δ (regular a)) p)) = G x y := by
  have hy := mem_closedBall_self (x := y) b.rOut_pos.le
  refine Eq.trans ?_ (poisson_off ho hg a ha (hb hy) (fun h => Set.disjoint_left.mp hd h hy))
  apply setIntegral_congr_fun ho.measurableSet
  intro p hp
  dsimp only
  by_cases h : p ∈ closedBall x a.rOut
  · rw [poisson_off ho hg b hb hp (fun h' => Set.disjoint_left.mp hd h h')]
  · simp [laplace_outside a h]

section
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

lemma positive_invertible (A : V →L[ℝ] V) {c : ℝ} (hc : 0 < c)
    (hb : ∀ v : V, c * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ) : A.IsInvertible := by
  let B : V →L[ℝ] V →L[ℝ] ℝ := (innerSL ℝ).comp A
  have h : IsCoercive B := by
    refine ⟨c, hc, fun v => ?_⟩
    change c * ‖v‖ * ‖v‖ ≤ ⟪A v, v⟫_ℝ
    rw [real_inner_comm, mul_assoc, ← sq]
    exact hb v
  refine ⟨h.continuousLinearEquivOfBilin, ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  exact ext_inner_right ℝ (fun w => h.continuousLinearEquivOfBilin_apply v w)

def gram (T : V →L[ℝ] W) : V →L[ℝ] V := T.adjoint.comp T

lemma gram_invertible (T : V →L[ℝ] W) (S : W →L[ℝ] W)
    (hl : ∀ u, ‖S (T u)‖ = ‖u‖) : (gram T).IsInvertible := by
  let k := ‖S‖ + 1
  have hk : 0 < k := by unfold k; positivity
  apply positive_invertible _ (show 0 < (k ^ 2)⁻¹ by positivity)
  intro v
  have hv : ‖v‖ ≤ k * ‖T v‖ := calc
    ‖v‖ = ‖S (T v)‖ := (hl v).symm
    _ ≤ ‖S‖ * ‖T v‖ := S.le_opNorm _
    _ ≤ k * ‖T v‖ := mul_le_mul_of_nonneg_right (by unfold k; linarith) (norm_nonneg _)
  change _ ≤ ⟪v, T.adjoint (T v)⟫_ℝ
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq,
    inv_mul_le_iff₀ (by positivity : 0 < k ^ 2), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hv 2

def response (T : V →L[ℝ] W) (F : W) := T ((gram T).inverse (T.adjoint F))

/-- 显式构造弱方程的解。令 T 为物理梯度映射，需求解 T* T u = T* F。 -/
lemma response_solves (T : V →L[ℝ] W) (hi : (gram T).IsInvertible) (F : W) :
    ∀ v : V, ⟪response T F, T v⟫_ℝ = ⟪F, T v⟫_ℝ := by
  have he : T.adjoint (response T F) = T.adjoint F :=
    (hi.inverse_apply_eq (x := (gram T).inverse (T.adjoint F)) (y := T.adjoint F) |>.mp rfl).symm
  intro v
  rw [← ContinuousLinearMap.adjoint_inner_left, he, ContinuousLinearMap.adjoint_inner_left]

def transp : (V →L[ℝ] W) →L[ℝ] (W →L[ℝ] V) :=
  (ContinuousLinearMap.adjoint : (V →L[ℝ] W) ≃ₗᵢ[ℝ] (W →L[ℝ] V)).toContinuousLinearEquiv.toContinuousLinearMap

lemma response_smooth {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {T : P → V →L[ℝ] W} {F : P → W} {p : P}
    (ht : ContDiffAt ℝ ∞ T p) (hf : ContDiffAt ℝ ∞ F p) (hi : (gram (T p)).IsInvertible) :
    ContDiffAt ℝ ∞ (fun a => response (T a) (F a)) p := by
  have ht' : ContDiffAt ℝ ∞ (fun a => (T a).adjoint) p :=
    (transp (V := V) (W := W)).contDiff.comp_contDiffAt p ht
  have hg : ContDiffAt ℝ ∞ (fun a => gram (T a)) p := ht'.clm_comp ht
  have hinv : ContDiffAt ℝ ∞ (fun a => (gram (T a)).inverse) p :=
    ContDiffAt.comp (f := fun a => gram (T a)) p hi.contDiffAt_map_inverse hg
  exact ht.clm_apply (hinv.clm_apply (ht'.clm_apply hf))

end

/- 空间变量取遍紧集时，用中值不等式一致控制余项，从联合光滑性推出一致范数下的光滑性。 -/
section
variable {K : Type} [TopologicalSpace K] [CompactSpace K]

def sectionMap (t : K → ℂ) (ht : Continuous t)
    {F : Type} [NormedAddCommGroup F]
    (f : PlaneMap × ℂ → F) (hf : Continuous f) (A : PlaneMap) : C(K, F) :=
  ⟨fun k => f (A, t k), hf.comp (continuous_const.prodMk ht)⟩

omit [CompactSpace K] in
lemma section_continuous (t : K → ℂ) (ht : Continuous t)
    {F : Type} [NormedAddCommGroup F]
    (f : PlaneMap × ℂ → F) (hf : Continuous f) :
    Continuous (sectionMap t ht f hf) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact hf.comp (continuous_fst.prodMk (ht.comp continuous_snd))

def sectionDeriv (M : C(K, PlaneMap →L[ℝ] ℂ)) : PlaneMap →L[ℝ] C(K, ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => ⟨fun k => M k A, M.continuous.clm_apply continuous_const⟩
      map_add' := by intros; ext1; simp
      map_smul' := by intros; ext1; simp }

lemma smooth_section (t : K → ℂ) (ht : Continuous t)
    (f : PlaneMap × ℂ → ℂ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (sectionMap t ht f hf.continuous) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing f with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact section_continuous _ _ _ _
  | succ n ih =>
    let g : PlaneMap × ℂ → PlaneMap →L[ℝ] ℂ := fun z =>
      (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ PlaneMap ℂ)
    have hg : ContDiff ℝ ∞ g :=
      (hf.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const
    let M := sectionMap t ht g hg.continuous
    have hM : Continuous M := section_continuous _ _ _ _
    have hd (A : PlaneMap) :
        HasFDerivAt (sectionMap t ht f hf.continuous) (sectionDeriv (M A)) A := by
      rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro ε hε
      obtain ⟨r, hr, hδ⟩ := Metric.continuousAt_iff.mp (hM.continuousAt (x := A)) ε hε
      filter_upwards [ball_mem_nhds A hr] with B hb
      apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr
      intro k
      have hder (C : PlaneMap) : HasFDerivAt (fun D : PlaneMap => f (D, t k)) (M C k) C := by
        have hp : HasFDerivAt (fun D : PlaneMap => (D, t k))
            (ContinuousLinearMap.inl ℝ PlaneMap ℂ) C :=
          (hasFDerivAt_id C).prodMk (hasFDerivAt_const (t k) C)
        exact (hf.differentiable (by simp) (C, t k)).hasFDerivAt.comp C hp
      change ‖f (B, t k) - f (A, t k) - M A k (B - A)‖ ≤ ε * ‖B - A‖
      refine (convex_ball A r).norm_image_sub_le_of_norm_fderiv_le'
        (fun C _ => (hder C).differentiableAt) ?_ (mem_ball_self hr) hb
      intro C hC
      rw [(hder C).fderiv]
      have hle := hδ (mem_ball.mp hC)
      rw [dist_eq_norm] at hle
      exact (ContinuousMap.norm_coe_le_norm (M C - M A) k).trans hle.le
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun A => (hd A).differentiableAt, by simp, fun B => ?_⟩
    simp_rw [(hd _).fderiv]
    exact ih (fun z => g z B) (hg.clm_apply contDiff_const)

end

lemma field_family {Ω : Set ℂ} (hb : Bornology.IsBounded Ω)
    (φ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ∃ F : PlaneMap → Fields Ω, ContDiff ℝ ∞ F ∧
      ∀ A : PlaneMap, ∀ᵐ q : closure Ω ∂area Ω, F A q = gradient φ (A q) := by
  let : CompactSpace (closure Ω) :=
    isCompact_iff_compactSpace.mp (Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure)
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (area Ω) := by unfold area; infer_instance
  let f : PlaneMap × ℂ → ℂ := fun z => gradient φ (z.1 z.2)
  have hgrad : ContDiff ℝ ∞ (gradient φ) :=
    (toDual ℝ ℂ).symm.toContinuousLinearEquiv.contDiff.comp
      (hφ.fderiv_right (m := ∞) (by simp))
  have hf : ContDiff ℝ ∞ f := hgrad.comp (contDiff_fst.clm_apply contDiff_snd)
  let U := sectionMap (fun q : closure Ω => (q : ℂ)) continuous_subtype_val f hf.continuous
  let J : C(closure Ω, ℂ) →L[ℝ] Fields Ω := ContinuousMap.toLp 2 (area Ω) ℝ
  refine ⟨fun A => J (U A), J.contDiff.comp (smooth_section _ _ f hf), fun A => ?_⟩
  exact ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (area Ω) (U A)

/- 在 L² 上逐点乘以转置矩阵即可恢复参考梯度，由此得到能量算子的强制性。 -/
local instance energy_complete (Ω : Set ℂ) : CompleteSpace (energy Ω) := by
  have hc : IsClosed (energy Ω : Set (Fields Ω)) := Submodule.isClosed_topologicalClosure _
  exact hc.completeSpace_coe

lemma physical_gram {Ω : Set ℂ} {A : PlaneMap} (hi : A.IsInvertible) :
    (gram (physical Ω A)).IsInvertible := by
  have hleft : A.inverse.comp A = ContinuousLinearMap.id ℝ ℂ := by
    apply ContinuousLinearMap.ext
    intro x
    exact hi.inverse_apply_eq.mpr rfl
  have ht : A.adjoint.comp A.inverse.adjoint = ContinuousLinearMap.id ℝ ℂ := by
    rw [← ContinuousLinearMap.adjoint_comp, hleft, ContinuousLinearMap.adjoint_id]
  apply gram_invertible _ (A.adjoint.compLpL 2 (area Ω))
  intro u
  have he : A.adjoint.compLpL 2 (area Ω) (physical Ω A u) = (u : Fields Ω) := by
    apply Lp.ext
    filter_upwards [A.adjoint.coeFn_compLpL (physical Ω A u),
      A.inverse.adjoint.coeFn_compLpL (u : Fields Ω)] with q hq hq'
    change physical Ω A u q = A.inverse.adjoint ((u : Fields Ω) q) at hq'
    rw [hq, hq']
    exact DFunLike.congr_fun ht ((u : Fields Ω) q)
  rw [he]
  rfl

lemma smooth_physical (Ω : Set ℂ) {A : PlaneMap} (hi : A.IsInvertible) :
    ContDiffAt ℝ ∞ (physical Ω) A := by
  let M : PlaneMap →L[ℝ] Fields Ω →L[ℝ] Fields Ω :=
    (ContinuousLinearMap.id ℝ PlaneMap).compLpL₂ 2 (area Ω)
  have h : ContDiffAt ℝ ∞ (fun B : PlaneMap => B.inverse.adjoint) A :=
    (transp (V := ℂ) (W := ℂ)).contDiff.comp_contDiffAt A hi.contDiffAt_map_inverse
  exact (M.contDiff.comp_contDiffAt A h).clm_comp (contDiffAt_const (c := (energy Ω).subtypeL))

lemma det_ne {A : PlaneMap} (hi : A.IsInvertible) :
    (A 1).re * (A Complex.I).im - (A 1).im * (A Complex.I).re ≠ 0 := by
  have hinj : Function.Injective A := by
    obtain ⟨e, rfl⟩ := hi
    exact e.injective
  have aux (a b : ℝ) (h : b • A 1 - a • A Complex.I = 0) : a = 0 := by
    have hz : b • (1 : ℂ) - a • Complex.I = 0 := by
      apply hinj
      rw [map_sub, map_smul, map_smul, h, map_zero]
    simpa using congrArg Complex.im hz
  intro h
  apply one_ne_zero (α := ℂ)
  apply hinj
  rw [map_zero]
  apply Complex.ext
  · apply aux _ (A Complex.I).re
    apply Complex.ext <;> simp <;> linarith
  · apply aux _ (A Complex.I).im
    apply Complex.ext <;> simp <;> linarith

lemma smooth_jac {A : PlaneMap} (hi : A.IsInvertible) :
    ContDiffAt ℝ ∞ jac A := by
  have hre (v : ℂ) : ContDiffAt ℝ ∞ (fun B : PlaneMap => (B v).re) A :=
    Complex.reCLM.contDiff.comp_contDiffAt A (contDiffAt_id.clm_apply contDiffAt_const)
  have him (v : ℂ) : ContDiffAt ℝ ∞ (fun B : PlaneMap => (B v).im) A :=
    Complex.imCLM.contDiff.comp_contDiffAt A (contDiffAt_id.clm_apply contDiffAt_const)
  exact (((hre 1).mul (him Complex.I)).sub ((him 1).mul (hre Complex.I))).abs (det_ne hi)

/- 在矩阵的一个邻域内，同一闭圆盘始终包含在变形区域中。 -/
lemma stable_ball {A : PlaneMap} (hi : A.IsInvertible)
    {Ω : Set ℂ} (ho : IsOpen Ω) {x : ℂ} (hx : x ∈ A '' Ω)
    {r : ℝ} (hr : 0 < r) :
    ∃ b : ContDiffBump x, b.rOut < r ∧
      ∀ᶠ B : PlaneMap in 𝓝 A, B.IsInvertible → closedBall x b.rOut ⊆ B '' Ω := by
  have hp : A.inverse x ∈ Ω := by
    obtain ⟨p, hp, he⟩ := hx
    exact (hi.inverse_apply_eq.mpr he.symm).symm ▸ hp
  have hc : ContinuousAt (fun a : PlaneMap × ℂ => a.1.inverse) (A, x) :=
    ContinuousAt.comp (f := Prod.fst) (x := (A, x))
      (hi.contDiffAt_map_inverse (n := ∞)).continuousAt continuousAt_fst
  have hf : ContinuousAt (fun a : PlaneMap × ℂ => a.1.inverse a.2) (A, x) :=
    hc.clm_apply continuousAt_snd
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp
    (hf.preimage_mem_nhds (ho.mem_nhds hp))
  obtain ⟨s, hs, hsv⟩ := Metric.mem_nhds_iff.mp hV
  let d := min s r / 2
  have hd : 0 < d := by unfold d; positivity
  have hds : d < s := by unfold d; linarith [min_le_left s r]
  have hdr : d < r := by unfold d; linarith [min_le_right s r]
  refine ⟨⟨d / 2, d, by positivity, by linarith⟩, hdr, ?_⟩
  filter_upwards [hU] with w hw
  intro hiw p hp
  have hv : p ∈ V := hsv (mem_ball.mpr ((mem_closedBall.mp hp).trans_lt hds))
  exact ⟨w.inverse p, hUV (show (w, p) ∈ U ×ˢ V from ⟨hw, hv⟩),
    (hiw.inverse_apply_eq.mp rfl).symm⟩

/-- 固定两个圆盘后，在包含它们的所有可逆线性像上，Green 点值由同一个矩阵光滑函数给出。 -/
lemma local_formula {Ω : Set ℂ} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {x y : ℂ} (a : ContDiffBump x) (b : ContDiffBump y)
    (hd : Disjoint (closedBall x a.rOut) (closedBall y b.rOut)) :
    ∃ f : PlaneMap → ℝ, ∀ A : PlaneMap, A.IsInvertible →
      ContDiffAt ℝ ∞ f A ∧
      ∀ G : ℂ → ℂ → ℝ, IsDirichletGreen Ω A G →
        closedBall x a.rOut ⊆ A '' Ω → closedBall y b.rOut ⊆ A '' Ω → G x y = f A := by
  obtain ⟨F, hF, hFe⟩ := field_family hb _ (smooth_regular b)
  obtain ⟨H, hH, hHe⟩ := field_family hb _ (smooth_regular a)
  refine ⟨fun A => jac A * ⟪response (physical Ω A) (F A), H A⟫_ℝ, ?_⟩
  intro A hi
  have hinv := physical_gram (Ω := Ω) hi
  constructor
  · exact (smooth_jac hi).mul ((response_smooth (smooth_physical Ω hi) hF.contDiffAt
      hinv).inner ℝ hH.contDiffAt)
  intro G hg ha hb'
  have hopen : IsOpen (A '' Ω) := by
    obtain ⟨e, rfl⟩ := hi
    exact e.isOpenMap Ω ho
  let T := physical Ω A
  let u := (gram T).inverse (T.adjoint (F A))
  have hv := hg.2 _ (smooth_regular b) (F A) (hFe A) u (response_solves T hinv (F A))
    _ (smooth_regular a) (H A) (hHe A)
  rw [point_from_kernel hopen hg.1 a b ha hb' hd] at hv
  exact hv

end GreenVariation

open GreenVariation

theorem OMA.solution : type_of% @OMA.S_mo_418885_c2.main := by
  intro Ω hΩ n X L hL hpos G hG x y hxy z hz
  obtain ⟨hzX, hx, hy⟩ := hz
  obtain ⟨c, hc, hco⟩ := hpos
  have hinv (w) (hw : w ∈ X) : (L w).IsInvertible :=
    positive_invertible (L w) hc (hco w hw)
  have hl := hL z hzX
  have hr : 0 < dist x y / 2 := half_pos (dist_pos.mpr hxy)
  obtain ⟨a, ha, hax⟩ := stable_ball (hinv z hzX) hΩ.1 hx hr
  obtain ⟨b, hb, hby⟩ := stable_ball (hinv z hzX) hΩ.1 hy hr
  have hd : Disjoint (closedBall x a.rOut) (closedBall y b.rOut) :=
    closedBall_disjoint_closedBall (by linarith)
  obtain ⟨f, hf⟩ := local_formula hΩ.1 hΩ.2.2.1 a b hd
  have hs : ContDiffWithinAt ℝ ∞ (fun w => f (L w)) X z :=
    ContDiffAt.comp_contDiffWithinAt (f := L) z (hf (L z) (hinv z hzX)).1 hl
  refine ContDiffWithinAt.mono (s := X) ?_ (fun _ hw => hw.1)
  refine hs.congr_of_eventuallyEq_of_mem ?_ hzX
  have ht := hl.continuousWithinAt.tendsto
  filter_upwards [self_mem_nhdsWithin, ht.eventually hax, ht.eventually hby] with w hw hwa hwb
  exact (hf (L w) (hinv w hw)).2 (G w) (hG w hw) (hwa (hinv w hw)) (hwb (hinv w hw))
end
