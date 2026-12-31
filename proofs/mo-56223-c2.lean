import OMAStatements.S_mo_56223_c2

open OMA.S_mo_56223_c2
open Filter MeasureTheory TopologicalSpace LineDeriv
open scoped Distributions ContDiff Convolution

noncomputable section
namespace SectionCalculus

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/- 对同一方向取各个阶段的分布导数，再下降到商空间。 -/
lemma cls_eq (T U : Family E) :
    cls T = cls U ↔ ∀ᶠ s in atTop, T s = U s := by
  rw [cls, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  change (∀ᶠ s in atTop, (T - U) s = 0) ↔ _
  simp only [Pi.sub_apply, sub_eq_zero]

def onFamily (h : E) : Module.End ℝ (Family E) where
  toFun := stageD h
  map_add' T U := funext fun s => lineDerivOp_add _ (T s) (U s)
  map_smul' c T := funext fun s => lineDerivOp_smul _ c (T s)

def onClasses (h : E) : Module.End ℝ (Generalized E) :=
  (vanishing E).mapQ (vanishing E) (onFamily h) (by
    intro T hT
    change ∀ᶠ s in atTop, T s = 0 at hT
    change ∀ᶠ s in atTop, stageD h T s = 0
    exact hT.mono fun s e => by rw [stageD, e, lineDerivOp_zero])

set_option maxHeartbeats 800000 in
def derivative : E →ₗ[ℝ] Module.End ℝ (Generalized E) where
  toFun := onClasses
  map_add' h k := by
    apply LinearMap.ext
    intro t
    obtain ⟨T, rfl⟩ := (vanishing E).mkQ_surjective t
    change cls (stageD (h + k) T) = cls (stageD h T) + cls (stageD k T)
    rw [← map_add]
    exact congrArg cls (funext fun s => by
      simp only [stageD, map_add, lineDerivOp_left_add, Pi.add_apply])
  map_smul' c h := by
    apply LinearMap.ext
    intro t
    obtain ⟨T, rfl⟩ := (vanishing E).mkQ_surjective t
    change cls (stageD (c • h) T) = c • cls (stageD h T)
    rw [← map_smul]
    exact congrArg cls (funext fun s => by
      simp only [stageD, map_smul, lineDerivOp_left_smul, Pi.smul_apply])

lemma derivative_cls (h : E) (T : Family E) :
    derivative h (cls T) = cls (stageD h T) := rfl

lemma descend (h : E) (T : Family E) (k : ℕ) :
    (derivative h)^[k] (cls T) = cls ((stageD h)^[k] T) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, derivative_cls]

lemma proj_val {s : Finset E} {h : E} (hh : h ∈ plane s) :
    ((plane s).orthogonalProjectionOnto h : E) = h :=
  Submodule.starProjection_eq_self_iff.mpr hh

lemma eventually_in (h : E) : ∀ᶠ s in atTop, h ∈ plane s :=
  (eventually_finset_mem_atTop h).mono fun _ hx => Submodule.subset_span hx

/- 有限维阶段的正则分布。 -/
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

def regular (f : C(H, ℝ)) : DistSpace H :=
  TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℝ ℝ) volume f

lemma reg_apply (f : C(H, ℝ)) (φ : Test H) :
    regular f φ = ∫ x, φ x * f x :=
  TestFunction.integralAgainstBilinCLM_eq_integral (B := ContinuousLinearMap.mul ℝ ℝ)
    (f.continuous.locallyIntegrable.locallyIntegrableOn _)

lemma test_int (φ : Test H) {f : H → ℝ} (hf : Continuous f) :
    Integrable (fun x => φ x * f x) volume :=
  (φ.continuous.mul hf).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right

lemma regular_inj : Function.Injective (regular (H := H)) := by
  intro f g e
  apply DFunLike.coe_injective
  apply (f.continuous.ae_eq_iff_eq (volume : Measure H) g.continuous).mp
  apply ae_eq_of_integral_contDiff_smul_eq f.continuous.locallyIntegrable
    g.continuous.locallyIntegrable
  intro ψ hψ hK
  let φ : Test H := ⟨ψ, hψ, hK, Set.subset_univ _⟩
  have a := congrArg (fun T : DistSpace H => T φ) e
  exact (reg_apply f φ).symm.trans (a.trans (reg_apply g φ))

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
lemma test_deriv (φ : Test H) (v x : H) :
    (∂_{v} φ) x = fderiv ℝ φ x v := by
  rw [TestFunction.lineDerivOp_eq_lineDerivCLM ℝ,
    TestFunction.lineDerivCLM_apply_of_le (by simp)]
  exact (φ.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv

lemma reg_deriv (f : C(H, ℝ)) (hf : ContDiff ℝ 1 f) (v : H) :
    ∂_{v} (regular f) = regular (classicalD f hf v) := by
  apply DFunLike.ext
  intro φ
  rw [Distribution.lineDerivOp_apply_apply, map_neg, reg_apply, reg_apply]
  simp only [test_deriv]
  symm
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · simp_rw [← test_deriv]
    exact test_int _ f.continuous
  · exact test_int φ (classicalD f hf v).continuous
  · exact test_int φ f.continuous
  · exact fun _ _ => (φ.contDiff.differentiable (by simp)).differentiableAt
  · exact fun _ _ => (hf.differentiable one_ne_zero).differentiableAt

variable [MeasurableSpace E] [BorelSpace E]

def restrictTo (s : Finset E) (f : C(E, ℝ)) : C(plane s, ℝ) :=
  ⟨fun x => f x, f.continuous.comp continuous_subtype_val⟩

def embed : C(E, ℝ) →ₗ[ℝ] Family E where
  toFun f s := regular (restrictTo s f)
  map_add' f g := by
    funext s
    apply DFunLike.ext
    intro φ
    change regular (restrictTo s (f + g)) φ =
      regular (restrictTo s f) φ + regular (restrictTo s g) φ
    rw [reg_apply, reg_apply, reg_apply, ← integral_add
      (test_int φ (restrictTo s f).continuous) (test_int φ (restrictTo s g).continuous)]
    exact integral_congr_ae (Eventually.of_forall fun x => mul_add _ _ _)
  map_smul' c f := by
    funext s
    apply DFunLike.ext
    intro φ
    change regular (restrictTo s (c • f)) φ = c • regular (restrictTo s f) φ
    rw [reg_apply, reg_apply, ← integral_smul]
    exact integral_congr_ae (Eventually.of_forall fun x => mul_left_comm _ _ _)

lemma embed_inj : Function.Injective (cls.comp (embed (E := E))) := by
  intro f g e
  have he := (cls_eq (embed f) (embed g)).mp e
  ext x
  obtain ⟨s, hs, hx⟩ := (he.and (eventually_in x)).exists
  have eq : restrictTo s f = restrictTo s g := regular_inj hs
  exact DFunLike.congr_fun eq ⟨x, hx⟩

lemma agree (f : C(E, ℝ)) (hf : ContDiff ℝ 1 f) (h : E) :
    derivative h (cls (embed f)) = cls (embed (classicalD f hf h)) := by
  apply (cls_eq (stageD h (embed f)) _).mpr
  filter_upwards [eventually_in h] with s hs
  let A := (plane s).subtypeL
  have hd : ContDiff ℝ 1 (restrictTo s f) := hf.comp A.contDiff
  refine (reg_deriv (restrictTo s f) hd ((plane s).orthogonalProjectionOnto h)).trans ?_
  apply congrArg regular
  ext x
  change fderiv ℝ (f ∘ A) x _ = fderiv ℝ f (A x) h
  rw [fderiv_comp x (hf.differentiable one_ne_zero _)
    A.differentiableAt, A.fderiv, ContinuousLinearMap.comp_apply]
  exact congrArg (fderiv ℝ f (A x)) (proj_val hs)

/- 将平移配对改写为卷积。所有微分都落在光滑测试函数上。 -/
def orbit (f : C(H, ℝ)) (φ : Test H) (y : H) : ℝ := regular (shift f y) φ

def reflectFun (f : C(H, ℝ)) : H → ℝ := fun x => f (-x)

lemma refl_int (f : C(H, ℝ)) : LocallyIntegrable (reflectFun f) volume :=
  (f.continuous.comp continuous_neg).locallyIntegrable

lemma orbit_conv (f : C(H, ℝ)) (φ : Test H) :
    orbit f φ = (φ ⋆[ContinuousLinearMap.mul ℝ ℝ] reflectFun f) ∘ (fun y => -y) := by
  funext y
  rw [orbit, reg_apply, Function.comp_apply, convolution_mul]
  apply integral_congr_ae
  filter_upwards with x
  change φ x * f (x + y) = φ x * f (-(-y - x))
  rw [neg_sub, sub_neg_eq_add]

lemma orbit_smooth (f : C(H, ℝ)) (φ : Test H) : ContDiff ℝ ∞ (orbit f φ) := by
  rw [orbit_conv]
  exact (φ.hasCompactSupport.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
    φ.contDiff (refl_int f)).comp contDiff_id.neg

lemma orbit_first (f : C(H, ℝ)) (φ : Test H) (y v : H) :
    fderiv ℝ (orbit f φ) y v = orbit f (- ∂_{v} φ) y := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hc := φ.hasCompactSupport.hasFDerivAt_convolution_left L
    (φ.contDiff.of_le (by simp)) (refl_int f) (-y)
  have hd := hc.comp y (hasFDerivAt_id (𝕜 := ℝ) y).neg
  have hi := (φ.hasCompactSupport.fderiv ℝ).convolutionExists_left (L.precompL H)
    (φ.contDiff.continuous_fderiv (by simp)) (refl_int f) (-y)
  rw [orbit_conv, hd.fderiv, ContinuousLinearMap.comp_apply]
  change ((fderiv ℝ φ ⋆[L.precompL H] reflectFun f) (-y)) (-v) = _
  rw [map_neg, convolution_def, ContinuousLinearMap.integral_apply hi, orbit, map_neg, reg_apply]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [ContinuousLinearMap.precompL_apply, test_deriv]
  change fderiv ℝ φ x v * f (-(-y - x)) = fderiv ℝ φ x v * f (x + y)
  rw [neg_sub, sub_neg_eq_add]

lemma mixed (f : C(H, ℝ)) (φ : Test H) (k : ℕ) (y : H) (v : Fin k → H) :
    iteratedFDeriv ℝ k (orbit f φ) y v =
      (∂^{fun i : Fin k => v i.rev} (regular (shift f y))) φ := by
  induction k generalizing φ with
  | zero => rw [iteratedFDeriv_zero_apply]; rfl
  | succ k ih =>
    have hF : ContDiff ℝ ∞ (fderiv ℝ (orbit f φ)) :=
      (orbit_smooth f φ).fderiv_right (by simp)
    rw [iteratedFDeriv_succ_apply_right,
      ← iteratedFDeriv_clm_apply_const_apply hF (i := k) (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)),
      show (fun x => fderiv ℝ (orbit f φ) x (v (Fin.last k))) =
        orbit f (- ∂_{v (Fin.last k)} φ) from funext fun x => orbit_first _ _ _ _,
      ih, iteratedLineDerivOp_succ_left, Distribution.lineDerivOp_apply_apply]
    simp only [Fin.tail_def, Fin.rev_succ, Fin.rev_zero, Fin.init_def]

/- 每个阶段的 Taylor 系数与商空间方向导数的代表元一致。 -/
omit [MeasurableSpace E] [BorelSpace E] in
lemma stage_iter (h : E) (T : Family E) (s : Finset E) (k : ℕ) :
    (stageD h)^[k] T s =
      ∂^{fun _ : Fin k => (plane s).orthogonalProjectionOnto h} (T s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', stageD, ih, iteratedLineDerivOp_succ_left]
    rfl

lemma diagonal (f : C(E, ℝ)) (h : E) (s : Finset E) (φ : Test (plane s))
    (y : plane s) (k : ℕ) :
    iteratedFDeriv ℝ k (orbit (restrictTo s f) φ) y
      (fun _ => (plane s).orthogonalProjectionOnto h) =
    (stageD h)^[k] (embed (shift f (y : E))) s φ := by
  rw [mixed, stage_iter]
  rfl

def evaluateAt (s : Finset E) (φ : Test (plane s)) : Family E →ₗ[ℝ] ℝ where
  toFun T := T s φ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rest (f : C(E, ℝ)) (h : E) (n : ℕ) : Family E :=
  embed (shift f h) -
    ∑ k ∈ Finset.range (n + 1), (k.factorial : ℝ)⁻¹ • (stageD h)^[k] (embed f)

lemma expand (f : C(E, ℝ)) (h : E) (n : ℕ) :
    cls (embed (shift f h)) =
      (∑ k ∈ Finset.range (n + 1),
        (k.factorial : ℝ)⁻¹ • (derivative h)^[k] (cls (embed f))) + cls (rest f h n) := by
  simp only [rest, map_sub, map_sum, map_smul, descend]
  abel

set_option maxHeartbeats 800000 in
lemma integral_rest (f : C(E, ℝ)) (h : E) (n : ℕ)
    (s : Finset E) (hs : h ∈ plane s) (φ : Test (plane s)) :
    rest f h n s φ = (n.factorial : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1,
      (1 - t)^n • ((stageD h)^[n+1] (embed (shift f (t • h)))) s φ := by
  have ht := map_add_eq_sum_add_integral_iteratedFDeriv
    (f := orbit (restrictTo s f) φ) (n := n) (x := 0)
    (y := (plane s).orthogonalProjectionOnto h)
    (fun _ _ => ((orbit_smooth _ _).of_le (by exact_mod_cast
      (le_top : ((n + 1 : ℕ) : ℕ∞) ≤ ⊤))).contDiffAt)
  have z : shift f 0 = f := by ext; simp [shift]
  have he (y : plane s) : orbit (restrictTo s f) φ y = embed (shift f (y : E)) s φ := rfl
  simp only [zero_add, diagonal, he, Submodule.coe_zero, Submodule.coe_smul, proj_val hs, z] at ht
  change evaluateAt s φ (rest f h n) = _
  rw [rest, map_sub, map_sum]
  simp only [map_smul]
  exact sub_eq_iff_eq_add'.mpr ht

/- 组合正交投影后，平移变量和所有混合方向都在原 Hilbert 空间内。
   对固定的平移和方向，投影从某个阶段起同时保持这些向量。 -/
lemma pairing_smooth (f : C(E, ℝ)) (s : Finset E) (φ : Test (plane s)) :
    ContDiff ℝ ∞ (pairing embed f s φ) :=
  (orbit_smooth (restrictTo s f) φ).comp (plane s).orthogonalProjectionOnto.contDiff

def jet (f : C(E, ℝ)) (y : E) {k : ℕ} (v : Fin k → E) : Family E :=
  fun s => ∂^{fun i : Fin k => (plane s).orthogonalProjectionOnto (v i.rev)}
    (embed (shift f ((plane s).starProjection y)) s)

lemma jet_eval (f : C(E, ℝ)) (y : E) {k : ℕ} (v : Fin k → E)
    (s : Finset E) (φ : Test (plane s)) :
    jet f y v s φ = iteratedFDeriv ℝ k (pairing embed f s φ) y v := by
  let P := (plane s).orthogonalProjectionOnto
  change _ = iteratedFDeriv ℝ k (orbit (restrictTo s f) φ ∘ P) y v
  rw [P.iteratedFDeriv_comp_right (orbit_smooth _ _) y
    (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)),
    ContinuousMultilinearMap.compContinuousLinearMap_apply, mixed]
  rfl

lemma fold_last {A B : Type} {k : ℕ} (v : Fin (k + 1) → A) (F : B → A → B) (b : B) :
    (List.ofFn v).foldl F b = F ((List.ofFn (Fin.init v)).foldl F b) (v (Fin.last k)) := by
  rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append]
  rfl

set_option maxHeartbeats 800000 in
lemma jet_class (f : C(E, ℝ)) (y : E) {k : ℕ} (v : Fin k → E) :
    cls (jet f y v) =
      (List.ofFn v).foldl (fun T h => derivative h T) (cls (embed (shift f y))) := by
  induction k with
  | zero =>
    rw [List.ofFn_zero, List.foldl_nil, cls_eq]
    filter_upwards [eventually_in y] with s hs
    rw [jet, iteratedLineDerivOp_fin_zero, Submodule.starProjection_eq_self_iff.mpr hs]
  | succ k ih =>
    rw [fold_last, ← ih (Fin.init v), derivative_cls]
    apply congrArg cls
    funext s
    simp only [stageD, jet, iteratedLineDerivOp_succ_left, Fin.rev_zero,
      Fin.tail_def, Fin.rev_succ, Fin.init_def]

/- 若弱导数可以由连续函数表示，则它在原函数等于线性泛函的开集上
   必须与该线性泛函的导数一致，连续性又把等式延拓到闭包。 -/
lemma local_agreement (f g : C(H, ℝ)) (v : H)
    (e : ∂_{v} (regular f) = regular g)
    (L : H →L[ℝ] ℝ) {U : Set H} (ho : IsOpen U) (hf : Set.EqOn f L U) :
    Set.EqOn g (fun _ => L v) (closure U) := by
  let l : C(H, ℝ) := ⟨L, L.continuous⟩
  let c : C(H, ℝ) := ⟨fun _ => L v, continuous_const⟩
  have el : ∂_{v} (regular l) = regular c := by
    refine (reg_deriv l L.contDiff v).trans (congrArg regular ?_)
    ext x
    change fderiv ℝ L x v = L v
    rw [L.fderiv]
  have test_eq (φ : Test H) (hφ : tsupport φ ⊆ U) : regular g φ = regular c φ := by
    rw [← e, ← el, Distribution.lineDerivOp_apply_apply,
      Distribution.lineDerivOp_apply_apply, map_neg, map_neg, reg_apply, reg_apply]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ tsupport φ
    · exact congrArg ((∂_{v} φ) x * ·) (hf (hφ hx))
    · rw [test_deriv, fderiv_of_notMem_tsupport ℝ hx]
      simp
  have hle : ∀ᵐ x ∂(volume : Measure H), x ∈ U → g x - c x = 0 := by
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((g.continuous.sub c.continuous).locallyIntegrable.locallyIntegrableOn _)
    intro ψ hψ hK hc
    let φ : Test H := ⟨ψ, hψ, hK, Set.subset_univ _⟩
    have heq := test_eq φ hc
    rw [reg_apply, reg_apply] at heq
    change ∫ x, φ x * (g x - c x) = 0
    simp only [mul_sub]
    rw [integral_sub (test_int φ g.continuous) (test_int φ c.continuous), heq, sub_self]
  have ha : g =ᵐ[(volume : Measure H).restrict U] c :=
    (ae_restrict_iff' ho.measurableSet).mpr (hle.mono fun _ h hx => sub_eq_zero.mp (h hx))
  exact (Measure.eqOn_open_of_ae_eq ha ho g.continuous.continuousOn
    c.continuous.continuousOn).closure g.continuous c.continuous

open scoped Topology

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
lemma boundary (L : H →L[ℝ] ℝ) (v : H) (hv : 0 < L v) :
    (0 : H) ∈ closure {x | 0 < L x} := by
  have ht : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 (0 : H)) := by
    have hc : Continuous (fun t : ℝ => t • v) := by fun_prop
    simpa only [zero_smul] using
      (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  apply mem_closure_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht'
  show 0 < L (t • v)
  rw [map_smul, smul_eq_mul]
  exact mul_pos ht' hv

lemma abs_singular (L : H →L[ℝ] ℝ) (v : H) (hv : 0 < L v) (g : C(H, ℝ)) :
    ∂_{v} (regular (⟨fun x => |L x|, L.continuous.abs⟩ : C(H, ℝ))) ≠ regular g := by
  intro e
  have pos : g 0 = L v := local_agreement _ _ _ e L
    (isOpen_lt continuous_const L.continuous) (fun _ hx => abs_of_pos hx) (boundary L v hv)
  have hn : 0 < (-L) (-v) := by simpa using hv
  have neg : g 0 = (-L) v := local_agreement _ _ _ e (-L)
    (isOpen_lt continuous_const (-L).continuous)
    (fun x hx => abs_of_neg (by simpa using hx : L x < 0)) (boundary (-L) (-v) hn)
  change g 0 = -(L v) at neg
  linarith

omit [MeasurableSpace E] [BorelSpace E] in
lemma at_origin (h : E) (hh : h ≠ 0) : ¬ DifferentiableAt ℝ (cusp h) 0 := by
  intro hd
  let L := innerSL ℝ h
  have hp : 0 < L h := real_inner_self_pos.mpr hh
  let a : ℝ → E := fun t => (t / L h) • h
  have ha : DifferentiableAt ℝ a 0 := by unfold a; fun_prop
  have hd' : DifferentiableAt ℝ (cusp h) (a 0) := by simpa [a] using hd
  have eq : (cusp h) ∘ a = (abs : ℝ → ℝ) := by
    funext t
    change |L ((t / L h) • h)| = |t|
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hp.ne']
  exact not_differentiableAt_abs_zero (eq ▸ hd'.comp 0 ha)

lemma not_regular (h : E) (hh : h ≠ 0) (g : C(E, ℝ)) :
    derivative h (cls (embed (cusp h))) ≠ cls (embed g) := by
  intro e
  rw [derivative_cls, cls_eq] at e
  obtain ⟨s, he, hs⟩ := (e.and (eventually_in h)).exists
  let L := (innerSL ℝ h).comp (plane s).subtypeL
  let v := (plane s).orthogonalProjectionOnto h
  have hp : 0 < L v := by
    change 0 < innerSL ℝ h ((plane s).orthogonalProjectionOnto h : E)
    rw [proj_val hs]
    exact real_inner_self_pos.mpr hh
  exact abs_singular L v hp (restrictTo s g) he

end SectionCalculus
open SectionCalculus

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_56223_c2.main := by
  intro E _ _ _ _ _
  refine ⟨embed, derivative, ?_, embed_inj, derivative_cls, agree, ?_, pairing_smooth, ?_, ?_⟩
  · intro f s φ
    exact reg_apply (restrictTo s f) φ
  · intro h hh
    exact ⟨at_origin h hh, not_regular h hh⟩
  · intro f y k v
    exact ⟨jet f y v, jet_class f y v, jet_eval f y v⟩
  · intro f h n
    exact ⟨rest f h n, expand f h n, integral_rest f h n⟩

end
