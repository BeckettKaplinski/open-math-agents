import OMAStatements.S_mo_406510_c2

open MeasureTheory Filter
open scoped Topology ComplexConjugate Matrix

namespace OMA.S_mo_406510_c2

noncomputable section

variable {n : ℕ}

private instance unitaryCompact : CompactSpace (G n) := by
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset isClosed_unitary ?_
  intro U hU i j
  simpa [Metric.mem_closedBall] using entry_norm_bound_of_unitary hU i j

/-- U ⊗ U̅ 的第 j 次张量幂的矩阵。 -/
private def tensor {n : ℕ} (j : ℕ) (U : G n) : Matrix (Word n j) (Word n j) ℂ :=
  Matrix.of fun a b => ∏ r, U.val (a r).1 (b r).1 * conj (U.val (a r).2 (b r).2)

private lemma tensor_mul (j : ℕ) (U V : G n) :
    tensor j (U * V) = tensor j U * tensor j V := by
  ext a b
  have h (r : Fin j) :
      (U * V).val (a r).1 (b r).1 * conj ((U * V).val (a r).2 (b r).2) =
      ∑ c : Fin n × Fin n, (U.val (a r).1 c.1 * conj (U.val (a r).2 c.2)) *
        (V.val c.1 (b r).1 * conj (V.val c.2 (b r).2)) := by
    change (U.val * V.val) _ _ * conj ((U.val * V.val) _ _) = _
    simp only [Matrix.mul_apply, map_sum, map_mul, Fintype.sum_prod_type,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp only [Matrix.mul_apply, tensor, Matrix.of_apply, h]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib

private lemma tensor_trace (j : ℕ) (U : G n) :
    (tensor j U).trace = ((‖Matrix.trace U.val‖ ^ 2 : ℝ) : ℂ) ^ j := by
  have h : ∑ c : Fin n × Fin n, U.val c.1 c.1 * conj (U.val c.2 c.2) =
      ((‖Matrix.trace U.val‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.sq_norm, ← Complex.mul_conj]
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, map_sum,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, tensor, Matrix.of_apply]
  rw [← Fintype.prod_sum (κ := fun _ : Fin j => Fin n × Fin n)
    (fun _ c => U.val c.1 c.1 * conj (U.val c.2 c.2))]
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Matrix.trace,
    Matrix.diag_apply]

private lemma tensor_continuous (j : ℕ) (a b : Word n j) :
    Continuous fun U : G n => tensor j U a b := by
  simp only [tensor, Matrix.of_apply]
  apply continuous_finsetProd
  intro r _
  exact (continuous_subtype_val.matrix_elem _ _).mul
    (Complex.continuous_conj.comp (continuous_subtype_val.matrix_elem _ _))

section Differentiation
open scoped Matrix.Norms.L2Operator
open NormedSpace

private lemma tensor_one (n j : ℕ) : tensor j (1 : G n) = 1 := by
  ext a b
  change (∏ r, (1 : Mat n) (a r).1 (b r).1 *
    conj ((1 : Mat n) (a r).2 (b r).2)) = (1 : Matrix (Word n j) (Word n j) ℂ) a b
  by_cases h : a = b
  · subst b
    simp
  rw [Matrix.one_apply_ne h]
  obtain ⟨r, hr⟩ := Function.ne_iff.mp h
  apply Finset.prod_eq_zero (Finset.mem_univ r)
  by_cases h₁ : (a r).1 = (b r).1
  · have h₂ : (a r).2 ≠ (b r).2 := fun e => hr (Prod.ext h₁ e)
    simp [Matrix.one_apply_ne h₂]
  · simp [Matrix.one_apply_ne h₁]

private def differential (n j : ℕ) : Mat n →ₗ[ℂ] Matrix (Word n j) (Word n j) ℂ where
  toFun := generator j
  map_add' := by
    intro A B
    ext a b
    simp only [generator, Matrix.of_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    ring
  map_smul' := by
    intro c A
    ext a b
    simp only [generator, Matrix.of_apply, RingHom.id_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    ring

private def flow (A : skewAdjoint (Mat n)) (t : ℝ) : G n :=
  ⟨exp (t • A.val), by
    let : NormedAlgebra ℚ (Mat n) := .restrictScalars ℚ ℂ _
    apply exp_mem_unitary_of_mem_skewAdjoint
    rw [skewAdjoint.mem_iff, star_smul, star_trivial, skewAdjoint.mem_iff.mp A.property,
      smul_neg]⟩

private lemma flow_zero (A : skewAdjoint (Mat n)) : flow A 0 = 1 := by
  apply Subtype.ext
  change exp ((0 : ℝ) • A.val) = (1 : Mat n)
  rw [zero_smul, exp_zero]

private lemma flow_add (A : skewAdjoint (Mat n)) (t u : ℝ) :
    flow A (t + u) = flow A t * flow A u := by
  let : NormedAlgebra ℚ (Mat n) := .restrictScalars ℚ ℂ _
  apply Subtype.ext
  change exp ((t + u) • A.val) = exp (t • A.val) * exp (u • A.val)
  rw [add_smul, exp_add_of_commute (((Commute.refl A.val).smul_left t).smul_right u)]

private lemma flow_entry (A : skewAdjoint (Mat n)) (i k : Fin n) :
    HasDerivAt (fun t : ℝ => (flow A t).val i k) (A.val i k) 0 := by
  let : NormedAlgebra ℝ (Mat n) := .restrictScalars ℝ ℂ _
  have h : HasDerivAt (fun t : ℝ => exp (t • A.val)) A.val 0 := by
    simpa using hasDerivAt_exp_smul_const A.val (0 : ℝ)
  exact (Matrix.entryLinearMap ℝ ℂ i k).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h

/- 改写 Mathlib 的 expUnitary_argSelfAdjoint 证明。有限谱上辐角函数自动连续，
即使谱包含 -1 也能用连续函数演算构造对数。 -/
open Complex selfAdjoint Unitary in
private lemma unitary_log {B : Type} [CStarAlgebra B] (u : unitary B)
    (hf : (spectrum ℂ (u : B)).Finite) : expUnitary (argSelfAdjoint u) = u := by
  apply Subtype.ext
  have : ContinuousOn arg (spectrum ℂ (u : B)) := hf.continuousOn _
  rw [expUnitary_coe, argSelfAdjoint_coe, ← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ),
    ← cfc_comp_smul .., ← cfc_comp' ..]
  conv_rhs => rw [← cfc_id' ℂ (u : B)]
  refine cfc_congr fun y hy => ?_
  have hy₁ : ‖y‖ = 1 := spectrum.norm_eq_one_of_unitary u.2 hy
  have he : I * y.arg = log y :=
    Complex.ext (by simp [log_re, hy₁]) (by simp [log_im])
  have hn : y ≠ 0 := by intro h; simp [h] at hy₁
  simpa [← exp_eq_exp_ℂ, he] using exp_log hn

private lemma exists_flow (U : G n) : ∃ A : skewAdjoint (Mat n), flow A 1 = U := by
  let H := Unitary.argSelfAdjoint U
  refine ⟨⟨Complex.I • H.val, H.prop.smul_mem_skewAdjoint Complex.conj_I⟩, ?_⟩
  apply Subtype.ext
  change exp ((1 : ℝ) • (Complex.I • H.val)) = U.val
  rw [one_smul]
  exact congrArg Subtype.val (unitary_log U U.val.finite_spectrum)

variable {j : ℕ}

private lemma tensor_derivative (A : skewAdjoint (Mat n)) (a b : Word n j) :
    HasDerivAt (fun t => tensor j (flow A t) a b) (generator j A.val a b) 0 := by
  let f (r : Fin j) (t : ℝ) := (flow A t).val (a r).1 (b r).1 *
    conj ((flow A t).val (a r).2 (b r).2)
  have hstar (i k : Fin n) : conj (A.val i k) = -A.val k i :=
    congrArg (fun M : Mat n => M k i) (skewAdjoint.mem_iff.mp A.property)
  have h0 (i k : Fin n) : (flow A 0).val i k = (1 : Mat n) i k := by
    rw [flow_zero]
    rfl
  have h1 (i k : Fin n) : conj ((1 : Mat n) i k) = (1 : Mat n) i k := by
    simp [Matrix.one_apply]
  have df (r : Fin j) : HasDerivAt (f r)
      (A.val (a r).1 (b r).1 * (1 : Mat n) (a r).2 (b r).2 -
        (1 : Mat n) (a r).1 (b r).1 * A.val (b r).2 (a r).2) 0 := by
    have hc : HasDerivAt (fun t => conj ((flow A t).val (a r).2 (b r).2))
        (conj (A.val (a r).2 (b r).2)) 0 := (flow_entry A _ _).star
    apply ((flow_entry A (a r).1 (b r).1).fun_mul hc).congr_deriv
    rw [h0, h0, h1, hstar, mul_neg, sub_eq_add_neg]
  apply (HasDerivAt.fun_finsetProd (u := Finset.univ) (fun r _ => df r)).congr_deriv
  simp only [generator, Matrix.of_apply, f, h0, h1, smul_eq_mul]

private lemma orbit_derivative (A : skewAdjoint (Mat n)) (v : Word n j → ℂ)
    (a : Word n j) :
    HasDerivAt (fun t => (tensor j (flow A t) *ᵥ v) a) ((generator j A.val *ᵥ v) a) 0 :=
  HasDerivAt.fun_sum (u := Finset.univ) fun b _ => (tensor_derivative A a b).mul_const (v b)

/-- 沿单参数子群平移，把原点处导数为零推广到每一点。 -/
private lemma fixed_of_derivative (A : skewAdjoint (Mat n)) (v : Word n j → ℂ)
    (h : generator j A.val *ᵥ v = 0) : tensor j (flow A 1) *ᵥ v = v := by
  let f (a : Word n j) (t : ℝ) := (tensor j (flow A t) *ᵥ v) a
  have h0 (b : Word n j) : HasDerivAt (f b) 0 0 := by
    simpa only [h, Pi.zero_apply] using orbit_derivative A v b
  funext a
  have hd (x : ℝ) : HasDerivAt (f a) 0 x := by
    have ht : HasDerivAt (fun t => ∑ b, tensor j (flow A x) a b * f b t) 0 (x - x) := by
      rw [sub_self]
      simpa only [mul_zero, Finset.sum_const_zero] using
        HasDerivAt.fun_sum (u := Finset.univ) (fun b _ =>
          (h0 b).const_mul (tensor j (flow A x) a b))
    apply (ht.comp_sub_const x x).congr_of_eventuallyEq
    refine Eventually.of_forall fun t => ?_
    change (tensor j (flow A t) *ᵥ v) a =
      (tensor j (flow A x) *ᵥ tensor j (flow A (t - x)) *ᵥ v) a
    rw [Matrix.mulVec_mulVec, ← tensor_mul, ← flow_add, add_sub_cancel]
  have he := is_const_of_deriv_eq_zero (f := f a)
    (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) 1 0
  simpa only [f, flow_zero, tensor_one, Matrix.one_mulVec] using he

/-- 反厄米矩阵在复数域上张成所有矩阵，故可把导数为零的条件复线性延拓。 -/
private lemma kill_of_fixed (v : Word n j → ℂ)
    (hv : ∀ U : G n, tensor j U *ᵥ v = v) (M : Mat n) :
    differential n j M *ᵥ v = 0 := by
  have hk (A : Mat n) (ha : A ∈ skewAdjoint (Mat n)) : differential n j A *ᵥ v = 0 := by
    funext a
    have hd := orbit_derivative ⟨A, ha⟩ v a
    simp only [hv] at hd
    exact hd.unique (hasDerivAt_const (0 : ℝ) (v a))
  have h₁ := hk (M - star M) (by rw [skewAdjoint.mem_iff, star_sub, star_star, neg_sub])
  have h₂ := hk (Complex.I • (M + star M))
    ((IsSelfAdjoint.add_star_self M).smul_mem_skewAdjoint Complex.conj_I)
  rw [map_sub, Matrix.sub_mulVec, sub_eq_zero] at h₁
  rw [map_smul, Matrix.smul_mulVec, smul_eq_zero, or_iff_right Complex.I_ne_zero,
    map_add, Matrix.add_mulVec, ← h₁] at h₂
  funext a
  exact add_self_eq_zero.mp (congrFun h₂ a)

private lemma kill_of_units (v : Word n j → ℂ)
    (hv : ∀ i k : Fin n, differential n j (Matrix.single i k 1) *ᵥ v = 0)
    (M : Mat n) : differential n j M *ᵥ v = 0 := by
  rw [Matrix.matrix_eq_sum_single M, map_sum, Matrix.sum_mulVec]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_sum, Matrix.sum_mulVec]
  apply Finset.sum_eq_zero
  intro k _
  have e : Matrix.single i k (M i k) = M i k • Matrix.single i k (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [e, map_smul, Matrix.smul_mulVec, hv, smul_zero]

private lemma fixed_space (n j : ℕ) :
    (⨅ U : G n, LinearMap.ker ((tensor j U).toLin' - LinearMap.id)) =
    (⨅ i : Fin n, ⨅ k : Fin n,
      LinearMap.ker (generator j (Matrix.single i k (1 : ℂ))).toLin') := by
  ext v
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero, Matrix.toLin'_apply]
  constructor
  · intro hv i k
    exact kill_of_fixed v hv (Matrix.single i k 1)
  · intro hv U
    obtain ⟨A, rfl⟩ := exists_flow U
    exact fixed_of_derivative A v (kill_of_units v hv A.val)

end Differentiation

private def scaled (U : G n) : ℝ := ‖Matrix.trace U.val‖ ^ 2 / (n : ℝ) ^ 2

private lemma cont_trace : Continuous fun U : G n => ‖Matrix.trace U.val‖ :=
  continuous_subtype_val.matrix_trace.norm

private lemma cont_scaled : Continuous (scaled (n := n)) :=
  (cont_trace.pow 2).div_const _

open scoped unitInterval

private lemma scaled_mem (U : G n) : scaled U ∈ I := by
  have ht : ‖Matrix.trace U.val‖ ≤ (n : ℝ) := by
    calc
      _ ≤ ∑ i, ‖U.val i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => entry_norm_bound_of_unitary U.property i i
      _ = _ := by simp
  exact ⟨div_nonneg (sq_nonneg _) (sq_nonneg _),
    div_le_one_of_le₀ (pow_le_pow_left₀ (norm_nonneg _) ht 2) (sq_nonneg _)⟩

private lemma sqrt_error {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * (Real.sqrt y - Real.sqrt x) ^ 2 ≤ (x - y) ^ 2 := by
  calc
    _ ≤ (Real.sqrt x + Real.sqrt y) ^ 2 * (Real.sqrt y - Real.sqrt x) ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact (Real.sq_sqrt hx).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg x)
        (le_add_of_nonneg_right (Real.sqrt_nonneg y)) 2)
    _ = _ := by
      rw [← mul_pow, show (Real.sqrt x + Real.sqrt y) * (Real.sqrt y - Real.sqrt x) =
        y - x by nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy]]
      ring

/-- Bernstein 方差带有因子 x，恰好消去平方根误差估计在原点附近的奇性。 -/
private lemma bernstein_bound {m : ℕ} (hm : 0 < m) (x : I) :
    |(∑ k : Fin (m + 1), Real.sqrt ((k : ℝ) / m) * bernstein m k x) -
      Real.sqrt x| ≤ 1 / Real.sqrt m := by
  rcases x.2.1.eq_or_lt with hx | hx
  · simp [← hx, Fin.sum_univ_succ, bernstein_apply, zero_pow]
  let w (k : Fin (m + 1)) := bernstein m k x
  let d (k : Fin (m + 1)) := Real.sqrt ((k : ℝ) / m) - Real.sqrt x
  have hw : ∑ k, w k = 1 := bernstein.probability m x
  have hd : (∑ k, w k * d k) ^ 2 ≤ ∑ k, w k * (d k) ^ 2 := by
    simpa only [smul_eq_mul] using
      (even_two.convexOn_pow (𝕜 := ℝ)).map_sum_le (p := d)
        (fun k _ => bernstein_nonneg) hw (fun _ _ => Set.mem_univ _)
  have he : (∑ k : Fin (m + 1), Real.sqrt ((k : ℝ) / m) * bernstein m k x) -
      Real.sqrt x = ∑ k, w k * d k := by
    simp only [d, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]
    congr 1
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [he]
  apply abs_le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ hx
  calc
    _ ≤ (x : ℝ) * ∑ k, w k * (d k) ^ 2 := mul_le_mul_of_nonneg_left hd hx.le
    _ ≤ ∑ k : Fin (m + 1), ((x : ℝ) - (bernstein.z k : ℝ)) ^ 2 * bernstein m k x := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      rw [mul_left_comm, mul_comm (w k)]
      exact mul_le_mul_of_nonneg_right (sqrt_error hx.le (bernstein.z k).2.1) bernstein_nonneg
    _ = (x : ℝ) * (1 - x) / m := bernstein.variance hm.ne' x
    _ ≤ _ := by
      rw [div_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc, one_pow]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_self _ hx.le) hx.le) (by positivity)

variable [MeasurableSpace (G n)] [BorelSpace (G n)]
variable (μ : Measure (G n)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private lemma integrable_cont {E : Type} [NormedAddCommGroup E] {f : G n → E}
    (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- 对矩阵表示逐项求 Haar 平均，得到投影到公共不动子空间的线性映射。 -/
private lemma average_trace {ι : Type} [Fintype ι] [DecidableEq ι]
    (R : G n → Matrix ι ι ℂ) (hm : ∀ U V, R (U * V) = R U * R V)
    (hc : ∀ i k, Continuous fun U => R U i k) :
    (∫ U, (R U).trace ∂μ) =
      (Module.finrank ℂ (⨅ U, LinearMap.ker ((R U).toLin' - LinearMap.id) :
        Submodule ℂ (ι → ℂ)) : ℂ) := by
  let W : Submodule ℂ (ι → ℂ) := ⨅ U, LinearMap.ker ((R U).toLin' - LinearMap.id)
  let P : Matrix ι ι ℂ := Matrix.of fun i k => ∫ U, R U i k ∂μ
  have mem (v : ι → ℂ) : v ∈ W ↔ ∀ U, (R U).toLin' v = v := by
    simp only [W, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.id_apply, sub_eq_zero]
  have inv (V : G n) : R V * P = P := by
    ext i k
    change (∑ l, R V i l * ∫ U, R U l k ∂μ) = ∫ U, R U i k ∂μ
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ (fun l _ => (integrable_cont μ (hc l k)).const_mul (R V i l))]
    exact (show (∫ U, (R V * R U) i k ∂μ) = ∫ U, R U i k ∂μ by
      simp_rw [← hm]
      exact integral_mul_left_eq_self (fun U => R U i k) V)
  have proj : LinearMap.IsProj W P.toLin' := by
    constructor
    · intro v
      rw [mem]
      intro V
      rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, inv]
    · intro v hv
      rw [mem] at hv
      funext i
      change (∑ k, (∫ U, R U i k ∂μ) * v k) = v i
      simp_rw [← integral_mul_const]
      rw [← integral_finsetSum _ (fun k _ => (integrable_cont μ (hc i k)).mul_const (v k))]
      change (∫ U, (R U).toLin' v i ∂μ) = v i
      simp [hv]
  calc
    _ = P.trace := by
      simp only [Matrix.trace, Matrix.diag_apply, P, Matrix.of_apply]
      exact integral_finsetSum _ (fun i _ => integrable_cont μ (hc i i))
    _ = _ := by rw [← Matrix.trace_toLin'_eq]; exact proj.trace

/-- 张量表示的迹是原迹的模的偶次幂。平均投影的迹给出所求公共零空间维数。 -/
private lemma even_moment (j : ℕ) :
    (∫ U : G n, (‖Matrix.trace U.val‖ ^ 2) ^ j ∂μ) = (multiplicity n j : ℝ) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_natCast]
  simp_rw [Complex.ofReal_pow (n := j), ← tensor_trace]
  rw [average_trace μ (tensor j) (tensor_mul j) (tensor_continuous j),
    fixed_space n j]
  rfl

private lemma eval_integral (p : Polynomial ℝ) :
    (∫ U, p.eval (scaled U) ∂μ) = evaluate n p := by
  simp only [Polynomial.eval_eq_sum, Polynomial.sum_def, evaluate]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul]
    simp_rw [scaled, div_pow, integral_div, even_moment]
  · intro j _
    exact (integrable_cont μ (cont_scaled.pow j)).const_mul _

private def sample (m : ℕ) (U : G n) : ℝ :=
  (n : ℝ) * ∑ k : Fin (m + 1), Real.sqrt ((k : ℝ) / m) *
    (bernsteinPolynomial ℝ m k).eval (scaled U)

omit [MeasurableSpace (G n)] [BorelSpace (G n)] in
private lemma sample_continuous (m : ℕ) : Continuous (sample (n := n) m) := by
  unfold sample
  exact continuous_const.mul (continuous_finsetSum _ fun k _ =>
    continuous_const.mul ((bernsteinPolynomial ℝ m k).continuous.comp cont_scaled))

private lemma sample_integral (m : ℕ) :
    (∫ U, sample m U ∂μ) = approximation n m := by
  unfold sample approximation
  rw [integral_const_mul, integral_finsetSum]
  · simp_rw [integral_const_mul, eval_integral]
  · intro k _
    exact (integrable_cont μ ((bernsteinPolynomial ℝ m k).continuous.comp
      cont_scaled)).const_mul _

omit [MeasurableSpace (G n)] [BorelSpace (G n)] in
private lemma sample_bound (hn : 0 < n) {m : ℕ} (hm : 0 < m) (U : G n) :
    |sample m U - ‖Matrix.trace U.val‖| ≤ (n : ℝ) / Real.sqrt m := by
  have hs : (n : ℝ) * Real.sqrt (scaled U) = ‖Matrix.trace U.val‖ := by
    rw [scaled, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (by positivity), mul_div_cancel₀ _ (by positivity)]
  have hb := mul_le_mul_of_nonneg_left (bernstein_bound hm ⟨scaled U, scaled_mem U⟩)
    (Nat.cast_nonneg (α := ℝ) n)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul, mul_sub,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), mul_one_div] at hb
  change |sample m U - (n : ℝ) * Real.sqrt (scaled U)| ≤ _ at hb
  rwa [hs] at hb

private lemma error_bound (hn : 0 < n) {m : ℕ} (hm : 0 < m) :
    |approximation n m - ∫ U, ‖Matrix.trace U.val‖ ∂μ| ≤ n / Real.sqrt m := by
  rw [← sample_integral μ, ← integral_sub (integrable_cont μ (sample_continuous m))
    (integrable_cont μ cont_trace), ← Real.norm_eq_abs]
  have hb : ∀ᵐ U ∂μ, ‖sample m U - ‖Matrix.trace U.val‖‖ ≤ (n : ℝ) / Real.sqrt m :=
    Eventually.of_forall fun U => by
      rw [Real.norm_eq_abs]
      exact sample_bound hn hm U
  simpa using norm_integral_le_of_norm_le_const hb

end
end OMA.S_mo_406510_c2

open OMA.S_mo_406510_c2

theorem OMA.solution : type_of% @OMA.S_mo_406510_c2.main := by
  intro n hn _ _ μ _ _
  refine ⟨?_, fun m hm => error_bound μ hn hm⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h : Tendsto (fun m : ℕ => (n : ℝ) / Real.sqrt m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  rw [Real.norm_eq_abs]
  exact error_bound μ hn hm
