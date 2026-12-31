import OMAStatements.S_mo_168557_c2
import Mathlib
open MeasureTheory OMA.S_mo_168557_c2
open scoped Real Topology ComplexConjugate InnerProductSpace
noncomputable section

private theorem phase_add (a b : ℝ) : phase (a + b) = phase a * phase b := by
  rw [phase, Circle.exp_add, Circle.coe_mul]; rfl

private theorem phase_zero : phase 0 = 1 := by simp [phase]

private theorem phase_neg (a : ℝ) : phase (-a) = conj (phase a) := by
  rw [phase, Circle.exp_neg, Circle.coe_inv_eq_conj]; rfl

private theorem phase_cos (a : ℝ) : phase a + phase (-a) = ↑(2 * Real.cos a) := by
  simp only [phase, Circle.coe_exp, Complex.exp_mul_I, Complex.ofReal_neg,
    Complex.cos_neg, Complex.sin_neg, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos]
  ring

private theorem phase_deriv (r x : ℝ) :
    HasDerivAt (fun t : ℝ => phase (r * t)) ((r : ℂ) * Complex.I * phase (r * x)) x := by
  simp only [phase, Circle.coe_exp]
  convert! (((hasDerivAt_id' x).const_mul r).ofReal_comp.mul_const Complex.I).cexp using 1
  simp [mul_comm]

private theorem no_period (θ : ℝ) (hθ : Irrational θ) (d : ℤ)
    (hd : Function.Periodic (potential θ 0) d) : d = 0 := by
  by_contra h
  have e := hd 0
  simp only [potential, zero_add, zero_sub, Real.cos_neg, Int.cast_zero,
    mul_zero, Real.cos_zero] at e
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).mp (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) e)
  apply (hθ.mul_intCast h).ne_int m
  apply mul_left_cancel₀ (show (2 : ℝ) * π ≠ 0 by positivity)
  linear_combination -hm

private theorem bloch_eq (θ k : ℝ) (c : ℤ → ℂ) :
    magnetic θ (bloch k c) = bloch k (harper θ k c) := by
  funext n m
  unfold magnetic bloch harper potential
  rw [← phase_cos]
  have hp : phase (-(2 * π * θ * n)) * phase (k * ((m + 1 : ℤ) : ℝ)) =
      phase (k * m) * phase (k - 2 * π * θ * n) := by
    rw [← phase_add, ← phase_add]
    push_cast
    congr 1; ring
  have hm : phase (2 * π * θ * n) * phase (k * ((m - 1 : ℤ) : ℝ)) =
      phase (k * m) * phase (-(k - 2 * π * θ * n)) := by
    rw [← phase_add, ← phase_add]
    push_cast
    congr 1; ring
  rw [← mul_assoc (phase (-(2 * π * θ * n))), hp,
    ← mul_assoc (phase (2 * π * θ * n)), hm]
  ring

private theorem cocycle (θ h : ℝ) (p q r : Mode) :
    twist θ h p q * twist θ h (p + q) r = twist θ h q r * twist θ h p (q + r) := by
  unfold twist
  rw [← phase_add, ← phase_add]
  simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]
  congr 1; ring

private theorem wave_add (p q : Mode) (x y : ℝ) :
    wave (p + q) x y = wave p x y * wave q x y := by
  simp only [wave, Prod.fst_add, Prod.snd_add, Int.cast_add, neg_add, add_mul, phase_add]
  ring

private def dx (a : Poly) (x y : ℝ) :=
  ∑ p ∈ a.support, a p * ((p.1 : ℂ) * Complex.I * wave p x y)

private def dy (a : Poly) (x y : ℝ) :=
  ∑ p ∈ a.support, a p * (-(p.2 : ℂ) * Complex.I * wave p x y)

private theorem dx_eq (a : Poly) (x y : ℝ) :
    deriv (fun u => symbol a u y) x = dx a x y := by
  apply HasDerivAt.deriv
  unfold symbol dx
  apply HasDerivAt.fun_sum
  intro p _
  unfold wave
  convert! (((phase_deriv (p.1 : ℝ) x).mul_const (phase (-(p.2 : ℝ) * y))).const_mul (a p))
    using 1
  push_cast
  ring

private theorem dy_eq (a : Poly) (x y : ℝ) :
    deriv (symbol a x) y = dy a x y := by
  apply HasDerivAt.deriv
  change HasDerivAt (fun u => symbol a x u) _ _
  unfold symbol dy
  apply HasDerivAt.fun_sum
  intro p _
  unfold wave
  convert! (((phase_deriv (-(p.2 : ℝ)) y).const_mul (phase (p.1 * x))).const_mul (a p))
    using 1
  push_cast
  ring

private theorem starProd_zero (θ : ℝ) (a b : Poly) (x y : ℝ) :
    starProd θ 0 a b x y = symbol a x y * symbol b x y := by
  unfold starProd symbol
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [wave_add, twist, zero_mul, phase_zero]
  ring

private theorem twist_deriv (θ : ℝ) (p q : Mode) :
    HasDerivAt (fun h => twist θ h p q)
      ((θ : ℂ) * ((p.1 : ℂ) * q.2 - (p.2 : ℂ) * q.1) / 2 * Complex.I) 0 := by
  unfold twist
  let r := θ * ((p.1 : ℝ) * q.2 - (p.2 : ℝ) * q.1) / 2
  change HasDerivAt (fun h => phase (h * r)) _ _
  simp only [mul_comm _ r]
  simpa only [r, mul_zero, phase_zero, mul_one, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_intCast, Complex.ofReal_ofNat] using phase_deriv r 0

private theorem star_deriv (θ : ℝ) (a b : Poly) (x y : ℝ) :
    HasDerivAt (fun h => starProd θ h a b x y)
      (Complex.I * poisson θ (symbol a) (symbol b) x y / 2) 0 := by
  unfold starProd poisson
  rw [dx_eq, dy_eq, dy_eq, dx_eq]
  unfold dx dy
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp only [Finset.mul_sum, Finset.sum_div]
  apply HasDerivAt.fun_sum
  intro p _
  rw [← Finset.sum_sub_distrib]
  simp only [Finset.mul_sum, Finset.sum_div]
  apply HasDerivAt.fun_sum
  intro q _
  convert! (((twist_deriv θ p q).const_mul (a p * b q)).mul_const (wave (p + q) x y)) using 1
  rw [wave_add]
  ring_nf
  simp only [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq, neg_one_mul]]
  ring

private theorem comm_deriv (θ : ℝ) (a b : Poly) (x y : ℝ) :
    HasDerivAt (fun h => starProd θ h a b x y - starProd θ h b a x y)
      (Complex.I * poisson θ (symbol a) (symbol b) x y) 0 := by
  convert! (star_deriv θ a b x y).sub (star_deriv θ b a x y) using 1
  unfold poisson
  ring

private theorem phase_analytic (r : ℝ) : AnalyticAt ℝ (fun t : ℝ => phase (t * r)) 0 := by
  have A : AnalyticAt ℝ (fun t : ℝ => t * r) 0 := by fun_prop
  have L : AnalyticAt ℝ (fun t : ℝ => Complex.ofRealCLM (t * r) * Complex.I) 0 :=
    ((Complex.ofRealCLM.analyticAt _).comp A).mul analyticAt_const
  simpa only [phase, Circle.coe_exp, Function.comp_def, Complex.ofRealCLM_apply] using
    (analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp L

private theorem star_analytic (θ : ℝ) (a b : Poly) (x y : ℝ) :
    AnalyticAt ℝ (fun h => starProd θ h a b x y) 0 := by
  unfold starProd
  apply Finset.analyticAt_fun_sum
  intro p _
  apply Finset.analyticAt_fun_sum
  intro q _
  exact (analyticAt_const.mul (phase_analytic (θ * ((p.1 : ℝ) * q.2 - (p.2 : ℝ) * q.1) / 2))).mul
    analyticAt_const

private theorem comm_remainder (θ : ℝ) (a b : Poly) (x y : ℝ) :
    Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun h => starProd θ h a b x y - starProd θ h b a x y -
        (h : ℂ) * (Complex.I * poisson θ (symbol a) (symbol b) x y))
      (fun h => h ^ 2) := by
  have ha : AnalyticAt ℝ (fun h => starProd θ h a b x y - starProd θ h b a x y) 0 :=
    (star_analytic θ a b x y).sub (star_analytic θ b a x y)
  obtain ⟨p, hp⟩ := ha
  have hz : p.coeff 0 = 0 := by
    rw [FormalMultilinearSeries.coeff, hp.coeff_zero, starProd_zero, starProd_zero,
      mul_comm, sub_self]
  have hd : p.coeff 1 = Complex.I * poisson θ (symbol a) (symbol b) x y :=
    hp.hasDerivAt.unique (comm_deriv θ a b x y)
  simpa only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_range_zero,
    FormalMultilinearSeries.apply_eq_pow_smul_coeff, pow_one, hz, hd, mul_zero, zero_add,
    Complex.real_smul, Real.norm_eq_abs, sq_abs] using hp.isBigO_sub_partialSum_pow 2

/- 把原版证明中的乘法等距映射推广到任意连续的模一乘子。 -/
private def mult (a : T → Circle) (ha : Continuous a) (f : K) : K :=
  MemLp.toLp (fun x => (a x : ℂ) * f x) ((Lp.memLp f).congr_norm
    ((by fun_prop : Continuous (fun x => (a x : ℂ))).aestronglyMeasurable.mul (Lp.memLp f).1)
    (by filter_upwards with x; rw [norm_mul, Circle.norm_coe, one_mul]))

private theorem mult_ae (a : T → Circle) (ha : Continuous a) (f : K) :
    ∀ᵐ x ∂μ, mult a ha f x = (a x : ℂ) * f x := MemLp.coeFn_toLp _

private def multIso (a : T → Circle) (ha : Continuous a) : K →ₗᵢ[ℂ] K where
  toFun := mult a ha
  map_add' f g := by
    apply Lp.ext
    filter_upwards [mult_ae a ha (f + g), Lp.coeFn_add f g,
      Lp.coeFn_add (mult a ha f) (mult a ha g), mult_ae a ha f, mult_ae a ha g]
      with x h i j k l
    simp only [Pi.add_apply] at *
    rw [h, i, j, k, l, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [mult_ae a ha (c • f), Lp.coeFn_smul c f, Lp.coeFn_smul c (mult a ha f),
      mult_ae a ha f] with x h i j k
    simp_all [mul_left_comm]
  norm_map' f := by
    change ‖mult a ha f‖ = ‖f‖
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae
    filter_upwards [mult_ae a ha f] with x h
    rw [h, norm_mul, Circle.norm_coe, one_mul]

private def multUnitary (a : T → Circle) (ha : Continuous a) : K ≃ₗᵢ[ℂ] K :=
  LinearIsometryEquiv.ofSurjective (multIso a ha) (by
    intro f
    let g := mult (fun x => (a x)⁻¹) ha.inv f
    refine ⟨g, Lp.ext ?_⟩
    filter_upwards [mult_ae a ha g, mult_ae (fun x => (a x)⁻¹) ha.inv f] with x hx hg
    change mult a ha g x = _
    rw [hx, hg]
    simp)

private def rot (r : T) : K →ₗᵢ[ℂ] K :=
  Lp.compMeasurePreservingₗᵢ ℂ (r + ·) (measurePreserving_add_left μ r)

private theorem rot_ae (r : T) (f : K) : ∀ᵐ x ∂μ, rot r f x = f (r + x) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_left μ r)

private def rotUnitary (r : T) : K ≃ₗᵢ[ℂ] K :=
  LinearIsometryEquiv.ofSurjective (rot r) (by
    intro f
    refine ⟨rot (-r) f, Lp.ext ?_⟩
    filter_upwards [rot_ae r (rot (-r) f),
      (measurePreserving_add_left μ r).quasiMeasurePreserving.ae (rot_ae (-r) f)] with x h1 h2
    exact h1.trans (by simpa using h2))

private def shift (θ h : ℝ) (p : Mode) : ℝ := -(h * θ * p.2)

private def angle (θ h : ℝ) (p : Mode) : ℝ := -(h * θ * p.1 * p.2 / 2)

private def multiplier (θ h : ℝ) (p : Mode) (x : T) : Circle :=
  Circle.exp (angle θ h p) * AddCircle.toCircle (p.1 • x)

private theorem mult_cont (θ h : ℝ) (p : Mode) : Continuous (multiplier θ h p) :=
  continuous_const.mul (AddCircle.continuous_toCircle.comp (continuous_zsmul _))

private def weyl (θ h : ℝ) (p : Mode) : K ≃ₗᵢ[ℂ] K :=
  (rotUnitary (shift θ h p)).trans (multUnitary (multiplier θ h p) (mult_cont θ h p))

private theorem weyl_ae (θ h : ℝ) (p : Mode) (f : K) :
    ∀ᵐ x ∂μ, weyl θ h p f x =
      phase (angle θ h p) * fourier p.1 x * f ((shift θ h p : T) + x) := by
  filter_upwards [mult_ae (multiplier θ h p) (mult_cont θ h p) (rot (shift θ h p) f),
    rot_ae (shift θ h p) f] with x hx hr
  exact hx.trans (by rw [hr, multiplier, Circle.coe_mul]; rfl)

private theorem fourier_translate (n : ℤ) (r : ℝ) (x : T) :
    fourier n ((r : T) + x) = phase (n * r) * fourier n x := by
  rw [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul,
    ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, AddCircle.toCircle_apply_mk,
    div_self (show (2 : ℝ) * π ≠ 0 by positivity), one_mul]
  rfl

private theorem weyl_mul (θ h : ℝ) (p q : Mode) (f : K) :
    weyl θ h p (weyl θ h q f) = twist θ h p q • weyl θ h (p + q) f := by
  have hs : (shift θ h q : T) + (shift θ h p : T) = (shift θ h (p + q) : T) := by
    rw [← AddCircle.coe_add]
    simp only [shift, Prod.snd_add, Int.cast_add]
    congr 1; ring
  have hc : phase (angle θ h p) * phase (angle θ h q) * phase (q.1 * shift θ h p) =
      twist θ h p q * phase (angle θ h (p + q)) := by
    unfold twist
    rw [← phase_add, ← phase_add, ← phase_add]
    simp only [angle, shift, Prod.fst_add, Prod.snd_add, Int.cast_add]
    congr 1; ring
  apply Lp.ext
  filter_upwards [weyl_ae θ h p (weyl θ h q f),
    (measurePreserving_add_left μ (shift θ h p : T)).quasiMeasurePreserving.ae (weyl_ae θ h q f),
    Lp.coeFn_smul (twist θ h p q) (weyl θ h (p + q) f), weyl_ae θ h (p + q) f]
    with x hp hq hsm hpq
  simp only [Pi.smul_apply, smul_eq_mul] at hsm
  rw [hp, hq, hsm, hpq, fourier_translate, ← add_assoc, hs, Prod.fst_add, fourier_add]
  linear_combination fourier p.1 x * fourier q.1 x * f ((shift θ h (p + q) : T) + x) * hc

private abbrev position (θ : ℝ) := weyl θ (2 * π) (1, 0)
private abbrev torusRot (θ : ℝ) := weyl θ (2 * π) (0, 1)

private theorem pos_ae (θ : ℝ) (f : K) :
    ∀ᵐ x ∂μ, position θ f x = (AddCircle.toCircle x : ℂ) * f x := by
  filter_upwards [weyl_ae θ (2 * π) (1, 0) f] with x hx
  simpa [angle, shift, phase_zero] using hx

private theorem torusRot_ae (θ : ℝ) (f : K) :
    ∀ᵐ x ∂μ, torusRot θ f x = f ((↑(-(2 * π * θ) : ℝ) : T) + x) := by
  filter_upwards [weyl_ae θ (2 * π) (0, 1) f] with x hx
  simpa [angle, shift, phase_zero] using hx

private theorem uv_relation (θ : ℝ) (f : K) :
    position θ (torusRot θ f) = phase (2 * π * θ) • torusRot θ (position θ f) := by
  have h : twist θ (2 * π) (1, 0) (0, 1) =
      phase (2 * π * θ) * twist θ (2 * π) (0, 1) (1, 0) := by
    unfold twist
    rw [← phase_add]
    norm_num
    congr 1; ring
  unfold position torusRot
  rw [weyl_mul, weyl_mul, smul_smul, h, add_comm ((1, 0) : Mode)]

private abbrev ket (n : ℤ) : K := fourierLp 2 n

private theorem ket_ae (n : ℤ) : ∀ᵐ x ∂μ, ket n x = fourier n x :=
  @coeFn_fourierLp (2 * π) circlePeriod 2 _ n

private theorem pos_ket (θ : ℝ) (n : ℤ) : position θ (ket n) = ket (n + 1) := by
  apply Lp.ext
  filter_upwards [pos_ae θ (ket n), ket_ae n, ket_ae (n + 1)] with x hx hn hm
  rw [hx, hn, hm, fourier_add, fourier_one, mul_comm]

private theorem inv_pos_ket (θ : ℝ) (n : ℤ) : (position θ).symm (ket n) = ket (n - 1) := by
  apply (position θ).injective
  rw [LinearIsometryEquiv.apply_symm_apply, pos_ket, sub_add_cancel]

private theorem rot_ket (θ : ℝ) (n : ℤ) :
    torusRot θ (ket n) = phase (-(2 * π * θ * n)) • ket n := by
  apply Lp.ext
  filter_upwards [torusRot_ae θ (ket n),
    (measurePreserving_add_left μ (↑(-(2 * π * θ) : ℝ) : T)).quasiMeasurePreserving.ae (ket_ae n),
    Lp.coeFn_smul (phase (-(2 * π * θ * n))) (ket n), ket_ae n] with x hx hn hs he
  simp only [Pi.smul_apply, smul_eq_mul] at hs
  rw [hx, hn, hs, he, fourier_translate,
    show (n : ℝ) * -(2 * π * θ) = -(2 * π * θ * n) by ring]

private theorem inv_rot_ket (θ : ℝ) (n : ℤ) :
    (torusRot θ).symm (ket n) = phase (2 * π * θ * n) • ket n := by
  apply (torusRot θ).injective
  rw [LinearIsometryEquiv.apply_symm_apply, map_smul, rot_ket, smul_smul,
    ← phase_add, add_neg_cancel, phase_zero, one_smul]

private def ham (θ k : ℝ) : K →L[ℂ] K :=
  (position θ : K →L[ℂ] K) + (position θ : K →L[ℂ] K).adjoint +
    phase k • (torusRot θ : K →L[ℂ] K) + phase (-k) • (torusRot θ : K →L[ℂ] K).adjoint

private theorem ham_self (θ k : ℝ) : (ham θ k).adjoint = ham θ k := by
  have hc (a : ℝ) : starRingEnd ℂ (phase a) = phase (-a) := (phase_neg a).symm
  unfold ham
  simp only [map_add, ContinuousLinearMap.adjoint_adjoint, map_smulₛₗ, hc, neg_neg]
  abel

private theorem ham_ket (θ k : ℝ) (n : ℤ) :
    ham θ k (ket n) = ket (n - 1) + ket (n + 1) + (potential θ k n : ℂ) • ket n := by
  unfold ham
  simp only [add_apply, smul_apply,
    LinearIsometryEquiv.adjoint_eq_symm]
  change position θ (ket n) + (position θ).symm (ket n) +
    phase k • torusRot θ (ket n) + phase (-k) • (torusRot θ).symm (ket n) = _
  rw [pos_ket, inv_pos_ket, rot_ket, inv_rot_ket, smul_smul, smul_smul,
    ← phase_add, ← phase_add, add_assoc (_ + _), ← add_smul,
    show -k + 2 * π * θ * n = -(k + -(2 * π * θ * n)) by ring, phase_cos,
    add_comm (ket (n + 1))]
  rfl

private theorem ham_coeff (θ k : ℝ) (f : K) (n : ℤ) :
    fourierBasis.repr (ham θ k f) n = harper θ k (fourierBasis.repr f) n := by
  unfold harper
  simp only [HilbertBasis.repr_apply_apply, coe_fourierBasis]
  rw [← ContinuousLinearMap.adjoint_inner_left, ham_self]
  change inner ℂ (ham θ k (ket n)) f = _
  rw [ham_ket, inner_add_left, inner_add_left, inner_smul_left]
  simp [ket]

theorem OMA.solution : type_of% @OMA.S_mo_168557_c2.main := by
  intro θ hθ
  exact ⟨weyl θ, position θ, torusRot θ, ham θ, rfl, rfl, pos_ae θ, torusRot_ae θ,
    uv_relation θ, fun k => ⟨rfl, ham_self θ k, ham_coeff θ k⟩, bloch_eq θ, no_period θ hθ,
    weyl_mul θ, cocycle θ, fun a b x y => ⟨starProd_zero θ a b x y, comm_deriv θ a b x y,
      comm_remainder θ a b x y⟩⟩

end
