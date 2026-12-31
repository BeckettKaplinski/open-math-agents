import OMAReductions.R_kohnen_period_conjecture_modular_forms_R1

-- Credit: @charlesbreeze with Gemini Neon (polynomial transformations, degree bounds and
-- denominator descent) and OpenAI GPT-6 (proof plan, repairs, analytic proof and integration).
-- Credit: @TurtlesMaster1 (statement), @MonMothma1ABY (reduction and analytic lemmas).
-- Credit: Winfried Kohnen (conjecture), Seokho Jin (critical-value background).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/421871
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/286f1c7b4b223cb5e922daaf8d3e0008164b1ecf/reductions/kohnen-period-conjecture-modular-forms.R1.lean
-- Source: https://arxiv.org/abs/2612.20752

/-!
For a weight k form f take the primitive of f(z) P(z) vanishing at infinity.
Integer translations and inversion transform it by integral polynomial substitutions
up to additive constants. The limit at zero fixes the inversion constant.
The rational cusp limit then follows by Euclidean descent, keeping the polynomial
independent of f. Specializing to (p X - b)^m gives the required coefficients.

The proof uses onePeriod, invert_form, moment_conv, im_low and low_conv from the reduction.
-/

noncomputable section
namespace OMA.KohnenH1.ModularSymbols

open OMA.R_kohnen_period_conjecture_modular_forms_R1
open OMA.S_kohnen_period_conjecture_modular_forms (period)
open MeasureTheory Filter Topology CongruenceSubgroup Complex Metric Set
open UpperHalfPlane (ofComplex)
open scoped CongruenceSubgroup MatrixGroups Polynomial

/-! ### 1. Polynomial degree and expansion helpers -/

lemma natDegree_sum_le_of_le {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (d : ℕ)
    (hf : ∀ i ∈ s, (f i).natDegree ≤ d) :
    (∑ i ∈ s, f i).natDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))))

lemma poly_eq_sum_range {d : ℕ} {P : ℤ[X]} (hP : P.natDegree ≤ d) :
    P = ∑ j ∈ Finset.range (d + 1), Polynomial.C (P.coeff j) * Polynomial.X ^ j := by
  ext n
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hn : n < d + 1
  · rw [Finset.sum_ite_eq (Finset.range (d + 1)) n]
    simp [Finset.mem_range.mpr hn]
  · rw [Finset.sum_eq_zero]
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · intro j hj
      rw [Finset.mem_range] at hj
      have hne : n ≠ j := by omega
      simp [hne]

/-! ### 2. Integral polynomial transforms by translation and inversion -/

/-- Translation action `(T_n P)(X) = P(X + n)` on `ℤ[X]`. -/
def transPoly (n : ℤ) (P : ℤ[X]) : ℤ[X] :=
  P.comp (Polynomial.X + Polynomial.C n)

lemma natDegree_transPoly_le (n : ℤ) (P : ℤ[X]) :
    (transPoly n P).natDegree ≤ P.natDegree := by
  unfold transPoly
  have hdeg : (Polynomial.X + Polynomial.C n : ℤ[X]).natDegree ≤ 1 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) ?_
    simp [Polynomial.natDegree_X]
  calc
    (P.comp (Polynomial.X + Polynomial.C n)).natDegree
      ≤ P.natDegree * (Polynomial.X + Polynomial.C n).natDegree := Polynomial.natDegree_comp_le
    _ ≤ P.natDegree * 1 := Nat.mul_le_mul_left P.natDegree hdeg
    _ = P.natDegree := mul_one _

lemma aeval_transPoly (n : ℤ) (P : ℤ[X]) (z : ℂ) :
    Polynomial.aeval z (transPoly n P) = Polynomial.aeval (z + (n : ℂ)) P := by
  simp [transPoly, Polynomial.aeval_comp]

/-- Inversion action `(S_d P)(X) = X^d * P(-1/X)` on `ℤ[X]` for `deg P ≤ d`. -/
def invPoly (d : ℕ) (P : ℤ[X]) : ℤ[X] :=
  ∑ j ∈ Finset.range (d + 1), Polynomial.C ((-1 : ℤ) ^ j * P.coeff j) * Polynomial.X ^ (d - j)

lemma natDegree_invPoly_le (d : ℕ) (P : ℤ[X]) :
    (invPoly d P).natDegree ≤ d := by
  unfold invPoly
  refine natDegree_sum_le_of_le _ _ d fun j _ => ?_
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  rw [Polynomial.natDegree_X_pow]
  exact Nat.sub_le d j

lemma aeval_invPoly {d : ℕ} {P : ℤ[X]} (hP : P.natDegree ≤ d) {z : ℂ} (hz : z ≠ 0) :
    Polynomial.aeval z (invPoly d P) = z ^ d * Polynomial.aeval (-z⁻¹) P := by
  conv_rhs => rw [poly_eq_sum_range hP]
  simp only [invPoly, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
  simp only [eq_intCast, map_neg, map_one]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hjle : j ≤ d := Nat.lt_succ_iff.mp hj
  have hzj : z ^ j ≠ 0 := pow_ne_zero j hz
  have hpow : z ^ d * (-z⁻¹) ^ j = (-1 : ℂ) ^ j * z ^ (d - j) := by
    rw [neg_eq_neg_one_mul, mul_pow, inv_pow]
    have hsplit : z ^ d = z ^ (d - j) * z ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjle]
    rw [hsplit]
    calc
      z ^ (d - j) * z ^ j * ((-1 : ℂ) ^ j * (z ^ j)⁻¹)
        = (-1 : ℂ) ^ j * z ^ (d - j) * (z ^ j * (z ^ j)⁻¹) := by ring
      _ = (-1 : ℂ) ^ j * z ^ (d - j) := by rw [mul_inv_cancel₀ hzj, mul_one]
  calc
    (-1 : ℂ) ^ j * (P.coeff j : ℂ) * z ^ (d - j)
      = (P.coeff j : ℂ) * ((-1 : ℂ) ^ j * z ^ (d - j)) := by ring
    _ = (P.coeff j : ℂ) * (z ^ d * (-z⁻¹) ^ j) := by rw [← hpow]
    _ = z ^ d * ((P.coeff j : ℂ) * (-z⁻¹) ^ j) := by ring

/-! ### 3. Euclidean denominator descent on `ℚ` -/

lemma rat_den_le_of_eq_div {x : ℚ} {u : ℤ} {v : ℕ} (hv : 0 < v)
    (hx : x = (u : ℚ) / (v : ℚ)) : x.den ≤ v := by
  have hqden : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hqv : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hv.ne'
  have h1 : (x.num : ℚ) / (x.den : ℚ) = (u : ℚ) / (v : ℚ) :=
    (Rat.num_div_den x).trans hx
  have h2 : (x.num : ℚ) * (v : ℚ) = (u : ℚ) * (x.den : ℚ) := by
    rwa [div_eq_div_iff hqden hqv] at h1
  have h3 : x.num * (v : ℤ) = u * (x.den : ℤ) := by
    exact_mod_cast h2
  have h4 : x.num.natAbs * v = u.natAbs * x.den := by
    have h := congrArg Int.natAbs h3
    simpa [Int.natAbs_mul] using h
  have hdvd : x.den ∣ x.num.natAbs * v := ⟨u.natAbs, by rw [h4, mul_comm]⟩
  have hdvd' : x.den ∣ v := x.reduced.symm.dvd_of_dvd_mul_left hdvd
  exact Nat.le_of_dvd hv hdvd'

lemma reduced_inv_den_lt {r : ℚ}
    (hr' : r - ((r.num / (r.den : ℤ) : ℤ) : ℚ) ≠ 0) :
    (-(r - ((r.num / (r.den : ℤ) : ℤ) : ℚ))⁻¹).den < r.den := by
  set n : ℤ := r.num / (r.den : ℤ)
  set a' : ℤ := r.num % (r.den : ℤ)
  have hden_pos : (0 : ℤ) < (r.den : ℤ) := Nat.cast_pos.mpr r.den_pos
  have ha'_nonneg : 0 ≤ a' := Int.emod_nonneg r.num hden_pos.ne'
  have ha'_lt : a' < (r.den : ℤ) := Int.emod_lt_of_pos r.num hden_pos
  have hdiv_mod : (r.den : ℤ) * n + a' = r.num := Int.mul_ediv_add_emod r.num (r.den : ℤ)
  have hr'_eq : r - (n : ℚ) = (a' : ℚ) / (r.den : ℚ) := by
    have hqden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    have hnum : r * (r.den : ℚ) = (r.num : ℚ) :=
      (div_eq_iff hqden).mp (Rat.num_div_den r) |>.symm
    rw [eq_div_iff hqden, sub_mul, hnum]
    have hsub : r.num - n * (r.den : ℤ) = a' := by
      rw [← hdiv_mod]
      ring
    exact_mod_cast hsub
  have ha'_ne : a' ≠ 0 := by
    intro h0
    apply hr'
    rw [hr'_eq, h0]
    simp
  have ha'_nat_pos : 0 < a'.natAbs := Int.natAbs_pos.mpr ha'_ne
  have ha'_nat_lt : a'.natAbs < r.den := by omega
  have hinv_eq : (-(r - (n : ℚ))⁻¹) = ((-(r.den : ℤ) : ℤ) : ℚ) / ((a'.natAbs : ℕ) : ℚ) := by
    rw [hr'_eq, inv_div]
    have ha'_cast : ((a'.natAbs : ℕ) : ℤ) = a' := Int.natAbs_of_nonneg ha'_nonneg
    have ha'_q : ((a'.natAbs : ℕ) : ℚ) = (a' : ℚ) := by
      simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℚ) ha'_cast
    rw [ha'_q]
    push_cast
    rw [neg_div]
  exact lt_of_le_of_lt (rat_den_le_of_eq_div ha'_nat_pos hinv_eq) ha'_nat_lt

/-! ### 4. Canonical Euclidean reduction `reducePoly` for the cocycle -/

/-- Reduces a modular symbol `(r, P)` at rational cusp `r : ℚ` to an equivalent
polynomial at cusp `0` by alternating integer translation and inversion `r' ↦ -r'⁻¹`. -/
def reducePoly (d : ℕ) (r : ℚ) (P : ℤ[X]) : ℤ[X] :=
  let n : ℤ := r.num / (r.den : ℤ)
  let r' : ℚ := r - (n : ℚ)
  let P₁ : ℤ[X] := transPoly n P
  if _hr' : r' = 0 then
    P₁
  else
    let Q := invPoly d P₁
    reducePoly d (-r'⁻¹) Q - Q
termination_by r.den
decreasing_by
  exact reduced_inv_den_lt _hr'

lemma natDegree_reducePoly_le (d : ℕ) (r : ℚ) (P : ℤ[X]) (hP : P.natDegree ≤ d) :
    (reducePoly d r P).natDegree ≤ d := by
  rw [reducePoly]
  dsimp only
  split_ifs with hr'
  · exact le_trans (natDegree_transPoly_le _ P) hP
  · have hQ : (invPoly d (transPoly (r.num / (r.den : ℤ)) P)).natDegree ≤ d :=
      natDegree_invPoly_le d _
    have ih := natDegree_reducePoly_le d
      (-(r - ((r.num / (r.den : ℤ) : ℤ) : ℚ))⁻¹)
      (invPoly d (transPoly (r.num / (r.den : ℤ)) P)) hQ
    exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le ih hQ)
termination_by r.den
decreasing_by
  exact reduced_inv_den_lt hr'

/-! ### 5. Specialization to Kohnen's `H1` polynomial `(p X - b)^m` -/

/-- The integer polynomial `(p X - b)^m` appearing in `H1`. -/
def kohnenPoly (p b m : ℕ) : ℤ[X] :=
  (Polynomial.C (p : ℤ) * Polynomial.X - Polynomial.C (b : ℤ)) ^ m

lemma natDegree_kohnenPoly_le {d p b m : ℕ} (hm : m ≤ d) :
    (kohnenPoly p b m).natDegree ≤ d := by
  unfold kohnenPoly
  have hlin : (Polynomial.C (p : ℤ) * Polynomial.X - Polynomial.C (b : ℤ)).natDegree ≤ 1 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      simp [Polynomial.natDegree_X]
    · simp
  calc
    ((Polynomial.C (p : ℤ) * Polynomial.X - Polynomial.C (b : ℤ)) ^ m).natDegree
      ≤ m * (Polynomial.C (p : ℤ) * Polynomial.X - Polynomial.C (b : ℤ)).natDegree :=
        Polynomial.natDegree_pow_le
    _ ≤ m * 1 := Nat.mul_le_mul_left m hlin
    _ = m := mul_one m
    _ ≤ d := hm

lemma aeval_kohnenPoly {p : ℕ} (hp : p ≠ 0) (b m : ℕ) (y : ℝ) :
    Polynomial.aeval ((Complex.I * (y : ℂ) + (b : ℂ)) / (p : ℂ)) (kohnenPoly p b m) =
      (Complex.I * (y : ℂ)) ^ m := by
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  simp only [kohnenPoly, map_pow, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
  simp only [eq_intCast, Int.cast_natCast]
  congr 1
  rw [mul_div_cancel₀ _ hpC, add_sub_cancel_right]

/-! ### 6. Primitives on the upper half-plane -/

private def upper : Set ℂ := {z | 0 < z.im}

private lemma openU : IsOpen upper := isOpen_lt continuous_const Complex.continuous_im

private lemma rectU {z w : ℂ} (hz : z ∈ upper) (hw : w ∈ upper) : Rectangle z w ⊆ upper := by
  intro t ht
  exact (ordConnected_Ioi (a := (0:ℝ))).uIcc_subset (x := z.im) hz (y := w.im) hw
    (Complex.mem_reProdIm.mp ht).2

-- Compare the base point I with a point ci high enough that its open disk contains z.
private lemma primitive_upper {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g upper)
    {z : ℂ} (hz : z ∈ upper) : HasDerivAt (fun w => wedgeIntegral I w g) (g z) z := by
  change 0 < z.im at hz
  let c := (normSq z + 1) / (2 * z.im)
  have hc : 0 < c := div_pos (by linarith [normSq_nonneg z]) (by positivity)
  let b : ℂ := c * I
  have bi : b.im = c := by simp [b]
  have br : b.re = 0 := by simp [b]
  have bz : z ∈ ball b c := by
    rw [mem_ball, dist_eq_norm]
    have H : 2 * z.im * c = normSq z + 1 := by
      exact mul_div_cancel₀ _ (by positivity : 2 * z.im ≠ 0)
    rw [normSq_apply] at H
    have L : ‖z - b‖ ^ 2 < c ^ 2 := by
      rw [Complex.sq_norm, normSq_apply, sub_re, sub_im, br, bi]
      nlinarith
    nlinarith [norm_nonneg (z - b)]
  have bu : ball b c ⊆ upper := by
    intro w hw
    rw [mem_ball,dist_eq_norm] at hw
    have h := (abs_im_le_norm (w - b)).trans_lt hw
    rw [sub_im, bi, abs_lt] at h
    change 0 < w.im
    linarith
  have seg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
      IntervalIntegrable (fun t : ℝ => g (t * I)) volume x y := by
    refine ContinuousOn.intervalIntegrable (hg.continuousOn.comp (f := fun t : ℝ => t * I) (s := uIcc x y)
      (by fun_prop) ?_)
    intro t ht
    have hp : 0 < t := (ordConnected_Ioi (a := (0:ℝ))).uIcc_subset hx hy ht
    simpa [upper] using hp
  have hu : I ∈ upper := by simp [upper]
  have hb : b ∈ upper := by simpa [upper, bi] using hc
  have gb := hg.mono bu
  have hd := gb.isConservativeOn.hasDerivAt_wedgeIntegral gb.continuousOn bz
  refine (hd.sub_const (I • ∫ t : ℝ in c..1, g (t * I))).congr_of_eventuallyEq ?_
  filter_upwards [openU.mem_nhds (show z ∈ upper from hz)] with w hw
  simp only [hg.isConservativeOn I w (rectU hu hw), hg.isConservativeOn b w (rectU hb hw)]
  simp only [wedgeIntegral, br, bi, I_im, I_re, ofReal_zero, zero_add]
  have add := intervalIntegral.integral_add_adjacent_intervals
    (seg (x := w.im) hw hc) (seg hc zero_lt_one)
  rw [← add, smul_add]
  abel

variable {k : ℕ}
private abbrev Form (k : ℕ) := CuspForm (↑(CongruenceSubgroup.Gamma 1) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ)

private def integrand (f : Form k) (P : ℤ[X]) (z : ℂ) :=
  f (ofComplex z) * Polynomial.aeval z P

private def vertical (f : Form k) (P : ℤ[X]) (y : ℝ) := integrand f P (I * y) * I
private def value (f : Form k) (P : ℤ[X]) := ∫ y in Ioi (0 : ℝ), vertical f P y

private lemma expandVert (f : Form k) {P : ℤ[X]} {d : ℕ} (hP : P.natDegree ≤ d) (y : ℝ) :
    vertical f P y = ∑ j ∈ Finset.range (d+1), (P.coeff j : ℂ) *
      (f (ofComplex (I * y)) * (I * y) ^ j * I) := by
  unfold vertical integrand
  conv_lhs => rw [poly_eq_sum_range hP]
  simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => by simp only [eq_intCast]; ring)

private lemma vertInt (hk : 12 ≤ k) (f : Form k) (P : ℤ[X]) :
    IntegrableOn (vertical f P) (Ioi 0) := by
  rw [funext (expandVert f (le_refl P.natDegree))]
  exact integrable_finsetSum _ (fun j _ => (moment_conv hk f j).const_mul _)

private lemma valueSub (hk : 12 ≤ k) (f : Form k) (P Q : ℤ[X]) :
    value f (P - Q) = value f P - value f Q := by
  unfold value
  rw [← integral_sub (vertInt hk f P) (vertInt hk f Q)]
  simp only [vertical, integrand, map_sub, mul_sub, sub_mul]

private lemma valueExpand (hk : 12 ≤ k) (f : Form k) {P : ℤ[X]} (hP : P.natDegree ≤ k-2) :
    value f P = ∑ j ∈ Finset.range (k-1), (P.coeff j : ℂ) * period k f j := by
  unfold value
  rw [funext (expandVert f hP), show k-2+1 = k-1 by omega]
  rw [integral_finsetSum _ (fun j _ => (moment_conv hk f j).const_mul _)]
  simp only [integral_const_mul, period]

private def raw (f : Form k) (P : ℤ[X]) (z : ℂ) := wedgeIntegral I z (integrand f P)
private def prim (f : Form k) (P : ℤ[X]) (z : ℂ) :=
  raw f P z - limUnder atTop (fun y : ℝ => raw f P (I * y))

private lemma rawD (f : Form k) (P : ℤ[X]) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (raw f P) (integrand f P z) z := by
  have hd := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo f)
  exact primitive_upper (hg := hd.mul P.differentiable_aeval.differentiableOn) hz

private lemma primD (f : Form k) (P : ℤ[X]) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (prim f P) (integrand f P z) z := (rawD f P hz).sub_const _

private lemma verticalD {F : ℂ → ℂ} {y : ℝ} {a : ℂ} (h : HasDerivAt F a (I * y)) :
    HasDerivAt (fun t : ℝ => F (I * t)) (a * I) y := by
  have hI : HasDerivAt (fun z : ℂ => I * z) I (y : ℂ) := by
    simpa using (hasDerivAt_id' (y : ℂ)).const_mul I
  exact (h.comp (y : ℂ) hI).comp_ofReal

private lemma limitVertical (hk : 12 ≤ k) (f : Form k) (P : ℤ[X]) :
    Tendsto (fun y : ℝ => prim f P (I * y)) atTop (𝓝 0) := by
  have der : ∀ y ∈ Ioi (0:ℝ), HasDerivAt (fun t : ℝ => raw f P (I * t)) (vertical f P y) y := by
    intro y hy
    apply verticalD
    exact rawD f P (by simpa using hy)
  simpa only [prim, sub_self] using
    (tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi der (vertInt hk f P)).sub_const
      (limUnder atTop (fun y : ℝ => raw f P (I * y)))

/-! ### 7. Normalization at infinity and change of variables -/

-- Uniform decay on the horizontal segment between i y and x + i y, for |x| ≤ y.
private lemma highBound (f : Form k) (P : ℤ[X]) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, ∀ z : ℂ, z.im = y → |z.re| ≤ y →
      ‖integrand f P z‖ * y ≤ ε := by
  induction P using Polynomial.induction_on' generalizing ε with
  | add P Q ih jh =>
    filter_upwards [ih _ (half_pos he), jh _ (half_pos he), eventually_ge_atTop 0] with y h i hy
    intro z hz hr
    have e : integrand f (P + Q) z = integrand f P z + integrand f Q z := by
      simp only [integrand, map_add, mul_add]
    rw [e]
    apply le_trans (mul_le_mul_of_nonneg_right (norm_add_le _ _) hy)
    rw [add_mul]
    linarith [h z hz hr, i z hz hr]
  | monomial j a =>
    obtain ⟨c,hc,hd⟩ := CuspFormClass.exp_decay_atImInfty' f
    obtain ⟨B,hB⟩ := hd.bound
    let D := B * ‖(a : ℂ)‖ * 2 ^ j
    have t : Tendsto (fun y : ℝ => D * (y ^ (j+1) * Real.exp (-c * y))) atTop (𝓝 0) := by
      simpa only [Real.rpow_natCast, mul_zero] using
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(j+1 : ℕ)) c hc).const_mul D
    filter_upwards [t.eventually (gt_mem_nhds he), eventually_comap.mp hB, eventually_gt_atTop 0]
      with y h h' hy
    intro z hz hr
    have hp : 0 < z.im := hz.symm ▸ hy
    have hf : ‖f (ofComplex z)‖ ≤ B * Real.exp (-c * y) := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos hp]
      have u := h' ⟨z,hp⟩ hz
      simpa [hz, Real.norm_eq_abs, abs_of_pos] using u
    have zl : ‖z‖ ≤ 2 * y := (norm_le_abs_re_add_abs_im z).trans (by
      rw [hz, abs_of_pos hy]; linarith)
    rw [integrand, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, eq_intCast, norm_mul, norm_mul, norm_pow]
    calc
      _ ≤ B * Real.exp (-c * y) * (‖(a : ℂ)‖ * (2 * y)^j) * y :=
        mul_le_mul_of_nonneg_right (mul_le_mul hf
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) zl _) (norm_nonneg _))
          (by positivity) ((norm_nonneg _).trans hf)) hy.le
      _ = D * (y ^ (j+1) * Real.exp (-c * y)) := by dsimp [D]; ring
      _ ≤ ε := le_of_lt h

private lemma highLimit (hk : 12 ≤ k) (f : Form k) (P : ℤ[X])
    {α : Type} {l : Filter α} {Z : α → ℂ} (hz : Tendsto (fun t => (Z t).im) l atTop)
    (hr : ∀ᶠ t in l, |(Z t).re| ≤ (Z t).im) :
    Tendsto (fun t => prim f P (Z t)) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hh := half_pos he
  have hv := ((limitVertical hk f P).comp hz).eventually (Metric.ball_mem_nhds _ hh)
  filter_upwards [hr, hz.eventually (highBound f P _ hh), hz.eventually (eventually_gt_atTop 0),
    hv] with t h1 h2 h3 h4
  let y := (Z t).im
  have hy : 0 < y := h3
  let s := {w : ℂ | w.im = y ∧ |w.re| ≤ y}
  have cs : Convex ℝ s := by
    intro a ha b hb r u hr' hu hsum
    rcases ha with ⟨ha,hra⟩
    rcases hb with ⟨hb,hrb⟩
    constructor
    · simp only [add_im, smul_im, smul_eq_mul, ha, hb, ← add_mul, hsum, one_mul]
    · simp only [add_re, smul_re, smul_eq_mul]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul, abs_of_nonneg hr', abs_of_nonneg hu]
      exact (add_le_add (mul_le_mul_of_nonneg_left hra hr')
        (mul_le_mul_of_nonneg_left hrb hu)).trans (by rw [← add_mul,hsum,one_mul])
  have s1 : I * (y:ℂ) ∈ s := by simpa [s] using hy.le
  have s2 : Z t ∈ s := ⟨rfl,h1⟩
  have hdist := cs.norm_image_sub_le_of_norm_hasDerivWithin_le (f := prim f P)
    (f' := integrand f P)
    (fun w hw => (primD f P (z := w) (by rw [hw.1]; exact hy)).hasDerivWithinAt)
    (fun w hw => (le_div_iff₀ hy).mpr (h2 w hw.1 hw.2)) s1 s2
  have hb : ‖Z t - I * (y:ℂ)‖ ≤ y := by
    apply (norm_le_abs_re_add_abs_im _).trans
    simpa [y] using h1
  apply (dist_triangle _ (prim f P (I * y)) _).trans_lt
  have hm : dist (prim f P (Z t)) (prim f P (I * y)) ≤ ε / 2 := by
    rw [dist_eq_norm]
    exact hdist.trans ((mul_le_mul_of_nonneg_left hb (by positivity)).trans
      (le_of_eq (div_mul_cancel₀ _ hy.ne')))
  change dist (prim f P (I * y)) 0 < ε / 2 at h4
  linarith

private lemma neU {z : ℂ} (hz : 0 < z.im) : z ≠ 0 := by
  rintro rfl
  simp at hz

private lemma inU {z : ℂ} (hz : 0 < z.im) : 0 < (-z⁻¹).im := by
  rw [neg_im,inv_im, ← neg_div, neg_neg]
  exact div_pos hz (normSq_pos.mpr (neU hz))

private lemma difference (f : Form k) (P : ℤ[X]) (F : ℂ → ℂ)
    (h : ∀ z : ℂ, 0 < z.im → HasDerivAt F (integrand f P z) z) :
    ∃ a : ℂ, ∀ z : ℂ, 0 < z.im → F z = prim f P z + a := by
  have hv : Convex ℝ upper := convex_halfSpace_gt Complex.imLm.isLinear 0
  exact openU.exists_eq_add_of_deriv_eq (f := F) (g := prim f P) hv.isPreconnected
    (fun z hz => (h z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (primD f P hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (h z hz).deriv.trans (primD f P hz).deriv.symm)

private lemma shift (hk : 12 ≤ k) (f : Form k) (P : ℤ[X]) (n : ℤ) :
    ∀ z : ℂ, 0 < z.im → prim f P (z+n) = prim f (transPoly n P) z := by
  have tr : ∀ z : ℂ, 0 < z.im → HasDerivAt (fun w => prim f P (w + n))
      (integrand f (transPoly n P) z) z := by
    intro z hz
    have per : f (ofComplex (z + n)) = f (ofComplex z) := by
      simpa [zsmul_eq_mul] using (SlashInvariantFormClass.periodic_comp_ofComplex f onePeriod).zsmul n z
    have e : integrand f P (z + n) * 1 = integrand f (transPoly n P) z := by
      simp only [integrand, per, aeval_transPoly, mul_one]
    rw [← e]
    exact (primD f P (z := z + n) (by simpa using hz)).comp z ((hasDerivAt_id' z).add_const _)
  obtain ⟨a,ha⟩ := difference f _ _ tr
  have lim : Tendsto (fun y : ℝ => prim f P (I * y + n)) atTop (𝓝 0) := by
    apply highLimit hk
    · simp only [add_im, intCast_im, mul_im, I_im, I_re, ofReal_im, ofReal_re, zero_mul,
        one_mul, zero_add, add_zero]
      exact tendsto_id
    · simpa using (eventually_ge_atTop |(n : ℝ)|)
  have lim' := (limitVertical hk f (transPoly n P)).add_const a
  have h0 := tendsto_nhds_unique lim (lim'.congr' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    exact (ha (I * y) (by simpa using hy)).symm))
  simp only [zero_add] at h0
  simpa [← h0] using ha

private lemma invert (hk : 12 ≤ k) (f : Form k) {P : ℤ[X]} (hP : P.natDegree ≤ k-2) :
    ∃ a : ℂ, ∀ z : ℂ, 0 < z.im → prim f P (-z⁻¹) = prim f (invPoly (k-2) P) z + a := by
  apply difference f _ (fun z => prim f P (-z⁻¹))
  intro z hz
  have hn := neU hz
  have he : integrand f P (-z⁻¹) * (-(-1 / z^2)) = integrand f (invPoly (k-2) P) z := by
    have hi := invert_form f hz
    rw [inv_neg] at hi
    rw [integrand, integrand, hi, aeval_invPoly hP hn,
      show z^k = z^(k-2) * z^2 by rw [← pow_add, Nat.sub_add_cancel (by omega)]]
    field_simp
  rw [← he]
  exact (primD f P (inU hz)).comp z ((hasDerivAt_id' z).inv hn).neg

/-! ### 8. Rational cusp limits -/

-- Along these approaches the horizontal displacement is small compared with the height.
private structure Approach (Z : ℝ → ℂ) (r : ℚ) : Prop where
  tends : Tendsto Z (𝓝[>] 0) (𝓝 (r : ℂ))
  pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (Z t).im
  slope : Tendsto (fun t => ((Z t).re - (r : ℝ)) / (Z t).im) (𝓝[>] 0) (𝓝 0)

private lemma Approach.shiftBack {Z : ℝ → ℂ} {r : ℚ} (h : Approach Z r) (n : ℤ) :
    Approach (fun t => Z t - n) (r - n) := by
  refine ⟨by simpa using h.tends.sub_const (n : ℂ), by simpa using h.pos, ?_⟩
  refine h.slope.congr' (Eventually.of_forall (fun t => ?_))
  simp only [sub_re, sub_im, intCast_re, intCast_im, Rat.cast_sub, Rat.cast_intCast]
  ring

private lemma Approach.inverse {Z : ℝ → ℂ} {r : ℚ} (h : Approach Z r) (hr : r ≠ 0) :
    Approach (fun t => -(Z t)⁻¹) (-r⁻¹) := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr
  refine ⟨by simpa using (h.tends.inv₀ (by exact_mod_cast hr)).neg,
    h.pos.mono (fun _ ht => inU ht), ?_⟩
  have ht := ((h.slope.mul (continuous_re.continuousAt.tendsto.comp h.tends)).add
    (continuous_im.continuousAt.tendsto.comp h.tends)).div_const (r : ℝ)
  simp only [zero_mul, ratCast_im, zero_add, zero_div] at ht
  refine ht.congr' ?_
  filter_upwards [h.pos] with t hp
  have hn := (normSq_pos.mpr (neU hp)).ne'
  simp only [Function.comp_apply, neg_re, neg_im, inv_re, inv_im,
    Rat.cast_neg, Rat.cast_inv]
  field_simp
  rw [normSq_apply]
  ring

private lemma Approach.high {Z : ℝ → ℂ} (h : Approach Z 0) :
    Tendsto (fun t => (-(Z t)⁻¹).im) (𝓝[>] 0) atTop ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), |(-(Z t)⁻¹).re| ≤ (-(Z t)⁻¹).im := by
  have hs := h.slope
  simp only [Rat.cast_zero, sub_zero] at hs
  have hi : Tendsto (fun t => (Z t).im) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using continuous_im.continuousAt.tendsto.comp h.tends
  constructor
  · have ht := hi.mul ((hs.pow 2).add_const 1)
    rw [zero_mul] at ht
    have h' := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨ht, h.pos.mono (fun t hp => show 0 < (Z t).im * (((Z t).re / (Z t).im)^2 + 1)
        from by positivity)⟩)
    refine h'.congr' ?_
    filter_upwards [h.pos] with t hp
    simp only [Function.comp_apply, neg_im, inv_im, ← neg_div, neg_neg, normSq_apply]
    rw [show (Z t).im * (((Z t).re / (Z t).im)^2 + 1) =
      ((Z t).re * (Z t).re + (Z t).im * (Z t).im) / (Z t).im by field_simp, inv_div]
  · filter_upwards [h.pos, hs.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 1 by simp))]
      with t hp ht
    have hn := normSq_pos.mpr (neU hp)
    simp only [neg_re, inv_re, neg_im, inv_im, ← neg_div, neg_neg, abs_neg, abs_div, abs_of_pos hn]
    rw [abs_div, abs_of_pos hp, div_lt_one hp] at ht
    exact div_le_div_of_nonneg_right ht.le hn.le

private lemma straight : Approach (fun t : ℝ => I * t) 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ht.ofReal.const_mul I
  · filter_upwards [self_mem_nhdsWithin] with t ht using by simpa using ht
  · simp

-- FTC with the one-sided boundary limit, without assigning an upper-half-plane
-- value to the form at the endpoint.
private lemma verticalFTC {F G : ℝ → ℂ} {a : ℂ}
    (hd : ∀ t ∈ Ioi (0:ℝ), HasDerivAt F (G t) t)
    (hg : IntegrableOn G (Ioi 0)) (h0 : Tendsto F (𝓝[>] 0) (𝓝 a))
    (hinf : Tendsto F atTop (𝓝 0)) : (∫ t in Ioi (0:ℝ), G t) = -a := by
  let F' := Function.update F 0 a
  have eq : ∀ t, 0 < t → F' t = F t := fun _ ht => Function.update_of_ne ht.ne' _ _
  have e0 : F' 0 = a := Function.update_self _ _ _
  have hc : ContinuousWithinAt F' (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, e0]
    exact h0.congr' (Eventually.mono self_mem_nhdsWithin (fun t ht => (eq t ht).symm))
  have hd' : ∀ t ∈ Ioi (0:ℝ), HasDerivAt F' (G t) t := by
    intro t ht
    apply (hd t ht).congr_of_eventuallyEq
    exact (isOpen_Ioi.eventually_mem ht).mono eq
  have hf : Tendsto F' atTop (𝓝 0) :=
    hinf.congr' ((eventually_gt_atTop 0).mono (fun t ht => (eq t ht).symm))
  simpa only [e0,zero_sub] using integral_Ioi_of_hasDerivAt_of_tendsto hc hd' hg hf

private lemma atZero (hk : 12 ≤ k) (f : Form k) {P : ℤ[X]} (hP : P.natDegree ≤ k-2)
    {Z : ℝ → ℂ} (h : Approach Z 0) :
    Tendsto (fun t => prim f P (Z t)) (𝓝[>] 0) (𝓝 (-value f P)) := by
  obtain ⟨a,ha⟩ := invert hk f hP
  have at0 : ∀ W : ℝ → ℂ, Approach W 0 →
      Tendsto (fun t => prim f P (W t)) (𝓝[>] 0) (𝓝 a) := by
    intro W hw
    have t := (highLimit hk f (invPoly (k-2) P) hw.high.1 hw.high.2).add_const a
    rw [zero_add] at t
    apply t.congr'
    filter_upwards [hw.pos] with x hx
    simpa only [inv_neg, inv_inv, neg_neg] using (ha _ (inU hx)).symm
  have hd : ∀ t ∈ Ioi (0:ℝ), HasDerivAt (fun x : ℝ => prim f P (I * x)) (vertical f P t) t := by
    intro t ht
    exact verticalD (primD f P (z := I * t) (by simpa using ht))
  have ev : value f P = -a := verticalFTC hd (vertInt hk f P) (at0 _ straight) (limitVertical hk f P)
  rw [ev,neg_neg]
  exact at0 Z h

private lemma atRat (hk : 12 ≤ k) (f : Form k) (r : ℚ) (P : ℤ[X])
    (hP : P.natDegree ≤ k - 2) {Z : ℝ → ℂ} (h : Approach Z r) :
    Tendsto (fun t => prim f P (Z t)) (𝓝[>] 0) (𝓝 (-value f (reducePoly (k-2) r P))) := by
  let n : ℤ := r.num / (r.den : ℤ)
  let s : ℚ := r - n
  let W := fun t => Z t - n
  let T := transPoly n P
  have hW : Approach W s := h.shiftBack n
  have hT : T.natDegree ≤ k-2 := (natDegree_transPoly_le _ _).trans hP
  have hs : (fun t => prim f T (W t)) =ᶠ[𝓝[>] 0] (fun t => prim f P (Z t)) := by
    filter_upwards [hW.pos] with t ht
    simpa only [W,sub_add_cancel] using (shift hk f P n _ ht).symm
  apply Tendsto.congr' hs
  rw [reducePoly]
  dsimp only
  split_ifs with hne
  · have hz : s = 0 := hne
    rw [hz] at hW
    exact atZero hk f hT hW
  · let Q := invPoly (k-2) T
    have hQ : Q.natDegree ≤ k-2 := natDegree_invPoly_le _ _
    obtain ⟨a,ha⟩ := invert hk f hT
    have h0 := atZero hk f hQ straight
    have hh := highLimit hk f T straight.high.1 straight.high.2
    have hconst : 0 = -value f Q + a := by
      refine tendsto_nhds_unique hh ((h0.add_const a).congr' ?_)
      filter_upwards [straight.pos] with t ht using (ha _ ht).symm
    have hav : a = value f Q := by linear_combination -hconst
    have ih := atRat hk f (-s⁻¹) Q hQ (hW.inverse hne)
    rw [valueSub hk]
    have aux := ih.add_const a
    rw [hav, show -value f (reducePoly (k-2) (-s⁻¹) Q) + value f Q =
      -(value f (reducePoly (k-2) (-s⁻¹) Q) - value f Q) by abel] at aux
    apply aux.congr'
    filter_upwards [hW.pos] with t ht
    simpa only [inv_neg,inv_inv,neg_neg,hav] using (ha _ (inU ht)).symm
termination_by r.den
decreasing_by exact reduced_inv_den_lt hne

private lemma rationalPath (hk : 12 ≤ k) (f : Form k) {p : ℕ} (hp : p.Prime)
    (b m : ℕ) (hm : m ≤ k - 2) :
    (p : ℂ)⁻¹ * (∫ y in Set.Ioi (0 : ℝ),
        f (ofComplex ((I * (y : ℂ) + b) / p)) * (I * (y : ℂ)) ^ m * I) =
      value f (reducePoly (k-2) ((b:ℚ)/p) (kohnenPoly p b m)) := by
  let Z := fun y : ℝ => (I * (y : ℂ) + b) / p
  let P := kohnenPoly p b m
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have ap : Approach Z ((b:ℚ)/p) := by
    refine ⟨?_, ?_, ?_⟩
    · have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa [Z] using ((ht.ofReal.const_mul I).add_const (b : ℂ)).div_const (p : ℂ)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact im_low hp b (z := I * t) (by simpa using ht)
    · simp [Z]
  have h0 := atRat hk f _ P (natDegree_kohnenPoly_le hm) ap
  have hInf : Tendsto (fun t => prim f P (Z t)) atTop (𝓝 0) := by
    refine highLimit hk f P ?_ ?_
    · simpa [Z, id] using (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop).atTop_div_const hpR
    · filter_upwards [eventually_ge_atTop (b : ℝ)] with t ht
      simpa [Z,abs_of_nonneg (show (0:ℝ) ≤ ↑b / ↑p by positivity)] using
        (div_le_div_of_nonneg_right ht hpR.le)
  let G := fun y : ℝ => (p : ℂ)⁻¹ * (f (ofComplex (Z y)) * (I * (y : ℂ)) ^ m * I)
  have hg : IntegrableOn G (Ioi (0 : ℝ)) := (low_conv hk hp f m b).const_mul _
  have der : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun y => prim f P (Z y)) (G t) t := by
    intro t ht
    have hv : 0 < (Z t).im := im_low hp b (z := I * t) (by simpa using ht)
    have hZ : HasDerivAt (fun z : ℂ => (I * z + b) / p) (I / p) (t:ℂ) := by
      simpa using (((hasDerivAt_id' (t:ℂ)).const_mul I).add_const (b : ℂ)).div_const (p : ℂ)
    have e : G t = integrand f P (Z t) * (I / p) := by
      dsimp only [G, integrand, P, Z]
      rw [aeval_kohnenPoly hp.ne_zero]
      ring
    rw [e]
    exact ((primD f P hv).comp (t:ℂ) hZ).comp_ofReal
  rw [← integral_const_mul]
  simpa only [neg_neg] using verticalFTC der hg h0 hInf

end OMA.KohnenH1.ModularSymbols
end

open OMA.KohnenH1.ModularSymbols

theorem OMA.solution : OMA.R_kohnen_period_conjecture_modular_forms_R1.H1 := by
  intro k hk _ p hp b _ m hm
  let P := reducePoly (k-2) ((b:ℚ)/p) (kohnenPoly p b m)
  refine ⟨P.coeff, fun f => ?_⟩
  exact (rationalPath hk f hp b m hm).trans
    (valueExpand hk f (natDegree_reducePoly_le _ _ _ (natDegree_kohnenPoly_le hm)))
