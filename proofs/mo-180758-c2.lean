import OMAStatements.S_mo_180758_c2

open OMA.S_mo_180758_c2 MvPolynomial
open scoped ComplexConjugate Topology

noncomputable section
namespace CurveTest

def q {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) : ℝ :=
  let v := fun i : Fin n => z ^ (i.val + 1)
  (star v ⬝ᵥ M.mulVec v).re

lemma power_eval {n : ℕ} (i : Fin n) (w : Poly) (x : Point) (z : ℂ)
    (h : eval (fun k => (x k : ℂ)) w = x 2 * z) :
    eval (fun k => (x k : ℂ)) (liftPower i w) =
      (x 2 : ℂ) ^ (n+1) * z ^ (i.val+1) := by
  simp only [liftPower, map_mul, map_pow, eval_X, h, mul_pow]
  rw [mul_right_comm, ← pow_add, show i.val + 1 + (n - i.val) = n+1 by omega]

lemma chart {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (x : Point) (z : ℂ)
    (h : (x 0 : ℂ) + x 1 * Complex.I = x 2 * z) :
    value (form M) x = (x 2 ^ (n+1)) ^ 2 * q M z := by
  have hc := congrArg (conj : ℂ → ℂ) h
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
    ← sub_eq_add_neg] at hc
  let v := fun i : Fin n => z ^ (i.val + 1)
  suffices he : eval (fun k => (x k : ℂ)) (form M) =
      (((x 2 ^ (n+1)) ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ M.mulVec v) by
    unfold value
    rw [he]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, q, v]
  unfold form
  simp only [map_sum, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul, eval_C, power_eval i _ x (conj z) (by simpa using hc),
    power_eval j _ x z (by simpa using h)]
  simp only [Pi.star_apply, v, ← starRingEnd_apply, map_pow, Complex.ofReal_pow]
  ring

lemma atInfinity {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (x : Point) (hx : x 2 = 0) :
    value (form M) x = 0 := by
  have hz (i : Fin n) (p : Poly) :
      eval (fun k => (x k : ℂ)) (liftPower i p) = 0 := by
    simp [liftPower, hx, zero_pow (Nat.sub_pos_of_lt i.isLt).ne']
  simp [value, form, hz]

def rad (x : Point) := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2

lemma bump (p : Poly) (x : Point) :
    value (barrier p) x = (1 - rad x)^2 * value p x := by
  have e : eval (fun k => (x k : ℂ)) (barrier p) =
      (((1 - rad x)^2 : ℝ) : ℂ) * eval (fun k => (x k : ℂ)) p := by
    simp [barrier, rad]
  unfold value
  rw [e]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

lemma diff (p : Poly) (x : Point) (i : Fin 3) :
    HasDerivAt (fun t : ℂ => eval (fun j => (x j : ℂ) + t * (if j = i then 1 else 0)) p)
      (eval (fun j => (x j : ℂ)) (pderiv i p)) 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using (hasDerivAt_const (0 : ℂ) a)
  | add p q hp hq => simpa using! hp.add hq
  | mul_X p j hp =>
    rw [pderiv_mul]
    have hj := ((hasDerivAt_id' (0 : ℂ)).mul_const (if j = i then (1 : ℂ) else 0)).const_add (x j : ℂ)
    by_cases h : j = i
    · subst j
      simpa [pderiv_mul] using! hp.mul hj
    · simpa [pderiv_mul, pderiv_X_of_ne h, h] using! hp.mul hj

lemma stationary (p : Poly) (x : Point) (h : IsLocalMin (value p) x) (i : Fin 3) :
    value (pderiv i p) x = 0 := by
  let g : ℝ → Point := fun t j => x j + t * (if j = i then 1 else 0)
  have hg : Continuous g := by unfold g; fun_prop
  have hm : IsLocalMin (value p) (g 0) := by simpa [g] using h
  have hd : HasDerivAt (value p ∘ g) (value (pderiv i p) x) (0 : ℝ) := by
    have d := diff p x i
    rw [← Complex.ofReal_zero] at d
    simpa [Function.comp_def, value, g, apply_ite] using d.real_of_complex
  exact hd.deriv.symm.trans (hm.comp_continuous hg.continuousAt).deriv_eq_zero

lemma compactBall : IsCompact {x : Point | rad x ≤ 1} := by
  have hc : Continuous rad := by unfold rad; fun_prop
  apply (isCompact_Icc (a := fun _ : Fin 3 => (-1 : ℝ)) (b := fun _ => 1)).of_isClosed_subset
    (isClosed_le hc continuous_const)
  intro x hx
  change rad x ≤ 1 at hx
  unfold rad at hx
  have hi (i : Fin 3) : x i ^ 2 ≤ 1 := by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  constructor
  · intro i
    change -1 ≤ x i
    nlinarith [hi i]
  · intro i
    change x i ≤ 1
    nlinarith [hi i]

lemma detect (p : Poly) (x : Point) (hx : rad x < 1) (hn : value p x < 0) :
    hasRoot (barrier p) := by
  have hc : Continuous (value (barrier p)) := by
    exact Complex.continuous_re.comp ((MvPolynomial.continuous_eval _).comp
      (show Continuous (fun y : Point => fun j => (y j : ℂ)) by fun_prop))
  obtain ⟨y, hy, hm⟩ := compactBall.exists_isMinOn ⟨x, hx.le⟩ hc.continuousOn
  have hneg : value (barrier p) y < 0 := by
    apply lt_of_le_of_lt (hm (show x ∈ {u | rad u ≤ 1} from hx.le))
    rw [bump]
    exact mul_neg_of_pos_of_neg (pow_pos (sub_pos.mpr hx) _) hn
  have hlt : rad y < 1 := by
    refine lt_of_le_of_ne hy ?_
    intro e
    rw [bump, e] at hneg
    norm_num at hneg
  have hr : Continuous rad := by unfold rad; fun_prop
  have hl := hm.isLocalMin (Filter.mem_of_superset
    ((isOpen_lt hr continuous_const).mem_nhds hlt) (fun u (h : rad u < 1) => h.le))
  refine ⟨y, Real.sqrt (-value (barrier p) y)⁻¹, stationary _ _ hl, ?_⟩
  rw [Real.sq_sqrt (inv_nonneg.mpr (neg_nonneg.mpr hneg.le)), inv_neg, neg_mul, inv_mul_cancel₀ hneg.ne]
  norm_num

lemma toForm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (h : curvePos M) :
    form M ∈ nonnegativeForms := by
  intro x
  by_cases hx : x 2 = 0
  · exact le_of_eq (atInfinity M x hx).symm
  let z := ((x 0 : ℂ) + x 1 * Complex.I) / (x 2 : ℂ)
  rw [chart M x z (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hx)).symm]
  exact mul_nonneg (sq_nonneg _) (h z)

lemma noRoot (p : Poly) (hp : p ∈ nonnegativeForms) : ¬ hasRoot (barrier p) := by
  rintro ⟨x, s, _, he⟩
  rw [bump] at he
  have h := mul_nonneg (sq_nonneg s) (mul_nonneg (sq_nonneg (1 - rad x)) (hp x))
  linarith

lemma fromTest {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (h : ¬ hasRoot (barrier (form M))) : curvePos M := by
  intro z
  change 0 ≤ q M z
  by_contra! hn
  let g : ℝ → Point := fun t => ![t * z.re, t * z.im, t]
  have hc : Continuous (fun t => rad (g t)) := by
    simp [rad, g]
    fun_prop
  have ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), rad (g t) < 1 :=
    (hc.continuousAt (x := 0)).continuousWithinAt.eventually
      (gt_mem_nhds (by simp [rad, g] : rad (g 0) < 1))
  obtain ⟨t, ht, ht'⟩ := (ev.and (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin)).exists
  change 0 < t at ht'
  apply h
  apply detect _ (g t) ht
  have e : ((g t) 0 : ℂ) + (g t) 1 * Complex.I = (g t) 2 * z := by
    simp [g, mul_assoc, ← mul_add]
  rw [chart M (g t) z e]
  exact mul_neg_of_pos_of_neg (pow_pos (pow_pos ht' _) _) hn

end CurveTest
open CurveTest

theorem OMA.solution : type_of% @OMA.S_mo_180758_c2.main := by
  intro n M _
  exact ⟨⟨toForm M, fun h => fromTest M (noRoot _ h)⟩,
    ⟨fun h => noRoot _ (toForm M h), fromTest M⟩⟩

end
