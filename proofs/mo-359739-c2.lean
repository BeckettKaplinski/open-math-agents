import OMAStatements.S_mo_359739_c2

open Filter Topology Complex OMA.S_mo_359739_c2

namespace InverseOrbit

private lemma high (c : ℝ) (n k : ℕ) :
    (n : ℝ) + 4 ≤ (approx c n (k + 1)).im := by
  rw [approx, add_im, mul_im]
  have h := neg_pi_lt_log_im (approx c (n + 1) k + c)
  simp only [natCast_re, natCast_im, I_im, mul_one, mul_re, mul_im,
    ofReal_re, ofReal_im, re_ofNat, im_ofNat, zero_mul, mul_zero, sub_zero, add_zero]
  push_cast
  nlinarith [Real.pi_gt_three, Nat.cast_nonneg (α := ℝ) n]

private lemma safe (c : ℝ) (n k : ℕ) : 4 ≤ (approx c n k + c).im := by
  rw [add_im, ofReal_im, add_zero]
  cases k with
  | zero => norm_num [approx]
  | succ k => linarith [high c n k, Nat.cast_nonneg (α := ℝ) n]

-- The principal logarithm contracts uniformly throughout this half-plane.
private lemma shrink {x y : ℂ} (hx : 4 ≤ x.im) (hy : 4 ≤ y.im) :
    ‖log x - log y‖ ≤ (1 / 4 : ℝ) * ‖x - y‖ := by
  have hs : Convex ℝ {z : ℂ | 4 ≤ z.im} := convex_halfSpace_ge imLm.isLinear 4
  have slit : ∀ z : ℂ, 4 ≤ z.im → z ∈ slitPlane :=
    fun z hz => mem_slitPlane_iff.mpr (.inr (by linarith))
  refine hs.norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hasDerivAt_log (slit z hz)).differentiableAt) ?_ hy hx
  intro z hz
  rw [deriv_log (slit z hz), norm_inv, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (le_trans hz (im_le_norm z))

private noncomputable def budget (c : ℝ) (n : ℕ) : ℝ :=
  ‖4 * I - log (4 * I + c)‖ + ((n : ℝ) + 2) * ‖2 * (Real.pi : ℂ) * I‖

private lemma step (c : ℝ) (n k : ℕ) :
    dist (approx c n k) (approx c n (k + 1)) ≤ budget c n * (1 / 2 : ℝ) ^ k := by
  rw [dist_eq_norm]
  induction k generalizing n with
  | zero =>
    simp only [approx, pow_zero, mul_one, budget]
    rw [← sub_sub]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_natCast]
    push_cast
    exact le_rfl
  | succ k ih =>
    simp only [approx, add_sub_add_right_eq_sub]
    have h := shrink (safe c (n + 1) k) (safe c (n + 1) (k + 1))
    rw [add_sub_add_right_eq_sub] at h
    refine h.trans ((mul_le_mul_of_nonneg_left (ih (n + 1)) (by norm_num : (0:ℝ) ≤ 1/4)).trans ?_)
    have hb : budget c (n + 1) ≤ 2 * budget c n := by
      unfold budget
      push_cast
      nlinarith [norm_nonneg (4 * I - log (4 * I + c)),
        norm_nonneg (2 * (Real.pi : ℂ) * I),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (norm_nonneg (2 * (Real.pi : ℂ) * I))]
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ) ≤ (1/2 : ℝ)^k)]

private noncomputable def orbit (c : ℝ) (n : ℕ) := limUnder atTop (approx c n)

private lemma converges (c : ℝ) (n : ℕ) :
    Tendsto (approx c n) atTop (𝓝 (orbit c n)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1/2) (budget c n) (by norm_num) (step c n)))

private lemma forward (c : ℝ) (n : ℕ) :
    exp (orbit c n) - c = orbit c (n + 1) := by
  have h := (tendsto_add_atTop_iff_nat 1).mpr (converges c n)
  refine tendsto_nhds_unique (((continuous_exp.tendsto _).comp h).sub_const (c : ℂ))
    ((converges c (n + 1)).congr' (Eventually.of_forall fun k => ?_))
  change approx c (n + 1) k = exp (approx c n (k + 1)) - c
  have hn : approx c (n + 1) k + c ≠ 0 := by
    intro he
    have hi := safe c (n + 1) k
    rw [he, zero_im] at hi
    norm_num at hi
  rw [approx, exp_periodic.nat_mul (n + 2), exp_log hn, add_sub_cancel_right]

end InverseOrbit

open InverseOrbit

theorem OMA.solution : type_of% @OMA.S_mo_359739_c2.main := by
  intro c
  refine ⟨converges c 0, tendsto_atTop_mono ?_ tendsto_natCast_atTop_atTop⟩
  intro n
  have he : (fun z : ℂ => exp z - c)^[n] (point c) = orbit c n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih]; exact forward c n
  rw [he]
  have h := (tendsto_add_atTop_iff_nat 1).mpr (converges c n)
  have hi : (n : ℝ) + 4 ≤ (orbit c n).im :=
    ge_of_tendsto ((continuous_im.tendsto _).comp h) (Eventually.of_forall (high c n))
  exact le_trans (by linarith : (n : ℝ) ≤ (orbit c n).im) (le_abs_self _)
