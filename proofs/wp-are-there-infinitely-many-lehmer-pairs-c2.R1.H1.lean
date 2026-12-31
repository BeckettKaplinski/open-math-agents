import OMAReductions.R_wp_are_there_infinitely_many_lehmer_pairs_c2_R1
import Mathlib

-- Credit: @Qwert-ly
-- Preserves upstream credits: @lzvxck (statement), @para1lel (reduction)
-- Source: https://en.wikipedia.org/wiki/Lehmer_pair
-- Credit: @lzvxck (original statement)
-- Credit: @para1lel

/-!
Backlund (1918), Titchmarsh Theorem 9.2, for distinct critical ordinates.
On each unit interval we differentiate the combined Euler–Maclaurin primitive.
The endpoint difference is already a holomorphic expression in the parameter.
A finite sequence of reflected linear factors then gives the disk estimate.
-/

noncomputable section
open Classical Filter Set Metric
open scoped Topology ComplexConjugate
open OMA.S_wp_are_there_infinitely_many_lehmer_pairs_c2

namespace LehmerUnit

private def b₁ (t : ℂ) := t - 1 / 2
private def b₂ (t : ℂ) := t ^ 2 - t + 1 / 6
private def b₃ (t : ℂ) := t ^ 3 - 3 / 2 * t ^ 2 + 1 / 2 * t
private def b₄ (t : ℂ) := t ^ 4 - 2 * t ^ 3 + t ^ 2 - 1 / 30

private lemma b₄_bound {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) : ‖b₄ t‖ ≤ 1 := by
  have he : b₄ t = (((t * (1 - t)) ^ 2 - 1 / 30 : ℝ) : ℂ) := by
    unfold b₄
    push_cast
    ring
  have ht : t * (1 - t) ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg h.1 (sub_nonneg.mpr h.2), by nlinarith [h.1, h.2, sq_nonneg t]⟩
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [sq_nonneg (t * (1 - t)), ht.1, ht.2]

private def prim (a : ℝ) (s : ℂ) (x : ℝ) : ℂ :=
  -((x : ℂ) ^ (-s + 1) / (-s + 1)) +
    b₁ ((x : ℂ) - a) * (x : ℂ) ^ (-s) +
    s / 2 * (b₂ ((x : ℂ) - a) * (x : ℂ) ^ (-s - 1)) +
    s * (s + 1) / 6 * (b₃ ((x : ℂ) - a) * (x : ℂ) ^ (-s - 2)) +
    s * (s + 1) * (s + 2) / 24 * (b₄ ((x : ℂ) - a) * (x : ℂ) ^ (-s - 3))

private def remDeriv (a : ℝ) (s : ℂ) (x : ℝ) : ℂ :=
  -(s * (s + 1) * (s + 2) * (s + 3) / 24) *
    b₄ ((x : ℂ) - a) * (x : ℂ) ^ (-s - 4)

private lemma prim_deriv (a : ℝ) {s : ℂ} (hs : s.im ≠ 0) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (prim a s) (remDeriv a s x) x := by
  have dt : HasDerivAt (fun y : ℝ => ((y : ℂ) - a)) 1 x := by
    simpa using (hasDerivAt_id' x).ofReal_comp.sub_const (a : ℂ)
  have d₁ : HasDerivAt (fun y : ℝ => b₁ ((y : ℂ) - a)) 1 x := dt.sub_const (1 / 2)
  have d₂ : HasDerivAt (fun y : ℝ => b₂ ((y : ℂ) - a)) (2 * b₁ ((x : ℂ) - a)) x := by
    refine (((dt.pow 2).sub dt).add_const (1 / 6)).congr_deriv ?_
    norm_num [b₁] <;> ring
  have d₃ : HasDerivAt (fun y : ℝ => b₃ ((y : ℂ) - a)) (3 * b₂ ((x : ℂ) - a)) x := by
    refine (((dt.pow 3).sub ((dt.pow 2).const_mul (3 / 2))).add
      (dt.const_mul (1 / 2))).congr_deriv ?_
    norm_num [b₂] <;> ring
  have d₄ : HasDerivAt (fun y : ℝ => b₄ ((y : ℂ) - a)) (4 * b₃ ((x : ℂ) - a)) x := by
    refine ((((dt.pow 4).sub ((dt.pow 3).const_mul 2)).add (dt.pow 2)).sub_const
      (1 / 30)).congr_deriv ?_
    norm_num [b₃] <;> ring
  have h₀ := hasDerivAt_ofReal_cpow_const' hx.ne' (r := -s)
    (by intro h; apply hs; simpa using congrArg Complex.im h)
  have h₁ := hasDerivAt_ofReal_cpow_const hx.ne' (r := -s)
    (by intro h; apply hs; simpa using congrArg Complex.im h)
  have h₂ := hasDerivAt_ofReal_cpow_const hx.ne' (r := -s - 1)
    (by intro h; apply hs; simpa using congrArg Complex.im h)
  have h₃ := hasDerivAt_ofReal_cpow_const hx.ne' (r := -s - 2)
    (by intro h; apply hs; simpa using congrArg Complex.im h)
  have h₄ := hasDerivAt_ofReal_cpow_const hx.ne' (r := -s - 3)
    (by intro h; apply hs; simpa using congrArg Complex.im h)
  have D := (((h₀.neg.add (d₁.mul h₁)).add ((d₂.mul h₂).const_mul (s / 2))).add
    ((d₃.mul h₃).const_mul (s * (s + 1) / 6))).add
    ((d₄.mul h₄).const_mul (s * (s + 1) * (s + 2) / 24))
  refine D.congr_deriv ?_
  unfold remDeriv
  rw [show -s - 1 - 1 = -s - 2 by ring, show -s - 2 - 1 = -s - 3 by ring,
    show -s - 3 - 1 = -s - 4 by ring]
  ring

private def base (n : ℕ) : ℝ := n + 1

private lemma base_pos (n : ℕ) : 0 < base n := by unfold base; positivity
private lemma base_succ (n : ℕ) : base (n + 1) = base n + 1 := by simp [base]

private def term (n : ℕ) (s : ℂ) : ℂ := (base n : ℂ) ^ (-s)

private def tail (n : ℕ) (s : ℂ) : ℂ :=
  -((base n : ℂ) ^ (-s + 1) / (-s + 1)) +
    1 / 2 * term n s + s / 12 * (base n : ℂ) ^ (-s - 1) -
    s * (s + 1) * (s + 2) / 720 * (base n : ℂ) ^ (-s - 3)

private def err (n : ℕ) (s : ℂ) : ℂ := term n s + (tail (n + 1) s - tail n s)

private lemma err_eq (n : ℕ) (s : ℂ) :
    err n s = prim (base n) s (base n + 1) - prim (base n) s (base n) := by
  unfold err tail term prim
  rw [base_succ, Complex.ofReal_add, Complex.ofReal_one, add_sub_cancel_left, sub_self]
  norm_num [b₁, b₂, b₃, b₄] <;> ring

private lemma prod_bound (s : ℂ) :
    ‖s * (s + 1) * (s + 2) * (s + 3)‖ ≤ (‖s‖ + 4) ^ 4 := by
  have h₁ : ‖s + 1‖ ≤ ‖s‖ + 4 := (norm_add_le _ _).trans (add_le_add le_rfl (by norm_num))
  have h₂ : ‖s + 2‖ ≤ ‖s‖ + 4 := (norm_add_le _ _).trans (add_le_add le_rfl (by norm_num))
  have h₃ : ‖s + 3‖ ≤ ‖s‖ + 4 := (norm_add_le _ _).trans (add_le_add le_rfl (by norm_num))
  simp only [norm_mul]
  rw [show (‖s‖ + 4) ^ 4 = (‖s‖ + 4) * (‖s‖ + 4) * (‖s‖ + 4) * (‖s‖ + 4) by ring]
  gcongr <;> linarith

private lemma err_bound (n : ℕ) {s : ℂ} (hs : s.im ≠ 0) {p : ℝ}
    (hp : -s.re - 4 ≤ p) (hp' : p ≤ 0) :
    ‖err n s‖ ≤ (‖s‖ + 4) ^ 4 / 24 * (base n) ^ p := by
  have ha := base_pos n
  have hd : ∀ x ∈ Icc (base n) (base n + 1),
      HasDerivWithinAt (prim (base n) s) (remDeriv (base n) s x)
        (Icc (base n) (base n + 1)) x :=
    fun x hx => (prim_deriv _ hs (ha.trans_le hx.1)).hasDerivWithinAt
  have hb : ∀ x ∈ Ico (base n) (base n + 1),
      ‖remDeriv (base n) s x‖ ≤ (‖s‖ + 4) ^ 4 / 24 * (base n) ^ p := by
    intro x hx
    have hx' := ha.trans_le hx.1
    have hb₄ : ‖b₄ ((x : ℂ) - base n)‖ ≤ 1 := by
      rw [← Complex.ofReal_sub]
      exact b₄_bound ⟨sub_nonneg.mpr hx.1, by linarith [hx.2]⟩
    have hpw : ‖(x : ℂ) ^ (-s - 4)‖ ≤ (base n) ^ p := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx']
      exact (Real.rpow_le_rpow_of_exponent_le
        (show 1 ≤ x by have := hx.1; unfold base at this; linarith [Nat.cast_nonneg (α := ℝ) n])
        (show (-s - 4).re ≤ p by simpa using hp)).trans
          (Real.rpow_le_rpow_of_nonpos ha hx.1 hp')
    unfold remDeriv
    rw [norm_mul, norm_mul, norm_neg, norm_div, Complex.norm_ofNat]
    calc
      _ ≤ (‖s‖ + 4) ^ 4 / 24 * 1 * (base n) ^ p := by
        have hprod := prod_bound s
        gcongr
      _ = _ := by rw [mul_one]
  rw [err_eq]
  simpa only [add_sub_cancel_left, mul_one] using
    norm_image_sub_le_of_norm_deriv_le_segment' hd hb (base n + 1)
      (right_mem_Icc.mpr (by linarith))

private lemma majorant : Summable (fun n : ℕ => (base n) ^ (-(3 / 2 : ℝ))) := by
  have h := Real.summable_nat_rpow.mpr (show -(3 / 2 : ℝ) < -1 by norm_num)
  simpa [base] using (summable_nat_add_iff 1).mpr h

private lemma err_summable {s : ℂ} (hs : s.im ≠ 0) (hr : -(5 / 2 : ℝ) < s.re) :
    Summable (fun n => err n s) :=
  (majorant.mul_left ((‖s‖ + 4) ^ 4 / 24)).of_norm_bounded
    (fun n => err_bound n hs (p := -(3 / 2 : ℝ)) (by linarith) (by norm_num))

private lemma term_sum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n => term n s) (riemannZeta s) := by
  have h := (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  simpa [term, base, Complex.cpow_neg, one_div] using h.hasSum

private lemma tail_limit {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun n => tail n s) atTop (𝓝 0) := by
  have hm : Tendsto base atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  have h (w : ℂ) (hw : w.re < 0) :
      Tendsto (fun n => (base n : ℂ) ^ w) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [Complex.norm_cpow_eq_rpow_re_of_pos (base_pos _)]
    simpa only [Function.comp_def, neg_neg] using
      (tendsto_rpow_neg_atTop (neg_pos.mpr hw)).comp hm
  have h₀ := h (-s + 1) (by simp <;> linarith)
  have h₁ := h (-s) (by simp <;> linarith)
  have h₂ := h (-s - 1) (by simp <;> linarith)
  have h₃ := h (-s - 3) (by simp <;> linarith)
  simpa only [tail, term, zero_div, neg_zero, mul_zero, add_zero, sub_zero] using
    ((((h₀.div_const (-s + 1)).neg.add (h₁.const_mul (1 / 2))).add
      (h₂.const_mul (s / 12))).sub (h₃.const_mul (s * (s + 1) * (s + 2) / 720)))

private def expansion (s : ℂ) : ℂ := tail 0 s + ∑' n, err n s

private lemma expansion_right {s : ℂ} (hs : s.im ≠ 0) (hr : 1 < s.re) :
    riemannZeta s = expansion s := by
  have h := (err_summable hs (by linarith)).hasSum.tendsto_sum_nat
  have e (N : ℕ) : ∑ n ∈ Finset.range N, err n s =
      (∑ n ∈ Finset.range N, term n s) + (tail N s - tail 0 s) := by
    unfold err
    rw [Finset.sum_add_distrib, Finset.sum_range_sub (fun n => tail n s)]
  simp_rw [e] at h
  have he := tendsto_nhds_unique h
    ((term_sum hr).tendsto_sum_nat.add ((tail_limit hr).sub_const (tail 0 s)))
  unfold expansion
  rw [he]
  ring

private lemma tail_diff (n : ℕ) {s : ℂ} (hs : s.im ≠ 0) :
    DifferentiableAt ℂ (tail n) s := by
  have h : -s + 1 ≠ 0 := by intro e; apply hs; simpa using congrArg Complex.im e
  have hn : (base n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (base_pos n).ne'
  unfold tail term
  fun_prop (disch := first | exact h | exact Or.inl hn | exact hn)

private lemma err_diff (n : ℕ) {s : ℂ} (hs : s.im ≠ 0) :
    DifferentiableAt ℂ (err n) s := by
  have hn : (base n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (base_pos n).ne'
  have ht : DifferentiableAt ℂ (term n) s := by
    unfold term
    exact (differentiableAt_id.neg).const_cpow (Or.inl hn)
  exact ht.add ((tail_diff (n + 1) hs).sub (tail_diff n hs))

-- Work on a bounded convex region on the same side of the real axis as s.
private lemma expansion_eq {s : ℂ} (hs : s.im ≠ 0) (hr : -(5 / 2 : ℝ) < s.re) :
    riemannZeta s = expansion s := by
  let w : ℂ := 2 + (s.im : ℂ) * Complex.I
  let R := ‖s‖ + ‖w‖ + 1
  let U : Set ℂ := ({z : ℂ | -(5 / 2 : ℝ) < z.re} ∩
    {z : ℂ | 0 < z.im * s.im}) ∩ ball (0 : ℂ) R
  have ho : IsOpen U :=
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const (Complex.continuous_im.mul continuous_const))).inter
        isOpen_ball
  have hc : Convex ℝ U := by
    have h₁ : IsLinearMap ℝ (fun z : ℂ => z.re) :=
      ⟨fun _ _ => rfl, fun c z => Complex.smul_re c z⟩
    have h₂ : IsLinearMap ℝ (fun z : ℂ => z.im * s.im) :=
      ⟨by intros; simp [add_mul], by intros; simp [Complex.smul_im, smul_eq_mul, mul_assoc]⟩
    exact ((convex_halfSpace_gt h₁ _).inter (convex_halfSpace_gt h₂ _)).inter
      (convex_ball _ _)
  have hpos : 0 < s.im * s.im := mul_self_pos.mpr hs
  have hsu : s ∈ U :=
    ⟨⟨hr, hpos⟩, by rw [mem_ball, dist_zero_right]; unfold R; linarith [norm_nonneg w]⟩
  have hw : 1 < w.re := by norm_num [w]
  have hwu : w ∈ U :=
    ⟨⟨by change -(5 / 2 : ℝ) < w.re; linarith, by simpa [w] using hpos⟩,
      by rw [mem_ball, dist_zero_right]; unfold R; linarith [norm_nonneg s]⟩
  have hn (z : ℂ) (hz : z ∈ U) : z.im ≠ 0 := by
    intro h
    have hh : 0 < z.im * s.im := hz.1.2
    simp [h] at hh
  have hzeta : DifferentiableOn ℂ riemannZeta U := by
    intro z hz
    refine (differentiableAt_riemannZeta ?_).differentiableWithinAt
    intro he
    exact hn z hz (by simp [he])
  have hd : DifferentiableOn ℂ expansion U := by
    have ht : DifferentiableOn ℂ (tail 0) U :=
      fun z hz => (tail_diff 0 (hn z hz)).differentiableWithinAt
    refine ht.add (Complex.differentiableOn_tsum_of_summable_norm (F := err)
      (majorant.mul_left ((R + 4) ^ 4 / 24))
      (fun n z hz => (err_diff n (hn z hz)).differentiableWithinAt) ho ?_)
    intro n z hz
    have hzr : -(5 / 2 : ℝ) < z.re := hz.1.1
    have hzn : ‖z‖ < R := by simpa using (show z ∈ ball (0 : ℂ) R from hz.2)
    refine (err_bound n (hn z hz) (p := -(3 / 2 : ℝ)) (by linarith) (by norm_num)).trans ?_
    have ha := base_pos n
    gcongr <;> linarith
  refine (hzeta.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    (hd.analyticOnNhd ho) hc.isPreconnected hwu ?_ hsu
  filter_upwards [ho.mem_nhds hwu,
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw] with z hz hzr
  exact expansion_right (hn z hz) hzr

-- A common majorant for the central Dirichlet series and the fourth-order error.
private def weight (n : ℕ) : ℝ := 1 / (base n) ^ 2

private lemma weight_sum : Summable weight := by
  have h := Real.summable_one_div_nat_pow.mpr (show 1 < (2 : ℕ) by norm_num)
  exact ((summable_nat_add_iff 1).mpr h).congr fun n => by simp [weight, base]

private lemma weight_tail : (∑' n : ℕ, weight (n + 1)) ≤ 3 / 4 := by
  have h (N : ℕ) : (∑ n ∈ Finset.range (N + 1), weight (n + 1)) ≤
      3 / 4 - 1 / base (N + 1) := by
    induction N with
    | zero => norm_num [weight, base]
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hb := base_pos (N + 1)
      have hstep : weight (N + 1 + 1) ≤ 1 / base (N + 1) - 1 / base (N + 1 + 1) := by
        unfold weight
        rw [base_succ (N + 1)]
        field_simp
        <;> nlinarith
      change (∑ n ∈ Finset.range (N + 1), weight (n + 1)) + weight (N + 1 + 1) ≤
        3 / 4 - 1 / base (N + 1 + 1)
      linarith
  apply le_of_tendsto ((summable_nat_add_iff 1).mpr weight_sum).hasSum.tendsto_sum_nat
  filter_upwards with N
  cases N with
  | zero => norm_num
  | succ N => exact (h N).trans (sub_le_self _ (one_div_nonneg.mpr (base_pos _).le))

private lemma weight_bound : (∑' n, weight n) ≤ 2 := by
  rw [weight_sum.tsum_eq_zero_add, show weight 0 = 1 by norm_num [weight, base]]
  linarith [weight_tail]

private lemma central {s : ℂ} (hs : s.re = 2) : 1 / 4 ≤ ‖riemannZeta s‖ := by
  have ht := term_sum (show 1 < s.re by linarith)
  have hb : ‖∑' n : ℕ, term (n + 1) s‖ ≤ 3 / 4 := by
    refine le_trans (tsum_of_norm_bounded
      ((summable_nat_add_iff 1).mpr weight_sum).hasSum ?_) weight_tail
    intro n
    apply le_of_eq
    unfold term weight
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (base_pos _), Complex.neg_re, hs,
      Real.rpow_neg (base_pos _).le, Real.rpow_two, one_div]
  rw [← ht.tsum_eq, ht.summable.tsum_eq_zero_add, show term 0 s = 1 by simp [term, base]]
  have h := norm_sub_le (1 + ∑' n : ℕ, term (n + 1) s) (∑' n : ℕ, term (n + 1) s)
  rw [add_sub_cancel_right, norm_one] at h
  linarith

private lemma growth {s : ℂ} (hs : s.im ≠ 0) (hr : -2 ≤ s.re) (hd : 1 ≤ ‖s - 1‖) :
    ‖riemannZeta s‖ ≤ 4 * (‖s‖ + 4) ^ 4 := by
  have he : ‖∑' n, err n s‖ ≤ (‖s‖ + 4) ^ 4 / 24 * 2 := by
    refine le_trans (tsum_of_norm_bounded
      (weight_sum.hasSum.mul_left ((‖s‖ + 4) ^ 4 / 24)) ?_)
      (mul_le_mul_of_nonneg_left weight_bound (by positivity))
    intro n
    have h := err_bound n hs (p := (-2 : ℝ)) (by linarith) (by norm_num)
    rw [Real.rpow_neg (base_pos _).le, Real.rpow_two] at h
    simpa only [weight, one_div] using h
  have h₀ : ‖-((1 : ℂ) / (-s + 1))‖ ≤ 1 := by
    rw [norm_neg, norm_div, norm_one, show -s + 1 = -(s - 1) by ring, norm_neg]
    exact (div_le_iff₀ (by linarith : 0 < ‖s - 1‖)).mpr (by linarith)
  have h₁ : ‖s + 1‖ ≤ ‖s‖ + 1 := by simpa using norm_add_le s 1
  have h₂ : ‖s + 2‖ ≤ ‖s‖ + 2 := by simpa using norm_add_le s 2
  have ht : ‖tail 0 s‖ ≤ 1 + 1 / 2 + ‖s‖ / 12 + ‖s‖ * (‖s‖ + 1) * (‖s‖ + 2) / 720 := by
    simp only [tail, term, base, Nat.cast_zero, zero_add, Complex.ofReal_one,
      Complex.one_cpow, mul_one]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add h₀ ?_)) ?_)) ?_)
    · simp [norm_div]
    · simp [norm_div]
    · simp only [norm_div, norm_mul, Complex.norm_ofNat]
      gcongr
  rw [expansion_eq hs (by linarith), expansion]
  refine (norm_add_le _ _).trans ((add_le_add ht he).trans ?_)
  have h := norm_nonneg s
  ring_nf
  linarith only [h, sq_nonneg ‖s‖, pow_nonneg h 3, pow_nonneg h 4]

-- Each removal preserves the boundary norm, even if the zero is multiple.
private lemma zero_count_disk_bound {r R M : ℝ} (hr : 0 < r) (hR : r < R)
    (Z : Finset ℂ) (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (closedBall 0 R))
    (hb : ∀ z : ℂ, ‖z‖ = R → ‖f z‖ ≤ M)
    (hz : ∀ w ∈ Z, f w = 0 ∧ ‖w‖ ≤ r) :
    (R / r) ^ Z.card * ‖f 0‖ ≤ M := by
  have hp := hr.trans hR
  induction Z using Finset.induction_on generalizing f with
  | empty =>
    rw [Finset.card_empty, pow_zero, one_mul]
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_closedBall
      (isClosed_closedBall.diffContOnCl_iff.mpr hf) ?_
      (subset_closure (mem_closedBall_self hp.le))
    intro z hz'
    rw [frontier_closedBall _ hp.ne', mem_sphere, dist_zero_right] at hz'
    exact hb z hz'
  | @insert w Z hw ih =>
    obtain ⟨hw₀, hw₁⟩ := hz w (Finset.mem_insert_self _ _)
    let g : ℂ → ℂ := fun z => ((R : ℂ) ^ 2 - conj w * z) / R * dslope f w z
    have hds (z : ℂ) : (z - w) * dslope f w z = f z :=
      sub_smul_dslope_of_zero hw₀ z
    have hg : DifferentiableOn ℂ g (closedBall 0 R) := by
      have hw' : w ∈ ball (0 : ℂ) R := by
        rw [mem_ball, dist_zero_right]
        exact hw₁.trans_lt hR
      have hd := (Complex.differentiableOn_dslope (closedBall_mem_nhds_of_mem hw')).mpr hf
      have hne := Complex.ofReal_ne_zero.mpr hp.ne'
      have hfac : DifferentiableOn ℂ (fun z : ℂ => ((R : ℂ) ^ 2 - conj w * z) / R)
          (closedBall 0 R) := by fun_prop (disch := intros; exact hne)
      exact hfac.mul hd
    have hgb (z : ℂ) (hz' : ‖z‖ = R) : ‖g z‖ ≤ M := by
      have he : (R : ℂ) ^ 2 - conj w * z = conj (z - w) * z := by
        rw [← hz', ← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_eq_conj_mul_self,
          map_sub, sub_mul]
      refine le_trans (le_of_eq ?_) (hb z hz')
      change ‖((R : ℂ) ^ 2 - conj w * z) / R * dslope f w z‖ = ‖f z‖
      rw [he, ← hds z, norm_mul, norm_div, norm_mul, Complex.norm_conj, hz',
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, mul_div_cancel_right₀ _ hp.ne',
        norm_mul]
    have hgz (z : ℂ) (hz' : z ∈ Z) : g z = 0 ∧ ‖z‖ ≤ r := by
      obtain ⟨h₀, h₁⟩ := hz z (Finset.mem_insert_of_mem hz')
      have hne : z ≠ w := by rintro rfl; exact hw hz'
      have he := (mul_eq_zero.mp ((hds z).trans h₀)).resolve_left (sub_ne_zero.mpr hne)
      exact ⟨by simp [g, he], h₁⟩
    have hgc : R / r * ‖f 0‖ ≤ ‖g 0‖ := by
      rw [← hds 0, zero_sub, norm_mul, norm_neg]
      have he : ‖g 0‖ = R * ‖dslope f w 0‖ := by
        simp only [g, mul_zero, sub_zero, norm_mul, norm_div, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hp, sq, mul_div_cancel_right₀ _ hp.ne']
      rw [he, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hw₁ (div_nonneg hp.le hr.le)).trans_eq
          (div_mul_cancel₀ R hr.ne')) (norm_nonneg _)
    rw [Finset.card_insert_of_notMem hw, pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hgc (by positivity : 0 ≤ (R / r) ^ Z.card)).trans
      (ih g hg hgb hgz)

-- The corresponding lemma in the reduction is private.
private lemma local_finite (a b : ℝ) :
    (criticalOrdinates ∩ Icc a b).Finite := by
  let φ : ℝ → ℂ := fun t => 1 / 2 + (t : ℂ) * Complex.I
  have hc : Continuous φ :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hi : Function.Injective φ := by
    intro t v h
    simpa [φ] using congrArg Complex.im h
  have hf := (isCompact_Icc.image hc : IsCompact (φ '' Icc a b)).inter_riemannZetaZeros_finite
  exact (hf.preimage hi.injOn).subset fun t ht => ⟨⟨t, ht.2, rfl⟩, ht.1⟩

private lemma large_height (u : ℝ) (hu : 10 ≤ |u|) :
    (2 : ℝ) ^ (criticalOrdinates ∩ Icc u (u + 1)).ncard ≤ 16 * (|u| + 10) ^ 4 := by
  let c : ℂ := 2 + (u : ℂ) * Complex.I
  let f : ℂ → ℂ := fun z => riemannZeta (c + z)
  have hc : c.re = 2 := by simp [c]
  have hci : c.im = u := by simp [c]
  have him (z : ℂ) (hz : ‖z‖ ≤ 4) : 6 ≤ |(c + z).im| := by
    have h := abs_add_le (u + z.im) (-z.im)
    rw [add_neg_cancel_right, abs_neg] at h
    rw [Complex.add_im, hci]
    linarith [Complex.abs_im_le_norm z]
  have hf : DifferentiableOn ℂ f (closedBall 0 4) := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    have hne : c + z ≠ 1 := by
      intro h
      have := him z hz
      norm_num [h] at this
    have htr : DifferentiableAt ℂ (fun w : ℂ => c + w) z := by fun_prop
    exact ((differentiableAt_riemannZeta hne).comp z htr).differentiableWithinAt
  have hb (z : ℂ) (hz : ‖z‖ = 4) : ‖f z‖ ≤ 4 * (|u| + 10) ^ 4 := by
    have hi := him z hz.le
    have hne : (c + z).im ≠ 0 := by intro h; norm_num [h] at hi
    have hr : -2 ≤ (c + z).re := by
      rw [Complex.add_re, hc]
      linarith [(abs_le.mp (Complex.abs_re_le_norm z)).1]
    have hd : 1 ≤ ‖c + z - 1‖ := by
      refine le_trans ?_ (Complex.abs_im_le_norm _)
      rw [Complex.sub_im, Complex.one_im, sub_zero]
      linarith
    have hcn := Complex.norm_le_abs_re_add_abs_im c
    rw [hc, hci, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hcn
    refine (growth hne hr hd).trans ?_
    gcongr 4 * ?_ ^ 4
    linarith [norm_add_le c z]
  let W : ℝ → ℂ := fun t => -3 / 2 + ((t - u : ℝ) : ℂ) * Complex.I
  have hinj : Function.Injective W := by
    intro x y h
    simpa [W] using congrArg Complex.im h
  let S := (local_finite u (u + 1)).toFinset
  have hz (z : ℂ) (hz : z ∈ S.image W) : f z = 0 ∧ ‖z‖ ≤ 2 := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
    have ht' : t ∈ criticalOrdinates ∩ Icc u (u + 1) :=
      (local_finite u (u + 1)).mem_toFinset.mp ht
    constructor
    · have he : c + W t = 1 / 2 + (t : ℂ) * Complex.I := by
        unfold c W
        rw [Complex.ofReal_sub]
        ring
      change riemannZeta (c + W t) = 0
      rw [he]
      exact ht'.1
    · have hsq : ‖W t‖ ^ 2 ≤ 4 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hx : (W t).re = -3 / 2 := by simp [W]
        have hy : (W t).im = t - u := by simp [W]
        rw [hx, hy]
        nlinarith [ht'.2.1, ht'.2.2]
      nlinarith [norm_nonneg (W t)]
  have h := zero_count_disk_bound (r := 2) (by norm_num) (by norm_num : (2 : ℝ) < 4)
    (S.image W) f hf hb hz
  have h₀ : 1 / 4 ≤ ‖f 0‖ := by simpa [f] using central hc
  rw [Finset.card_image_of_injective S hinj, show (4 : ℝ) / 2 = 2 by norm_num] at h
  rw [ncard_eq_toFinset_card _ (local_finite u (u + 1))]
  change (2 : ℝ) ^ S.card ≤ 16 * (|u| + 10) ^ 4
  linarith only [(mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ (2 : ℝ) ^ S.card)).trans h]

private lemma log_count (u : ℝ) (hu : 10 ≤ |u|) :
    ((criticalOrdinates ∩ Icc u (u + 1)).ncard : ℝ) ≤
      12 / Real.log 2 * Real.log (|u| + 2) := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := Real.log_le_log (by positivity) (large_height u hu)
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow] at h
  have h₁ := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
    (show 2 ≤ |u| + 2 by linarith)
  have h₂ := Real.log_le_log (by positivity : 0 < |u| + 10)
    (show |u| + 10 ≤ (|u| + 2) ^ 2 by nlinarith)
  rw [Real.log_pow] at h₂
  rw [div_mul_eq_mul_div₀, le_div_iff₀ hp]
  norm_num at h h₂
  linarith

private lemma unit_bound : OMA.R_wp_are_there_infinitely_many_lehmer_pairs_c2_R1.H1 := by
  let N : ℝ := (criticalOrdinates ∩ Icc (-10) 11).ncard
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨max (12 / Real.log 2) (N / Real.log 2), lt_max_of_lt_left (by positivity), ?_⟩
  intro u
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
    (show 2 ≤ |u| + 2 by linarith [abs_nonneg u])
  rcases le_or_gt 10 |u| with hu | hu
  · exact (log_count u hu).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hp.le.trans hlog))
  have hsub : criticalOrdinates ∩ Icc u (u + 1) ⊆ criticalOrdinates ∩ Icc (-10) 11 := by
    obtain ⟨hl, hr⟩ := abs_lt.mp hu
    exact fun t ht => ⟨ht.1, by linarith [ht.2.1], by linarith [ht.2.2]⟩
  calc
    _ ≤ N := Nat.cast_le.mpr (ncard_le_ncard hsub (local_finite _ _))
    _ = N / Real.log 2 * Real.log 2 := (div_mul_cancel₀ _ hp.ne').symm
    _ ≤ _ := mul_le_mul (le_max_right _ _) hlog hp.le
      (le_trans (by positivity : 0 ≤ 12 / Real.log 2) (le_max_left _ _))

end LehmerUnit
end

theorem OMA.solution : OMA.R_wp_are_there_infinitely_many_lehmer_pairs_c2_R1.H1 := by
  exact LehmerUnit.unit_bound
