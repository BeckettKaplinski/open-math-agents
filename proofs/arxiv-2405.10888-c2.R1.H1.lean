import OMAReductions.R_arxiv_2405_10888_c2_R1

-- Credit: @Qwert-ly
-- Reduction arxiv-2405.10888-c2.R1 of The fourth moment of the Hurwitz zeta function
-- Credit: @para1lel
-- Source: Winston Heap and Anurag Sahay, *The fourth moment of the Hurwitz zeta function*,
-- https://arxiv.org/abs/2405.10888v1, abstract and Conjecture 2.

open Filter MeasureTheory Finset
open scoped Topology ComplexConjugate

noncomputable section
namespace HurwitzMean

def step (x : ℝ) := Real.log (x + 1) - Real.log x

lemma step_bounds {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) ≤ step x ∧ step x ≤ 1 / x := by
  have hp : 0 < (x + 1) / x := by positivity
  rw [step, ← Real.log_div (by positivity) hx.ne']
  constructor
  · refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hp)
    rw [inv_div]
    exact le_of_eq (by field_simp; ring)
  · apply (Real.log_le_sub_one_of_pos hp).trans
    exact le_of_eq (by field_simp; ring)

lemma step_err {x : ℝ} (hx : 0 < x) :
    |1 / x - step x| ≤ 1 / x ^ 2 ∧ |step (x + 1) - step x| ≤ 2 / x ^ 2 := by
  obtain ⟨h₁,h₂⟩ := step_bounds hx
  obtain ⟨h₃,h₄⟩ := step_bounds (x := x + 1) (by positivity)
  rw [abs_of_nonneg (sub_nonneg.mpr h₂), abs_of_nonpos (sub_nonpos.mpr (h₄.trans h₁))]
  constructor
  · refine (sub_le_sub_left h₁ _).trans ?_
    field_simp
    linarith
  · rw [neg_sub]
    refine (sub_le_sub h₂ h₃).trans ?_
    field_simp
    linarith

-- The analytic germ b(w) = w / (exp w - 1) regularizes a discrete primitive.
def b (w : ℂ) := (dslope Complex.exp 0 w)⁻¹

structure Germ where
  r : ℝ
  L : ℝ
  hr : 0 < r
  hL : 0 ≤ L
  diff : ∀ w : ℂ, ‖w‖ < r → DifferentiableAt ℂ b w
  bd : ∀ w : ℂ, ‖w‖ < r → ‖b w‖ ≤ 2
  eq : ∀ w : ℂ, ‖w‖ < r → (Complex.exp w - 1) * b w = w
  lip : ∀ u v : ℂ, ‖u‖ < r → ‖v‖ < r → ‖b u - b v‖ ≤ L * ‖u - v‖

lemma germ_exists : Nonempty Germ := by
  have hd : Differentiable ℂ (dslope Complex.exp 0) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope (univ_mem : Set.univ ∈ 𝓝 (0 : ℂ))).2
      Complex.differentiable_exp.differentiableOn)
  have h0 : dslope Complex.exp 0 0 = 1 := by
    rw [dslope_same, Complex.deriv_exp, Complex.exp_zero]
  have hn : dslope Complex.exp 0 0 ≠ 0 := by rw [h0]; exact one_ne_zero
  have hc : ContDiffAt ℂ 1 b 0 := hd.contDiff.contDiffAt.inv hn
  obtain ⟨L,U,hU,hLip⟩ := hc.exists_lipschitzOnWith
  have he : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ U ∧ dslope Complex.exp 0 w ≠ 0 ∧ ‖b w‖ < 2 :=
    (show ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ U from hU).and (((hd 0).continuousAt.eventually_ne hn).and
      (hc.continuousAt.norm.tendsto.eventually (gt_mem_nhds (show ‖b 0‖ < 2 by norm_num [b, h0]))))
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp he
  have hs (w : ℂ) (hw : ‖w‖ < r) : w ∈ U ∧ dslope Complex.exp 0 w ≠ 0 ∧ ‖b w‖ < 2 :=
    h (by rw [Metric.mem_ball, dist_zero_right]; exact hw)
  refine ⟨⟨r,L,hr,L.coe_nonneg,fun w hw => (hd w).inv (hs w hw).2.1,
    fun w hw => (hs w hw).2.2.le, ?_, ?_⟩⟩
  · intro w hw
    have e := sub_smul_dslope Complex.exp 0 w
    rw [sub_zero, smul_eq_mul, Complex.exp_zero] at e
    rw [← e, b, mul_inv_cancel_right₀ (hs w hw).2.1]
  · intro u v hu hv
    simpa only [dist_eq_norm] using hLip.dist_le_mul u (hs u hu).1 v (hs v hv).1

def E (z : ℂ) (x : ℝ) := Complex.exp (z * (Real.log x : ℂ))
def term (z : ℂ) (x : ℝ) := E z x / x
def arg (z : ℂ) (x : ℝ) := z * (step x : ℂ)
def prim (z : ℂ) (x : ℝ) := E z x / z * b (arg z x)
def err (x : ℝ) (z : ℂ) := term z x - (prim z (x + 1) - prim z x)

lemma norm_E (z : ℂ) {x : ℝ} (hx : 0 < x) : ‖E z x‖ = x ^ z.re := by
  rw [E, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, mul_comm, Real.rpow_def_of_pos hx]

lemma term_eq (z : ℂ) {x : ℝ} (hx : 0 < x) :
    term z x = 1 / (x : ℂ) ^ (1 - z) := by
  have e : Complex.exp (Real.log x : ℂ) = x := by
    rw [← Complex.ofReal_exp, Real.exp_log hx]
  rw [term, E, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le, mul_sub, mul_one, Complex.exp_sub, e, mul_comm z]
  simp only [one_div, inv_div]

lemma arg_small (g : Germ) {z : ℂ} {x : ℝ} (hx : 0 < x) (hz : ‖z‖ < g.r * x) :
    ‖arg z x‖ < g.r := by
  obtain ⟨hl,hu⟩ := step_bounds hx
  rw [arg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
    (le_trans (by positivity) hl)]
  refine (mul_le_mul_of_nonneg_left hu (norm_nonneg z)).trans_lt ?_
  rwa [← mul_div_assoc, mul_one, div_lt_iff₀ hx]

lemma err_id (g : Germ) {z : ℂ} {x : ℝ} (hz : z ≠ 0) (ha : ‖arg z x‖ < g.r) :
    err x z = E z x * ((1 / x - step x : ℝ) : ℂ) -
      E z (x+1) / z * (b (arg z (x+1)) - b (arg z x)) := by
  have he : E z (x+1) = E z x * Complex.exp (arg z x) := by
    unfold E arg step
    rw [← Complex.exp_add, Complex.ofReal_sub]
    congr 1
    ring
  have h : (E z (x+1) - E z x) * b (arg z x) = E z x * (z * (step x : ℂ)) := by
    rw [he, ← mul_sub_one, mul_assoc, g.eq _ ha, arg]
  unfold err prim term
  push_cast
  have h' : (E z (x+1) - E z x) * b (arg z x) / z = E z x * (step x : ℂ) := by
    rw [h, mul_comm z, ← mul_assoc, mul_div_cancel_right₀ _ hz]
  linear_combination -h'

def major (g : Germ) (n : ℕ) := (1 + 4 * g.L) * ((n : ℝ) + 1) ^ (-5/4 : ℝ)

lemma major_sum (g : Germ) : Summable (major g) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.mpr
    (show (-5/4 : ℝ) < -1 by norm_num))
  change Summable (fun n : ℕ => (1 + 4 * g.L) * ((n : ℝ) + 1) ^ (-5/4 : ℝ))
  simpa only [Nat.cast_add, Nat.cast_one] using h.mul_left (1 + 4 * g.L)

def region (g : Germ) (X : ℝ) : Set ℂ :=
  {z | z.re < 3/4} ∩ {z | z.im < 0} ∩ Metric.ball 0 (g.r * X)

lemma small {g : Germ} {X x : ℝ} {z : ℂ} (hz : z ∈ region g X)
    (hX : 1 ≤ X) (hx : X ≤ x) : ‖arg z x‖ < g.r := by
  have h := hz.2
  rw [Metric.mem_ball, dist_zero_right] at h
  exact arg_small g (by linarith) (h.trans_le (mul_le_mul_of_nonneg_left hx g.hr.le))

lemma nz {g : Germ} {X : ℝ} {z : ℂ} (hz : z ∈ region g X) : z ≠ 0 := by
  have h : z.im < 0 := hz.1.2
  intro e
  simp [e] at h

lemma err_bd {g : Germ} {X : ℝ} {z : ℂ} (hz : z ∈ region g X)
    (hX : 1 ≤ X) (n : ℕ) : ‖err (n + X) z‖ ≤ major g n := by
  let x := (n : ℝ) + X
  have hn : (n : ℝ) + 1 ≤ x := add_le_add le_rfl hX
  have hx : X ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hx1 := hX.trans hx
  have hp : 0 < x := by linarith
  have hp' : 0 < x + 1 := by positivity
  have ha := small hz hX hx
  have ha' := small hz hX (show X ≤ x + 1 by linarith)
  have hL := g.hL
  have hne := norm_pos_iff.mpr (nz hz)
  have hb := g.lip _ _ ha' ha
  unfold arg at hb
  rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_real,
    Real.norm_eq_abs] at hb
  have hr : z.re < 3/4 := hz.1.1
  have h₁ : ‖E z x‖ ≤ x ^ (3/4 : ℝ) := by
    rw [norm_E _ hp]
    exact Real.rpow_le_rpow_of_exponent_le hx1 hr.le
  have h₂ : ‖E z (x+1)‖ ≤ 2 * x ^ (3/4 : ℝ) := by
    rw [norm_E _ hp']
    calc
      _ ≤ (x+1) ^ (3/4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hr.le
      _ ≤ (2*x) ^ (3/4 : ℝ) := Real.rpow_le_rpow hp'.le (by linarith) (by norm_num)
      _ ≤ _ := by
        rw [Real.mul_rpow (by norm_num) hp.le]
        exact mul_le_mul_of_nonneg_right
          ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
            (by norm_num : (3/4:ℝ) ≤ 1)).trans (by rw [Real.rpow_one])) (by positivity)
  change ‖err x z‖ ≤ _
  rw [err_id g (nz hz) ha]
  apply (norm_sub_le _ _).trans
  rw [norm_mul, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ x ^ (3/4 : ℝ) * (1 / x ^ 2) +
        (2 * x ^ (3/4 : ℝ)) / ‖z‖ * (g.L * (‖z‖ * (2 / x ^ 2))) := by
      have h₃ := hb.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (step_err hp).2 hne.le) hL)
      exact add_le_add (mul_le_mul h₁ (step_err hp).1 (abs_nonneg _) (by positivity))
        (mul_le_mul (div_le_div_of_nonneg_right h₂ hne.le) h₃ (norm_nonneg _) (by positivity))
    _ = (1 + 4 * g.L) * x ^ (-5/4 : ℝ) := by
      rw [show (-5/4:ℝ) = 3/4 - 1 - 1 by norm_num, Real.rpow_sub_one hp.ne',
        Real.rpow_sub_one hp.ne']
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
      (by positivity) hn (by norm_num)) (by positivity)

def tail (X : ℝ) (z : ℂ) := (∑' n : ℕ, err (n + X) z) - prim z X
def poly (a : ℝ) (N : ℕ) (z : ℂ) := ∑ n ∈ range N, term z (n + a)

lemma tail_diff (g : Germ) {X : ℝ} (hX : 1 ≤ X) (ho : IsOpen (region g X)) :
    DifferentiableOn ℂ (tail X) (region g X) := by
  have hd (x : ℝ) (hx : X ≤ x) (z : ℂ) (hz : z ∈ region g X) :
      DifferentiableAt ℂ (fun w => prim w x) z := by
    have he : DifferentiableAt ℂ (fun w => E w x) z := by unfold E; fun_prop
    have hb := (g.diff _ (small hz hX hx)).comp z
      (show DifferentiableAt ℂ (fun w => arg w x) z by unfold arg; fun_prop)
    exact (he.div differentiableAt_id (nz hz)).mul hb
  have hf (n : ℕ) : DifferentiableOn ℂ (err (n + X)) (region g X) := by
    intro z hz
    have hn : X ≤ n + X := le_add_of_nonneg_left (Nat.cast_nonneg _)
    exact (DifferentiableAt.sub
      (show DifferentiableAt ℂ (fun w => term w (n + X)) z by unfold term E; fun_prop)
      ((hd _ (by linarith : X ≤ (n : ℝ) + X + 1) z hz).sub
        (hd _ hn z hz))).differentiableWithinAt
  have hp : DifferentiableOn ℂ (fun z => prim z X) (region g X) :=
    fun z hz => (hd X le_rfl z hz).differentiableWithinAt
  exact (Complex.differentiableOn_tsum_of_summable_norm
    (F := fun n : ℕ => err (n + X)) (major_sum g) hf ho (fun n _ hz => err_bd hz hX n)).sub hp

lemma prim_limit {g : Germ} {X : ℝ} {z : ℂ} (hz : z ∈ region g X)
    (hX : 1 ≤ X) (hr : z.re < 0) :
    Tendsto (fun n : ℕ => prim z (n + X)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + X) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have ht' : Tendsto (fun n : ℕ => ((n : ℝ) + X) ^ z.re) atTop (𝓝 0) := by
    simpa only [neg_neg, Function.comp_def] using
      (tendsto_rpow_neg_atTop (neg_pos.mpr hr)).comp ht
  apply squeeze_zero_norm (a := fun n : ℕ => ((n : ℝ) + X) ^ z.re / ‖z‖ * 2)
  · intro n
    have hx : X ≤ n + X := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hp : 0 < (n:ℝ) + X := by linarith
    rw [prim, norm_mul, norm_div, norm_E _ hp]
    exact mul_le_mul_of_nonneg_left (g.bd _ (small hz hX hx)) (by positivity)
  · simpa using (ht'.div_const ‖z‖).mul_const 2

def Z (a : ℝ) (z : ℂ) := HurwitzZeta.hurwitzZeta (a : UnitAddCircle) (1-z)

lemma identify {a : ℝ} (ha : 0 < a) (ha' : a < 1) {N : ℕ}
    {g : Germ} (hX : 1 ≤ (N : ℝ) + a) {z : ℂ} (hz : z ∈ region g (N + a))
    (hr : z.re < 0) : Z a z = poly a N z + tail (N+a) z := by
  let X := (N : ℝ) + a
  have hs : HasSum (fun n : ℕ => term z (n + a)) (Z a z) := by
    have h := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re
      (show a ∈ Set.Icc (0:ℝ) 1 from ⟨ha.le, ha'.le⟩)
      (show 1 < (1-z).re by rw [Complex.sub_re, Complex.one_re]; linarith)
    refine h.congr_fun (fun n => ?_)
    rw [term_eq _ (show 0 < (n:ℝ) + a by positivity)]
    simp only [Complex.ofReal_add, Complex.ofReal_natCast]
  have ht : HasSum (fun n : ℕ => term z (n + X)) (Z a z - poly a N z) := by
    simpa only [Nat.cast_add, add_assoc, X, poly] using (hasSum_nat_add_iff' N).2 hs
  have hu : Summable (fun n : ℕ => err (n + X) z) :=
    .of_norm_bounded (major_sum g) (err_bd hz hX)
  have hl := ht.tendsto_sum_nat.sub ((prim_limit hz hX hr).sub
    (tendsto_const_nhds (x := prim z X)))
  have he : (fun n : ℕ => ∑ i ∈ range n, err (i + X) z) =
      fun n : ℕ => (∑ i ∈ range n, term z (i + X)) - (prim z (n + X) - prim z X) := by
    funext n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, sum_range_succ, err, Nat.cast_succ,
        add_right_comm (n : ℝ) 1 X]
      ring
  have hu' := hu.hasSum.tendsto_sum_nat
  rw [he] at hu'
  have heq := tendsto_nhds_unique hu' hl
  change _ = poly a N z + tail X z
  rw [tail, heq]
  ring

lemma continuation (g : Germ) {a : ℝ} (ha : 0 < a) (ha' : a < 1) {N : ℕ}
    (hX : 1 ≤ (N : ℝ) + a) (hR : 2 < g.r * (N+a)) :
    Set.EqOn (Z a) (fun z => poly a N z + tail (N+a) z) (region g (N+a)) := by
  let X := (N : ℝ) + a
  have ho : IsOpen (region g X) :=
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt Complex.continuous_im continuous_const)).inter Metric.isOpen_ball
  have hc : Convex ℝ (region g X) := by
    have h₁ : Convex ℝ {z : ℂ | z.re < 3/4} := by
      intro x hx y hy a b ha hb hab
      change (a • x + b • y).re < 3/4
      have hx' : x.re < 3/4 := hx
      have hy' : y.re < 3/4 := hy
      rw [Complex.add_re, Complex.smul_re, Complex.smul_re]
      simp only [smul_eq_mul]
      by_cases ha0 : a = 0
      · subst ha0
        have hb1 : b = 1 := by linarith
        subst hb1
        simpa using hy'
      · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have h1 := mul_lt_mul_of_pos_left hx' hapos
        have h2 := mul_le_mul_of_nonneg_left hy'.le hb
        have h3 : a * (3 / 4) + b * (3 / 4) = 3 / 4 := by nlinarith
        linarith
    have h₂ : Convex ℝ {z : ℂ | z.im < 0} := by
      intro x hx y hy a b ha hb hab
      change (a • x + b • y).im < 0
      have hx' : x.im < 0 := hx
      have hy' : y.im < 0 := hy
      rw [Complex.add_im, Complex.smul_im, Complex.smul_im]
      simp only [smul_eq_mul]
      by_cases ha0 : a = 0
      · subst ha0
        have hb1 : b = 1 := by linarith
        subst hb1
        simpa using hy'
      · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have h1 := mul_neg_of_pos_of_neg hapos hx'
        have h2 := mul_nonpos_of_nonneg_of_nonpos hb hy'.le
        linarith
    exact (h₁.inter h₂).inter (convex_ball _ _)
  have hd : DifferentiableOn ℂ (Z a) (region g X) := by
    intro z hz
    have hne : 1-z ≠ 1 := by
      intro e
      apply nz hz
      linear_combination -e
    exact ((HurwitzZeta.differentiableAt_hurwitzZeta (a : UnitAddCircle) hne).comp z
      (show DifferentiableAt ℂ (fun w : ℂ => 1-w) z by fun_prop)).differentiableWithinAt
  have hp : DifferentiableOn ℂ (poly a N) (region g X) := by
    unfold poly term E
    fun_prop
  let w := -1 - Complex.I
  have hw : w ∈ region g X := by
    refine ⟨⟨by norm_num [w], by norm_num [w]⟩, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact (norm_sub_le _ _).trans_lt (by simpa [X, one_add_one_eq_two] using hR)
  apply (hd.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    ((hp.add (tail_diff g hX ho)).analyticOnNhd ho) hc.isPreconnected hw
  filter_upwards [ho.mem_nhds hw, (Complex.continuous_re.tendsto w).eventually
    (gt_mem_nhds (show w.re < 0 by norm_num [w]))] with z hz hr
  exact identify ha ha' hX hz hr

def line (t : ℝ) : ℂ := 1 / 2 - (t : ℂ) * Complex.I
def cutoff (K T : ℝ) := ⌈K*T⌉₊
def bound (g : Germ) (K : ℝ) := (∑' n, major g n) + (K+2)*2

lemma cutoff_bounds {K T a : ℝ} (hK : 1 ≤ K) (hT : 1 ≤ T) (ha : 0 < a) (ha' : a < 1) :
    K*T ≤ (cutoff K T : ℝ) + a ∧ (cutoff K T : ℝ) + a ≤ (K+2)*T := by
  have ht : 0 < T := by linarith
  have hk : 0 < K := by linarith
  unfold cutoff
  constructor
  · linarith [Nat.le_ceil (K*T)]
  · linarith [Nat.ceil_lt_add_one (show 0 ≤ K*T by positivity)]

lemma approx (g : Germ) {a K T t : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hK : 1 ≤ K) (hKr : 4 ≤ g.r * K) (hT : 1 ≤ T) (ht : t ∈ Set.Icc T (2*T)) :
    ‖Z a (line t) - poly a (cutoff K T) (line t)‖ ≤ bound g K := by
  let N := cutoff K T
  let X := (N : ℝ) + a
  have hp : 0 < T := by linarith
  have ht' := ht.1
  have ht'' := ht.2
  obtain ⟨hl,hu⟩ := cutoff_bounds hK hT ha ha'
  have hX : 1 ≤ X := le_trans (one_le_mul_of_one_le_of_one_le hK hT) hl
  have hR : 4*T ≤ g.r * X := by
    exact (mul_le_mul_of_nonneg_right hKr hp.le).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hl g.hr.le)
  have hz : line t ∈ region g X := by
    refine ⟨⟨by norm_num [line], by simp [line]; linarith⟩, ?_⟩
    rw [Metric.mem_ball, dist_zero_right, line]
    apply (norm_sub_le _ _).trans_lt
    norm_num [norm_div, norm_mul, abs_of_pos (show 0 < t by linarith)]
    linarith
  have he := continuation g (N := N) ha ha' hX (by change 2 < g.r * X; linarith) hz
  rw [he, add_sub_cancel_left]
  change ‖tail X (line t)‖ ≤ _
  unfold tail bound
  apply (norm_sub_le _ _).trans
  refine add_le_add ?_ ?_
  · have hs : Summable (fun n : ℕ => err (n + X) (line t)) :=
      .of_norm_bounded (major_sum g) (err_bd hz hX)
    exact hs.hasSum.norm_le_of_bounded (major_sum g).hasSum (err_bd hz hX)
  · have hn : T ≤ ‖line t‖ := by
      refine le_trans ?_ (Complex.abs_im_le_norm (line t))
      simpa [line, abs_of_pos (show 0 < t by linarith)] using ht'
    have hE : ‖E (line t) X‖ ≤ X := by
      rw [norm_E _ (show 0 < X by linarith)]
      exact (Real.rpow_le_rpow_of_exponent_le hX
        (show (line t).re ≤ 1 by norm_num [line])).trans (by rw [Real.rpow_one])
    rw [prim, norm_mul, norm_div]
    refine mul_le_mul ?_ (g.bd _ (small hz hX le_rfl)) (norm_nonneg _) (by linarith)
    rw [div_le_iff₀ (hp.trans_le hn)]
    exact hE.trans (hu.trans (mul_le_mul_of_nonneg_left hn (by linarith)))

-- Averaging translates gives a product of two interval Fourier integrals.
def window (A B H : ℝ) (f : ℝ → ℝ) :=
  ∫ u in (0:ℝ)..H, ∫ v in A..B, f (v+u)

lemma slide {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : Continuous f) (A B : ℝ) :
    Continuous (fun u : ℝ => ∫ v in A..B, f (v+u)) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun u v => f (v+u))
  unfold Function.uncurry
  fun_prop

lemma win_add (A B H : ℝ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    window A B H (fun t => f t + g t) = window A B H f + window A B H g := by
  have h (u : ℝ) : (∫ v in A..B, f (v+u) + g (v+u)) =
      (∫ v in A..B, f (v+u)) + ∫ v in A..B, g (v+u) :=
    intervalIntegral.integral_add
      ((show Continuous (fun v => f (v+u)) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun v => g (v+u)) by fun_prop).intervalIntegrable _ _)
  unfold window
  simp_rw [h]
  exact intervalIntegral.integral_add ((slide hf A B).intervalIntegrable _ _)
    ((slide hg A B).intervalIntegrable _ _)

lemma win_sum (A B H : ℝ) (f : ℕ → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) (N : ℕ) :
    window A B H (fun t => ∑ i ∈ range N, f i t) =
      ∑ i ∈ range N, window A B H (f i) := by
  induction N with
  | zero => simp [window]
  | succ n ih =>
    simp_rw [sum_range_succ]
    rw [win_add A B H (continuous_finsetSum (range n) (fun i _ => hf i)) (hf n), ih]

def wave (r t : ℝ) := Complex.exp (((r : ℂ) * Complex.I) * t)

lemma wave_bound {r : ℝ} (hr : 0 < r) (A B : ℝ) :
    ‖∫ v in A..B, wave r v‖ ≤ 2/r := by
  have hw (v : ℝ) : ‖Complex.exp (((r : ℂ) * Complex.I) * v)‖ = 1 := by
    simp [Complex.norm_exp]
  unfold wave
  rw [integral_exp_mul_complex (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne')
    Complex.I_ne_zero), norm_div, norm_mul, Complex.norm_of_nonneg hr.le,
    Complex.norm_I, mul_one]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (by rw [hw, hw]; norm_num)) hr.le

lemma win_wave (c : ℂ) {r : ℝ} (hr : 0 < r) (A B H : ℝ) :
    |window A B H (fun t => (c * wave r t).re)| ≤ ‖c‖ * (2/r) * (2/r) := by
  let f (t : ℝ) := c * wave r t
  have hf : Continuous f := by unfold f wave; fun_prop
  have h (u : ℝ) : (∫ v in A..B, (f (v+u)).re) = (∫ v in A..B, f (v+u)).re :=
    Complex.reCLM.intervalIntegral_comp_comm
      ((show Continuous (fun v => f (v+u)) by fun_prop).intervalIntegrable _ _)
  change |∫ u in (0:ℝ)..H, ∫ v in A..B, (f (v+u)).re| ≤ _
  simp_rw [h]
  rw [show (∫ u in (0:ℝ)..H, (∫ v in A..B, f (v+u)).re) =
      (∫ u in (0:ℝ)..H, ∫ v in A..B, f (v+u)).re from
        Complex.reCLM.intervalIntegral_comp_comm ((slide hf A B).intervalIntegrable _ _)]
  apply (Complex.abs_re_le_norm _).trans
  have hmul (v u : ℝ) : f (v+u) = c * wave r v * wave r u := by
    unfold f wave
    rw [Complex.ofReal_add, mul_add, Complex.exp_add, mul_assoc c]
  simp_rw [hmul, intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
  rw [norm_mul, norm_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (wave_bound hr A B) (norm_nonneg _))
    (wave_bound hr 0 H) (norm_nonneg _) (by positivity)

def coeff (x t : ℝ) := term (line t) x
def cross (x y t : ℝ) := (coeff x t * conj (coeff y t)).re

lemma coeff_sq {x : ℝ} (hx : 0 < x) (t : ℝ) : ‖coeff x t‖ ^ 2 = 1 / x := by
  rw [coeff, term, norm_div, norm_E _ hx, Complex.norm_of_nonneg hx.le,
    show (line t).re = 1/2 by norm_num [line], ← Real.sqrt_eq_rpow, div_pow,
    Real.sq_sqrt hx.le]
  field_simp

lemma cross_eq (x y t : ℝ) :
    cross x y t = ((coeff x 0 * conj (coeff y 0)) * wave (Real.log y - Real.log x) t).re := by
  have e (v : ℝ) : coeff v t = coeff v 0 * wave (-Real.log v) t := by
    unfold coeff term E line wave
    rw [Complex.ofReal_zero, zero_mul, sub_zero, Complex.ofReal_neg,
      show ((1:ℂ) / 2 - t * Complex.I) * (Real.log v : ℂ) =
        1/2 * (Real.log v : ℂ) + -(Real.log v : ℂ) * Complex.I * t by ring,
      Complex.exp_add]
    ring
  rw [cross, e, e, map_mul]
  have hw : wave (-Real.log x) t * conj (wave (-Real.log y) t) =
      wave (Real.log y - Real.log x) t := by
    unfold wave
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg, Complex.ofReal_sub]
    ring
  rw [← hw]
  congr 1
  ring

lemma cross_bound (A B H : ℝ) {x y : ℝ} (hx : 0 < x) (hy : x < y) :
    |window A B H (cross x y)| ≤ 8 * y * (1 / (y-x)^2) + 8 / x := by
  have hy' := hx.trans hy
  have hd := sub_pos.mpr hy
  have hr : 0 < Real.log y - Real.log x := sub_pos.mpr (Real.log_lt_log hx hy)
  have hl : (y-x)/y ≤ Real.log y - Real.log x := by
    rw [← Real.log_div hy'.ne' hx.ne']
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (div_pos hy' hx))
    have heq : (y - x) / y = 1 - (y / x)⁻¹ := by
      rw [inv_div, sub_div, div_self hy'.ne']
    exact le_of_eq heq
  have hc : ‖coeff x 0 * conj (coeff y 0)‖ ≤ 1/x := by
    rw [norm_mul, Complex.norm_conj]
    have h₁ := coeff_sq hx 0
    have h₂ := coeff_sq hy' 0
    nlinarith [sq_nonneg (‖coeff x 0‖ - ‖coeff y 0‖), one_div_le_one_div_of_le hx hy.le]
  have he : cross x y = fun t =>
      ((coeff x 0 * conj (coeff y 0)) * wave (Real.log y - Real.log x) t).re :=
    funext (cross_eq x y)
  rw [he]
  apply (win_wave _ hr A B H).trans
  have hb : 2 / (Real.log y - Real.log x) ≤ 2*y/(y-x) := by
    rw [← div_div_eq_mul_div]
    exact div_le_div_of_nonneg_left (by norm_num) (div_pos hd hy') hl
  calc
    _ ≤ (1/x) * (2*y/(y-x)) * (2*y/(y-x)) :=
      mul_le_mul (mul_le_mul hc hb (by positivity) (by positivity)) hb
        (by positivity) (by positivity)
    _ ≤ _ := by
      field_simp
      linarith only [sq_nonneg (y-2*x), mul_pos hx hd, sq_nonneg x, sq_nonneg (y-x)]

def mass (a : ℝ) (N : ℕ) := ∑ n ∈ range N, 1 / ((n : ℝ) + a)
def energy (a : ℝ) (N : ℕ) (t : ℝ) := ‖poly a N (line t)‖ ^ 2
def invsq (i : ℕ) := 1 / ((i : ℝ) + 1)^2
def cost (a : ℝ) := 16 * (∑' i, invsq i) + 16 / a

lemma cost_nonneg {a : ℝ} (ha : 0 < a) : 0 ≤ cost a := by
  have h : 0 ≤ ∑' i, invsq i := tsum_nonneg fun i => by unfold invsq; positivity
  unfold cost
  positivity

lemma energy_cont (a : ℝ) (N : ℕ) : Continuous (energy a N) := by
  unfold energy poly term E line
  fun_prop

lemma cross_cont (x y : ℝ) : Continuous (cross x y) := by
  unfold cross coeff term E line
  fun_prop

lemma energy_succ {a : ℝ} (ha : 0 < a) (n : ℕ) (t : ℝ) :
    energy a (n+1) t = energy a n t + 1 / (n+a) +
      ∑ i ∈ range n, 2 * cross (i+a) (n+a) t := by
  unfold energy poly
  rw [sum_range_succ, Complex.sq_norm, Complex.normSq_add,
    ← Complex.sq_norm, ← Complex.sq_norm, ← coeff_sq (show 0 < (n:ℝ)+a by positivity) t]
  unfold cross coeff
  rw [sum_mul, Complex.re_sum, mul_sum]

lemma cross_sum (A B H : ℝ) {a : ℝ} (ha : 0 < a) (ha' : a < 1) (n : ℕ) :
    |∑ i ∈ range n, window A B H (fun t => 2 * cross (i+a) (n+a) t)| ≤
      cost a * ((n:ℝ)+1) := by
  have hs : Summable invsq := by
    unfold invsq
    simpa [one_div] using (summable_nat_add_iff 1).2
      (Real.summable_one_div_nat_pow.mpr (show 1 < (2:ℕ) by decide))
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ range n, (16 * ((n:ℝ)+1) * invsq (n-1-i) + 16/a) := by
      apply sum_le_sum
      intro i hi
      have hi' : i < n := mem_range.mp hi
      have hi'' : (i:ℝ) < n := by exact_mod_cast hi'
      have he : ((n-1-i : ℕ) : ℝ) + 1 = (n:ℝ)+a-(i+a) := by
        rw [Nat.cast_sub (by omega : i ≤ n-1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        ring
      have h := cross_bound A B H (show 0 < (i:ℝ)+a by positivity)
        (show (i:ℝ)+a < n+a by linarith)
      rw [show window A B H (fun t => 2 * cross (i+a) (n+a) t) =
        2 * window A B H (cross (i+a) (n+a)) by
          unfold window
          simp_rw [intervalIntegral.integral_const_mul], abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
      unfold invsq
      rw [he]
      have hu := mul_le_mul_of_nonneg_right (show (n:ℝ)+a ≤ n+1 by linarith)
        (show 0 ≤ 1 / ((n:ℝ)+a-(i+a))^2 by positivity)
      have hi₁ := one_div_le_one_div_of_le ha (show a ≤ i+a by simp)
      simp only [div_eq_mul_inv] at h hu hi₁ ⊢
      linarith only [h, hu, hi₁]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_range_reflect, sum_const, card_range, nsmul_eq_mul]
      have h := hs.sum_le_tsum (range n) (fun i _ => by unfold invsq; positivity)
      unfold cost
      linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (n:ℝ)+1 by positivity),
        show 0 ≤ 16/a by positivity]

lemma window_energy (A B H : ℝ) {a : ℝ} (ha : 0 < a) (ha' : a < 1) (N : ℕ) :
    |window A B H (energy a N) - H * (B-A) * mass a N| ≤ cost a * (N:ℝ)^2 := by
  induction N with
  | zero => simp [window, energy, poly, mass]
  | succ n ih =>
    have hc (i : ℕ) : Continuous (fun t => 2 * cross (i+a) (n+a) t) :=
      continuous_const.mul (cross_cont _ _)
    have he : energy a (n+1) = fun t => energy a n t + 1 / (n+a) +
        ∑ i ∈ range n, 2 * cross (i+a) (n+a) t := funext (energy_succ ha n)
    have hd : window A B H (fun _ => 1 / ((n:ℝ)+a)) = H * (B-A) * (1 / (n+a)) := by
      simp [window, smul_eq_mul, mul_assoc]
      ring
    have hcont : Continuous (fun t => energy a n t + 1 / (n+a)) :=
      (energy_cont a n).add continuous_const
    have hsum : Continuous (fun t => ∑ i ∈ range n, 2 * cross (i+a) (n+a) t) :=
      continuous_finsetSum (range n) (fun i _ => hc i)
    rw [he, win_add A B H hcont hsum, win_add A B H (energy_cont a n)
      (show Continuous (fun _ : ℝ => 1 / ((n:ℝ)+a)) from continuous_const),
      hd, win_sum A B H _ hc, mass, sum_range_succ, Nat.cast_succ]
    unfold mass at ih
    have hs := cross_sum A B H ha ha' n
    obtain ⟨hl,hu⟩ := abs_le.mp hs
    obtain ⟨hl',hu'⟩ := abs_le.mp ih
    apply abs_le.mpr
    constructor <;> linarith [mul_nonneg (cost_nonneg ha) (Nat.cast_nonneg (α := ℝ) n)]

lemma trap {T H : ℝ} (hT : 0 < T) (hH : 0 ≤ H) (hle : H ≤ T) (a : ℝ) (N : ℕ) :
    window T (2*T-H) H (energy a N) ≤ H * (∫ t in T..2*T, energy a N t) ∧
    H * (∫ t in T..2*T, energy a N t) ≤ window (T-H) (2*T) H (energy a N) := by
  have hc := energy_cont a N
  have he : H * (∫ t in T..2*T, energy a N t) =
      ∫ _ in (0:ℝ)..H, (∫ t in T..2*T, energy a N t) := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [he]
  constructor
  · apply intervalIntegral.integral_mono_on hH ((slide hc _ _).intervalIntegrable _ _)
      (intervalIntegrable_const)
    intro u hu
    rw [intervalIntegral.integral_comp_add_right]
    exact intervalIntegral.integral_mono_interval (by linarith [hu.1]) (by linarith)
      (by linarith [hu.2]) (Eventually.of_forall fun t => sq_nonneg _) (hc.intervalIntegrable _ _)
  · apply intervalIntegral.integral_mono_on hH (intervalIntegrable_const)
      ((slide hc _ _).intervalIntegrable _ _)
    intro u hu
    rw [intervalIntegral.integral_comp_add_right]
    exact intervalIntegral.integral_mono_interval (by linarith [hu.2]) (by linarith)
      (by linarith [hu.1]) (Eventually.of_forall fun t => sq_nonneg _) (hc.intervalIntegrable _ _)

lemma mass_bounds {a : ℝ} (ha : 0 < a) (N : ℕ) :
    Real.log (N+a) - Real.log a ≤ mass a N ∧
    mass a N ≤ Real.log (N+a) - Real.log a + 1/a - 1/(N+a) := by
  induction N with
  | zero => simp [mass]
  | succ n ih =>
    have h := step_bounds (show 0 < (n:ℝ)+a by positivity)
    unfold step at h
    rw [Nat.cast_succ, add_right_comm (n:ℝ) 1 a, mass, sum_range_succ]
    unfold mass at ih
    constructor <;> linarith [h.1, h.2, ih.1, ih.2]

def offset (a K : ℝ) := Real.log (K+2) - Real.log a + 1/a

lemma mass_cut {a K T : ℝ} (ha : 0 < a) (ha' : a < 1) (hK : 1 ≤ K) (hT : 1 ≤ T) :
    Real.log T ≤ mass a (cutoff K T) ∧ mass a (cutoff K T) ≤ Real.log T + offset a K := by
  obtain ⟨hl,hu⟩ := cutoff_bounds hK hT ha ha'
  obtain ⟨h₁,h₂⟩ := mass_bounds ha (cutoff K T)
  have hp : 0 < T := by linarith
  have hk : 0 < K+2 := by linarith
  have hx := Real.log_le_log hp ((le_mul_of_one_le_left hp.le hK).trans hl)
  have hy := Real.log_le_log (by positivity) hu
  rw [Real.log_mul hk.ne' hp.ne'] at hy
  unfold offset
  constructor
  · linarith [Real.log_neg ha ha']
  · linarith [show 0 < 1 / ((cutoff K T:ℝ)+a) by positivity]

def avg (f : ℝ → ℝ) (T : ℝ) := (∫ t in T..2*T, f t) / T
def loss (a K d : ℝ) := cost a * (K+2)^2 / d

lemma poly_avg {a K T d : ℝ} (ha : 0 < a) (ha' : a < 1) (hK : 1 ≤ K)
    (hT : 1 ≤ T) (hd : 0 < d) (hd' : d ≤ 1) :
    (1-d) * Real.log T - loss a K d ≤ avg (energy a (cutoff K T)) T ∧
    avg (energy a (cutoff K T)) T ≤ (1+d) * (Real.log T + offset a K) + loss a K d := by
  let N := cutoff K T
  have hp : 0 < T := by linarith
  have hH : d*T ≤ T := mul_le_of_le_one_left hp.le hd'
  have hx := trap hp (mul_pos hd hp).le hH a N
  have hl := (abs_le.mp (window_energy T (2*T-d*T) (d*T) ha ha' N)).1
  have hu := (abs_le.mp (window_energy (T-d*T) (2*T) (d*T) ha ha' N)).2
  have hn : (N:ℝ) ≤ (K+2)*T :=
    (le_add_of_nonneg_right ha.le).trans (cutoff_bounds hK hT ha ha').2
  have hc : cost a * (N:ℝ)^2 ≤ cost a * ((K+2)*T)^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn 2) (cost_nonneg ha)
  obtain ⟨hm,hM⟩ := mass_cut ha ha' hK hT
  have hm' : (1-d)*Real.log T ≤ (1-d)*mass a N :=
    mul_le_mul_of_nonneg_left hm (by linarith)
  have hM' : (1+d)*mass a N ≤ (1+d)*(Real.log T + offset a K) :=
    mul_le_mul_of_nonneg_left hM (by positivity)
  change _ ≤ avg (energy a N) T ∧ avg (energy a N) T ≤ _
  constructor
  · refine (sub_le_sub hm' (le_refl (loss a K d))).trans ?_
    unfold avg loss
    field_simp
    refine le_of_mul_le_mul_left ?_ hp
    linarith only [hl, hx.1, hc]
  · refine le_trans ?_ (add_le_add hM' (le_refl (loss a K d)))
    unfold avg loss
    field_simp
    refine le_of_mul_le_mul_left ?_ hp
    linarith only [hu, hx.2, hc]

def squareZ (a t : ℝ) := ‖Z a (line t)‖ ^ 2

lemma squareZ_cont (a : ℝ) : Continuous (squareZ a) := by
  have hc : Continuous (fun t => Z a (line t)) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hn : 1 - line t ≠ 1 := by
      intro e
      have h := congrArg Complex.re e
      norm_num [line] at h
    have hline : ContinuousAt (fun u : ℝ => line u) t := by
      unfold line
      fun_prop
    have hone : ContinuousAt (fun u : ℝ => 1 - line u) t :=
      continuousAt_const.sub hline
    exact ContinuousAt.comp (g := HurwitzZeta.hurwitzZeta (a : UnitAddCircle))
      (f := fun u : ℝ => 1 - line u)
      (HurwitzZeta.differentiableAt_hurwitzZeta (a : UnitAddCircle) hn).continuousAt
      hone
  exact hc.norm.pow 2

def penalty (C d : ℝ) := C^2 + C^2/d

lemma compare_sq {z w : ℂ} {C d : ℝ} (h : ‖z-w‖ ≤ C) (hd : 0 < d) :
    (1-d)*‖w‖^2 - penalty C d ≤ ‖z‖^2 ∧ ‖z‖^2 ≤ (1+d)*‖w‖^2 + penalty C d := by
  have h₁ := (abs_norm_sub_norm_le z w).trans h
  have h₂ : |‖z‖^2 - ‖w‖^2| ≤ C * (C+2*‖w‖) := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
    exact mul_le_mul h₁ (by linarith [(abs_le.mp h₁).2])
      (by positivity) ((abs_nonneg _).trans h₁)
  have hy : 2*C*‖w‖ ≤ d*‖w‖^2 + C^2/d := by
    field_simp
    linarith only [sq_nonneg (d*‖w‖-C)]
  unfold penalty
  constructor <;> linarith [(abs_le.mp h₂).1, (abs_le.mp h₂).2]

lemma compare_avg {a C T d : ℝ} {N : ℕ} (hp : 0 < T) (hd : 0 < d)
    (h : ∀ t ∈ Set.Icc T (2*T), ‖Z a (line t) - poly a N (line t)‖ ≤ C) :
    (1-d)*avg (energy a N) T - penalty C d ≤ avg (squareZ a) T ∧
    avg (squareZ a) T ≤ (1+d)*avg (energy a N) T + penalty C d := by
  have hf := (energy_cont a N).intervalIntegrable T (2*T) (μ := volume)
  have hg := (squareZ_cont a).intervalIntegrable T (2*T) (μ := volume)
  have hc : IntervalIntegrable (fun _ => penalty C d) volume T (2*T) := intervalIntegrable_const
  have ht : T ≤ 2*T := by linarith
  have hl := intervalIntegral.integral_mono_on ht ((hf.const_mul (1-d)).sub hc) hg
    (fun t ht' => (compare_sq (h t ht') hd).1)
  have hu := intervalIntegral.integral_mono_on ht hg ((hf.const_mul (1+d)).add hc)
    (fun t ht' => (compare_sq (h t ht') hd).2)
  rw [intervalIntegral.integral_sub (hf.const_mul _) hc, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hl
  rw [intervalIntegral.integral_add (hf.const_mul _) hc, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hu
  unfold avg
  constructor <;> field_simp <;> linarith

lemma final_estimate {d l p q M R D : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    (hl : 0 < l) (hp : (1-d)*l - R ≤ p ∧ p ≤ (1+d)*(l+M) + R)
    (hq : (1-d)*p - D ≤ q ∧ q ≤ (1+d)*p + D)
    (h₁ : (1-d)*R+D < d*l) (h₂ : (1+d)*((1+d)*M+R)+D < d*l) :
    |q/l - 1| < 4*d := by
  have ha := mul_le_mul_of_nonneg_left hp.1 (show 0 ≤ 1-d by linarith)
  have hb := mul_le_mul_of_nonneg_left hp.2 (show 0 ≤ 1+d by linarith)
  rw [abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ hl, div_lt_iff₀ hl]
  constructor
  · linarith only [ha, hq.1, h₁, mul_pos hd hl, mul_nonneg (sq_nonneg d) hl.le]
  · linarith only [hb, hq.2, h₂, mul_nonneg (mul_nonneg hd.le (sub_nonneg.mpr hd')) hl.le]

lemma mean_limit {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    Tendsto (fun T => avg (squareZ a) T / Real.log T) atTop (𝓝 1) := by
  obtain ⟨g⟩ := germ_exists
  let K := max 1 (4/g.r)
  have hK : 1 ≤ K := le_max_left _ _
  have hKr : 4 ≤ g.r*K := by
    rw [mul_comm, ← div_le_iff₀ g.hr]
    exact le_max_right _ _
  rw [Metric.tendsto_nhds]
  intro ε hε
  let d := min (ε/4) 1
  have hd : 0 < d := lt_min (by positivity) zero_lt_one
  have hd' : d ≤ 1 := min_le_right _ _
  have he : 4*d ≤ ε := by linarith [show d ≤ ε/4 from min_le_left _ _]
  let R := loss a K d
  let M := offset a K
  let D := penalty (bound g K) d
  have ht := Real.tendsto_log_atTop.const_mul_atTop hd
  filter_upwards [eventually_gt_atTop (1:ℝ), ht.eventually (eventually_gt_atTop ((1-d)*R+D)),
    ht.eventually (eventually_gt_atTop ((1+d)*((1+d)*M+R)+D))] with T hT h₁ h₂
  rw [Real.dist_eq]
  have hq := compare_avg (zero_lt_one.trans hT) hd
    (fun t ht' => approx g ha ha' hK hKr hT.le ht')
  exact (final_estimate hd hd' (Real.log_pos hT)
    (poly_avg ha ha' hK hT.le hd hd') hq h₁ h₂).trans_le he

lemma normalize {a T : ℝ} (hT : 1 < T) :
    (1/T) * (∫ t in T..2*T,
      ‖HurwitzZeta.hurwitzZeta (a : UnitAddCircle) (1/2 + (t : ℂ) * Complex.I) /
        (Real.sqrt (Real.log T) : ℂ)‖ ^ 2) = avg (squareZ a) T / Real.log T := by
  have h (t : ℝ) : 1 - line t = 1/2 + (t : ℂ) * Complex.I := by unfold line; ring
  unfold avg squareZ Z
  simp_rw [h, norm_div, div_pow, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (Real.log_pos hT).le, intervalIntegral.integral_div]
  ring

end HurwitzMean
end

theorem OMA.solution : OMA.R_arxiv_2405_10888_c2_R1.H1 := by
  intro a ha ha' _ _
  apply (HurwitzMean.mean_limit ha ha').congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  exact (HurwitzMean.normalize (a := a) hT).symm
