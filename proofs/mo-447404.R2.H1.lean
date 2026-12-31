import OMAReductions.R_mo_447404_R2
import Mathlib

-- Credit: @Qwert-ly
-- Credit: @max-otc
-- Source: https://mathoverflow.net/questions/447404
-- From the R2 reduction
-- The countable case was settled earlier by @qixingyiguan in mo-447404.R1.H2.R1; it is reproved here.

noncomputable section
open Classical Filter Set Metric Topology OnePoint
open OMA.S_mo_447404 OMA.R_mo_447404_R2

namespace FatouJulia

private lemma moving {g : ℂ → ℂ} {a : ℂ} (ha : deriv g a ≠ 0) :
    ∃ᶠ z in 𝓝 a, g z ≠ g a := by
  by_contra h
  have e : g =ᶠ[𝓝 a] fun _ => g a := by
    change ∀ᶠ z in 𝓝 a, g z = g a
    simpa [not_frequently] using h
  exact ha (e.deriv_eq.trans (deriv_const _ _))

-- Cauchy estimates bound the error from the affine approximation on a smaller disk.
private lemma blochLocal {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (a : ℂ) (ha : deriv g a ≠ 0) (r : ℝ) (hr : 0 < r)
    (hb : ∀ z ∈ closedBall a r, ‖deriv g z‖ ≤ 2 * ‖deriv g a‖) :
    ball (g a) (‖deriv g a‖ * (r / 8) / 2 / 2) ⊆ range g := by
  let D := ‖deriv g a‖
  have hD : 0 < D := norm_pos_iff.mpr ha
  let K := closedBall a (r / 8)
  have hK : Convex ℝ K := convex_closedBall _ _
  have haK : a ∈ K := mem_closedBall_self (by positivity)
  have h₂ (z) (hz : z ∈ K) : ‖deriv (deriv g) z‖ ≤ 2 * D / (r / 2) := by
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
      hg.deriv.diffContOnCl
    intro w hw
    apply hb
    rw [mem_sphere] at hw
    exact mem_closedBall.mpr ((dist_triangle w z a).trans
      (by linarith [mem_closedBall.mp hz]))
  let F := fun z => g z - deriv g a * z
  have hF (z) : HasDerivAt F (deriv g z - deriv g a) z := by
    simpa [F] using! (hg z).hasDerivAt.sub ((hasDerivAt_id' z).const_mul (deriv g a))
  have h₁ (z) (hz : z ∈ K) : ‖deriv F z‖ ≤ D / 2 := by
    rw [(hF z).deriv]
    refine (hK.norm_image_sub_le_of_norm_deriv_le (fun x _ => hg.deriv x) h₂ haK hz).trans ?_
    have hz' := mem_closedBall.mp hz
    rw [dist_eq_norm] at hz'
    calc
      _ ≤ 2 * D / (r / 2) * (r / 8) := by gcongr
      _ = D / 2 := by field_simp; ring
  have low (z) (hz : z ∈ sphere a (r / 8)) :
      D * (r / 8) / 2 ≤ ‖g z - g a‖ := by
    have e := hK.norm_image_sub_le_of_norm_deriv_le
      (fun x _ => (hF x).differentiableAt) h₁ haK (sphere_subset_closedBall hz)
    have eq : deriv g a * (z - a) = (g z - g a) - (F z - F a) := by unfold F; ring
    have t := norm_sub_le (g z - g a) (F z - F a)
    rw [← eq, norm_mul] at t
    rw [mem_sphere, dist_eq_norm] at hz
    rw [hz] at t e
    change D * _ ≤ _ at t
    linarith
  exact (hg.diffContOnCl.ball_subset_image_closedBall (by positivity) low
    (moving ha)).trans (image_subset_range _ _)

private lemma bloch {g : ℂ → ℂ} (hg : Differentiable ℂ g) {x : ℂ} (hx : deriv g x ≠ 0)
    (L : ℝ) (hL : 0 < L) : ∃ c, ball c L ⊆ range g := by
  have hd := norm_pos_iff.mpr hx
  let R := 64 * L / ‖deriv g x‖
  have hR : 0 < R := by unfold R; positivity
  let F := fun z => (R - dist z x) * ‖deriv g z‖
  have hc : Continuous F :=
    (continuous_const.sub (continuous_id.dist continuous_const)).mul hg.deriv.continuous.norm
  have hx' : x ∈ closedBall x R := mem_closedBall_self hR.le
  obtain ⟨a, ha, hm⟩ := (isCompact_closedBall x R).exists_isMaxOn ⟨x, hx'⟩ hc.continuousOn
  have hmax : 64 * L ≤ (R - dist a x) * ‖deriv g a‖ := by
    simpa [F, R, hx] using (show F x ≤ F a from hm hx')
  have hd' : deriv g a ≠ 0 := by
    intro e
    rw [e, norm_zero, mul_zero] at hmax
    linarith
  let r := (R - dist a x) / 2
  have hr : 0 < r := by
    have := pos_of_mul_pos_left (by linarith : 0 < (R - dist a x) * ‖deriv g a‖)
      (norm_nonneg _)
    exact half_pos this
  have hL' : L ≤ ‖deriv g a‖ * (r / 8) / 2 / 2 := by unfold r; linarith
  refine ⟨g a, (ball_subset_ball hL').trans (blochLocal hg a hd' r hr ?_)⟩
  intro z hz
  have hzx : r ≤ R - dist z x := by
    have h := mem_closedBall.mp hz
    unfold r at h ⊢
    linarith [dist_triangle z a x]
  have h : F z ≤ F a := hm (mem_closedBall.mpr (by linarith))
  apply le_of_mul_le_mul_left _ hr
  refine (mul_le_mul_of_nonneg_right hzx (norm_nonneg _)).trans (h.trans ?_)
  unfold F r
  exact le_of_eq (by ring)

private lemma logarithm {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hn : ∀ z, f z ≠ 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, Complex.exp (g z) = f z := by
  obtain ⟨g, hg, hd⟩ := (hf.deriv.div hf hn).isExactOn_univ.with_val_at 0
    (Complex.log (f 0))
  have h (z) : HasDerivAt g (deriv f z / f z) z := hd z (mem_univ z)
  let F := fun z => Complex.exp (g z) / f z
  have d (z) : HasDerivAt F 0 z := by
    convert! (h z).cexp.div (hf z).hasDerivAt (hn z) using 1
    have := hn z
    field_simp; ring
  refine ⟨g, fun z => (h z).differentiableAt, fun z => ?_⟩
  have e := is_const_of_deriv_eq_zero (fun z => (d z).differentiableAt)
    (fun z => (d z).deriv) z 0
  unfold F at e
  rw [hg, Complex.exp_log (hn 0), div_self (hn 0)] at e
  exact (div_eq_one_iff_eq (hn z)).mp e

private lemma coshGridReal (x : ℝ) :
    ∃ y : ℝ, |y - x| ≤ 2 ∧ ∃ n : ℤ, Real.cosh y = n := by
  have aux (t : ℝ) (ht : 0 ≤ t) :
      ∃ y ∈ Icc t (t + 2), Real.cosh y = (⌈Real.cosh t⌉ : ℝ) := by
    have h : 2 ≤ Real.cosh 2 := by
      have h₁ : 1 ≤ Real.sinh 1 := Real.self_le_sinh_iff.mpr zero_le_one
      have h₂ := Real.cosh_two_mul 1
      rw [mul_one] at h₂
      nlinarith [Real.one_le_cosh 1]
    apply intermediate_value_Icc (by linarith : t ≤ t + 2) Real.continuous_cosh.continuousOn
    refine ⟨Int.le_ceil _, ?_⟩
    rw [Real.cosh_add]
    have hs := mul_nonneg (Real.sinh_nonneg_iff.mpr ht)
      (Real.sinh_nonneg_iff.mpr (by norm_num : (0 : ℝ) ≤ 2))
    nlinarith [Real.one_le_cosh t, Int.ceil_lt_add_one (Real.cosh t)]
  rcases le_total 0 x with hx | hx
  · obtain ⟨y, ⟨h, h'⟩, e⟩ := aux x hx
    exact ⟨y, abs_le.mpr ⟨by linarith, by linarith⟩, _, e⟩
  · obtain ⟨y, ⟨h, h'⟩, e⟩ := aux (-x) (neg_nonneg.mpr hx)
    exact ⟨-y, abs_le.mpr ⟨by linarith, by linarith⟩, _, (Real.cosh_neg _).trans e⟩

private lemma coshGrid (c : ℂ) :
    ∃ z ∈ ball c 11, ∃ n : ℤ, Complex.cosh z = n := by
  obtain ⟨y, hy, n, hn⟩ := coshGridReal c.re
  let k := ⌊c.im / (2 * Real.pi)⌋
  have hp : 0 < 2 * Real.pi := by positivity
  have hk : (k : ℝ) * (2 * Real.pi) ≤ c.im := (le_div_iff₀ hp).mp (Int.floor_le _)
  have hk' : c.im < ((k : ℝ) + 1) * (2 * Real.pi) :=
    (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
  refine ⟨(y : ℂ) + k * (2 * Real.pi * Complex.I), ?_, n, ?_⟩
  · rw [mem_ball, dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
      Complex.I_re, Complex.I_im, Complex.sub_im, Complex.add_im, Complex.re_ofNat,
      Complex.im_ofNat, mul_zero, zero_mul, mul_one, sub_zero, zero_add, add_zero]
    rw [abs_of_nonpos (sub_nonpos.mpr hk)]
    linarith [Real.pi_lt_four]
  · rw [Complex.cosh_periodic.int_mul k _, ← Complex.ofReal_cosh, hn, Complex.ofReal_intCast]

-- A logarithm divided by the exponential period omits all integers.
-- Taking a square root of g² - 1 then gives a lift through cosh.
private lemma picard {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h₀ : ∀ z, f z ≠ 0) (h₁ : ∀ z, f z ≠ 1) (x y : ℂ) : f x = f y := by
  obtain ⟨l, hl, el⟩ := logarithm hf h₀
  let p : ℂ := 2 * Real.pi * Complex.I
  have hp : p ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  let g := fun z => l z / p
  have hg : Differentiable ℂ g := hl.div_const _
  have eg (z) : Complex.exp (g z * p) = f z := by
    unfold g
    rw [div_mul_cancel₀ _ hp, el]
  have hi (z) (n : ℤ) : g z ≠ n := by
    intro h
    apply h₁ z
    rw [← eg, h]
    exact Complex.exp_int_mul_two_pi_mul_I n
  have hn (z) : g z ^ 2 - 1 ≠ 0 := by
    have h : g z ≠ 1 := by simpa using hi z 1
    have h' : g z ≠ -1 := by simpa using hi z (-1)
    rw [show g z ^ 2 - 1 = (g z - 1) * (g z - -1) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr h) (sub_ne_zero.mpr h')
  obtain ⟨u, hu, eu⟩ := logarithm ((hg.pow 2).sub (differentiable_const (1 : ℂ))) hn
  let b := fun z => Complex.exp (u z / 2)
  have hb : Differentiable ℂ b := (hu.div_const _).cexp
  have eb (z) : (g z + b z) * (g z - b z) = 1 := by
    have e : b z ^ 2 = g z ^ 2 - 1 := by
      unfold b
      rw [sq, ← Complex.exp_add, add_halves, eu]
      simp
    linear_combination -e
  obtain ⟨w, hw, ew⟩ := logarithm (hg.add hb) (fun z => left_ne_zero_of_mul_eq_one (eb z))
  have ec (z) : Complex.cosh (w z) = g z := by
    have e : Complex.exp (w z) = g z + b z := ew z
    rw [Complex.cosh, Complex.exp_neg, e, inv_eq_of_mul_eq_one_right (eb z)]
    ring
  have hzero (z) : deriv w z = 0 := by
    by_contra he
    obtain ⟨c, hc⟩ := bloch hw he 11 (by norm_num)
    obtain ⟨v, hv, n, en⟩ := coshGrid c
    obtain ⟨t, rfl⟩ := hc hv
    exact hi t n ((ec t).symm.trans en)
  rw [← eg x, ← eg y, ← ec x, ← ec y, is_const_of_deriv_eq_zero hw hzero x y]

private abbrev S := OnePoint ℂ

private def invS (x : S) : S :=
  x.elim (↑(0 : ℂ)) fun z => if z = 0 then ∞ else ↑(z⁻¹)

private lemma invS_zero : invS (↑(0 : ℂ)) = ∞ := by simp [invS]

private lemma invS_ne {z : ℂ} (h : z ≠ 0) : invS ↑z = ↑(z⁻¹) := by simp [invS, h]

private lemma invS_inv (x : S) : invS (invS x) = x := by
  induction x using OnePoint.rec with
  | infty => exact invS_zero
  | coe z =>
    by_cases h : z = 0
    · rw [h, invS_zero]; rfl
    · rw [invS_ne h, invS_ne (inv_ne_zero h), inv_inv]

private lemma invS_cont : Continuous invS := by
  apply continuous_iff_continuousAt.mpr
  intro x
  induction x using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty', coclosedCompact_eq_cocompact,
      ← cobounded_eq_cocompact]
    refine (OnePoint.continuous_coe.continuousAt.tendsto.comp
      (tendsto_inv₀_cobounded (α := ℂ))).congr' ?_
    have hn : ({0}ᶜ : Set ℂ) ∈ Bornology.cobounded ℂ := by
      rw [cobounded_eq_cocompact]
      exact isCompact_singleton.compl_mem_cocompact
    filter_upwards [hn] with z hz using (invS_ne hz).symm
  | coe z =>
    rw [OnePoint.continuousAt_coe]
    by_cases h : z = 0
    · subst z
      rw [continuousAt_iff_punctured_nhds, Function.comp_apply, invS_zero]
      have ht := OnePoint.tendsto_coe_infty (X := ℂ)
      rw [coclosedCompact_eq_cocompact, ← cobounded_eq_cocompact] at ht
      refine (ht.comp tendsto_inv₀_nhdsNE_zero).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw using (invS_ne hw).symm
    · refine (OnePoint.continuous_coe.continuousAt.comp
        (continuousAt_inv₀ h)).congr ?_
      filter_upwards [eventually_ne_nhds h] with w hw using (invS_ne hw).symm

private def inversion : S ≃ₜ S where
  toFun := invS
  invFun := invS
  left_inv := invS_inv
  right_inv := invS_inv
  continuous_toFun := invS_cont
  continuous_invFun := invS_cont

-- The frame with excluded point a sends z to a + 1/z.
-- Excluding infinity gives the ordinary affine coordinate.
private def frame (p : S) : S ≃ₜ S :=
  p.elim (Homeomorph.refl S) fun a => inversion.trans (Homeomorph.addLeft a).onePointCongr

private def chart (p : S) (z : ℂ) : S := frame p ↑z
private def coord (p x : S) : ℂ := ((frame p).symm x).elim 0 id

private lemma embed (p : S) : IsOpenEmbedding (chart p) :=
  (frame p).isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe

private lemma pole (p : S) : frame p ∞ = p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe a => change (↑(a + 0) : S) = ↑a; rw [add_zero]

private lemma avoids (p : S) (z : ℂ) : chart p z ≠ p :=
  fun h => OnePoint.coe_ne_infty z ((frame p).injective (h.trans (pole p).symm))

private lemma read_chart (p : S) (z : ℂ) : coord p (chart p z) = z := by
  unfold coord chart
  rw [Homeomorph.symm_apply_apply]; rfl

private lemma write_coord {p x : S} (h : x ≠ p) : chart p (coord p x) = x := by
  have e : (frame p).symm x ≠ ∞ := by
    intro he
    apply h
    rw [← (frame p).apply_symm_apply x, he, pole]
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp e
  unfold coord chart
  rw [← hz, OnePoint.elim_some, id_eq, hz, Homeomorph.apply_symm_apply]

private lemma read_cont {p x : S} (h : x ≠ p) : ContinuousAt (coord p) x := by
  rw [← write_coord h, ContinuousAt, ← (embed p).map_nhds_eq, tendsto_map'_iff]
  simp only [Function.comp_def, read_chart]
  exact tendsto_id

private lemma choosePole (x : S) : ∃ p : S, (p = ∞ ∨ p = ↑(0 : ℂ)) ∧ x ≠ p := by
  by_cases h : x = ∞
  · exact ⟨_, Or.inr rfl, h.symm ▸ OnePoint.infty_ne_coe (0 : ℂ)⟩
  · exact ⟨_, Or.inl rfl, h⟩

private def Mer (H : ℂ → S) (x : ℂ) : Prop :=
  ContinuousAt H x ∧ ∀ p, H x ≠ p → AnalyticAt ℂ (coord p ∘ H) x

private def frac (u v : ℂ) : S := if v = 0 then ∞ else ↑(u / v)

private lemma chart_zero (a : ℂ) : chart ↑a 0 = ∞ := by
  change (Homeomorph.addLeft a).onePointCongr (invS ↑(0 : ℂ)) = _
  rw [invS_zero]; rfl

private lemma chart_ne (a : ℂ) {z : ℂ} (hz : z ≠ 0) :
    chart ↑a z = ↑(a + z⁻¹) := by
  change (Homeomorph.addLeft a).onePointCongr (invS ↑z) = _
  rw [invS_ne hz]; rfl

private lemma frac_chart (a u v : ℂ) (h : u - a * v ≠ 0) :
    chart ↑a (v / (u - a * v)) = frac u v := by
  by_cases e : v = 0
  · simp [e, frac, chart_zero]
  rw [chart_ne _ (div_ne_zero e h), frac, if_neg e, inv_div]
  congr 1
  field_simp
  ring

private lemma mer_pair {H : ℂ → S} {x : ℂ} {u v : ℂ → ℂ}
    (hu : AnalyticAt ℂ u x) (hv : AnalyticAt ℂ v x)
    (hn : v x = 0 → u x ≠ 0) (he : ∀ᶠ z in 𝓝 x, H z = frac (u z) (v z)) : Mer H x := by
  have aux (p : S) (hp : H x ≠ p) :
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g x ∧ H =ᶠ[𝓝 x] chart p ∘ g := by
    rw [he.self_of_nhds] at hp
    induction p using OnePoint.rec with
    | infty =>
      have h : v x ≠ 0 := fun e => hp (by simp [frac, e])
      refine ⟨_, hu.div hv h, ?_⟩
      filter_upwards [he, hv.continuousAt.eventually_ne h] with z hz h'
      rw [hz, frac, if_neg h']; rfl
    | coe a =>
      have h : u x - a * v x ≠ 0 := by
        by_cases e : v x = 0
        · simpa [e] using hn e
        exact fun t => hp (by rw [frac, if_neg e, (div_eq_iff e).mpr (sub_eq_zero.mp t)])
      have d : AnalyticAt ℂ (fun z => u z - a * v z) x :=
        hu.sub (analyticAt_const.mul hv)
      refine ⟨_, hv.div d h, ?_⟩
      filter_upwards [he, d.continuousAt.eventually_ne h] with z hz h'
      exact hz.trans (frac_chart _ _ _ h').symm
  constructor
  · obtain ⟨p, -, hp⟩ := choosePole (H x)
    obtain ⟨g, hg, e⟩ := aux p hp
    exact ((embed p).continuous.continuousAt.comp hg.continuousAt).congr e.symm
  · intro p hp
    obtain ⟨g, hg, e⟩ := aux p hp
    apply hg.congr
    filter_upwards [e] with z hz
    rw [Function.comp_apply, hz, Function.comp_apply, read_chart]

private lemma mer_chart (p : S) (x : ℂ) : Mer (chart p) x := by
  induction p using OnePoint.rec with
  | infty =>
    exact mer_pair (u := id) (v := fun _ => 1) analyticAt_id analyticAt_const
      (by simp) (Eventually.of_forall fun z => by simp [frac]; rfl)
  | coe a =>
    refine mer_pair (u := fun z => a * z + 1) (v := id)
      (((analyticAt_const (v := a)).mul analyticAt_id).add (analyticAt_const (v := (1 : ℂ)))) analyticAt_id
      (by intro h; change x = 0 at h; simp [h]) (Eventually.of_forall fun z => ?_)
    simpa using frac_chart a (a * z + 1) z (by simp)

private lemma Mer.comp {H : ℂ → S} {g : ℂ → ℂ} {x : ℂ}
    (h : Mer H (g x)) (hg : AnalyticAt ℂ g x) : Mer (H ∘ g) x :=
  ⟨h.1.comp hg.continuousAt, fun p hp => (h.2 p hp).comp hg⟩

private lemma Mer.congr {H G : ℂ → S} {x : ℂ} (h : Mer H x) (e : H =ᶠ[𝓝 x] G) :
    Mer G x :=
  ⟨h.1.congr e, fun p hp => (h.2 p (e.eq_of_nhds.symm ▸ hp)).congr (e.fun_comp _)⟩

private def Good (f : S → S) : Prop :=
  ∀ (H : ℂ → S) x, Mer H x → Mer (f ∘ H) x

private lemma Good.iter {f : S → S} (hf : Good f) (n : ℕ) : Good f^[n] := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih =>
    rw [Function.iterate_succ']
    exact fun H x h => hf _ _ (ih H x h)

private lemma chart_eq {p : S} {H : ℂ → S} {x : ℂ} (hc : ContinuousAt H x)
    (hp : H x ≠ p) : chart p ∘ (coord p ∘ H) =ᶠ[𝓝 x] H := by
  filter_upwards [hc.eventually_ne hp] with z hz using write_coord hz

private lemma good_of_charts {f : S → S}
    (h : ∀ p : S, p = ∞ ∨ p = ↑(0 : ℂ) → ∀ z, Mer (f ∘ chart p) z) : Good f := by
  intro H x hx
  obtain ⟨p, hp, e⟩ := choosePole (H x)
  exact ((h p hp (coord p (H x))).comp (hx.2 p e)).congr ((chart_eq hx.1 e).fun_comp f)

open Polynomial in
private lemma reversed {z : ℂ} (hz : z ≠ 0) (P : Polynomial ℂ)
    {n : ℕ} (hn : P.natDegree ≤ n) :
    (reflect n P).eval z * (z⁻¹) ^ n = P.eval z⁻¹ := by
  let : Invertible (z⁻¹) := invertibleOfNonzero (inv_ne_zero hz)
  simpa [invOf_eq_inv, eval₂_eq_eval_map] using
    eval₂_reflect_mul_pow (RingHom.id ℂ) z⁻¹ n P hn

open Polynomial in
private lemma rationalGood {P Q : Polynomial ℂ} (hpq : IsCoprime P Q) :
    Good (ratMap P Q) := by
  have nz (z : ℂ) (h : Q.eval z = 0) : P.eval z ≠ 0 := by
    intro e
    obtain ⟨a, b, hab⟩ := hpq
    have := congrArg (fun R : Polynomial ℂ => R.eval z) hab
    simp [e, h] at this
  apply good_of_charts
  rintro p (rfl | rfl) x
  · exact mer_pair (P.differentiable.analyticAt x) (Q.differentiable.analyticAt x)
      (nz x) (Eventually.of_forall fun _ => rfl)
  by_cases hx : x = 0
  · subst x
    let n := max P.natDegree Q.natDegree
    have en : ((reflect n Q).eval 0 = 0 → (reflect n P).eval 0 ≠ 0) ∧
        ratMap P Q ∞ = frac ((reflect n P).eval 0) ((reflect n Q).eval 0) := by
      rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero,
        coeff_reflect, coeff_reflect, revAt_zero]
      by_cases hP : P = 0
      · subst P
        have hQ : Q ≠ 0 := fun h => not_isCoprime_zero_zero (h ▸ hpq)
        simp [n, ratMap, frac, hQ, coeff_natDegree, leadingCoeff_ne_zero.mpr hQ]
      by_cases hQ : Q = 0
      · subst Q
        simp [n, ratMap, frac, hP, coeff_natDegree, leadingCoeff_ne_zero.mpr hP]
      rcases lt_trichotomy P.natDegree Q.natDegree with h | h | h
      · simp [n, max_eq_right h.le, coeff_eq_zero_of_natDegree_lt h, coeff_natDegree,
          ratMap, frac, degree_lt_degree h, leadingCoeff_ne_zero.mpr hQ]
      · have hd : P.degree = Q.degree := by
          rw [degree_eq_natDegree hP, degree_eq_natDegree hQ, h]
        have hn : n = P.natDegree := max_eq_left h.ge
        rw [hn, coeff_natDegree, h, coeff_natDegree]
        simp [ratMap, frac, hd, leadingCoeff_ne_zero.mpr hQ]
      · have hd := degree_lt_degree h
        simp [n, max_eq_left h.le, coeff_eq_zero_of_natDegree_lt h, coeff_natDegree,
          ratMap, frac, hd.not_gt, hd.ne', leadingCoeff_ne_zero.mpr hP]
    refine mer_pair ((reflect n P).differentiable.analyticAt 0)
      ((reflect n Q).differentiable.analyticAt 0) en.1 (Eventually.of_forall fun z => ?_)
    by_cases hz : z = 0
    · rw [hz, Function.comp_apply, chart_zero]; exact en.2
    rw [Function.comp_apply, chart_ne _ hz, zero_add]
    simp only [ratMap]
    rw [← reversed hz P (show P.natDegree ≤ n from le_max_left _ _),
      ← reversed hz Q (show Q.natDegree ≤ n from le_max_right _ _)]
    have he := pow_ne_zero n hz
    simp [frac, he, mul_div_mul_right]
  · have he : chart (↑(0 : ℂ)) x ≠ ∞ := by rw [chart_ne _ hx]; simp
    have h := mer_chart (↑(0 : ℂ)) x
    have a := h.2 ∞ he
    have b (z) : Mer (ratMap P Q ∘ chart ∞) z :=
      mer_pair (P.differentiable.analyticAt z) (Q.differentiable.analyticAt z)
        (nz z) (Eventually.of_forall fun _ => rfl)
    exact ((b _).comp a).congr ((chart_eq h.1 he).fun_comp _)

private lemma Mer.open_or_const {H : ℂ → S} {x : ℂ} (h : Mer H x) :
    (∀ᶠ z in 𝓝 x, H z = H x) ∨ 𝓝 (H x) ≤ Filter.map H (𝓝 x) := by
  obtain ⟨p, -, hp⟩ := choosePole (H x)
  have e := chart_eq h.1 hp
  rcases (h.2 p hp).eventually_constant_or_nhds_le_map_nhds with he | ho
  · left
    filter_upwards [e, he] with z hz he'
    exact hz.symm.trans ((congrArg (chart p) he').trans e.eq_of_nhds)
  · right
    have t := map_mono (m := chart p) ho
    rw [(embed p).map_nhds_eq, map_map, map_congr e] at t
    simpa only [Function.comp_apply, write_coord hp] using t

private lemma merOpen {H : ℂ → S} (h : ∀ x, Mer H x)
    (hn : ∃ x y, H x ≠ H y) : IsOpenMap H := by
  apply IsOpenMap.of_nhds_le
  intro x
  refine (h x).open_or_const.resolve_left fun he => ?_
  let A := {z | H z = H x}
  have cl : IsClosed A := isClosed_eq (continuous_iff_continuousAt.mpr fun z => (h z).1)
    continuous_const
  have c : IsClosed (interior A) := by
    apply isClosed_iff_frequently.mpr
    intro y hy
    have ey : H y = H x := closure_minimal interior_subset cl (mem_closure_iff_frequently.mpr hy)
    obtain ⟨p, -, hp⟩ := choosePole (H y)
    have e := chart_eq (h y).1 hp
    rcases ((h y).2 p hp).eventually_eq_or_eventually_ne
        (analyticAt_const (v := coord p (H y))) with ha | ha
    · apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [ha, e] with z hz ez
      exact ez.symm.trans ((congrArg (chart p) hz).trans ((write_coord hp).trans ey))
    · by_contra hno
      have h' := (eventually_nhdsWithin_iff.mp ha)
      obtain ⟨z, hz, he'⟩ := (hy.and_eventually h').exists
      have hzA : z ∈ A := interior_subset hz
      exact he' (show z ≠ y from fun t => hno (t ▸ hz))
        (congrArg (coord p) (hzA.trans ey.symm))
  have hall := IsClopen.eq_univ ⟨c, isOpen_interior⟩
    ⟨x, mem_interior_iff_mem_nhds.mpr he⟩
  have eq (z) : H z = H x := by
    have hzI : z ∈ interior A := hall.symm ▸ mem_univ z
    have hzA : z ∈ A := interior_subset hzI
    exact hzA
  obtain ⟨a, b, hab⟩ := hn
  exact hab ((eq a).trans (eq b).symm)

private abbrev Basic (p : S) := p = ∞ ∨ p = ↑(0 : ℂ)

private lemma root_inv {z : ℂ} (h : z ≠ 0) :
    Real.sqrt (1 + ‖z⁻¹‖ ^ 2) = Real.sqrt (1 + ‖z‖ ^ 2) / ‖z‖ := by
  have h' := norm_pos_iff.mpr h
  rw [show 1 + ‖z⁻¹‖ ^ 2 = (1 + ‖z‖ ^ 2) / ‖z‖ ^ 2 by
    rw [norm_inv]; field_simp; ring, Real.sqrt_div (by positivity),
    Real.sqrt_sq (norm_nonneg _)]

private lemma chord_bound {p : S} (hp : Basic p) (z w : ℂ) :
    chordal (chart p z) (chart p w) ≤ 2 * dist z w := by
  have b (t : ℂ) : 1 ≤ Real.sqrt (1 + ‖t‖ ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖t‖])
  have e : chordal (chart p z) (chart p w) =
      2 * ‖z - w‖ / (Real.sqrt (1 + ‖z‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2)) := by
    rcases hp with rfl | rfl
    · rfl
    by_cases hz : z = 0
    · subst z
      by_cases hw : w = 0
      · simp [hw, chart_zero, chordal]
      rw [chart_zero, chart_ne _ hw, zero_add]
      simp only [chordal]
      rw [root_inv hw]
      simp [div_div_eq_mul_div]
    rw [chart_ne _ hz, zero_add]
    by_cases hw : w = 0
    · subst w
      rw [chart_zero]
      simp only [chordal]
      rw [root_inv hz]
      simp [div_div_eq_mul_div]
    rw [chart_ne _ hw, zero_add]
    simp only [chordal]
    rw [root_inv hz, root_inv hw, inv_sub_inv hz hw, norm_div, norm_mul, norm_sub_rev w z]
    have hz' := norm_pos_iff.mpr hz
    have hw' := norm_pos_iff.mpr hw
    field_simp
  rw [e, dist_eq_norm]
  exact div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le (b z) (b w))

private lemma boundedLip {g : ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hg : ∀ x ∈ ball a (3 * r), AnalyticAt ℂ g x)
    (hb : ∀ x ∈ ball a (3 * r), ‖g x‖ < 2) {x y : ℂ}
    (hx : x ∈ closedBall a r) (hy : y ∈ closedBall a r) :
    dist (g x) (g y) ≤ 2 / r * dist x y := by
  have sub (z) (hz : z ∈ closedBall a r) : closedBall z r ⊆ ball a (3 * r) := by
    intro w hw
    have h₁ := dist_triangle w z a
    have h₂ := mem_closedBall.mp hw
    have h₃ := mem_closedBall.mp hz
    exact mem_ball.mpr (by linarith)
  have hd : DifferentiableOn ℂ g (ball a (3 * r)) :=
    fun z hz => (hg z hz).differentiableAt.differentiableWithinAt
  rw [dist_eq_norm, dist_eq_norm]
  apply (convex_closedBall a r).norm_image_sub_le_of_norm_deriv_le
    (𝕜 := ℂ) (fun z hz => (hg z (sub z hz (mem_closedBall_self hr.le))).differentiableAt) _ hy hx
  intro z hz
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (hd.diffContOnCl_ball (sub z hz)) fun w hw =>
      (hb w (sub z hz (sphere_subset_closedBall hw))).le

private lemma boundedSubseq {g : ℕ → ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hg : ∀ n x, x ∈ ball a (3 * r) → AnalyticAt ℂ (g n) x ∧ ‖g n x‖ < 2) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ G : ℂ → ℂ, ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ x ∈ closedBall a r, dist (g (φ n) x) (G x) < ε := by
  let K := closedBall a r
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall a r)
  have hK (x : K) := (closedBall_subset_ball (by linarith : r < 3 * r)) x.property
  let F (n : ℕ) : BoundedContinuousFunction K ℂ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => g n x, continuous_iff_continuousAt.mpr fun x =>
      (hg n _ (hK x)).1.continuousAt.comp continuous_subtype_val.continuousAt⟩
  have hc : IsCompact (closure (range F)) := by
    apply BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℂ) 2)
      (isCompact_closedBall _ _)
    · rintro _ x ⟨n, rfl⟩
      exact mem_closedBall.mpr (by rw [dist_zero_right]; exact (hg n _ (hK x)).2.le)
    intro x
    apply Metric.equicontinuousAt_iff.mpr
    intro ε hε
    refine ⟨ε / (2 / r), by positivity, fun y hy => ?_⟩
    rintro ⟨_, n, rfl⟩
    refine (boundedLip hr (fun z hz => (hg n z hz).1)
      (fun z hz => (hg n z hz).2) x.property y.property).trans_lt ?_
    rw [dist_comm] at hy
    exact (lt_div_iff₀' (by positivity : 0 < 2 / r)).mp hy
  obtain ⟨G, -, φ, hφ, he⟩ := hc.tendsto_subseq (x := F) fun n => subset_closure ⟨n, rfl⟩
  refine ⟨φ, hφ, fun z => if h : z ∈ K then G ⟨z, h⟩ else 0, fun ε hε => ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp he ε hε] with n hn
  intro z hz
  rw [dif_pos hz]
  exact (BoundedContinuousFunction.dist_coe_le_dist (f := F (φ n)) (g := G)
    (⟨z, hz⟩ : K)).trans_lt hn

private lemma dichotomy (P : ℕ → Prop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ((∀ n, P (φ n)) ∨ (∀ n, ¬P (φ n))) := by
  by_cases h : ∃ᶠ n in atTop, P n
  · obtain ⟨φ, hφ, e⟩ := extraction_of_frequently_atTop h
    exact ⟨φ, hφ, Or.inl e⟩
  obtain ⟨φ, hφ, e⟩ := extraction_of_frequently_atTop (not_frequently.mp h).frequently
  exact ⟨φ, hφ, Or.inr e⟩

private lemma normalSmall {f : S → S} (hf : Good f) (q : S) (a : ℂ)
    {r : ℝ} (hr : 0 < r)
    (hb : ∀ n : ℕ, ∃ p, Basic p ∧ ∀ z ∈ ball a (3 * r),
      f^[n] (chart q z) ∈ chart p '' ball 0 2) :
    NormalOn f (chart q '' ball a r) := by
  intro s
  choose p hp hb' using hb
  obtain ⟨ψ, hψ, e⟩ := dichotomy fun k => p (s k) = ∞
  obtain ⟨b, hbasic, eq⟩ : ∃ b, Basic b ∧ ∀ k, p (s (ψ k)) = b := by
    rcases e with he | he
    · exact ⟨_, Or.inl rfl, he⟩
    · exact ⟨_, Or.inr rfl, fun k => (hp _).resolve_left (he k)⟩
  let H (k) := f^[s (ψ k)] ∘ chart q
  let g (k) := coord b ∘ H k
  have h (k z) (hz : z ∈ ball a (3 * r)) :
      (AnalyticAt ℂ (g k) z ∧ ‖g k z‖ < 2) ∧ chart b (g k z) = H k z := by
    have t : H k z ∈ chart b '' ball 0 2 := by rw [← eq k]; exact hb' _ _ hz
    obtain ⟨v, hv, ev⟩ := t
    have ne : H k z ≠ b := ev ▸ avoids b v
    refine ⟨⟨(hf.iter _ _ _ (mer_chart q z)).2 b ne, ?_⟩, write_coord ne⟩
    change ‖coord b (H k z)‖ < 2
    rw [← ev, read_chart]
    simpa using hv
  obtain ⟨φ, hφ, G, hG⟩ := boundedSubseq (g := g) hr fun k z hz => (h k z hz).1
  refine ⟨ψ ∘ φ, hψ.comp hφ, chart b ∘ G ∘ coord q, fun K hK _ ε hε => ?_⟩
  apply eventually_atTop.mp
  filter_upwards [hG (ε / 2) (by positivity)] with k hk
  intro x hx
  obtain ⟨z, hz, rfl⟩ := hK hx
  change chordal (H (φ k) z) (chart b (G (coord q (chart q z)))) < ε
  rw [read_chart, ← (h _ _ (ball_subset_ball (by linarith : r ≤ 3 * r) hz)).2]
  exact (chord_bound hbasic _ _).trans_lt (by linarith [hk z (ball_subset_closedBall hz)])

local instance sphereMetric : MetricSpace S := by
  letI : TopologicalSpace.MetrizableSpace S :=
    (onePointEquivSphereOfFinrankEq (V := ℂ) (ι := Fin 3)
      (by simp)).isEmbedding.metrizableSpace
  exact TopologicalSpace.metrizableSpaceMetric S

private lemma smallCover : ∃ δ > 0, ∀ x : S, ∃ p, Basic p ∧
    ball x δ ⊆ chart p '' ball 0 2 := by
  let C := fun p : {p // Basic p} => chart p.val '' ball 0 2
  have cover : univ ⊆ ⋃ p, C p := by
    intro x _
    induction x using OnePoint.rec with
    | infty =>
      exact mem_iUnion.mpr ⟨⟨_, Or.inr rfl⟩, 0, by simp, chart_zero _⟩
    | coe z =>
      by_cases hz : ‖z‖ < 2
      · exact mem_iUnion.mpr ⟨⟨_, Or.inl rfl⟩, z, by simpa using hz, rfl⟩
      have h : 0 < ‖z‖ := by linarith
      refine mem_iUnion.mpr ⟨⟨_, Or.inr rfl⟩, z⁻¹, ?_, ?_⟩
      · rw [mem_ball, dist_zero_right, norm_inv, inv_eq_one_div, div_lt_iff₀ h]; linarith
      · rw [chart_ne _ (inv_ne_zero (norm_pos_iff.mp h)), inv_inv, zero_add]
  obtain ⟨δ, hd, he⟩ := lebesgue_number_lemma_of_metric (c := C) isCompact_univ
    (fun p => (embed p.val).isOpenMap _ isOpen_ball) cover
  exact ⟨δ, hd, fun x => by obtain ⟨p, hp⟩ := he x (mem_univ x); exact ⟨_, p.property, hp⟩⟩

-- Maximize the distance to the boundary divided by the separation of a pair
-- whose images differ by at least δ. After rescaling the pair to 0 and 1,
-- points less than half a unit apart have close images on the larger disk.
private lemma selectPair (F : ℂ → S) (hc : Continuous F) {a : ℂ} {R M δ : ℝ}
    (hd : 0 < δ) (hm : 1 ≤ M) {u v : ℂ}
    (hu : dist u a < R / (16 * M)) (hv : dist v a < R / (16 * M))
    (he : δ ≤ dist (F u) (F v)) :
    ∃ x y : ℂ, dist x a ≤ R ∧ dist y a ≤ R ∧ δ ≤ dist (F x) (F y) ∧
      ∀ z w : ℂ, ‖z‖ < M → ‖w‖ < M → dist z w < 1 / 2 →
        dist (F (x + (y - x) * z)) (F (x + (y - x) * w)) < δ := by
  have hm' : 0 < M := by linarith
  rw [lt_div_iff₀ (by positivity)] at hu hv
  have h₁ : dist u a * 16 ≤ dist u a * (16 * M) :=
    mul_le_mul_of_nonneg_left (by linarith) dist_nonneg
  have h₂ : dist v a * 16 ≤ dist v a * (16 * M) :=
    mul_le_mul_of_nonneg_left (by linarith) dist_nonneg
  let K := closedBall a R
  let A := (K ×ˢ K) ∩ {t : ℂ × ℂ | δ ≤ dist (F t.1) (F t.2)}
  have hA : IsCompact A := ((isCompact_closedBall _ _).prod
    (isCompact_closedBall _ _)).inter_right (isClosed_le continuous_const
      ((hc.comp continuous_fst).dist (hc.comp continuous_snd)))
  have hmem : (u,v) ∈ A := ⟨⟨mem_closedBall.mpr (by linarith [dist_nonneg (x := u) (y := a)]),
    mem_closedBall.mpr (by linarith [dist_nonneg (x := v) (y := a)])⟩, he⟩
  have dp {x y : ℂ} (h : δ ≤ dist (F x) (F y)) : 0 < dist x y := by
    apply dist_pos.mpr
    rintro rfl
    rw [dist_self] at h
    linarith
  let D := fun t : ℂ × ℂ => (R - dist t.1 a) / dist t.1 t.2
  have hD : ContinuousOn D A :=
    (continuous_const.sub (continuous_fst.dist continuous_const)).continuousOn.div
      (continuous_fst.dist continuous_snd).continuousOn (fun _ h => (dp h.2).ne')
  obtain ⟨⟨x,y⟩, ⟨⟨hx,hy⟩, hxy⟩, hmax⟩ := hA.exists_isMaxOn ⟨_, hmem⟩ hD
  have d : 0 < dist x y := dp hxy
  have big : 4 * M * dist x y < R - dist x a := by
    apply (lt_div_iff₀ d).mp
    refine lt_of_lt_of_le ?_ (show D (u,v) ≤ D (x,y) from hmax hmem)
    apply (lt_div_iff₀ (dp he)).mpr
    have t := mul_le_mul_of_nonneg_left (dist_triangle_right u v a) hm'.le
    linarith [dist_nonneg (x := u) (y := a), dist_nonneg (x := v) (y := a)]
  let T := fun z => x + (y - x) * z
  have bound (z : ℂ) (hz : ‖z‖ < M) : dist (T z) a < dist x a + M * dist x y := by
    refine (dist_triangle (T z) x a).trans_lt ?_
    rw [show dist (T z) x = dist x y * ‖z‖ by
      unfold T; rw [dist_eq_norm, add_sub_cancel_left, norm_mul, ← dist_eq_norm, dist_comm y]]
    nlinarith
  refine ⟨x, y, mem_closedBall.mp hx, mem_closedBall.mp hy, hxy, ?_⟩
  intro z w hz hw hzw
  by_contra! h
  have hz' := bound z hz
  have hw' := bound w hw
  have hpos := mul_pos hm' d
  have ht : (T z, T w) ∈ A :=
    ⟨⟨mem_closedBall.mpr (by linarith), mem_closedBall.mpr (by linarith)⟩, h⟩
  have e : dist (T z) (T w) = dist x y * dist z w := by
    unfold T
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← mul_sub, norm_mul, ← dist_eq_norm, dist_comm y,
      dist_eq_norm z]
  have hle : (R - dist (T z) a) / dist (T z) (T w) ≤ (R - dist x a) / dist x y :=
    hmax ht
  rw [div_le_div_iff₀ (dp ht.2) d, e] at hle
  have t := le_of_mul_le_mul_right (show (R - dist (T z) a) * dist x y ≤
      ((R - dist x a) * dist z w) * dist x y by linarith) d
  nlinarith [t, hz', big, hpos, d, hzw,
    mul_lt_mul_of_pos_left hzw (show 0 < R - dist x a by linarith only [big, hpos])]

-- One ultrafilter gives compatible limits on all disks. Joint convergence
-- also allows the evaluation point to vary with the index.
private abbrev L : Filter ℕ := (Filter.hyperfilter ℕ).toFilter

private def Joint {Y : Type} [TopologicalSpace Y] (F : ℕ → ℂ → Y) (G : ℂ → Y) :=
  ∀ z, Tendsto (fun t : ℕ × ℂ => F t.1 t.2) (L ×ˢ 𝓝 z) (𝓝 (G z))

private lemma uniformAt {Y : Type} [TopologicalSpace Y] {F : ℕ → ℂ → Y} {G : ℂ → Y}
    (h : Joint F G) {K : Set ℂ} (hk : IsCompact K) {P : ℂ → Y → Prop}
    (hp : ∀ z ∈ K, ∀ᶠ t in 𝓝 (z, G z), P t.1 t.2) :
    ∀ᶠ n in L, ∀ z ∈ K, P z (F n z) := by
  have he : ∀ᶠ t : ℕ × ℂ in L ×ˢ 𝓝ˢ K, P t.2 (F t.1 t.2) :=
    hk.mem_prod_nhdsSet_of_forall fun z hz =>
      (tendsto_snd.prodMk_nhds (h z)).eventually (hp z hz)
  exact he.curry.mono fun _ e => e.self_of_nhdsSet

private lemma jointPoint {Y : Type} [TopologicalSpace Y] {F : ℕ → ℂ → Y} {G : ℂ → Y}
    (h : Joint F G) (x : ℂ) : Tendsto (fun n => F n x) L (𝓝 (G x)) :=
  (h x).comp (tendsto_id.prodMk tendsto_const_nhds)

private lemma jointContinuous {Y : Type} [TopologicalSpace Y] [T3Space Y]
    {F : ℕ → ℂ → Y} {G : ℂ → Y} (h : Joint F G) : Continuous G := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply (closed_nhds_basis (G x)).tendsto_right_iff.mpr
  rintro s ⟨hs, hc⟩
  obtain ⟨p, hp, q, hq, e⟩ := eventually_prod_iff.mp ((h x).eventually hs)
  filter_upwards [hq] with y hy
  exact hc.mem_of_tendsto (jointPoint h y) (hp.mono fun n hn => e hn hy)

private lemma chartLimit {F : ℕ → ℂ → S} {G : ℂ → S} (h : Joint F G)
    (hf : ∀ n z, Mer (F n) z) {x : ℂ} {p : S} (hp : G x ≠ p) :
    ∃ U : Set ℂ, IsOpen U ∧ x ∈ U ∧
      TendstoLocallyUniformlyOn (fun n => coord p ∘ F n) (coord p ∘ G) L U ∧
      ∀ᶠ n in L, DifferentiableOn ℂ (coord p ∘ F n) U ∧ ∀ z ∈ U, F n z ≠ p := by
  have hc := jointContinuous h
  obtain ⟨P, hP, Q, hQ, e⟩ := eventually_prod_iff.mp ((h x).eventually_ne hp)
  obtain ⟨U, hu, ho, hx⟩ := _root_.mem_nhds_iff.mp
    (inter_mem hQ (hc.continuousAt.eventually_ne hp : ∀ᶠ z in 𝓝 x, G z ≠ p))
  refine ⟨U,ho,hx,?_,?_⟩
  · apply ho.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
    intro z hz
    have c := read_cont (show G z ≠ p from (hu hz).2)
    exact (((c.comp (hc.continuousAt (x := z))).tendsto.comp tendsto_snd).prodMk_nhds
      (c.tendsto.comp (h z))).mono_right (nhds_le_uniformity _)
  · filter_upwards [hP] with n hn
    exact ⟨fun z hz => ((hf n z).2 p (e hn (hu hz).1)).differentiableAt.differentiableWithinAt,
      fun z hz => e hn (hu hz).1⟩

private lemma jointMer {F : ℕ → ℂ → S} {G : ℂ → S} (h : Joint F G)
    (hf : ∀ n z, Mer (F n) z) (x : ℂ) : Mer G x := by
  refine ⟨(jointContinuous h).continuousAt, fun p hp => ?_⟩
  obtain ⟨U, ho, hx, ht, hd⟩ := chartLimit h hf hp
  exact (ht.differentiableOn (hd.mono fun _ e => e.1) ho).analyticAt (ho.mem_nhds hx)

private lemma normalLimit {F : ℕ → ℂ → S} (hf : ∀ n z, Mer (F n) z)
    {δ : ℝ} (hd : 0 < δ) (cover : ∀ x : S, ∃ p, Basic p ∧ ball x δ ⊆ chart p '' ball 0 2)
    (sep : ∀ n, δ ≤ dist (F n 0) (F n 1))
    (small : ∀ (n : ℕ) (z w : ℂ), ‖z‖ < (n : ℝ) + 1 → ‖w‖ < (n : ℝ) + 1 →
      dist z w < 1 / 2 → dist (F n z) (F n w) < δ) :
    ∃ G, Joint F G ∧ (∀ z, Mer G z) ∧ IsOpenMap G := by
  let G := fun z => ((Filter.hyperfilter ℕ).map (fun n => F n z)).lim
  have lim (z) : Tendsto (fun n => F n z) L (𝓝 (G z)) :=
    Ultrafilter.le_nhds_lim ((Filter.hyperfilter ℕ).map (fun n => F n z))
  have j : Joint F G := by
    intro z
    let A := fun n p => ∀ w ∈ ball z (3 * (1 / 8)), F n w ∈ chart p '' ball 0 2
    have aux : ∀ᶠ n in L, A n ∞ ∨ A n ↑(0 : ℂ) := by
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        (eventually_gt_atTop ‖z‖) |>.filter_mono Nat.hyperfilter_le_atTop] with n hn
      obtain ⟨p, hp, hm⟩ := cover (F n z)
      have ha : A n p := by
        intro w hw
        rw [mem_ball, dist_eq_norm] at hw
        apply hm
        rw [mem_ball]
        exact small n w z (by linarith [norm_le_norm_sub_add w z])
          (by linarith) (by rw [dist_eq_norm]; linarith)
      rcases hp with rfl | rfl
      · exact Or.inl ha
      · exact Or.inr ha
    obtain ⟨p, hA⟩ : ∃ p, ∀ᶠ n in L, A n p := by
      rcases Ultrafilter.eventually_or.mp aux with h | h <;> exact ⟨_, h⟩
    let g := fun n => coord p ∘ F n
    have ha (n) (hn : A n p) (w) (hw : w ∈ ball z (3 * (1 / 8))) :
        (AnalyticAt ℂ (g n) w ∧ ‖g n w‖ < 2) ∧ chart p (g n w) = F n w := by
      obtain ⟨v, hv, ev⟩ := hn w hw
      have ne : F n w ≠ p := ev ▸ avoids p v
      refine ⟨⟨(hf n w).2 p ne, ?_⟩, write_coord ne⟩
      change ‖coord p (F n w)‖ < _
      rw [← ev, read_chart]
      simpa using hv
    have hz : ∀ᶠ n in L, chart p (g n z) = F n z ∧ ‖g n z‖ < 2 := by
      filter_upwards [hA] with n hn
      have t := ha n hn z (mem_ball_self (by norm_num))
      exact ⟨t.2, t.1.2⟩
    have hmem : G z ∈ chart p '' closedBall 0 2 := by
      apply ((isCompact_closedBall _ _).image (embed p).continuous).isClosed.mem_of_tendsto (lim z)
      filter_upwards [hz] with n hn
      exact ⟨g n z, by simpa using hn.2.le, hn.1⟩
    obtain ⟨v, -, ev⟩ := hmem
    have hne : G z ≠ p := ev ▸ avoids p v
    have lt : Tendsto (fun t : ℕ × ℂ => g t.1 t.2) (L ×ˢ 𝓝 z) (𝓝 (coord p (G z))) := by
      have h₁ : Tendsto (fun t : ℕ × ℂ => g t.1 z) (L ×ˢ 𝓝 z) (𝓝 (coord p (G z))) :=
        ((read_cont hne).tendsto.comp (lim z)).comp tendsto_fst
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [tendsto_fst.eventually hA,
        tendsto_snd.eventually (ball_mem_nhds z (by norm_num : (0 : ℝ) < 1 / 8)),
        tendsto_snd.eventually (ball_mem_nhds z (by positivity : 0 < ε / 32)),
        Metric.tendsto_nhds.mp h₁ (ε / 2) (by positivity)] with t hn hw hw' hh
      have hl := boundedLip (g := g t.1) (by norm_num : (0 : ℝ) < 1 / 8)
        (fun w e => (ha _ hn w e).1.1) (fun w e => (ha _ hn w e).1.2)
        (ball_subset_closedBall hw) (mem_closedBall_self (by norm_num))
      exact (dist_triangle _ (g t.1 z) _).trans_lt (by linarith [mem_ball.mp hw'])
    rw [← write_coord hne]
    apply (((embed p).continuous.tendsto _).comp lt).congr'
    filter_upwards [tendsto_fst.eventually hA, tendsto_snd.eventually
      (ball_mem_nhds z (by norm_num : (0 : ℝ) < 3 * (1 / 8)))] with t hn hw
    exact (ha _ hn _ hw).2
  have h := jointMer j hf
  refine ⟨G, j, h, merOpen h ⟨0, 1, ?_⟩⟩
  exact dist_pos.mp (hd.trans_le (ge_of_tendsto ((lim 0).dist (lim 1))
    (Eventually.of_forall sep)))

private lemma rescale {f : S → S} (hf : Good f) (p : S) (a : ℂ)
    (hj : chart p a ∈ julia f) :
    ∃ (n : ℕ → ℕ) (T : ℕ → ℂ → ℂ) (G : ℂ → S),
      (∀ i, Differentiable ℂ (T i)) ∧ Joint T (fun _ => a) ∧
      Joint (fun i => f^[n i] ∘ chart p ∘ T i) G ∧ (∀ z, Mer G z) ∧ IsOpenMap G := by
  obtain ⟨δ, hd, cover⟩ := smallCover
  let F := fun n : ℕ => f^[n] ∘ chart p
  have hm (n z) : Mer (F n) z := hf.iter n _ z (mer_chart p z)
  let M := fun i : ℕ => (i : ℝ) + 1
  let R := fun i => 1 / M i
  have pick (i : ℕ) : ∃ (n : ℕ) (x y : ℂ), dist x a ≤ R i ∧ dist y a ≤ R i ∧
      δ ≤ dist (F n x) (F n y) ∧ ∀ z w : ℂ, ‖z‖ < M i → ‖w‖ < M i →
        dist z w < 1 / 2 → dist (F n (x + (y - x) * z)) (F n (x + (y - x) * w)) < δ := by
    let r := R i / (16 * M i) / 3
    have hr : 0 < r := by unfold r R M; positivity
    obtain ⟨n,u,hu,e⟩ : ∃ n u, u ∈ ball a (3*r) ∧ δ ≤ dist (F n u) (F n a) := by
      by_contra! h
      apply hj _ ((embed p).isOpenMap _ isOpen_ball) ⟨a, mem_ball_self hr, rfl⟩
      apply normalSmall hf p a hr
      intro n
      obtain ⟨b, hb, hsub⟩ := cover (F n a)
      exact ⟨b, hb, fun z hz => hsub (mem_ball.mpr (h n z hz))⟩
    refine ⟨n, selectPair (F n) (continuous_iff_continuousAt.mpr fun z => (hm n z).1)
      hd (by unfold M; simp : 1 ≤ M i) ?_ ?_ e⟩
    · rw [mem_ball] at hu
      unfold r at hu
      linarith
    · rw [dist_self]; unfold R M; positivity
  choose n x y hx hy he hs using pick
  let T := fun i (z : ℂ) => x i + (y i - x i) * z
  have ht (i) : Differentiable ℂ (T i) := by unfold T; fun_prop
  have tr : Tendsto R L (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
  have tx : Tendsto x L (𝓝 a) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) hx tr)
  have ty : Tendsto y L (𝓝 a) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) hy tr)
  have jt : Joint T (fun _ => a) := by
    intro z
    have u : Tendsto Prod.fst (L ×ˢ 𝓝 z) L := tendsto_fst
    simpa [T, Function.comp_def] using
      (tx.comp u).add (((ty.comp u).sub (tx.comp u)).mul
        (show Tendsto Prod.snd (L ×ˢ 𝓝 z) (𝓝 z) from tendsto_snd))
  obtain ⟨G,hG,mG,oG⟩ := normalLimit (F := fun i => F (n i) ∘ T i)
    (fun i z => (hm _ _).comp ((ht i).analyticAt z)) hd cover
    (fun i => by simpa [T] using he i) hs
  exact ⟨n, T, G, ht, jt, hG, mG, oG⟩

private lemma goodCont {f : S → S} (hf : Good f) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨p, -, hp⟩ := choosePole x
  rw [← write_coord hp, ContinuousAt, ← (embed p).map_nhds_eq, tendsto_map'_iff]
  exact (hf _ _ (mer_chart p _)).1

private lemma noFlat {X : Type} [TopologicalSpace X] [T1Space X] [PerfectSpace X]
    {H : ℂ → X} (ho : IsOpenMap H) (z : ℂ) : ∃ᶠ w in 𝓝 z, H w ≠ H z := by
  intro h
  have he : ∀ᶠ w in 𝓝 z, H w = H z := by
    filter_upwards [h] with w hw using not_ne_iff.mp hw
  have ht := ho.image_mem_nhds (show {w | H w = H z} ∈ 𝓝 z from he)
  have t : H '' {w | H w = H z} ∈ 𝓝[≠] (H z) := mem_nhdsWithin_of_mem_nhds ht
  obtain ⟨y, ⟨w, hw, rfl⟩, hn⟩ := Filter.nonempty_of_mem
    (inter_mem t (self_mem_nhdsWithin (s := {H z}ᶜ)))
  exact hn hw

private lemma goodOpen {f : S → S} (hf : Good f) (hn : ¬∃ c, ∀ x, f x = c) :
    IsOpenMap f := by
  apply IsOpenMap.of_nhds_le
  intro x
  obtain ⟨p, -, hp⟩ := choosePole x
  have h : ∃ u v, (f ∘ chart p) u ≠ (f ∘ chart p) v := by
    by_contra! he
    apply hn
    refine ⟨f (chart p 0), fun y => ?_⟩
    have hd : DenseRange (chart p) :=
      (frame p).surjective.denseRange.comp OnePoint.denseRange_coe (frame p).continuous
    exact closure_minimal (s := range (chart p)) (t := {z | f z = f (chart p 0)})
      (by rintro _ ⟨z, rfl⟩; exact he z 0) (isClosed_eq (goodCont hf) continuous_const) (hd y)
  have ho := merOpen (fun z => hf _ _ (mer_chart p z)) h
  rw [← write_coord hp, ← (embed p).map_nhds_eq, map_map]
  exact ho.nhds_le _

private lemma juliaClosed (f : S → S) : IsClosed (julia f) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  change ¬∀ U, IsOpen U → x ∈ U → ¬NormalOn f U at hx
  push Not at hx
  obtain ⟨U, hU, hu, h⟩ := hx
  exact mem_of_superset (hU.mem_nhds hu) fun y hy h' => h' U hU hy h

private lemma backward {f : S → S} (ho : IsOpenMap f) {x : S} (hx : f x ∈ julia f) :
    x ∈ julia f := by
  intro U hu hxu hN
  obtain ⟨K, ⟨hk, hc⟩, hsub⟩ := (compact_basis_nhds x).mem_iff.mp (hu.mem_nhds hxu)
  have hi := mem_interior_iff_mem_nhds.mpr (ho.image_mem_nhds hk)
  apply hx _ isOpen_interior hi
  intro s
  obtain ⟨φ, hφ, g, hg⟩ := hN (fun i => s i + 1)
  let t := fun z => if h : z ∈ f '' K then Classical.choose h else x
  have e (z) (hz : z ∈ f '' K) : t z ∈ K ∧ f (t z) = z := by
    unfold t; rw [dif_pos hz]; exact Classical.choose_spec hz
  refine ⟨φ,hφ,g ∘ t, fun V hv _ ε hε => ?_⟩
  obtain ⟨N,h⟩ := hg K hsub hc ε hε
  refine ⟨N, fun k hk' z hz => ?_⟩
  obtain ⟨ht,he⟩ := e z (interior_subset (hv hz))
  have H := h k hk' (t z) ht
  change chordal (f^[s (φ k) + 1] (t z)) (g (t z)) < ε at H
  rw [Function.iterate_succ_apply, he] at H
  exact H

private lemma backIter {f : S → S} (ho : IsOpenMap f) {x : S} (n : ℕ)
    (hx : f^[n] x ∈ julia f) : x ∈ julia f := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hx
    exact ih (backward ho hx)

private lemma iterOpen {f : S → S} (ho : IsOpenMap f) (n : ℕ) : IsOpenMap f^[n] := by
  induction n with
  | zero => exact IsOpenMap.id
  | succ n ih => rw [Function.iterate_succ']; exact ho.comp ih

private def Back (f : S → S) (x : S) : Set S := {y | ∃ n : ℕ, 0 < n ∧ f^[n] y = x}

private lemma picardHit {G : ℂ → S} (hm : ∀ z, Mer G z) (ho : IsOpenMap G)
    {a b c : S} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    a ∈ range G ∨ b ∈ range G ∨ c ∈ range G := by
  by_contra! h
  have ha (z) : G z ≠ a := fun e => h.1 ⟨z,e⟩
  let g := coord a ∘ G
  let u := coord a b
  let v := coord a c
  have eu : chart a u = b := write_coord hab.symm
  have ev : chart a v = c := write_coord hac.symm
  have eg (z) : chart a (g z) = G z := write_coord (ha z)
  have dne : v - u ≠ 0 := sub_ne_zero.mpr fun e =>
    hbc (eu.symm.trans ((congrArg (chart a) e.symm).trans ev))
  have hg : Differentiable ℂ g := fun z => ((hm z).2 a (ha z)).differentiableAt
  have h₀ (z) : (g z - u) / (v - u) ≠ 0 := div_ne_zero (sub_ne_zero.mpr fun e =>
    h.2.1 ⟨z,(eg z).symm.trans ((congrArg (chart a) e).trans eu)⟩) dne
  have h₁ (z) : (g z - u) / (v - u) ≠ 1 := by
    intro e
    have eq : g z = v := sub_left_inj.mp ((div_eq_one_iff_eq dne).mp e)
    exact h.2.2 ⟨z, (eg z).symm.trans ((congrArg (chart a) eq).trans ev)⟩
  apply noFlat ho 0
  apply Eventually.of_forall
  intro z
  have he := picard ((hg.sub (differentiable_const u)).div_const (v - u)) h₀ h₁ z 0
  change (g z - u) / (v - u) = (g 0 - u) / (v - u) at he
  have h' : g z = g 0 := sub_left_inj.mp ((div_left_inj' dne).mp he)
  exact not_ne_iff.mpr ((eg z).symm.trans ((congrArg (chart a) h').trans (eg 0)))

private lemma hitBack {f : S → S} (hs : Function.Surjective f) {x : S}
    (hn : x ∉ Back f x) {G : ℂ → S} (hm : ∀ z, Mer G z) (ho : IsOpenMap G) :
    ∃ z, G z ∈ Back f x := by
  obtain ⟨a,ha⟩ := hs x
  obtain ⟨b,hb⟩ := hs a
  obtain ⟨c,hc⟩ := hs b
  have ea : a ∈ Back f x := ⟨1, one_pos, ha⟩
  have eb : b ∈ Back f x := ⟨2, by decide, (congrArg f hb).trans ha⟩
  have ec : c ∈ Back f x := ⟨3, by decide, (congrArg f ((congrArg f hc).trans hb)).trans ha⟩
  have ax : x ≠ a := fun e => hn (e.symm ▸ ea)
  have bx : x ≠ b := fun e => hn (e.symm ▸ eb)
  have ab : a ≠ b := fun e => ax (ha.symm.trans ((congrArg f e).trans hb))
  have ac : a ≠ c := fun e => bx (ha.symm.trans ((congrArg f e).trans hc))
  have bc : b ≠ c := fun e => ab (hb.symm.trans ((congrArg f e).trans hc))
  rcases picardHit hm ho ab ac bc with ⟨z,rfl⟩ | ⟨z,rfl⟩ | ⟨z,rfl⟩
  · exact ⟨z,ea⟩
  · exact ⟨z,eb⟩
  · exact ⟨z,ec⟩

private lemma uc {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {U K : Set ℂ}
    (h : TendstoLocallyUniformlyOn F g L U) (ho : IsOpen U) (hs : K ⊆ U) (hk : IsCompact K)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in L, ∀ z ∈ K, dist (g z) (F n z) < ε :=
  Metric.tendstoUniformlyOn_iff.mp
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mp h K hs hk) ε he

private lemma notFlatCoord {G : ℂ → S} (hg : ∀ z, Mer G z) (ho : IsOpenMap G)
    {z : ℂ} {p : S} (hp : G z ≠ p) :
    ∃ᶠ w in 𝓝 z, (coord p ∘ G) w ≠ (coord p ∘ G) z := by
  apply ((noFlat ho z).and_eventually ((hg z).1.eventually_ne hp)).mono
  rintro w ⟨hw,h⟩ e
  exact hw ((write_coord h).symm.trans ((congrArg (chart p) e).trans (write_coord hp)))

private lemma stableHit {F : ℕ → ℂ → S} {G : ℂ → S} (h : Joint F G)
    (hf : ∀ n z, Mer (F n) z) (hg : ∀ z, Mer G z) (ho : IsOpenMap G) (x : ℂ) :
    ∃ K : Set ℂ, IsCompact K ∧ ∀ᶠ n in L, G x ∈ F n '' K := by
  obtain ⟨p, -, hp⟩ := choosePole (G x)
  obtain ⟨U,hU,hx,ht,hd⟩ := chartLimit h hf hp
  let g := coord p ∘ G
  let f := fun n => coord p ∘ F n
  have ha : AnalyticAt ℂ g x := (hg x).2 _ hp
  have hne := (ha.eventually_eq_or_eventually_ne
    (analyticAt_const (v := g x))).resolve_left (by
      intro e
      exact notFlatCoord hg ho hp (by simpa [g, Function.comp_def] using e))
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (hU.mem_nhds hx) (eventually_nhdsWithin_iff.mp hne))
  let K := closedBall x r
  have sub : K ⊆ U := fun _ hz => (hs hz).1
  have hc := (ht.differentiableOn (hd.mono fun _ e => e.1) hU).continuousOn
  have hc' : ContinuousOn (fun z => dist (g z) (g x)) (sphere x r) := by
    intro z hz
    have hgz : ContinuousWithinAt (coord p ∘ G) (sphere x r) z :=
      hc.mono (sphere_subset_closedBall.trans sub) z hz
    exact Filter.Tendsto.dist hgz continuousWithinAt_const
  obtain ⟨y,hy,hmin⟩ := (isCompact_sphere x r).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr.le) hc'
  have he : 0 < dist (g y) (g x) := dist_pos.mpr
    ((hs (sphere_subset_closedBall hy)).2 (show y ≠ x from fun e => by
      rw [mem_sphere, e, dist_self] at hy; linarith))
  refine ⟨K, isCompact_closedBall _ _, ?_⟩
  filter_upwards [hd, uc ht hU sub (isCompact_closedBall x r) (half_pos he)] with n hn hu
  by_contra hn'
  have ne (z) (hz : z ∈ K) : f n z - g x ≠ 0 := by
    apply sub_ne_zero.mpr
    intro e
    exact hn' ⟨z,hz,(write_coord (hn.2 z (sub hz))).symm.trans
      ((congrArg (chart p) e).trans (write_coord hp))⟩
  let m := dist (g y) (g x) / 2
  have hm : 0 < m := half_pos he
  have d : DifferentiableOn ℂ (fun z => (f n z - g x)⁻¹) K :=
    ((hn.1.mono sub).sub (differentiableOn_const _)).inv ne
  have b (z) (hz : z ∈ frontier (ball x r)) : ‖(f n z - g x)⁻¹‖ ≤ m⁻¹ := by
    have hz' := frontier_ball_subset_sphere hz
    rw [norm_inv, ← dist_eq_norm]
    apply (inv_le_inv₀ (dist_pos.mpr (sub_ne_zero.mp
      (ne z (sphere_subset_closedBall hz')))) hm).mpr
    have h₁ : dist (g y) (g x) ≤ dist (g z) (g x) := hmin hz'
    have h₂ : dist (g z) (f n z) < m := hu z (sphere_subset_closedBall hz')
    unfold m at h₂ ⊢
    linarith [dist_triangle (g z) (f n z) (g x)]
  have t := Complex.norm_le_of_forall_mem_frontier_norm_le (Metric.isBounded_ball (x := x) (r := r))
    (d.diffContOnCl_ball (by exact Subset.rfl)) b (subset_closure (mem_ball_self hr))
  have hx' : x ∈ K := mem_closedBall_self hr.le
  rw [norm_inv, ← dist_eq_norm, inv_le_inv₀ (dist_pos.mpr (sub_ne_zero.mp (ne x hx'))) hm,
    dist_comm] at t
  exact t.not_gt (hu x hx')

private lemma denseBack {f : S → S} (hf : Good f) (hs : Function.Surjective f)
    {x : S} (hn : x ∉ Back f x) {y : S} (hy : y ∈ julia f)
    {V : Set S} (hv : V ∈ 𝓝 y) : (V ∩ Back f x).Nonempty := by
  obtain ⟨p, -, hp⟩ := choosePole y
  let a := coord p y
  have e : chart p a = y := write_coord hp
  obtain ⟨n,T,G,ht,jt,hG,hm,ho⟩ := rescale hf p a (e.symm ▸ hy)
  obtain ⟨z,m,hm',he⟩ := hitBack hs hn hm ho
  obtain ⟨K,hk,h⟩ := stableHit hG
    (fun i w => hf.iter _ _ _ ((mer_chart p _).comp ((ht i).analyticAt w))) hm ho z
  have hV : ∀ᶠ i in L, ∀ w ∈ K, chart p (T i w) ∈ V := by
    apply uniformAt jt hk (P := fun _ t => chart p t ∈ V)
    intro w _
    have hv' : V ∈ 𝓝 (chart p a) := by rw [e]; exact hv
    exact (((embed p).continuous.comp (continuous_snd (X := ℂ) (Y := ℂ))).tendsto (w,a)) hv'
  obtain ⟨i, ⟨w,hw,ew⟩, hi⟩ := (h.and hV).exists
  refine ⟨_, hi w hw, m + n i, Nat.add_pos_left hm' _, ?_⟩
  rw [Function.iterate_add_apply]
  exact (congrArg (f^[m]) ew).trans he

private lemma regularNear {G : ℂ → S} (hg : ∀ z, Mer G z) (ho : IsOpenMap G)
    {z : ℂ} {p : S} (hp : G z ≠ p) :
    ∀ᶠ w in 𝓝 z, w ≠ z → deriv (coord p ∘ G) w ≠ 0 := by
  let g := coord p ∘ G
  have h : AnalyticAt ℂ g z := (hg z).2 _ hp
  apply (eventually_nhdsWithin_iff (s := {z}ᶜ)).mp
  refine h.deriv.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun he => ?_
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (he.and h.eventually_analyticAt)
  have hd : DifferentiableOn ℂ g (ball z r) :=
    fun w hw => (hs hw).2.differentiableAt.differentiableWithinAt
  apply notFlatCoord hg ho hp
  filter_upwards [ball_mem_nhds z hr] with w hw
  exact not_ne_iff.mpr (isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball z r).isPreconnected hd (fun _ h' => (hs h').1) hw (mem_ball_self hr))

private def critical (G : ℂ → S) := {z | G z ≠ ∞ ∧ deriv (coord ∞ ∘ G) z = 0}

private lemma countCritical {G : ℂ → S} (hg : ∀ z, Mer G z) (ho : IsOpenMap G) :
    (critical G).Countable := by
  apply (IsLindelof.of_coe (s := critical G)).countable_of_isDiscrete
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro z hz
  obtain ⟨U,hu,hU,hzU⟩ := _root_.mem_nhds_iff.mp (regularNear hg ho hz.1)
  refine ⟨U,hU,Subset.antisymm (fun w hw => ?_) (singleton_subset_iff.mpr ⟨hzU,hz⟩)⟩
  exact show w = z from Classical.byContradiction fun ne => hu hw.1 ne hw.2.2

private def bad (f : S → S) : Set S :=
  insert ∞ (⋃ n : ℕ, ⋃ p ∈ ({∞, ↑(0 : ℂ)} : Set S),
    (f^[n] ∘ chart p) '' critical (f^[n] ∘ chart p))

private lemma countBad {f : S → S} (hf : Good f) (ho : IsOpenMap f) :
    (bad f).Countable := by
  apply Set.Countable.insert
  apply Set.countable_iUnion
  intro n
  apply Set.Countable.biUnion (s := ({∞, ↑(0 : ℂ)} : Set S)) (by simp)
  intro p _
  exact (countCritical (fun z => hf.iter n _ _ (mer_chart p z))
    ((iterOpen ho n).comp (embed p).isOpenMap)).image _

private lemma backJulia {f : S → S} (ho : IsOpenMap f) {x y : S}
    (hx : x ∈ julia f) (hy : y ∈ Back f x) : y ∈ julia f := by
  obtain ⟨m, -, e⟩ := hy
  exact backIter ho m (e.symm ▸ hx)

private lemma genericPoint {f : S → S} (hf : Good f) (ho : IsOpenMap f)
    (hs : Function.Surjective f) {U : Set S} (hu : IsOpen U)
    (hne : (U ∩ julia f).Nonempty) (hn : ∀ x ∈ U ∩ julia f, x ∉ Back f x) :
    ∃ x ∈ U ∩ julia f, x ∉ bad f := by
  let A := U ∩ julia f
  have hl : IsLocallyClosed A := ⟨U, julia f, hu, juliaClosed f, rfl⟩
  let : LocallyCompactSpace A := hl.locallyCompactSpace
  let : Nonempty A := hne.to_subtype
  by_contra! he
  have hA : A.Countable := (countBad hf ho).mono fun x hx => he x hx
  let : Countable A := hA.to_subtype
  obtain ⟨x,y,hy⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun x : A => {x}) (fun _ => isClosed_singleton) (by ext; simp)
  have hyx : y = x := by
    have hmem : y ∈ ({x} : Set A) := interior_subset hy
    simpa using hmem
  subst x
  obtain ⟨V,hV,e⟩ := (isOpen_induced_iff (f := (Subtype.val : A → S))).mp
    (isOpen_interior (s := ({y} : Set A)))
  have hv : y.val ∈ V := show y ∈ (Subtype.val : A → S) ⁻¹' V from e.symm ▸ hy
  obtain ⟨z,⟨hz,hz'⟩,hback⟩ := denseBack hf hs (hn _ y.property) y.property.2
    ((hV.inter hu).mem_nhds ⟨hv,y.property.1⟩)
  let w : A := ⟨z,hz',backJulia ho y.property.2 hback⟩
  have hw : w ∈ (Subtype.val : A → S) ⁻¹' V := hz
  rw [e] at hw
  have eq : w = y := by
    have hmem : w ∈ ({y} : Set A) := interior_subset hw
    simpa using hmem
  exact hn _ y.property (show y.val ∈ Back f y.val by
    have t : z = y.val := congrArg Subtype.val eq
    exact t ▸ hback)

private lemma regularHit {f : S → S} (hf : Good f) (ho : IsOpenMap f)
    (hs : Function.Surjective f) {x : S} (hx : x ∈ julia f) (hn : x ∉ Back f x)
    (hb : x ∉ bad f) {G : ℂ → S} (hg : ∀ z, Mer G z) (hG : IsOpenMap G) :
    ∃ (m : ℕ) (w : ℂ), 0 < m ∧ f^[m] (G w) = x ∧
      deriv (coord ∞ ∘ f^[m] ∘ G) w ≠ 0 := by
  obtain ⟨z,hz⟩ := hitBack hs hn hg hG
  obtain ⟨p,hp,ne⟩ := choosePole (G z)
  obtain ⟨V,hv,hV,hzV⟩ := _root_.mem_nhds_iff.mp
    ((regularNear hg hG ne).and ((hg z).1.eventually_ne ne))
  have hy := backJulia ho hx hz
  have hny : G z ∉ Back f (G z) := by
    rintro ⟨a,ha,ea⟩
    obtain ⟨b,-,eb⟩ := hz
    apply hn
    refine ⟨a,ha,?_⟩
    rw [← eb, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, ea]
  obtain ⟨_, ⟨w,hw,rfl⟩, m₁, hm₁, he⟩ :=
    denseBack hf hs hny hy ((hG V hV).mem_nhds ⟨z,hzV,rfl⟩)
  have ne' : w ≠ z := fun h => hny ⟨m₁,hm₁,by simpa [h] using he⟩
  obtain ⟨m₂,hm₂,he'⟩ := hz
  let m := m₂ + m₁
  have e : f^[m] (G w) = x := by unfold m; rw [Function.iterate_add_apply, he, he']
  refine ⟨m,w,Nat.add_pos_left hm₂ _,e,?_⟩
  let H := f^[m] ∘ chart p
  let g := coord p ∘ G
  have eq : H (g w) = x := (congrArg (f^[m]) (write_coord (hv hw).2)).trans e
  have hne : H (g w) ≠ ∞ := fun t => hb (Or.inl (eq.symm.trans t))
  have d : deriv (coord ∞ ∘ H) (g w) ≠ 0 := by
    intro h
    apply hb
    exact Or.inr (mem_iUnion.mpr ⟨m, mem_iUnion₂.mpr
      ⟨p, hp.imp_right (fun t => mem_singleton_iff.mpr t), g w, ⟨hne,h⟩, eq⟩⟩)
  have a : AnalyticAt ℂ (coord ∞ ∘ H) (g w) :=
    (hf.iter m _ _ (mer_chart p _)).2 _ hne
  have b : AnalyticAt ℂ g w := (hg w).2 p (hv hw).2
  have hloc : (coord ∞ ∘ H) ∘ g =ᶠ[𝓝 w] coord ∞ ∘ f^[m] ∘ G :=
    (chart_eq (hg w).1 (hv hw).2).fun_comp (coord ∞ ∘ f^[m])
  rw [← hloc.deriv_eq, deriv_comp w a.differentiableAt b.differentiableAt]
  exact mul_ne_zero d ((hv hw).1 ne')

private lemma lowerBound {H : ℂ → ℂ} {a d : ℂ} {r : ℝ}
    (ha : ∀ z ∈ closedBall a r, DifferentiableAt ℂ H z)
    (hb : ∀ z ∈ closedBall a r, dist (deriv H z) d ≤ ‖d‖ / 2)
    {z w} (hz : z ∈ closedBall a r) (hw : w ∈ closedBall a r) :
    ‖d‖ / 2 * dist z w ≤ dist (H z) (H w) := by
  let g := fun x => H x - d * x
  have h (x) (hx : x ∈ closedBall a r) : HasDerivAt g (deriv H x - d) x := by
    simpa [g] using! (ha x hx).hasDerivAt.sub ((hasDerivAt_id' x).const_mul d)
  have b (x) (hx : x ∈ closedBall a r) : ‖deriv g x‖ ≤ ‖d‖ / 2 := by
    rw [(h x hx).deriv, ← dist_eq_norm]; exact hb x hx
  have e := (convex_closedBall a r).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (h x hx).differentiableAt) b hw hz
  have t := norm_sub_le (H z - H w) (g z - g w)
  rw [show H z - H w - (g z - g w) = d * (z - w) by unfold g; ring, norm_mul] at t
  rw [dist_eq_norm, dist_eq_norm]
  linarith

private lemma coverDisk {H : ℂ → ℂ} {a d : ℂ} {r : ℝ} (hr : 0 < r) (hd : 0 < ‖d‖)
    (ha : ∀ z ∈ closedBall a r, DifferentiableAt ℂ H z)
    (hb : ∀ z ∈ closedBall a r, dist (deriv H z) d ≤ ‖d‖ / 2) :
    ball (H a) (‖d‖ / 2 * r / 2) ⊆ H '' closedBall a r := by
  have hx : a ∈ closedBall a r := mem_closedBall_self hr.le
  have he : deriv H a ≠ 0 := by
    intro e
    have h := hb a hx
    rw [e,dist_zero_left] at h
    linarith
  have h : DifferentiableOn ℂ H (closedBall a r) :=
    fun z hz => (ha z hz).differentiableWithinAt
  refine (h.diffContOnCl_ball Subset.rfl).ball_subset_image_closedBall hr ?_ (moving he)
  intro z hz
  have h' := lowerBound ha hb (sphere_subset_closedBall hz) hx
  rwa [mem_sphere.mp hz, dist_eq_norm] at h'

-- The image covers the entire small source disk. A nearest Julia point
-- to the fixed point has a preimage even closer, unless the two coincide.
private lemma expandingReturn {f : S → S} (ho : IsOpenMap f) (U : Set S)
    {a w d : ℂ} {r : ℝ} (hr : 0 < r) (hd : 0 < ‖d‖) (hj : (↑a : S) ∈ julia f)
    {N : ℕ} (hn : 0 < N) (F T : ℂ → ℂ)
    (hF : ∀ z ∈ closedBall w r, DifferentiableAt ℂ F z)
    (hT : Differentiable ℂ T)
    (hE : ∀ z ∈ closedBall w r, f^[N] (↑(T z)) = ↑(F z))
    (hU : ∀ z ∈ closedBall w r, (↑(T z) : S) ∈ U)
    (h₁ : ∀ z ∈ closedBall w r, dist (deriv F z) d ≤ ‖d‖ / 4)
    (h₂ : ∀ z ∈ closedBall w r, ‖deriv T z‖ ≤ ‖d‖ / 4)
    (h₃ : ∀ z ∈ closedBall w r, dist (T z) a < ‖d‖ / 2 * r / 4)
    (h₄ : dist (F w) a < ‖d‖ / 2 * r / 4) :
    ∃ y ∈ U ∩ julia f, y ∈ Back f y := by
  let K := closedBall w r
  have hw : w ∈ K := mem_closedBall_self hr.le
  have b (z) (hz : z ∈ K) : dist (deriv F z) d ≤ ‖d‖ / 2 := by linarith [h₁ z hz]
  have sub := coverDisk hr hd hF b
  have b' (z) (hz : z ∈ K) : dist (deriv (F - T) z) d ≤ ‖d‖ / 2 := by
    rw [deriv_sub (hF z hz) (hT z), dist_eq_norm, sub_right_comm]
    refine (norm_sub_le _ _).trans ?_
    rw [← dist_eq_norm]
    linarith [h₁ z hz,h₂ z hz]
  have s := coverDisk hr hd (H := F - T) (fun z hz => (hF z hz).sub (hT z)) b'
  obtain ⟨v,hv,ev⟩ := s (show (0 : ℂ) ∈ ball ((F - T) w) (‖d‖ / 2 * r / 2) by
    rw [mem_ball, dist_zero_left, Pi.sub_apply, ← dist_eq_norm]
    linarith [dist_triangle_right (F w) (T w) a, h₃ w hw])
  have e : F v = T v := sub_eq_zero.mp ev
  refine ⟨↑(T v),⟨hU v hv,?_⟩, N,hn, (hE v hv).trans (congrArg OnePoint.some e)⟩
  let A := K ∩ (fun z => (↑(T z) : S)) ⁻¹' julia f
  have hc : IsCompact A := (isCompact_closedBall _ _).inter_right
    ((juliaClosed f).preimage (OnePoint.continuous_coe.comp hT.continuous))
  have hit (y : ℂ) (hy : (↑y : S) ∈ julia f) (hy' : y ∈ ball (F w) (‖d‖ / 2 * r / 2)) :
      ∃ z ∈ A, F z = y := by
    obtain ⟨z,hz,he⟩ := sub hy'
    refine ⟨z,⟨hz,backIter ho N ?_⟩,he⟩
    rw [hE z hz, he]; exact hy
  obtain ⟨z,hz,-⟩ := hit a hj (by
    rw [mem_ball, dist_comm]
    linarith [mul_pos hd hr])
  obtain ⟨u,hu,hmin⟩ := hc.exists_isMinOn ⟨z,hz⟩
    (hT.continuous.dist (continuous_const (y := T v))).continuousOn
  obtain ⟨t,ht,et⟩ := hit (T u) hu.2 (by
    rw [mem_ball]; linarith [dist_triangle_right (T u) (F w) a, h₃ u hu.1])
  have low := lowerBound hF b ht.1 hv
  rw [et,e] at low
  have mi : dist (T u) (T v) ≤ dist (T t) (T v) := hmin ht
  have up := (convex_closedBall w r).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hT x) h₂ hv ht.1
  rw [← dist_eq_norm, ← dist_eq_norm] at up
  have eq : t = v := by
    by_contra ne
    linarith [mul_pos hd (dist_pos.mpr ne)]
  exact eq ▸ (show (↑(T t) : S) ∈ julia f from ht.2)

private lemma conclude {f : S → S} (ho : IsOpenMap f)
    {U : Set S} {a w : ℂ} (hu : U ∈ 𝓝 (↑a : S)) (hj : (↑a : S) ∈ julia f)
    {N : ℕ → ℕ} (hn : ∀ i, 0 < N i) {T : ℕ → ℂ → ℂ}
    (ht : ∀ i, Differentiable ℂ (T i)) (jt : Joint T (fun _ => a))
    {G : ℂ → S} (hG : Joint (fun i => f^[N i] ∘ chart ∞ ∘ T i) G)
    (hf : ∀ i z, Mer (f^[N i] ∘ chart ∞ ∘ T i) z)
    (hw : G w = ↑a) (hd : deriv (coord ∞ ∘ G) w ≠ 0) :
    ∃ y ∈ U ∩ julia f, y ∈ Back f y := by
  let H := fun i => f^[N i] ∘ chart ∞ ∘ T i
  let F := fun i => coord ∞ ∘ H i
  let g := coord ∞ ∘ G
  let d := deriv g w
  have hd' : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hp : G w ≠ ∞ := by rw [hw]; exact OnePoint.coe_ne_infty _
  have hg : AnalyticAt ℂ g w := (jointMer hG hf w).2 ∞ hp
  obtain ⟨V,hV,hwV,hc,he⟩ := chartLimit hG hf hp
  have ht' : TendstoLocallyUniformlyOn T (fun _ => a) L V := by
    apply hV.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
    intro z _
    exact (tendsto_const_nhds.prodMk_nhds (jt z)).mono_right (nhds_le_uniformity _)
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (hV.mem_nhds hwV)
      (hg.deriv.continuousAt (ball_mem_nhds d (by positivity : 0 < ‖d‖ / 8))))
  let K := closedBall w r
  have sub : K ⊆ V := fun _ hz => (hs hz).1
  have hk : IsCompact K := isCompact_closedBall _ _
  have h₁ := uc (hc.deriv (he.mono fun _ e => e.1) hV) hV sub hk
    (by positivity : 0 < ‖d‖ / 8)
  have h₂ := uc (ht'.deriv (Eventually.of_forall fun i => (ht i).differentiableOn) hV)
    hV sub hk (by positivity : 0 < ‖d‖ / 4)
  have h₃ := uc ht' hV sub hk (by positivity : 0 < ‖d‖ / 2 * r / 4)
  have e : g w = a := by unfold g; rw [Function.comp_apply,hw]; rfl
  have h₄ : ∀ᶠ i in L, dist (F i w) a < ‖d‖ / 2 * r / 4 := by
    have h : Tendsto (fun i => F i w) L (𝓝 (g w)) := hc.tendsto_at hwV
    rw [e] at h
    exact Metric.tendsto_nhds.mp h _ (by positivity)
  have h₅ : ∀ᶠ i in L, ∀ z ∈ K, (↑(T i z) : S) ∈ U := by
    apply uniformAt jt hk (P := fun _ t => (↑t : S) ∈ U)
    intro z _
    exact ((OnePoint.continuous_coe.comp (continuous_snd (X := ℂ) (Y := ℂ))).tendsto (z,a)) hu
  obtain ⟨i,hi,b₁,b₂,b₃,b₄,b₅⟩ :=
    (he.and (h₁.and (h₂.and (h₃.and (h₄.and h₅))))).exists
  refine expandingReturn ho U hr hd' hj (hn i) (F i) (T i)
    (fun z hz => hi.1.differentiableAt (hV.mem_nhds (sub hz))) (ht i)
    (fun z hz => (write_coord (hi.2 z (sub hz))).symm) b₅ ?_ ?_ ?_ b₄
  · intro z hz
    have h : dist (deriv g z) (deriv (F i) z) < ‖d‖ / 8 := b₁ z hz
    have h' : dist (deriv g z) d < ‖d‖ / 8 := (hs hz).2
    linarith [dist_triangle_left (deriv (F i) z) d (deriv g z)]
  · intro z hz
    have h : dist (deriv (fun _ : ℂ => a) z) (deriv (T i) z) < ‖d‖ / 4 := b₂ z hz
    rw [deriv_const, dist_zero_left] at h
    exact h.le
  · intro z hz
    rw [dist_comm]; exact b₃ z hz

private lemma density {f : S → S} (hf : Good f) (ho : IsOpenMap f)
    {U : Set S} (hu : IsOpen U) (hne : (U ∩ julia f).Nonempty) :
    ∃ y ∈ U ∩ julia f, y ∈ Back f y := by
  have hs : Function.Surjective f := Set.range_eq_univ.mp
    (IsClopen.eq_univ ⟨(isCompact_range (goodCont hf)).isClosed, ho.isOpen_range⟩
      (range_nonempty _))
  by_contra! hn
  obtain ⟨x,hx,hb⟩ := genericPoint hf ho hs hu hne hn
  have ne : x ≠ ∞ := fun t => hb (Or.inl t)
  obtain ⟨a,rfl⟩ := OnePoint.ne_infty_iff_exists.mp ne
  obtain ⟨n,T,G,ht,jt,hG,hg,oG⟩ := rescale hf ∞ a hx.2
  obtain ⟨m,w,hm,e,d⟩ := regularHit hf ho hs hx.2 (hn _ hx) hb hg oG
  let N := fun i => m + n i
  have j : Joint (fun i => f^[N i] ∘ chart ∞ ∘ T i) (f^[m] ∘ G) := by
    intro z
    simpa only [N, Function.iterate_add, Function.comp_def] using
      ((goodCont (hf.iter m)).tendsto (G z)).comp (hG z)
  obtain ⟨y,hy,h⟩ := conclude ho (hu.mem_nhds hx.1) hx.2
    (fun i => Nat.add_pos_left hm (n i)) ht jt j
    (fun i z => hf.iter _ _ _ ((mer_chart ∞ _).comp ((ht i).analyticAt z))) e d
  exact hn y hy h

theorem result : OMA.R_mo_447404_R2.H1 := by
  intro P Q hpq U hu hne
  by_cases h : ∃ c, ∀ x, ratMap P Q x = c
  · obtain ⟨c,hc⟩ := h
    rw [julia_const hc, inter_empty] at hne
    exact False.elim (Set.not_nonempty_empty hne)
  have hf := rationalGood hpq
  exact density hf (goodOpen hf h) hu hne

end FatouJulia
end

theorem OMA.solution : OMA.R_mo_447404_R2.H1 := by
  exact FatouJulia.result
