import OMAStatements.S_mo_429122_c2
import Mathlib

open OMA.S_mo_429122_c2 Set Filter Real
open scoped Topology
noncomputable section

namespace PlaneLift

variable {n : ℕ}

private theorem det_iff (F : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) :
    (jacobian F x).det ≠ 0 ↔ ∀ v, fderiv ℝ F x v = 0 → v = 0 := by
  have e : jacobian F x = LinearMap.toMatrix' (fderiv ℝ F x).toLinearMap := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    rfl
  rw [e, LinearMap.det_toMatrix', ← isUnit_iff_ne_zero,
    ← LinearMap.isUnit_iff_isUnit_det, LinearMap.isUnit_iff_ker_eq_bot,
    LinearMap.ker_eq_bot']
  rfl

private theorem local_image {F : (Fin n → ℝ) → Fin n → ℝ} (h : Admissible F)
    {x : Fin n → ℝ} {s : Set (Fin n → ℝ)} (hs : s ∈ 𝓝 x) : F '' s ∈ 𝓝 (F x) := by
  have hker : LinearMap.ker (fderiv ℝ F x).toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot'.mpr ((det_iff F x).mp (h.det_ne_zero x))
  have hmap := (h.contDiff.hasStrictFDerivAt (x := x) one_ne_zero).map_nhds_eq_of_surj
    (LinearMap.ker_eq_bot_iff_range_eq_top.mp hker)
  rw [← hmap]
  exact image_mem_map hs

private theorem increasing {F : (Fin n → ℝ) → Fin n → ℝ} (h : Admissible F)
    (i : Fin n) : StrictMono (fun x => F x i) := by
  intro x y hxy
  have pos (z : Fin n → ℝ) : 0 < fderiv ℝ F z (y - x) i := by
    have decomp : y - x = ∑ j, (y j - x j) • (Pi.single j 1 : Fin n → ℝ) := by
      simp_rw [← Pi.single_smul', smul_eq_mul, mul_one]
      exact (Finset.univ_sum_single (y - x)).symm
    rw [decomp, map_sum, Finset.sum_apply]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hxy.ne
    exact Finset.sum_pos' (fun k _ => mul_nonneg (sub_nonneg.mpr (hxy.le k))
      (h.partial_pos z i k).le) ⟨j, Finset.mem_univ _, mul_pos
        (sub_pos.mpr (lt_of_le_of_ne (hxy.le j) hj)) (h.partial_pos z i j)⟩
  have m : StrictMono (fun t : ℝ => F (AffineMap.lineMap x y t) i) := by
    apply strictMono_of_deriv_pos
    intro t
    have d := ((h.contDiff.differentiable one_ne_zero) (AffineMap.lineMap x y t)).hasFDerivAt
    have e := d.comp_hasDerivAt t (AffineMap.hasDerivAt_lineMap (a := x) (b := y))
    exact lt_of_lt_of_eq (pos _) (hasDerivAt_pi.mp e i).deriv.symm
  simpa using m zero_lt_one

private theorem no_compare {F : (Fin n → ℝ) → Fin n → ℝ} (h : Admissible F)
    {i : Fin n} {x y : Fin n → ℝ} (he : F x i = F y i) (hn : x ≠ y) : ¬ x ≤ y :=
  fun hl => (increasing h i (lt_of_le_of_ne hl hn)).ne he

private theorem le_pair {x y : Fin 2 → ℝ} (h0 : x 0 ≤ y 0) (h1 : x 1 ≤ y 1) :
    x ≤ y := by
  intro i
  fin_cases i
  · exact h0
  · exact h1

-- 同一原像纤维中的两点必不可比。在它们张成的矩形内固定第一分量，
-- 由介值定理找一个内点，再选择第二分量的符号，使最大值能在内部取得。
-- 局部开映射性质允许单独增大这个带符号的分量，从而得到矛盾。
set_option maxHeartbeats 800000 in
private theorem plane {F : (Fin 2 → ℝ) → Fin 2 → ℝ} (h : Admissible F)
    {x y : Fin 2 → ℝ} (he : F x = F y) (hn : x ≠ y) (h0 : x 0 ≤ y 0) : False := by
  have e : F x 0 = F y 0 := congrFun he 0
  have h1 : y 1 < x 1 := lt_of_not_ge fun ha => no_compare h e hn (le_pair h0 ha)
  have h2 : x 0 < y 0 := lt_of_not_ge fun ha =>
    no_compare h e.symm hn.symm (le_pair ha h1.le)
  let B := Icc (![x 0, y 1] : Fin 2 → ℝ) ![y 0, x 1]
  let S := B ∩ {z | F z 0 = F x 0}
  have hc (i : Fin 2) : Continuous (fun z => F z i) :=
    (continuous_apply i).comp h.contDiff.continuous
  have compact : IsCompact S := isCompact_Icc.inter_right (isClosed_eq (hc 0) continuous_const)
  have interiorPoint (z : Fin 2 → ℝ) (hz : z ∈ S) (hx : z ≠ x) (hy : z ≠ y) :
      B ∈ 𝓝 z := by
    have a : x 0 ≤ z 0 := hz.1.1 0
    have b : y 1 ≤ z 1 := hz.1.1 1
    have c : z 0 ≤ y 0 := hz.1.2 0
    have d : z 1 ≤ x 1 := hz.1.2 1
    have ex : F z 0 = F x 0 := hz.2
    have ey := ex.trans e
    apply pi_Icc_mem_nhds
    · intro i
      fin_cases i
      · exact lt_of_not_ge fun ha => no_compare h ex hx (le_pair ha d)
      · exact lt_of_not_ge fun ha => no_compare h ey hy (le_pair c ha)
    · intro i
      fin_cases i
      · exact lt_of_not_ge fun ha => no_compare h ey.symm hy.symm (le_pair ha b)
      · exact lt_of_not_ge fun ha => no_compare h ex.symm hx.symm (le_pair a ha)
  obtain ⟨r, hr, hr'⟩ := exists_between h2
  have low : (![r, y 1] : Fin 2 → ℝ) < y :=
    lt_of_le_not_ge (le_pair hr'.le le_rfl) (fun ha => hr'.not_ge (ha 0))
  have high : x < (![r, x 1] : Fin 2 → ℝ) :=
    lt_of_le_not_ge (le_pair hr.le le_rfl) (fun ha => hr.not_ge (ha 0))
  have cg : Continuous (fun t : ℝ => F ![r, t] 0) := by
    apply (hc 0).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  obtain ⟨t, ht, et⟩ := intermediate_value_Ioo h1.le cg.continuousOn
    (show F x 0 ∈ Ioo (F ![r, y 1] 0) (F ![r, x 1] 0) from
      ⟨lt_of_lt_of_eq (increasing h 0 low) e.symm, increasing h 0 high⟩)
  let w : Fin 2 → ℝ := ![r, t]
  have hw : w ∈ S := ⟨⟨le_pair hr.le ht.1.le, le_pair hr'.le ht.2.le⟩, et⟩
  have hwB : B ∈ 𝓝 w := interiorPoint w hw
    (fun hwx => hr.ne (congrFun hwx 0).symm) (fun hwy => hr'.ne (congrFun hwy 0))
  obtain ⟨k, hk, hk'⟩ : ∃ k : ℝ, k ≠ 0 ∧ k * F x 1 ≤ k * F w 1 := by
    rcases le_total (F x 1) (F w 1) with hh | hh
    · exact ⟨1, one_ne_zero, by simpa⟩
    · exact ⟨-1, by norm_num, by simpa⟩
  let g := fun z => k * F z 1
  obtain ⟨u, hu, hmax⟩ := compact.exists_isMaxOn ⟨w, hw⟩
    (show Continuous g from continuous_const.mul (hc 1)).continuousOn
  have existsMax : ∃ z ∈ S, B ∈ 𝓝 z ∧ IsMaxOn g S z := by
    by_cases ha : u = x ∨ u = y
    · have eu : F u = F x := ha.elim (fun h' => congrArg F h') (fun h' => (congrArg F h').trans he.symm)
      have hu' : g u ≤ g w := by unfold g; rw [eu]; exact hk'
      exact ⟨w, hw, hwB, fun _ hz => (hmax hz).trans hu'⟩
    · exact ⟨u, hu, interiorPoint u hu (fun h' => ha (.inl h')) (fun h' => ha (.inr h')), hmax⟩
  obtain ⟨z, hz, hzB, hm⟩ := existsMax
  have cv : Continuous (fun t : ℝ => (![F x 0, t] : Fin 2 → ℝ)) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  have ez : (![F x 0, F z 1] : Fin 2 → ℝ) = F z := by
    funext i
    fin_cases i
    · exact (show F z 0 = F x 0 from hz.2).symm
    · rfl
  have near : ∀ᶠ t in 𝓝 (F z 1), (![F x 0, t] : Fin 2 → ℝ) ∈ F '' B :=
    cv.continuousAt.preimage_mem_nhds (by rw [ez]; exact local_image h hzB)
  have lm : IsLocalMax (fun t : ℝ => k * t) (F z 1) := by
    filter_upwards [near] with t ht'
    obtain ⟨v, hv, ev⟩ := ht'
    have hv' : v ∈ S := ⟨hv, congrFun ev 0⟩
    have et' : F v 1 = t := congrFun ev 1
    rw [← et']
    exact hm hv'
  exact hk (by simpa using lm.hasDerivAt_eq_zero ((hasDerivAt_id' (F z 1)).const_mul k))

private theorem small (hn : n ≤ 2) (F : (Fin n → ℝ) → Fin n → ℝ)
    (h : Admissible F) : Function.Injective F := by
  interval_cases n
  · exact fun _ _ _ => Subsingleton.elim _ _
  · intro x y he
    by_contra hn
    have e := congrFun he 0
    rcases le_total (x 0) (y 0) with h' | h'
    · exact no_compare h e hn (fun i => by fin_cases i; exact h')
    · exact no_compare h e.symm (Ne.symm hn) (fun i => by fin_cases i; exact h')
  · intro x y he
    by_contra hn
    rcases le_total (x 0) (y 0) with h' | h'
    · exact plane h he hn h'
    · exact plane h he.symm (Ne.symm hn) h'

-- 平移只在角度介于 -1 和 0 时变化，此处正弦非正，故平移保持定向。
private theorem shift_sign (y : ℝ) : deriv smoothTransition (y + 1) * sin y ≤ 0 := by
  by_cases h : y < -1
  · have hz : smoothTransition =ᶠ[𝓝 (y+1)] fun _ => 0 := by
      filter_upwards [gt_mem_nhds (show y + 1 < 0 by linarith)] with t ht
      exact smoothTransition.zero_of_nonpos ht.le
    simp [hz.deriv_eq]
  by_cases h' : 0 < y
  · have ho : smoothTransition =ᶠ[𝓝 (y+1)] fun _ => 1 := by
      filter_upwards [lt_mem_nhds (show 1 < y + 1 by linarith)] with t ht
      exact smoothTransition.one_of_one_le ht.le
    simp [ho.deriv_eq]
  exact mul_nonpos_of_nonneg_of_nonpos smoothTransition.monotone.deriv_nonneg
    (sin_nonpos_of_nonpos_of_neg_pi_le (le_of_not_gt h') (by linarith [pi_gt_three]))

private theorem polar_onto (u v : ℝ) :
    ∃ x y : ℝ, exp (x+y) * cos y + smoothTransition (y+1) = u ∧ exp (x+y) * sin y = v := by
  let z : ℂ := ⟨u - 1, v⟩
  by_cases h : z = 0
  · have a : u - 1 = 0 := congrArg Complex.re h
    have b : v = 0 := congrArg Complex.im h
    refine ⟨2 * π, -(2 * π), ?_⟩
    rw [smoothTransition.zero_of_nonpos (by linarith [pi_gt_three] : -(2 * π) + 1 ≤ 0)]
    simp [cos_two_pi, sin_two_pi, sub_eq_zero.mp a, b]
  let y := z.arg + 2 * π
  have hy : 1 ≤ y + 1 := by dsimp [y]; linarith [Complex.neg_pi_lt_arg z, pi_pos]
  have hz := norm_pos_iff.mpr h
  refine ⟨log ‖z‖ - y, y, ?_⟩
  rw [sub_add_cancel, exp_log hz, smoothTransition.one_of_one_le hy]
  dsimp only [y]
  rw [cos_add_two_pi, sin_add_two_pi, Complex.cos_arg h, Complex.sin_arg,
    mul_div_cancel₀ _ hz.ne', mul_div_cancel₀ _ hz.ne']
  exact ⟨sub_add_cancel u 1, rfl⟩

variable (a b c : Fin n)

-- 令 r = exp (x a + x b)。从每个输出中减去第 c 个输出后，
-- 第 a、b 个分量给出平移的极坐标，其余非 c 分量保留输入。
-- 公共项中的 3r 控制三角函数的导数，x c 则可自由调节公共项。
private def liftMap (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (∑ j, x j) + 3 * exp (x a + x b) +
    (if i = a then exp (x a + x b) * cos (x b) + smoothTransition (x b + 1)
    else if i = b then exp (x a + x b) * sin (x b)
    else if i = c then 0 else x i)

private theorem smooth_lift : ContDiff ℝ 1 (liftMap a b c) := by
  have p (i : Fin n) : ContDiff ℝ 1 (fun x : Fin n → ℝ => x i) := by fun_prop
  have r := ((p a).add (p b)).exp
  apply contDiff_pi.mpr
  intro i
  unfold liftMap
  apply ContDiff.add
  · exact (ContDiff.sum (fun j _ => p j)).add (contDiff_const.mul r)
  by_cases ha : i = a
  · simp only [if_pos ha]
    exact (r.mul (p b).cos).add (smoothTransition.contDiff.comp ((p b).add contDiff_const))
  simp only [if_neg ha]
  by_cases hb : i = b
  · simp only [if_pos hb]
    exact r.mul (p b).sin
  simp only [if_neg hb]
  by_cases hc : i = c
  · simp only [if_pos hc]; exact contDiff_const
  · simp only [if_neg hc]; exact p i

private theorem sum_single (j : Fin n) (d : ℝ) :
    ∑ i, (Pi.single j d : Fin n → ℝ) i = d := by
  simp [Pi.single_apply]

variable {a b c}

private theorem realize (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (w : Fin n → ℝ) (u v : ℝ)
    (hu : exp (u+v) * cos v + smoothTransition (v+1) = w a - w c)
    (hv : exp (u+v) * sin v = w b - w c) :
    ∃ x, liftMap a b c x = w ∧ x b = v := by
  let p := fun i => if i = a then u else if i = b then v else w i - w c
  let d := w c - (∑ j, p j) - 3 * exp (u + v)
  let x : Fin n → ℝ := p + Pi.single c d
  have xa : x a = u := by simp [x, p, ac]
  have xb : x b = v := by simp [x, p, bc, ab.symm]
  have xs : (∑ j, x j) + 3 * exp (u+v) = w c := by
    simp only [x, Pi.add_apply, Finset.sum_add_distrib, sum_single]
    unfold d
    ring
  refine ⟨x, ?_, xb⟩
  funext i
  unfold liftMap
  rw [xa, xb, xs, hu, hv]
  split_ifs with ha hb hc
  · rw [ha]; ring
  · rw [hb]; ring
  · rw [hc, add_zero]
  · have xi : x i = w i - w c := by simp [x, p, ha, hb, hc]
    rw [xi]; ring

private theorem onto_lift (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Function.Surjective (liftMap a b c) := by
  intro w
  obtain ⟨u, v, hu, hv⟩ := polar_onto (w a - w c) (w b - w c)
  obtain ⟨x, hx, _⟩ := realize ab ac bc w u v hu hv
  exact ⟨x, hx⟩

private theorem collision (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ¬ Function.Injective (liftMap a b c) := by
  let w : Fin n → ℝ := fun i => if i = a then 2 else 0
  have wa : w a - w c = 2 := by simp [w, ac.symm]
  have wb : w b - w c = 0 := by simp [w, ab.symm, ac.symm]
  obtain ⟨x, hx, xb⟩ := realize ab ac bc w 0 0
    (by norm_num [wa, smoothTransition.one]) (by simp [wb])
  obtain ⟨y, hy, yb⟩ := realize ab ac bc w (-(2 * π)) (2 * π)
    (by rw [wa, smoothTransition.one_of_one_le (by linarith [pi_pos] : 1 ≤ 2 * π + 1)]
        norm_num [cos_two_pi]) (by simp [wb, sin_two_pi])
  intro inj
  have e := congrFun (inj (hx.trans hy.symm)) b
  linarith [pi_pos]

variable (a b c)

set_option maxHeartbeats 600000 in
private theorem differential (x v : Fin n → ℝ) (i : Fin n) :
    fderiv ℝ (liftMap a b c) x v i =
      (∑ j, v j) + 3 * (exp (x a + x b) * (v a + v b)) +
      (if i = a then
         exp (x a + x b) * (v a + v b) * cos (x b) +
         exp (x a + x b) * (-sin (x b) * v b) + deriv smoothTransition (x b + 1) * v b
       else if i = b then
         exp (x a + x b) * (v a + v b) * sin (x b) +
         exp (x a + x b) * (cos (x b) * v b)
       else if i = c then 0 else v i) := by
  let p := fun t : ℝ => x + t • v
  have dp (j : Fin n) : HasDerivAt (fun t => p t j) (v j) 0 := by
    simpa only [one_mul] using! (((hasDerivAt_id' (0 : ℝ)).mul_const (v j)).const_add (x j))
  have p0 : p 0 = x := by simp [p]
  have dr : HasDerivAt (fun t => exp (p t a + p t b))
      (exp (x a + x b) * (v a + v b)) 0 := by
    simpa only [p0, Pi.add_apply] using ((dp a).add (dp b)).exp
  have ds : HasDerivAt (fun t => ∑ j, p t j) (∑ j, v j) 0 :=
    HasDerivAt.fun_sum (fun j _ => dp j)
  have db := ds.add (dr.const_mul 3)
  have df := (((smooth_lift a b c).differentiable one_ne_zero) x).hasFDerivAt.hasLineDerivAt v
  unfold HasLineDerivAt at df
  apply (hasDerivAt_pi.mp df i).unique
  change HasDerivAt (fun t => liftMap a b c (p t) i) _ 0
  unfold liftMap
  by_cases ha : i = a
  · simp only [if_pos ha]
    have dt := ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
      (p 0 b + 1)).hasDerivAt.comp (0 : ℝ) ((dp b).add_const 1)
    simpa only [p0] using! db.add ((dr.mul (dp b).cos).add dt)
  simp only [if_neg ha]
  by_cases hb : i = b
  · simp only [if_pos hb]
    simpa only [p0] using! db.add (dr.mul (dp b).sin)
  simp only [if_neg hb]
  by_cases hc : i = c
  · simp only [if_pos hc, add_zero]; exact db
  · simp only [if_neg hc]; exact db.add (dp i)

private theorem partials (x : Fin n → ℝ) (i j : Fin n) :
    0 < jacobian (liftMap a b c) x i j := by
  let v : Fin n → ℝ := Pi.single j 1
  have vp (k) : 0 ≤ v k := by simp [v, Pi.single_apply]; split <;> norm_num
  have vs : ∑ k, v k = 1 := sum_single j 1
  change 0 < fderiv ℝ (liftMap a b c) x v i
  rw [differential, vs]
  have hr := (exp_pos (x a + x b)).le
  have hp := mul_nonneg hr (vp a)
  have hq := mul_nonneg hr (vp b)
  have hsum := mul_nonneg hr (add_nonneg (vp a) (vp b))
  split_ifs
  · have hd : 0 ≤ deriv smoothTransition (x b + 1) * v b :=
      mul_nonneg smoothTransition.monotone.deriv_nonneg (vp b)
    linarith only [hd, hp, hq, mul_le_mul_of_nonneg_left (neg_one_le_cos (x b)) hsum,
      mul_le_mul_of_nonneg_left (sin_le_one (x b)) hq]
  · linarith only [hp, hq, mul_le_mul_of_nonneg_left (neg_one_le_sin (x b)) hsum,
      mul_le_mul_of_nonneg_left (neg_one_le_cos (x b)) hq]
  · linarith only [hsum]
  · linarith only [hsum, vp i]

private theorem polar_kernel (r y u v : ℝ) (hr : 0 < r)
    (h1 : r * (u + v) * cos y + r * (-sin y * v) + deriv smoothTransition (y + 1) * v = 0)
    (h2 : r * (u + v) * sin y + r * (cos y * v) = 0) : u = 0 ∧ v = 0 := by
  have hp : 0 < r - deriv smoothTransition (y + 1) * sin y := by linarith [shift_sign y]
  have ev : (r - deriv smoothTransition (y + 1) * sin y) * v = 0 := by
    linear_combination cos y * h2 - sin y * h1 - r * v * sin_sq_add_cos_sq y
  have hv := (mul_eq_zero.mp ev).resolve_left hp.ne'
  subst v
  have eu : r * u = 0 := by
    linear_combination cos y * h1 + sin y * h2 - r * u * sin_sq_add_cos_sq y
  exact ⟨(mul_eq_zero.mp eu).resolve_left hr.ne', rfl⟩

variable {a b c}

private theorem nonsingular (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (x : Fin n → ℝ) : (jacobian (liftMap a b c) x).det ≠ 0 := by
  apply (det_iff _ _).mpr
  intro v hv
  have eq (i : Fin n) := (differential a b c x v i).symm.trans (congrFun hv i)
  have ec := eq c
  simp only [if_neg ac.symm, if_neg bc.symm, if_true, add_zero, Pi.zero_apply] at ec
  have ea := eq a
  have eb := eq b
  simp only [if_neg ab.symm, if_true, ec, zero_add, Pi.zero_apply] at ea eb
  obtain ⟨va, vb⟩ := polar_kernel _ _ _ _ (exp_pos _) ea eb
  have vs : ∑ j, v j = 0 := by simpa [va, vb] using ec
  have other (i : Fin n) (hi : i ≠ c) : v i = 0 := by
    by_cases ha : i = a
    · exact ha ▸ va
    by_cases hb : i = b
    · exact hb ▸ vb
    simpa only [if_neg ha, if_neg hb, if_neg hi, ec, zero_add, Pi.zero_apply] using eq i
  have vc : v c = 0 := by
    rw [Finset.sum_eq_single c (fun i _ hi => other i hi) (by simp)] at vs
    exact vs
  exact funext fun i => by
    by_cases hi : i = c
    · exact hi ▸ vc
    · exact other i hi

private theorem large (hn : 2 < n) :
    ¬ ∀ F : (Fin n → ℝ) → (Fin n → ℝ), Admissible F → Function.Injective F := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, hn⟩
  have ab : a ≠ b := by simp [a, b]
  have ac : a ≠ c := by simp [a, c]
  have bc : b ≠ c := by simp [b, c]
  intro h
  exact collision ab ac bc (h (liftMap a b c)
    ⟨smooth_lift a b c, onto_lift ab ac bc, partials a b c, nonsingular ab ac bc⟩)

end PlaneLift

theorem OMA.solution : type_of% @OMA.S_mo_429122_c2.main := by
  intro n
  exact ⟨fun h => le_of_not_gt fun hn => PlaneLift.large hn h, PlaneLift.small⟩
