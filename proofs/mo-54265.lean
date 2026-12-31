import OMAStatements.S_mo_54265
import Mathlib

-- P: transport along a normal is the boundary value over the root of the Jacobian; it serves both the Jacobian and the inward sphere parts.
open OMA.S_mo_54265 Set Filter Topology

lemma K {f : ℝ → ℝ} {a b} (l : a ≤ b) (h : ∀ t ∈ Icc a b, HasDerivAt f 0 t) : f b = f a :=
  constant_of_has_deriv_right_zero (fun t m => (h t m).continuousAt.continuousWithinAt) (fun t m => (h t (Ico_subset_Icc_self m)).hasDerivWithinAt) b ⟨l, le_rfl⟩

lemma P {H J : ℝ → ℝ} {w t} (l : 0 ≤ t) (c : ContinuousOn H (Icc 0 t)) (j : J 0 = 1) (p : ∀ s ∈ Icc 0 t, 0 < J s) (d : ∀ s ∈ Icc 0 t, HasDerivAt J (H s * J s) s) : transportSol H w t = w / √(J t) := by
  rw [← uIcc_of_le l] at *
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s m => ((d s m).log (p s m).ne').congr_deriv (mul_div_cancel_right₀ _ (p s m).ne')) c.intervalIntegrable
  rw [transportSol, e, j, Real.log_one, sub_zero, neg_mul, Real.exp_neg, one_div_mul_eq_div, Real.exp_half, Real.exp_log (p t right_mem_uIcc), div_eq_mul_inv]

lemma N {n : ℕ} {x : Fin n → ℝ} (h : 0 < euclidNorm x) (i) :
    HasDerivAt (fun s => euclidNorm (Function.update x i s)) (x i / euclidNorm x) (x i) := by
  have := (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => (hasDerivAt_pi.1 (hasDerivAt_update x i (x i)) j).pow 2).sqrt (by simpa using (Real.sqrt_pos.1 h).ne')
  apply this.congr_deriv
  simp [Pi.single_apply, euclidNorm]
  ring

lemma F {R r : ℝ} (hR : 0 < R) (h : 0 < r) (m : ℕ) : HasDerivAt (fun r => √((R / r) ^ (m + 1))) (-((m + 1) / 2) * √((R / r) ^ (m + 1)) / r) r := by
  have p : 0 < (R / r) ^ (m + 1) := by positivity
  apply ((((hasDerivAt_id r).fun_inv h.ne').const_mul R).fun_pow (m + 1)).sqrt p.ne' |>.congr_deriv
  have := Real.sq_sqrt p.le
  simp [← div_eq_mul_inv]
  field_simp
  rw [this, pow_succ]
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_54265.main := by
  refine ⟨fun H w c => ?_, fun H J w T _ c j p d t m => ?_, fun n l R hR x h w g d o => ?_, fun n l R w hR => ?_, fun L a b l n => ⟨fun x _ h => ?_, fun x h _ => ?_, fun Z i j d e => ?_⟩⟩
  · have i t := (c.integral_hasStrictDerivAt 0 t).hasDerivAt
    have D t : HasDerivAt (transportSol H w) (-(1 / 2 : ℝ) * H t * transportSol H w t) t :=
      (((i t).const_mul _).exp.const_mul w).congr_deriv (by rw [transportSol]; ring)
    refine ⟨by simp [transportSol], D, fun T z y _ q d e t m => ?_, fun t h d => ((d.const_mul _).mul (D t)).congr_deriv (by ring)⟩
    have := K m.1 fun s k => ((d s ⟨k.1, k.2.trans m.2⟩).mul ((i s).const_mul (1 / 2)).exp).congr_deriv (by linear_combination Real.exp (1 / 2 * ∫ u in 0..s, H u) / 2 * e s ⟨k.1, k.2.trans m.2⟩)
    simp [q] at this
    simp [transportSol, ← this, mul_assoc, ← Real.exp_add]
  · have s : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right m.2
    have h := P (w := w) m.1 c.continuousOn j (fun u v => p u (s v)) fun u v => d u (s v)
    have := p t m
    exact ⟨h, by rw [h, div_pow, Real.sq_sqrt this.le]; field_simp⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' l
    have q : euclidNorm x ^ 2 = ∑ i, x i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    refine ⟨fun e => by simp [exteriorBallSol, e, hR.ne'], fun i => (N h i).sub_const R, fun i => ?_, ?_, fun i => ?_, ?_⟩
    · simp only [Function.update_self]
      apply ((hasDerivAt_id _).fun_div (N h i) (by simpa using h.ne')).congr_deriv
      simp
      field_simp
    · rw [← Finset.sum_div, Finset.sum_sub_distrib, ← q]
      simp
      field_simp
    · apply ((d i).mul ((F hR h m).comp_of_eq _ (N h i) (by simp))).congr_deriv
      simp [exteriorBallSol]
      ring
    · have e i (u v : ℝ) : x i / euclidNorm x * (g i * u - v * (x i / euclidNorm x ^ 2)) = x i * g i * (u / euclidNorm x) - x i ^ 2 * (v / euclidNorm x ^ 3) := by ring
      simp only [e, Finset.sum_sub_distrib, ← Finset.sum_mul, o, ← q]
      field_simp
      ring
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' l
    have f t (h : 0 ≤ t) (k : t < R) : transportSol (inwardSphereMeanCurv (m + 2) R) w t = w / √((1 - t / R) ^ (m + 1)) := by
      have p s (h : s ∈ Icc 0 t) : 0 < R - s := by linarith [h.2]
      have p' s (h : s ∈ Icc 0 t) : 0 < 1 - s / R := by have := p s h; field_simp; linarith
      refine P h (fun s h => ?_) (by simp) (fun s h => pow_pos (p' s h) _) fun s h => ?_
      · have := (p s h).ne'
        unfold inwardSphereMeanCurv
        fun_prop (disch := assumption)
      · have := (p s h).ne'
        apply (((hasDerivAt_id s).div_const R).const_sub 1).fun_pow (m + 1) |>.congr_deriv
        simp [inwardSphereMeanCurv, pow_succ]
        field_simp
        ring
    refine ⟨f, fun h M => ?_⟩
    have : Tendsto (fun t => |w| * (√((1 - t / R) ^ (m + 1)))⁻¹) (𝓝[<] R) atTop := by
      refine (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)).const_mul_atTop (abs_pos.2 h)
      · exact ((by fun_prop : Continuous fun t => √((1 - t / R) ^ (m + 1))).tendsto' _ _ (by simp [hR.ne'])).mono_left inf_le_left
      · filter_upwards [self_mem_nhdsWithin] with t h
        have : 0 < 1 - t / R := by simpa [div_lt_one hR] using h
        exact Real.sqrt_pos.2 (by positivity)
    obtain ⟨r, i, j⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 (this.eventually_gt_atTop M)
    refine ⟨R - r, sub_pos.2 i, fun t a b c => ?_⟩
    rw [f t a c, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact j ⟨by linarith, c⟩
  · refine (hasDerivAt_id x).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with y h using min_eq_left (by linarith)
  · refine ((hasDerivAt_id x).const_sub (2 * L)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h] with y h using min_eq_right (by linarith)
  · have f x (h : 0 ≤ x) (k : x < L) : Z x = a := (K h fun y m => d y m.1 (m.2.trans_lt k)).trans i
    have g x (h : L < x) (k : x ≤ 2 * L) : Z x = b := (K k fun y m => e y (h.trans_le m.1) m.2).symm.trans j
    refine ⟨f, g, fun c => n ?_⟩
    trans Z L
    · refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (c.mono_left (nhdsWithin_le_nhds (s := Iio L)))
      filter_upwards [Ioo_mem_nhdsLT l] with y h using (f y h.1.le h.2).symm
    · refine tendsto_nhds_unique (c.mono_left (nhdsWithin_le_nhds (s := Ioi L))) (tendsto_const_nhds.congr' ?_)
      filter_upwards [Ioo_mem_nhdsGT (by linarith : L < 2 * L)] with y h using (g y h.1 h.2.le).symm
