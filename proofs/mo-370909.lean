import OMAStatements.S_mo_370909

-- Daniel Li's question and Giorgio Metafune's pointwise approach:
-- https://mathoverflow.net/questions/370909
-- First Lean proof by caa1982 (https://github.com/lefttosolve2/open-math-agents/pull/26753).
-- Retains Jensen from the earlier proofs, including the shortenings by
-- rodolfoquint and hamehrabi. Bound the absolute integrand directly,
-- with coefficient 1 instead of 2 on the p-th moment.

open MeasureTheory Real

private lemma entropy_bound {t p : ℝ} (ht : 0 ≤ t) (hp : 1 < p) :
    ‖t * log t‖ ≤ 2 * |t-1| + 1/(p-1) * |t-1| ^ p := by
  have hs := sub_pos.mpr hp
  have h : 0 ≤ 1/(p-1) * |t-1| ^ p := by positivity
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨by linarith [self_sub_one_le_mul_log ht, neg_le_abs (t-1), abs_nonneg (t-1)], ?_⟩
  rcases le_or_gt t 1 with he | he
  · exact (mul_nonpos_of_nonneg_of_nonpos ht (log_nonpos ht he)).trans (by positivity)
  have hx := sub_pos.mpr he
  have L := log_le_sub_one_of_pos (zero_lt_one.trans he)
  have B : log t ≤ 1 + (t-1) ^ (p-1) / (p-1) := by
    rcases le_or_gt (t-1) 1 with ha | ha
    · exact (L.trans ha).trans (le_add_of_nonneg_right (by positivity))
    have hlog := log_le_log (zero_lt_one.trans he) (show t ≤ 2*(t-1) by linarith)
    rw [log_mul (by norm_num) hx.ne'] at hlog
    linarith [log_two_lt_d9, log_le_rpow_div hx.le hs]
  have P := rpow_add_one hx.ne' (p-1)
  rw [sub_add_cancel] at P
  rw [abs_of_pos hx, P]
  calc
    t * log t = log t + log t * (t-1) := by ring
    _ ≤ _ := (add_le_add L (mul_le_mul_of_nonneg_right B hx.le)).trans_eq (by ring)

theorem OMA.solution : type_of% @OMA.S_mo_370909.main := by
  intro Ω _ μ _ f p hp _ hf h1 hI
  have fi : Integrable f μ := by
    by_contra h
    simp [integral_undef h] at h1
  have gi : Integrable (fun x => |f x-1|) μ := (fi.sub (integrable_const 1)).abs
  have h0 : 0 ≤ ∫ x, |f x-1| ^ p ∂μ := integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _
  have hs := sub_pos.mpr hp
  refine (le_abs_self _).trans ((norm_integral_le_of_norm_le
    ((gi.const_mul 2).add (hI.const_mul (1/(p-1))))
    (ae_of_all μ fun x => entropy_bound (hf x) hp)).trans ?_)
  rw [integral_add' (gi.const_mul 2) (hI.const_mul _), integral_const_mul, integral_const_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) ?_
  · rw [one_div]
    exact (le_rpow_inv_iff_of_pos (integral_nonneg fun x => abs_nonneg (f x-1)) h0 (by linarith : 0 < p)).2
      ((convexOn_rpow hp.le).map_integral_le (Real.continuous_rpow_const (by linarith : 0 ≤ p)).continuousOn
        isClosed_Ici (ae_of_all μ fun _ => Set.mem_Ici.mpr (abs_nonneg _)) gi hI)
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hs.le) h0
