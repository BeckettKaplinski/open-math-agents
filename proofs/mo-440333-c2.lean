import OMAStatements.S_mo_440333_c2

open Complex Filter MeasureTheory Set OMA.S_mo_440333_c2
open scoped Topology Real ContDiff Interval

noncomputable section
namespace MO440333

/-! First prove the contour shift across one real simple pole. -/

private def line (F : ℂ → ℂ) (a : ℝ) : ℂ :=
  (∫ y : ℝ, F (a + y * I)) / (2 * π)

private def kernel (d t : ℝ) : ℂ := ((d : ℂ) + t * I)⁻¹

private lemma kernel_cont {d : ℝ} (hd : d ≠ 0) : Continuous (kernel d) := by
  refine Continuous.inv₀ (by fun_prop) ?_
  intro t h
  exact hd (by simpa using congrArg Complex.re h)

private lemma kernel_pair {d : ℝ} (hd : d ≠ 0) (t : ℝ) :
    kernel d t + kernel d (-t) =
      ((2 / d : ℝ) : ℂ) * (((1 + (t / d)^2)⁻¹ : ℝ) : ℂ) := by
  have hpos : 0 < d * d + t * t := by nlinarith [sq_pos_of_ne_zero hd, sq_nonneg t]
  rw [← ofReal_mul]
  apply Complex.ext <;> simp only [kernel, add_re, add_im, inv_re, inv_im, normSq_apply,
    ofReal_re, ofReal_im, mul_I_re, mul_I_im, neg_zero, zero_add, add_zero,
    neg_mul_neg, neg_neg]
  · have hsq : d^2 + t^2 ≠ 0 := by nlinarith
    rw [show 1 + (t / d)^2 = (d^2 + t^2) / d^2 by field_simp, inv_div]
    simp only [← sq]
    field_simp
    ring
  · ring

private lemma kernel_integral {d : ℝ} (hd : d ≠ 0) (T : ℝ) :
    (∫ t in -T..T, kernel d t) = 2 * (Real.arctan (T / d) : ℂ) := by
  have hc := kernel_cont hd
  have he : (∫ t in -T..T, kernel d t + kernel d (-t)) =
      2 * (∫ t in -T..T, kernel d t) := by
    rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
      (show IntervalIntegrable (fun t => kernel d (-t)) volume (-T) T from
        (hc.comp continuous_neg).intervalIntegrable _ _),
      intervalIntegral.integral_comp_neg, neg_neg, two_mul]
  simp_rw [kernel_pair hd] at he
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_comp_div (fun x => (1 + x^2)⁻¹) hd, smul_eq_mul,
    integral_inv_one_add_sq, neg_div, Real.arctan_neg] at he
  have he' : (2 / d : ℝ) * (d * (Real.arctan (T / d) - -Real.arctan (T / d))) =
      2 * (2 * Real.arctan (T / d)) := by field_simp; ring
  rw [← ofReal_mul, he'] at he
  simp only [ofReal_mul, ofReal_ofNat] at he
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) he.symm

private lemma kernel_limit {d : ℝ} (hd : d ≠ 0) :
    Tendsto (fun T : ℝ => ∫ t in -T..T, kernel d t) atTop
      (𝓝 (if 0 < d then (π : ℂ) else -(π : ℂ))) := by
  simp_rw [kernel_integral hd]
  rcases lt_or_gt_of_ne hd with h | h
  · rw [if_neg h.not_gt]
    have H := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp
      (tendsto_id.atTop_div_const_of_neg h)
    have hh := (continuous_ofReal.tendsto _ |>.comp H).const_mul (2 : ℂ)
    simp only [Function.comp_def, id_eq] at hh
    convert hh using 2
    push_cast
    ring
  · rw [if_pos h]
    have H := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      (tendsto_id.atTop_div_const h)
    have hh := (continuous_ofReal.tendsto _ |>.comp H).const_mul (2 : ℂ)
    simp only [Function.comp_def, id_eq] at hh
    convert hh using 2
    push_cast
    ring

private def strip (a b : ℝ) : Set ℂ := {s | s.re ∈ Icc a b}

private lemma regular_part {a b p : ℝ} (ha : a < p) (hb : p < b)
    {F : ℂ → ℂ} {R : ℂ}
    (hF : ∀ z ∈ strip a b, z ≠ (p : ℂ) → DifferentiableAt ℂ F z)
    (hr : Tendsto (fun z : ℂ => (z - p) * F z) (𝓝[≠] (p : ℂ)) (𝓝 R)) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (strip a b) ∧
      ∀ z : ℂ, z ≠ p → H z = F z - R * (z - p)⁻¹ := by
  let G := Function.update (fun z : ℂ => (z - p) * F z) (p : ℂ) R
  have hs : strip a b ∈ 𝓝 (p : ℂ) :=
    continuous_re.continuousAt.preimage_mem_nhds (Icc_mem_nhds ha hb)
  have hg : DifferentiableOn ℂ G (strip a b) := by
    apply (differentiableOn_compl_singleton_and_continuousAt_iff hs).mp
    refine ⟨?_, continuousAt_update_same.mpr hr⟩
    have hd : DifferentiableOn ℂ (fun z : ℂ => (z - p) * F z) (strip a b \ {(p : ℂ)}) :=
      fun z hz => ((differentiableAt_id.sub_const _).mul (hF z hz.1 hz.2)).differentiableWithinAt
    exact hd.congr fun z hz => Function.update_of_ne hz.2 _ _
  refine ⟨dslope G p, (differentiableOn_dslope hs).mpr hg, ?_⟩
  intro z hz
  rw [dslope_of_ne _ hz, slope_def_field, show G z = (z - p) * F z from Function.update_of_ne hz R (fun w => (w - p) * F w),
    show G p = R from Function.update_self _ _ _]
  field_simp [sub_ne_zero.mpr hz]

private lemma vertical_limit {F H : ℂ → ℂ} {R : ℂ} {p a : ℝ}
    (he : ∀ z : ℂ, z ≠ p → H z = F z - R * (z - p)⁻¹)
    (ha : a ≠ p) (hi : VerticalIntegrable F a) :
    Tendsto (fun T : ℝ => ∫ y in -T..T, H (a + y * I)) atTop
      (𝓝 ((∫ y : ℝ, F (a + y * I)) - R * (if 0 < a - p then (π : ℂ) else -(π : ℂ)))) := by
  have hd := sub_ne_zero.mpr ha
  have heq (y : ℝ) : H (a + y * I) = F (a + y * I) - R * kernel (a - p) y := by
    rw [he _ (fun h => ha (by simpa using congrArg Complex.re h)), kernel, ofReal_sub]
    congr 3
    ring
  unfold VerticalIntegrable at hi
  refine ((intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id).sub
    ((kernel_limit hd).const_mul R)).congr (fun T => ?_)
  simp only [id_eq, heq]
  rw [intervalIntegral.integral_sub (hi.intervalIntegrable)
    (((kernel_cont hd).const_mul R).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]

private lemma horizontal_limit {F H : ℂ → ℂ} {R : ℂ} {p a b : ℝ} (hab : a < b)
    (he : ∀ z : ℂ, z ≠ p → H z = F z - R * (z - p)⁻¹)
    (hdec : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.re ∈ Icc a b → 1 ≤ |z.im| → ‖F z‖ ≤ C / |z.im|)
    (g : ℝ → ℝ) (hg : ∀ T, |g T| = |T|) :
    Tendsto (fun T : ℝ => ∫ u in a..b, H (u + g T * I)) atTop (𝓝 0) := by
  obtain ⟨C, _, hc⟩ := hdec
  have hb : Tendsto (fun T : ℝ => ((C + ‖R‖) / T) * |b - a|) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := C + ‖R‖)).div_atTop
      (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)).mul_const |b - a|
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ hb
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
  intro u hu
  rw [uIoc_of_le hab.le] at hu
  let z : ℂ := u + g T * I
  have hz : |z.im| = T := by simp [z, hg T, abs_of_pos (show 0 < T by linarith)]
  have hm : T ≤ ‖z - p‖ := by simpa [hz] using abs_im_le_norm (z - p)
  have hne : z ≠ p := fun h => by rw [h, sub_self, norm_zero] at hm; linarith
  have h1 := hc z (by simpa [z] using Ioc_subset_Icc_self hu) (by rw [hz]; exact hT)
  rw [hz] at h1
  change ‖H z‖ ≤ _
  rw [he z hne, add_div]
  refine (norm_sub_le _ _).trans (add_le_add h1 ?_)
  rw [norm_mul, norm_inv, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by linarith) hm

private lemma shift {F : ℂ → ℂ} {R : ℂ} {p a b : ℝ} (ha : a < p) (hb : p < b)
    (hF : ∀ z ∈ strip a b, z ≠ (p : ℂ) → DifferentiableAt ℂ F z)
    (hr : Tendsto (fun z : ℂ => (z - p) * F z) (𝓝[≠] (p : ℂ)) (𝓝 R))
    (hia : VerticalIntegrable F a) (hib : VerticalIntegrable F b)
    (hdec : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.re ∈ Icc a b → 1 ≤ |z.im| → ‖F z‖ ≤ C / |z.im|) :
    line F b - line F a = R := by
  obtain ⟨H, hH, he⟩ := regular_part ha hb hF hr
  have vl := vertical_limit he ha.ne hia
  have vr := vertical_limit he hb.ne' hib
  rw [if_pos (sub_pos.mpr hb)] at vr
  rw [if_neg (not_lt.mpr (sub_nonpos.mpr ha.le))] at vl
  have bottom := horizontal_limit (ha.trans hb) he hdec Neg.neg abs_neg
  have top := horizontal_limit (ha.trans hb) he hdec id (fun _ => rfl)
  have lim := (((bottom.sub top).add (vr.const_mul I)).sub (vl.const_mul I))
  have hzero := lim.congr (f₂ := fun _ => (0 : ℂ)) (fun T => by
    have hrect := integral_boundary_rect_eq_zero_of_differentiableOn H ⟨a, -T⟩ ⟨b, T⟩
      (hH.mono (by
        intro z hz
        change z.re ∈ uIcc a b ∧ _ at hz
        rw [uIcc_of_le (ha.trans hb).le] at hz
        exact hz.1))
    simpa only [smul_eq_mul, id_eq] using hrect)
  have h := tendsto_nhds_unique hzero tendsto_const_nhds
  simp only [sub_self, zero_add, ← mul_sub, mul_eq_zero, I_ne_zero, false_or] at h
  unfold line
  rw [← sub_div, div_eq_iff (by exact mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero))]
  linear_combination h

/-! Continue integration by parts for the normalized Mellin transforms. -/

variable {x d : ℝ} {f : ℝ → ℂ} {m : ℕ} {D : ℕ → ℝ}

private lemma deriv_family (h : RapidDecay f) (k : ℕ) (t : ℝ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k+1) f t) t := by
  rw [iteratedDeriv_succ]
  exact (h.smooth.differentiable_iteratedDeriv k (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)) t).hasDerivAt

private lemma mellin_regular (h : RapidDecay f) (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (iteratedDeriv k f) s ∧
    DifferentiableAt ℂ (mellin (iteratedDeriv k f)) s := by
  have hc : Continuous (iteratedDeriv k f) :=
    continuous_iff_continuousAt.mpr fun t => (deriv_family h k t).continuousAt
  have hi : LocallyIntegrableOn (iteratedDeriv k f) (Ioi 0) :=
    hc.continuousOn.locallyIntegrableOn measurableSet_Ioi
  have ht : iteratedDeriv k f =O[atTop] (fun t : ℝ => t ^ (-(s.re + 1))) := by
    apply Asymptotics.IsBigO.of_bound'
    filter_upwards [eventually_gt_atTop (0 : ℝ), (h.decay k (s.re+1)).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht he
    rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos ht _).le, Real.rpow_neg ht.le,
      ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos ht _), mul_comm]
    exact le_of_lt he
  have hb : iteratedDeriv k f =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(0 : ℝ))) := by
    simp only [neg_zero, Real.rpow_zero]
    exact hc.continuousWithinAt.tendsto.isBigO_one ℝ
  exact ⟨mellinConvergent_of_isBigO_rpow hi ht (lt_add_one _) hb hs,
    mellin_differentiableAt_of_isBigO_rpow hi ht (lt_add_one _) hb hs⟩

private lemma by_parts (h : RapidDecay f) (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    mellin (iteratedDeriv k f) s / Gamma s =
      -(mellin (iteratedDeriv (k+1) f) (s+1) / Gamma (s+1)) := by
  have hn : s ≠ 0 := by intro e; simp [e] at hs
  have hs' : 0 < (s+1).re := by simp; linarith
  have hi := (mellin_regular h k hs).1
  have hi' := (mellin_regular h (k+1) hs').1
  simp only [MellinConvergent, smul_eq_mul, add_sub_cancel_right] at hi hi'
  have h0 : Tendsto (fun t : ℝ => (t : ℂ) ^ s * iteratedDeriv k f t) (𝓝[>] 0) (𝓝 0) := by
    have hc := (continuousAt_ofReal_cpow_const 0 s (.inl hs)).mul
      (deriv_family h k 0).continuousAt
    simpa only [Pi.mul_apply, ofReal_zero, zero_cpow hn, zero_mul] using!
      (hc.continuousWithinAt (s := Ioi 0)).tendsto
  have hu (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      HasDerivAt (fun a : ℝ => (a : ℂ) ^ s) (s * (t : ℂ) ^ (s-1)) t :=
    hasDerivAt_ofReal_cpow_const (ne_of_gt ht) hn
  have hv (t : ℝ) (_ : t ∈ Ioi (0 : ℝ)) := deriv_family h k t
  have hi₂ : IntegrableOn (fun t : ℝ => s * (t : ℂ) ^ (s-1) * iteratedDeriv k f t) (Ioi 0) := by
    simp_rw [mul_assoc]
    exact hi.const_mul s
  have ht : Tendsto (fun t : ℝ => (t : ℂ) ^ s * iteratedDeriv k f t) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (h.decay k s.re).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht]
  have E := integral_Ioi_mul_deriv_eq_deriv_mul hu hv hi' hi₂ h0 ht
  simp only [zero_sub, sub_zero, mul_assoc, integral_const_mul] at E
  simp only [mellin, smul_eq_mul, add_sub_cancel_right, Gamma_add_one _ hn, E]
  field_simp [Gamma_ne_zero_of_re_pos hs]

private lemma shifted_step (h : RapidDecay f) (k : ℕ) {s : ℂ} (hs : 0 < (s+k).re) :
    shifted f k s = shifted f (k+1) s := by
  unfold shifted
  rw [by_parts h k hs, Nat.cast_succ, ← add_assoc, pow_succ]
  ring

private lemma shifted_mono (h : RapidDecay f) {k l : ℕ} (hkl : k ≤ l)
    {s : ℂ} (hs : 0 < (s+k).re) : shifted f k s = shifted f l s := by
  induction l, hkl using Nat.le_induction with
  | base => rfl
  | succ l hkl ih =>
    refine ih.trans (shifted_step h l ?_)
    simp only [add_re, natCast_re] at hs ⊢
    linarith [show (k : ℝ) ≤ l from Nat.cast_le.mpr hkl]

private lemma floor_pos (s : ℂ) : 0 < (s + (↑(⌊-s.re⌋₊ + 1 : ℕ) : ℂ)).re := by
  rw [add_re, natCast_re, Nat.cast_succ]
  linarith [Nat.lt_floor_add_one (-s.re)]

private lemma normalized_eq (h : RapidDecay f) (k : ℕ) {s : ℂ} (hs : 0 < (s+k).re) :
    normalized f s = shifted f k s := by
  rcases le_total (⌊-s.re⌋₊ + 1) k with hle | hle
  · exact shifted_mono h hle (floor_pos s)
  · exact (shifted_mono h hle hs).symm

private lemma normalized_diff (h : RapidDecay f) (s : ℂ) :
    DifferentiableAt ℂ (normalized f) s := by
  let k := ⌊-s.re⌋₊ + 1
  have hp : 0 < (s+k).re := floor_pos s
  have hne (j : ℕ) : s + k ≠ -(j : ℂ) := by
    intro hj
    rw [hj, neg_re, natCast_re] at hp
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hd : DifferentiableAt ℂ (shifted f k) s := by
    have hc : DifferentiableAt ℂ (fun z : ℂ => z+k) s := by fun_prop
    have hm : DifferentiableAt ℂ (fun z : ℂ => mellin (iteratedDeriv k f) (z+k)) s :=
      (mellin_regular h k hp).2.comp (g := mellin (iteratedDeriv k f)) (f := fun z : ℂ => z+k) s hc
    have hg : DifferentiableAt ℂ (fun z : ℂ => Gamma (z+k)) s :=
      (differentiableAt_Gamma _ hne).comp s hc
    exact (hm.div hg (Gamma_ne_zero_of_re_pos hp)).const_mul _
  refine hd.congr_of_eventuallyEq ?_
  have hc : ContinuousAt (fun z : ℂ => (z+k).re) s := by fun_prop
  filter_upwards [hc.preimage_mem_nhds (Ioi_mem_nhds hp)] with z hz
  exact normalized_eq h k hz

private lemma transform (h : RapidDecay f) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent f s ∧ continuation f s = mellin f s := by
  refine ⟨by simpa only [iteratedDeriv_zero] using (mellin_regular h 0 hs).1, ?_⟩
  rw [continuation, normalized_eq h 0 (by simpa using hs)]
  simp only [shifted, pow_zero, one_mul, iteratedDeriv_zero, Nat.cast_zero, add_zero,
    mul_div_cancel₀ _ (Gamma_ne_zero_of_re_pos hs)]

private lemma normalized_nat (h : RapidDecay f) (k : ℕ) :
    normalized f (-(k : ℂ)) = (-1 : ℂ)^k * iteratedDeriv k f 0 := by
  have he : -(k : ℂ) + (↑(k+1 : ℕ) : ℂ) = 1 := by push_cast; ring
  have hi := (mellin_regular h (k+1) (s := 1) (by simp)).1
  simp only [MellinConvergent, sub_self, cpow_zero, one_smul] at hi
  have ht : Tendsto (iteratedDeriv k f) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa using h.decay k 0
  rw [normalized_eq h (k+1) (by rw [he]; simp), shifted, he, Gamma_one,
    mellin, pow_succ]
  simp only [sub_self, cpow_zero, one_smul, div_one]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => deriv_family h k t) hi ht]
  ring

private lemma gamma_residue (k : ℕ) :
    Tendsto (fun s : ℂ => (s - -(k : ℂ)) * Gamma s)
      (𝓝[≠] (-(k : ℂ))) (𝓝 ((-1 : ℂ)^k / k.factorial)) := by
  induction k with
  | zero => simpa using tendsto_self_mul_Gamma_nhds_zero
  | succ k ih =>
    have hn : -(↑(k+1 : ℕ) : ℂ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast k.succ_ne_zero)
    have ht : Tendsto (fun s : ℂ => s + 1) (𝓝[≠] (-(↑(k+1 : ℕ) : ℂ))) (𝓝[≠] (-(k : ℂ))) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have hh : ContinuousAt (fun s : ℂ => s + 1) (-(↑(k+1 : ℕ) : ℂ)) := by fun_prop
        convert (hh.continuousWithinAt (s := {-(↑(k+1 : ℕ) : ℂ)}ᶜ)).tendsto using 2
        push_cast
        ring
      · filter_upwards [self_mem_nhdsWithin] with s hs
        intro he
        apply hs
        change s+1 = -(k : ℂ) at he
        change s = -(↑(k+1 : ℕ) : ℂ)
        push_cast
        linear_combination he
    have hi := (ih.comp ht).div (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) hn
    rw [show (-1 : ℂ)^(k+1) / (k+1).factorial = ((-1 : ℂ)^k / k.factorial) /
        (-(↑(k+1 : ℕ) : ℂ)) by
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ, div_neg, div_div]
      ring]
    refine hi.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_ne_nhds hn)] with s hs
    simp only [Pi.div_apply, Function.comp_apply, id_eq, Gamma_add_one s hs, Nat.cast_succ]
    field_simp
    ring
private lemma taylor_residue (h : RapidDecay f) (k : ℕ) :
    Tendsto (fun s : ℂ => (s - -(k : ℂ)) * continuation f s)
      (𝓝[≠] (-(k : ℂ))) (𝓝 (coeff f k)) := by
  have he : ((-1 : ℂ)^k / k.factorial) * normalized f (-(k : ℂ)) = coeff f k := by
    rw [normalized_nat h k, coeff, div_mul_eq_mul_div,
      ← mul_assoc, ← mul_pow]
    simp
  rw [← he]
  simpa only [continuation, mul_assoc] using
    (gamma_residue k).mul ((normalized_diff h _).continuousAt.continuousWithinAt.tendsto)

private lemma correction_value (h : RapidDecay f) (hm : -(m : ℝ) < x + 1) :
    continuation f ((x + 1 : ℝ) : ℂ) =
      Gamma ((x + 1 : ℝ) : ℂ) * weylOrder (x + 1) m f := by
  have hp : 0 < (↑(x + 1 + m : ℝ) : ℂ).re := by rw [ofReal_re]; linarith
  rw [ofReal_add (x + 1) (m : ℝ), ofReal_natCast] at hp
  rw [continuation, normalized_eq h m hp, shifted, weylOrder, weyl,
    ofReal_add (x + 1) (m : ℝ), ofReal_natCast]
  rfl

/-! Mellin inversion and absolute convergence on Re s = D 0. -/

private def dirTerm (x c : ℝ) (n : ℕ) (y : ℝ) : ℂ :=
  1 / ((n : ℂ) + 1) ^ ((c : ℂ) + y * I - x)

private lemma dir_norm (x c : ℝ) (n : ℕ) (y : ℝ) :
    ‖dirTerm x c n y‖ = 1 / |(n : ℝ) + 1| ^ (c - x) := by
  have hp : 0 < (n : ℝ) + 1 := by positivity
  rw [dirTerm, norm_div, norm_one, abs_of_pos hp, ← ofReal_natCast,
    ← ofReal_one, ← ofReal_add, norm_cpow_eq_rpow_re_of_pos hp]
  simp only [sub_re, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]

private lemma dir_cont (x c : ℝ) (n : ℕ) : Continuous (dirTerm x c n) := by
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (show n + 1 ≠ 0 by omega)
  unfold dirTerm
  simp only [one_div, cpow_def_of_ne_zero hn]
  exact Continuous.inv₀ (by fun_prop) (fun _ => Complex.exp_ne_zero _)

private lemma dir_invert (h : RapidDecay f)
    (q : Contours x m (continuation f) D d) (n : ℕ) :
    (∫ y : ℝ, dirTerm x (D 0) n y * continuation f ((D 0 : ℂ) + y * I)) / (2 * π) =
      weighted x f n := by
  have hp : 0 < (n : ℝ) + 1 := by positivity
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (show n + 1 ≠ 0 by omega)
  have hc : 0 < (D 0) := by simpa using q.above 0
  have hm (y : ℝ) :
      continuation f ((D 0 : ℂ) + y * I) = mellin f ((D 0 : ℂ) + y * I) :=
    (transform h (by simpa using hc)).2
  have hmi : VerticalIntegrable (mellin f) (D 0) := by
    unfold VerticalIntegrable
    simp_rw [← hm]
    exact q.inversion
  have he (y : ℝ) : dirTerm x (D 0) n y * continuation f ((D 0 : ℂ) + y * I) =
      ((n : ℂ) + 1) ^ (x : ℂ) * (((n : ℂ) + 1) ^ (-((D 0 : ℂ) + y * I)) *
      mellin f ((D 0 : ℂ) + y * I)) := by
    rw [dirTerm, hm, one_div, ← cpow_neg, ← mul_assoc, ← cpow_add _ _ hn]
    congr 2
    ring
  unfold weighted
  rw [← mellinInv_mellin_eq (D 0) f hp (transform h hc).1 hmi h.smooth.continuous.continuousAt]
  simp_rw [he, mellinInv, ofReal_add, ofReal_one, ofReal_natCast, real_smul, ofReal_div, ofReal_mul, ofReal_ofNat,
    smul_eq_mul, integral_const_mul, ofReal_one]
  ring

private lemma weighted_sum (h : RapidDecay f)
    (q : Contours x m (continuation f) D d) :
    HasSum (weighted x f) (line (integrand x (continuation f)) (D 0)) := by
  let u := fun y : ℝ => (D 0 : ℂ) + y * I
  let A := fun n : ℕ => fun y : ℝ => dirTerm x (D 0) n y * continuation f (u y)
  have hM : Integrable (fun y => continuation f (u y)) := q.inversion
  have hi : ∀ n, Integrable (A n) := fun n =>
    hM.bdd_mul (dir_cont x (D 0) n).aestronglyMeasurable
      (Eventually.of_forall fun y => (dir_norm x (D 0) n y).le)
  have hs : Summable (fun n => ∫ y, ‖A n y‖) := by
    simp_rw [A, norm_mul, dir_norm, integral_const_mul]
    exact ((Real.summable_one_div_nat_add_rpow 1 (D 0 - x)).mpr
      (by linarith [q.right])).mul_right _
  have he (y : ℝ) : (∑' n, A n y) = integrand x (continuation f) (u y) := by
    have hre : 1 < (u y - x).re := by
      simp [u]
      linarith [q.right]
    simp only [A, tsum_mul_right, integrand, zeta_eq_tsum_one_div_nat_add_one_cpow hre]
    exact mul_comm _ _
  have H := (hasSum_integral_of_summable_integral_norm hi hs).div_const (2 * (π : ℂ))
  simp_rw [he] at H
  have ht : (fun n => (∫ y, A n y) / (2 * π)) = weighted x f :=
    funext (dir_invert h q)
  rw [ht] at H
  exact H

/-! Each Taylor pole is crossed once. In the strip containing the zeta pole
we insert the additional vertical line d before crossing the Taylor pole. -/

private lemma continuation_regular (h : RapidDecay f) {z : ℂ}
    (hz : ∀ k : ℕ, z ≠ -(k : ℂ)) : DifferentiableAt ℂ (continuation f) z :=
  (differentiableAt_Gamma z hz).mul (normalized_diff h z)

private lemma pole_limit (hreg : DifferentiableAt ℂ (continuation f) ((x + 1 : ℝ) : ℂ)) :
    Tendsto (fun s : ℂ => (s - ↑(x + 1 : ℝ)) * integrand x (continuation f) s)
      (𝓝[≠] (↑(x + 1 : ℝ) : ℂ)) (𝓝 (continuation f ((x + 1 : ℝ) : ℂ))) := by
  have ht : Tendsto (fun z : ℂ => z - x) (𝓝[≠] ((x + 1 : ℝ) : ℂ)) (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have ht' := (tendsto_nhdsWithin_of_tendsto_nhds (s := {(↑(x + 1 : ℝ) : ℂ)}ᶜ) (tendsto_id (x := 𝓝 ((x + 1 : ℝ) : ℂ)))).sub
        (tendsto_const_nhds (x := (x : ℂ)))
      simpa [add_sub_cancel_left] using ht'
    · filter_upwards [self_mem_nhdsWithin] with z hz
      intro e
      apply hz
      change z - x = 1 at e
      change z = ((x + 1 : ℝ) : ℂ)
      rw [ofReal_add, ofReal_one]
      linear_combination e
  have hm := hreg.continuousAt.continuousWithinAt
    (s := {(↑(x + 1 : ℝ) : ℂ)}ᶜ)
  have H := hm.tendsto.mul (riemannZeta_residue_one.comp ht)
  rw [mul_one] at H
  refine H.congr fun z => ?_
  simp only [Function.comp_apply, integrand, ofReal_add, ofReal_one]
  ring

private lemma pole_for_rapid (h : RapidDecay f) (hx : -(m : ℝ) < x + 1)
    (hx' : ∀ k : ℕ, k < m → x + 1 < -(k : ℝ)) :
    Tendsto (fun s : ℂ => (s - ↑(x + 1 : ℝ)) * integrand x (continuation f) s)
      (𝓝[≠] (↑(x + 1 : ℝ) : ℂ)) (𝓝 (Gamma ((x + 1 : ℝ) : ℂ) * weylOrder (x + 1) m f)) := by
  rw [← correction_value h hx]
  apply pole_limit
  apply continuation_regular h
  intro k hk
  have he := congrArg Complex.re hk
  rw [ofReal_re, neg_re, natCast_re] at he
  rcases lt_or_ge k m with hkm | hkm
  · exact (hx' k hkm).ne he
  · have hle : (m : ℝ) ≤ k := Nat.cast_le.mpr hkm
    linarith

private lemma zeta_shift (h : RapidDecay f) (q : Contours x m (continuation f) D d) :
    line (integrand x (continuation f)) (D m) - line (integrand x (continuation f)) d =
      continuation f ((x + 1 : ℝ) : ℂ) := by
  obtain ⟨ha, hb, hc⟩ := q.sep
  have hreg (z : ℂ) (hz : z ∈ strip d (D m)) : DifferentiableAt ℂ (continuation f) z := by
    apply continuation_regular h
    intro j hj
    obtain ⟨hl, hu⟩ := show d ≤ z.re ∧ z.re ≤ D m from hz
    rw [hj, neg_re, natCast_re] at hl hu
    rcases lt_or_ge j m with hjm | hjm
    · have hlt : D m < -(j : ℝ) := by
        cases m with
        | zero => omega
        | succ n =>
          have hn : (j : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ hjm
          exact lt_of_lt_of_le (q.below n) (neg_le_neg hn)
      exact hlt.not_ge hu
    · exact (ha.trans_le hl).not_ge (neg_le_neg (Nat.cast_le.mpr hjm))
  refine shift hb hc ?_ ?_ q.extra (q.lines _) (q.decay _ _)
  · intro z hz hne
    have hn : z - x ≠ 1 := by
      intro e
      apply hne
      rw [ofReal_add, ofReal_one]
      linear_combination e
    exact (hreg z hz).mul
      ((differentiableAt_riemannZeta hn).comp z (differentiableAt_id.sub_const _))
  · exact pole_limit (hreg _ ⟨hb.le, hc.le⟩)

private def cut (D : ℕ → ℝ) (m : ℕ) (d : ℝ) (k : ℕ) : ℝ :=
  if k = m then d else D k

private lemma taylor_shift (h : RapidDecay f) (q : Contours x m (continuation f) D d)
    (k : ℕ) :
    line (integrand x (continuation f)) (cut D m d k) -
    line (integrand x (continuation f)) (D (k + 1)) = zetaTerm x f k := by
  have hb : -(k : ℝ) < cut D m d k := by
    by_cases he : k = m
    · subst k; simpa [cut] using q.sep.1
    · simpa [cut, he] using q.above k
  have hi : VerticalIntegrable (integrand x (continuation f)) (cut D m d k) := by
    unfold cut
    split
    · exact q.extra
    · exact q.lines k
  have hlt : cut D m d k ≤ D k := by
    unfold cut
    split
    · subst k; exact (q.sep.2.1.trans q.sep.2.2).le
    · exact le_rfl
  have hsep : x + 1 < D (k+1) ∨ cut D m d k < x + 1 := by
    rcases lt_trichotomy k m with hkm | rfl | hmk
    · left
      have hanti : Antitone D :=
        (strictAnti_nat_of_succ_lt fun j => (q.below j).trans (q.above j)).antitone
      exact q.sep.2.2.trans_le (hanti hkm)
    · right; simpa [cut] using q.sep.2.1
    · right
      cases k with
      | zero => omega
      | succ j =>
        have hj : (m : ℝ) ≤ j := by exact_mod_cast Nat.le_of_lt_succ hmk
        exact hlt.trans_lt ((q.below j).trans_le (neg_le_neg hj) |>.trans
          (q.sep.1.trans q.sep.2.1))
  have hnz (z : ℂ) (hz : z ∈ strip (D (k+1)) (cut D m d k)) : z - x ≠ 1 := by
    intro e
    have he := congrArg Complex.re e
    rw [sub_re, ofReal_re, one_re] at he
    rcases hsep with h1 | h1
    · linarith [hz.1]
    · linarith [hz.2]
  refine shift (p := -(k : ℝ)) (q.below k) hb ?_ ?_ (q.lines _) hi (q.decay _ _)
  · intro z hz hn
    have hl : D (k+1) ≤ z.re := hz.1
    have hu : z.re ≤ D k := hz.2.trans hlt
    push_cast at hn
    have H : DifferentiableAt ℂ (continuation f) z := by
      apply continuation_regular h
      intro j hj
      rcases lt_trichotomy j k with hjk | rfl | hjk
      · rw [hj, neg_re, natCast_re] at hu
        cases k with
        | zero => omega
        | succ i =>
          have hi' : (j : ℝ) ≤ i := by exact_mod_cast Nat.le_of_lt_succ hjk
          exact (hu.trans_lt (q.below i)).not_ge (neg_le_neg hi')
      · exact hn hj
      · rw [hj, neg_re, natCast_re] at hl
        have hjk' : (↑(k+1 : ℕ) : ℝ) ≤ j := by exact_mod_cast hjk
        exact ((q.above _).trans_le hl).not_ge (neg_le_neg hjk')
    exact H.mul ((differentiableAt_riemannZeta (hnz z hz)).comp z
      (differentiableAt_id.sub_const _))
  · have hz : -(k : ℂ) - x ≠ 1 := hnz _ (by
      change (-(k : ℂ)).re ∈ Icc _ _
      rw [neg_re, natCast_re]
      exact ⟨(q.below k).le, hb.le⟩)
    have hc : ContinuousAt (fun z : ℂ => riemannZeta (z - x)) (-(k : ℂ)) :=
      (differentiableAt_riemannZeta hz).continuousAt.comp (f := fun z : ℂ => z - x)
        (show ContinuousAt (fun z : ℂ => z - x) (-(k : ℂ)) by fun_prop)
    simp only [ofReal_neg, ofReal_natCast, zetaTerm, integrand]
    rw [show -(x : ℂ) - k = -(k : ℂ) - x by ring]
    simpa only [mul_assoc] using (taylor_residue h k).mul hc.continuousWithinAt.tendsto

private lemma correction (hx : -(m : ℝ) < x + 1) (h : RapidDecay f)
    (q : Contours x m (continuation f) D d) :
    Summable (weighted x f) ∧
    (∀ N : ℕ, m < N →
      (∑' n, weighted x f n) - ∑ k ∈ Finset.range N, zetaTerm x f k =
        Gamma ((x + 1 : ℝ) : ℂ) * weylOrder (x + 1) m f + remainder x f (D N)) ∧
    (Tendsto (fun n : ℕ =>
      ∫ y : ℝ, ‖integrand x (continuation f) ((D n : ℂ) + y * I)‖) atTop (𝓝 0) →
      Tendsto (fun N : ℕ => (∑' n, weighted x f n) - ∑ k ∈ Finset.range N, zetaTerm x f k)
        atTop (𝓝 (Gamma ((x + 1 : ℝ) : ℂ) * weylOrder (x + 1) m f))) := by
  have hw := weighted_sum h q
  let F := integrand x (continuation f)
  let R := continuation f ((x + 1 : ℝ) : ℂ)
  have hstep (k : ℕ) : line F (D k) - line F (D (k+1)) =
      zetaTerm x f k + (if k = m then R else 0) := by
    have he : line F (D k) - line F (cut D m d k) = if k = m then R else 0 := by
      by_cases hk : k = m
      · subst k
        simpa only [cut, if_true] using zeta_shift h q
      · simp [cut, hk]
    rw [← he, ← taylor_shift h q k]
    unfold F
    ring
  have htel (N : ℕ) : line F (D 0) - line F (D N) =
      ∑ k ∈ Finset.range N, (zetaTerm x f k + if k = m then R else 0) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← ih, ← hstep N]
      ring
  simp only [← correction_value h hx]
  have he (N : ℕ) (hN : m < N) :
      (∑' n, weighted x f n) - ∑ k ∈ Finset.range N, zetaTerm x f k = R + line F (D N) := by
    have ht := htel N
    rw [Finset.sum_add_distrib] at ht
    simp only [Finset.sum_ite_eq', Finset.mem_range, if_pos hN] at ht
    rw [hw.tsum_eq]
    change line F (D 0) - _ = R + line F (D N)
    linear_combination ht
  refine ⟨hw.summable, he, ?_⟩
  intro hr
  have hl : Tendsto (fun n : ℕ => ∫ y : ℝ, F ((D n : ℂ) + y * I)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun _ => norm_integral_le_integral_norm _) hr
  have hl' : Tendsto (fun n : ℕ => line F (D n)) atTop (𝓝 0) := by
    simpa only [zero_div, line] using hl.div_const (2 * (π : ℂ))
  have hlim : Tendsto (fun n : ℕ => R + line F (D n)) atTop (𝓝 R) := by
    simpa using hl'.const_add R
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop m] with N hN
  exact (he N hN).symm

/-! Normalization on the exponential from the question. -/

private def expo (t : ℝ) : ℂ := Real.exp (-t)

private lemma expo_deriv (k : ℕ) :
    iteratedDeriv k expo = fun t => (-1 : ℂ)^k * expo t := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hd (t : ℝ) : HasDerivAt expo (-expo t) t := by
      unfold expo
      simpa using (hasDerivAt_neg t).exp.ofReal_comp
    rw [iteratedDeriv_succ, ih]
    funext t
    rw [((hd t).const_mul ((-1 : ℂ)^k)).deriv, pow_succ]
    ring

private lemma expo_decay : RapidDecay expo := by
  constructor
  · exact ofRealCLM.contDiff.comp (Real.contDiff_exp.comp contDiff_neg)
  · intro k r
    rw [expo_deriv]
    simpa only [expo, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, neg_one_mul] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero r 1 zero_lt_one

private lemma expo_weyl (a : ℝ) (m : ℕ) (ha : 0 < a + m) : weylOrder a m expo = 1 := by
  have hp : 0 < (↑(a + m : ℝ) : ℂ).re := ha
  have he : mellin expo (↑(a + m : ℝ) : ℂ) = Gamma (↑(a + m : ℝ) : ℂ) := by
    rw [Gamma_eq_integral hp, GammaIntegral_eq_mellin]
    rfl
  rw [weylOrder, expo_deriv, weyl]
  simp_rw [mul_left_comm _ ((-1 : ℂ)^m) _, integral_const_mul]
  simp only [mellin, smul_eq_mul] at he
  rw [he, mul_div_cancel_right₀ _ (Gamma_ne_zero_of_re_pos hp), ← mul_pow]
  simp

/-! A smooth bump invisible to both series. Its Weyl integral is nonzero at
every positive order. -/

private def bump : ContDiffBump (1/2 : ℝ) :=
  ⟨1/8, 1/4, by norm_num, by norm_num⟩

private def testFn (t : ℝ) : ℂ := bump t

private lemma bump_low {t : ℝ} (ht : t ≤ 1/4) : bump t = 0 := by
  apply bump.zero_of_le_dist
  rw [Real.dist_eq]
  change (1 : ℝ)/4 ≤ |t - 1/2|
  exact le_trans (by linarith) (neg_le_abs _)

private lemma bump_nat (n : ℕ) : testFn n = 0 := by
  cases n with
  | zero => simp [testFn, bump_low (t := 0) (by norm_num)]
  | succ n =>
    unfold testFn
    rw [bump.zero_of_le_dist, ofReal_zero]
    rw [Real.dist_eq]
    change (1 : ℝ)/4 ≤ |(↑(n + 1 : ℕ) : ℝ) - 1/2|
    refine le_trans ?_ (le_abs_self _)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma coeff_test (k : ℕ) : coeff testFn k = 0 := by
  have he : testFn =ᶠ[𝓝 0] (fun _ => (0 : ℂ)) := by
    filter_upwards [gt_mem_nhds (show (0 : ℝ) < 1/4 by norm_num)] with t ht
    rw [testFn, bump_low ht.le, ofReal_zero]
  rw [coeff, he.iteratedDeriv_eq k, iteratedDeriv_const]
  simp

private lemma weyl_test (hx : -1 < x) :
    MellinConvergent testFn ((x + 1 : ℝ) : ℂ) ∧ weyl (x + 1) testFn ≠ 0 := by
  let w : ℝ → ℝ := fun t => (max t (1/4)) ^ x * bump t
  have hpos (t : ℝ) : 0 < max t (1/4) := lt_max_of_lt_right (by norm_num)
  have hc : Continuous w :=
    ((continuous_id.max continuous_const).rpow_const
      (fun t => Or.inl (hpos t).ne')).mul bump.continuous
  have hk : HasCompactSupport w := bump.hasCompactSupport.mul_left
  have hi : Integrable w := hc.integrable_of_hasCompactSupport hk
  have h0 : 0 < ∫ t, w t := by
    apply integral_pos_of_integrable_nonneg_nonzero (x := (1/2 : ℝ)) hc hi
    · intro t
      exact mul_nonneg (Real.rpow_pos_of_pos (hpos t) _).le bump.nonneg
    · exact mul_ne_zero (Real.rpow_pos_of_pos (hpos _) _).ne'
        (bump.pos_of_mem_ball (Metric.mem_ball_self bump.rOut_pos)).ne'
  have he (t : ℝ) :
      (t : ℂ) ^ (((x + 1 : ℝ) : ℂ) - 1) * testFn t = (w t : ℂ) := by
    unfold w testFn
    by_cases ht : t ≤ 1/4
    · simp [bump_low ht]
    · rw [max_eq_left (le_of_not_ge ht), ofReal_mul, ofReal_cpow (by linarith), ofReal_add,
        ofReal_one, add_sub_cancel_right]
  have hz : (∫ t in Ioi (0 : ℝ), (w t : ℂ)) ≠ 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_complex_ofReal]
    · exact ofReal_ne_zero.mpr h0.ne'
    · intro t ht
      have ht' : t ≤ 0 := le_of_not_gt ht
      simp [w, bump_low (t := t) (by linarith)]
  simp only [MellinConvergent, smul_eq_mul, weyl, he]
  exact ⟨hi.ofReal.integrableOn, div_ne_zero hz (Gamma_ne_zero_of_re_pos (by
    rw [ofReal_re]
    linarith))⟩

end MO440333

open MO440333

theorem OMA.solution : type_of% @OMA.S_mo_440333_c2.main := by
  refine ⟨fun x m hx hx' f h =>
    ⟨pole_for_rapid h hx hx', fun D d q => correction hx h q⟩,
    ⟨expo_decay, expo_weyl⟩, testFn, ?_, ?_, ?_, ?_⟩
  · exact ofRealCLM.contDiff.comp bump.contDiff
  · exact bump.hasCompactSupport.comp_left (g := Complex.ofReal) ofReal_zero
  · intro n
    simp only [coeff_test, zero_mul, bump_nat]
    exact hasSum_zero
  · intro x hx
    obtain ⟨hm, hw⟩ := weyl_test hx
    have h1 : weighted x testFn = (fun _ => 0) := by
      funext n
      rw [weighted, ← Nat.cast_succ (R := ℝ), bump_nat, mul_zero]
    have h2 : zetaTerm x testFn = (fun _ => 0) := by
      funext k
      rw [zetaTerm, coeff_test, zero_mul]
    rw [h1, h2, tsum_zero, sub_zero]
    exact ⟨hm, summable_zero, summable_zero, fun c hc => (mul_ne_zero hc hw).symm⟩

end
