import OMAStatements.S_mo_342446

-- Idea: integrate over the gaps, sliding each variable down from its upper end (lemma R). The innermost integrand
-- becomes even in z, so lemma J does it in closed form; the other two integrals are small polynomials.

open OMA.S_mo_342446
open MeasureTheory Set

lemma R {f g : ℝ → ℝ} (l : ℝ) {d : ℝ} (h : 0 ≤ d)
    (o : ∀ x, f x ≠ 0 → l ≤ x + d ∧ x ≤ l) (i : ∀ x, 0 ≤ x → x ≤ d → f (l - x) = g x) : ∫ x, f x = ∫ x in 0..d, g x := by
  rw [← integral_sub_left_eq_self f _ l, intervalIntegral.integral_of_le h, ← integral_Icc_eq_integral_Ioc,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero fun x h => by_contra fun e => h (by grind : x ∈ Icc 0 d)]
  exact setIntegral_congr_fun measurableSet_Icc fun x h => i x h.1 h.2

lemma E {f : ℝ → ℝ} (h : ∫ x, f x ≠ 0) : ∃ x, f x ≠ 0 := exists_ne_zero_of_integral_ne_zero h

lemma J (k c b : ℝ) : ∫ z in 0..c, k * (z * (c ^ 2 - z ^ 2) * (b - z ^ 2)) ^ 2 = 8 * k * c ^ 7 * (b ^ 2 / 105 - 2 * b * c ^ 2 / 315 + c ^ 4 / 693) := by
  ring_nf
  simp (disch := (apply Continuous.intervalIntegrable; fun_prop))
  ring

theorem OMA.solution : type_of% @OMA.S_mo_342446.main := by
  have c : IsClosed orderedRegion := by
    simp only [orderedRegion, ofPred_and]
    repeat' apply IsClosed.inter
    all_goals apply isClosed_le <;> fun_prop
  refine (integral_indicator c.measurableSet).symm.trans ((integral_prod _ ?i).trans ((integral_congr_ae
    (Integrable.prod_right_ae ?i |>.mono fun a h => integral_prod _ h)).trans ((R (1 / 4) (d := 1 / 4) (by simp) ?_ fun x _ _ => R (1 / 4 + x / 3) (d := 4 / 3 * x) (by linarith) ?_ fun y _ _ =>
    (R (1 / 4 + x / 3 + y / 2) (d := 3 / 2 * y) (by linarith) ?_ fun z _ _ => (indicator_of_mem (by and_intros <;> grind) _).trans (by unfold hsMeasure; ring)).trans
      (J (4 * (4 / 3 * x - y) ^ 2) _ ((4 / 3 * x + y / 2) ^ 2))).trans ?_)))
  · refine (integrable_indicator_iff c.measurableSet).2 (ContinuousOn.integrableOn_compact ((isCompact_Icc (a := 0) (b := 1)).of_isClosed_subset c ?_) ?_)
    · rintro ⟨a, b, c⟩ ⟨_, _, _, _⟩
      simp_all [Prod.le_def]
      grind
    · unfold hsMeasure
      fun_prop
  rotate_right
  · ring_nf
    simp (disch := (apply Continuous.intervalIntegrable; fun_prop))

    ring_nf
    simp (disch := (apply Continuous.intervalIntegrable; fun_prop))
    norm_num
  · intro a h
    have ⟨_, _, _, _⟩ := mem_of_indicator_ne_zero (E (E h).choose_spec).choose_spec
    grind
  · intro a h
    have ⟨_, _, _, _⟩ := mem_of_indicator_ne_zero (E h).choose_spec
    grind
  · intro a h
    have ⟨_, _, _, _⟩ := mem_of_indicator_ne_zero h
    grind
