import OMAStatements.S_mo_356183_c2

open OMA.S_mo_356183_c2 Real Finset

namespace SoftmaxBound
variable {n d : ℕ} [NeZero n] (x u v : Fin n → Fin d → ℝ)

private lemma part_pos (i : Fin n) : 0 < partition x u i :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

omit [NeZero n] in
private lemma normalized (i : Fin n) (t : ℝ) :
    (∑ j, exp (score x u i j - t)) = partition x u i / exp t := by
  simp only [partition, exp_sub, sum_div]

omit [NeZero n] in
private lemma mix_score (i j : Fin n) (a b : ℝ) :
    score x (a • u + b • v) i j = a * score x u i j + b * score x v i j := by
  simp only [score, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    sum_add_distrib, mul_sum]

private lemma log_mix (i : Fin n) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    log (partition x (a • u + b • v) i) ≤
      a * log (partition x u i) + b * log (partition x v i) := by
  let A := log (partition x u i)
  let B := log (partition x v i)
  apply (log_le_iff_le_exp (part_pos x _ i)).2
  apply (div_le_one (exp_pos _)).1
  rw [← normalized]
  calc
    _ ≤ ∑ j, (a * exp (score x u i j - A) + b * exp (score x v i j - B)) := by
      apply sum_le_sum
      intro j _
      rw [mix_score, show a * score x u i j + b * score x v i j -
          (a * log (partition x u i) + b * log (partition x v i)) =
          a * (score x u i j - A) + b * (score x v i j - B) by unfold A B; ring]
      exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
    _ = 1 := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, normalized, normalized]
      unfold A B
      rw [exp_log (part_pos x u i), exp_log (part_pos x v i),
        div_self (part_pos x u i).ne', div_self (part_pos x v i).ne', mul_one, mul_one, hab]

end SoftmaxBound

open SoftmaxBound

theorem OMA.solution : type_of% @OMA.S_mo_356183_c2.main := by
  intro n d inst x c _hx hc
  have ht : 0 < ∑ i, c i := sum_pos (fun i _ => hc i) univ_nonempty
  have hp (i : Fin n) : 0 ≤ c i / ∑ k, c k := (div_pos (hc i) ht).le
  constructor
  · refine ⟨convex_Ici _, ?_⟩
    intro u _ v _ a b ha hb hab
    simp only [surrogate, smul_eq_mul, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [mix_score]
    have h := mul_le_mul_of_nonneg_left (log_mix x u v i a b ha hb hab) (hp i)
    linarith only [h]
  intro w _
  constructor
  · have hone : (∑ i, c i / ∑ k, c k) = 1 := by
      rw [← sum_div, div_self ht.ne']
    have h := convexOn_exp.map_sum_le (fun i _ => hp i) hone
      (fun i _ => Set.mem_univ (score x w i i - log (partition x w i)))
    simp only [smul_eq_mul] at h
    refine (mul_le_mul_of_nonneg_left h ht.le).trans_eq ?_
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [exp_sub, exp_log (part_pos x w i), ← mul_assoc, mul_div_cancel₀ _ ht.ne']
  · apply sum_le_sum
    intro i _
    apply mul_le_of_le_one_right (hc i).le
    exact (div_le_one (part_pos x w i)).2
      (single_le_sum (f := fun j => exp (score x w i j))
        (fun j _ => (exp_pos _).le) (mem_univ i))

