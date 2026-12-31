import OMAStatements.S_mo_286705_c2

open Polynomial OMA.S_mo_286705_c2

namespace KrawtchoukObstruction

private def Good (p : ℝ[X]) : Prop :=
  p.coeff 0 = 1 ∧ p.coeff 1 * p.coeff 1 + p.coeff 1 = p.coeff 2 + p.coeff 2

private lemma good_mul {p q : ℝ[X]} (hp : Good p) (hq : Good q) : Good (p*q) := by
  have h (k : ℕ) : (p*q).coeff k =
      ∑ j ∈ Finset.range (k+1), p.coeff j * q.coeff (k-j) := by
    rw [coeff_mul]
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => p.coeff i * q.coeff j) k
  unfold Good
  rw [h 0, h 1, h 2]
  norm_num [Finset.sum_range_succ, hp.1, hq.1]
  linarith only [hp.2, hq.2]

private lemma good_pow {p : ℝ[X]} (hp : Good p) (a : ℕ) : Good (p^a) := by
  induction a with
  | zero => norm_num [Good, coeff_one]
  | succ a ih => rw [pow_succ]; exact good_mul ih hp

private lemma good_gen {d : ℕ} (hd : 2 ≤ d) (n i : ℕ) : Good (generating d n i) := by
  apply good_mul
  · apply good_pow
    norm_num [Good, coeff_sub, coeff_one, coeff_X]
  · apply good_pow
    have h (k : ℕ) (hk : k ≤ 2) :
        (∑ j ∈ Finset.range (d+1), (X : ℝ[X])^j).coeff k = 1 := by
      change lcoeff ℝ k (∑ j ∈ Finset.range (d+1), (X : ℝ[X])^j) = 1
      rw [map_sum]
      simp [coeff_X_pow, show k < d+1 by omega]
    unfold Good
    rw [h 0 (by decide), h 1 (by decide), h 2 le_rfl]
    simp

end KrawtchoukObstruction

open KrawtchoukObstruction

theorem OMA.solution : type_of% @OMA.S_mo_286705_c2.main := by
  intro d n r hd hn hr
  rintro ⟨P, L, deg, vals, orth, norms⟩
  have hr0 : 0 ≤ r := Nat.zero_le _
  have hr1 : 1 ≤ r := by omega
  have h0 : P 0 = 1 := by
    have e := (vals 0 (Nat.zero_le _) 0 hr0).trans (good_gen hd n 0).1
    rw [eq_C_of_natDegree_eq_zero (deg 0 hr0)] at e ⊢
    simpa using congrArg (C : ℝ → ℝ[X]) e
  have h : P 1 * P 1 + P 1 = P 2 + P 2 := by
    have a : (P 1 * P 1 + P 1).natDegree ≤ 2 := by
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_mul_le).trans (by rw [deg 1 hr1])
      · rw [deg 1 hr1]; decide
    have b : (P 2 + P 2).natDegree ≤ 2 := by
      exact (natDegree_add_le _ _).trans (by simp [deg 2 hr])
    have e (i : ℕ) (hi : i ≤ n) :
        eval (i : ℝ) (P 1 * P 1 + P 1) = eval (i : ℝ) (P 2 + P 2) := by
      simp only [eval_add, eval_mul, vals i hi 1 hr1, vals i hi 2 hr]
      exact (good_gen hd n i).2
    apply eq_of_degrees_lt_of_eval_finset_eq ({0,1,2} : Finset ℝ)
    · refine lt_of_le_of_lt (degree_le_natDegree) ?_
      apply WithBot.coe_lt_coe.mpr
      norm_num
      omega
    · refine lt_of_le_of_lt (degree_le_natDegree) ?_
      apply WithBot.coe_lt_coe.mpr
      norm_num
      omega
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · simpa using e 0 (by omega)
      · simpa using e 1 (by omega)
      · simpa using e 2 hn
  have z1 := orth 0 hr0 1 hr1 (by decide)
  have z2 := orth 0 hr0 2 hr (by decide)
  rw [h0, one_mul] at z1 z2
  have eq := congrArg L h
  rw [map_add, map_add, z1, z2, add_zero, add_zero] at eq
  exact norms 1 hr1 eq
