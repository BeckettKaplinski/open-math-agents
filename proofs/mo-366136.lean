import OMAStatements.S_mo_366136
-- The dyadic partial sums at s = 1 telescope (lemma E), so the signed error is computed by finite induction.
open OMA.S_mo_366136 Finset

theorem W (r : ℕ) : ∀ n, ‖weights r n‖ ≤ 1 := by
  induction r with
  | zero => simp [weights]
  | succ r h =>
    intro n
    have k : ‖delayed (weights r) n‖ ≤ 1 := by cases n <;> simp [delayed, h]
    rw [weights, norm_div]
    grw [norm_sub_le, norm_mul, h, k]
    norm_num

theorem T (r) : ∀ n, r ≤ n → weights r n = (-1)^n := by
  induction r with
  | zero => exact fun _ _ ↦ rfl
  | succ r h =>
    rintro (_ | n) k
    · omega
    simp [weights, delayed, h n (by omega), h (n+1) (by omega)]
    ring

theorem H (r) {z : ℂ} (h : ‖z‖ < 1) : HasSum (fun n ↦ weights r n * z^n) (generating r z) := by
  induction r with
  | zero => simpa [generating, weights, ← mul_pow] using hasSum_geometric_of_norm_lt_one (ξ := -z) (by simpa)
  | succ r i =>
    have k : HasSum (fun n ↦ delayed (weights r) n * z^n) (z * generating r z) := by
      rw [← hasSum_nat_add_iff' 1]
      simpa [delayed, pow_succ, mul_comm z, mul_assoc] using i.mul_right z
    rw [show generating (r+1) z = (generating r z - 2 * (z * generating r z)) / 3 by rw [generating, generating]; ring]
    exact ((i.sub (k.mul_left 2)).div_const 3).congr_fun fun n ↦ by
      simp [weights]
      ring

theorem D (r m s) : LSeries.term (coefficient r) s (2^m) = weights r m * zvar s^m := by
  have := Complex.natCast_cpow_natCast_mul 2 m s
  simp_all [coefficient, Nat.log_pow, zvar, ← Complex.cpow_nat_mul, Complex.cpow_neg, div_eq_mul_inv]

theorem O {r s n} (h : 2^Nat.log 2 n ≠ n) : LSeries.term (coefficient r) s n = 0 := by
  simp [LSeries.term_def, coefficient, h]

theorem Z : zvar 1 = 1/2 := by simp [zvar, Complex.cpow_neg]

theorem Y : AnalyticAt ℂ zvar 1 := analyticAt_const.cpow analyticAt_id.neg (by simp)

theorem E (r M) (h : r ≤ M + 1) : generating r (1/2) - ∑ m ∈ range (M+1), weights r m * (1/2)^m = (-1/2)^(M+1) * (2/3) := by
  cases r with
  | zero =>
    clear h
    induction M with
    | zero => norm_num [generating, weights]
    | succ M h =>
      rw [sum_range_succ, ← sub_sub, h, weights, ← mul_pow]
      ring
  | succ r =>
    have : ∑ m ∈ range (M+1), weights (r+1) m * (1/2)^m = weights r M * (1/2)^M / 3 := by
      clear h
      induction M with
      | zero => simp [weights, delayed]
      | succ M h =>
        rw [sum_range_succ, h]
        simp [weights, delayed]
        ring
    rw [this, T r M (by omega), ← mul_pow]
    simp [generating]
    ring

theorem P (r M) : partialSum (coefficient r) (2^M) = ∑ m ∈ range (M+1), weights r m * (1/2)^m := by
  refine (sum_of_injOn (2^·) (Nat.pow_right_injective le_rfl).injOn (fun m h ↦ ?_) (fun n h k ↦ O fun e ↦ k ⟨_, ?_, e⟩) fun m _ ↦ by rw [D, Z]).symm
  · simp at *
    exact Nat.pow_le_pow_right two_pos h
  · simp at *
    exact (Nat.pow_le_pow_iff_right one_lt_two).1 (e.trans_le h)

theorem C (s : ℂ) (n) (h : n ∉ ({1, 2} : Finset ℕ)) : LSeries.term correction s n = 0 := by
  simp_all [LSeries.term_def, correction]

theorem B (s : ℂ) : ∑ n ∈ {1, 2}, LSeries.term correction s n = bump s := by
  simp [LSeries.term_def, correction, bump, zvar, Complex.cpow_neg]
  ring

theorem A {F : ℂ → ℂ} (h : AnalyticAt ℂ F 1) (h0 : F 1 = 0) (h1 : deriv F 1 = 0) : AnalyticAt ℂ (F + bump) 1 ∧ analyticOrderAt (F + bump) 1 = 1 := by
  have b : HasDerivAt bump _ 1 := (((hasDerivAt_id (1 : ℂ)).neg.const_cpow (c := 2) (.inl two_ne_zero)).const_mul 2).const_sub 1
  have a : AnalyticAt ℂ (F + bump) 1 := h.add (analyticAt_const.sub (analyticAt_const.mul Y))
  refine ⟨a, a.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp [h0, bump, Z]) ?_⟩
  rw [(h.differentiableAt.hasDerivAt.add b).deriv, h1]
  simp
  exact fun h ↦ by simpa [Complex.exp_log] using congr_arg Complex.exp h

theorem OMA.solution : type_of% @OMA.S_mo_366136.main := by
  refine ⟨fun a F h h0 h1 k ↦ ⟨fun s i ↦ (k s i).add (B s ▸ hasSum_sum_of_ne_finset_zero (C s)), and_assoc.1 ⟨A h h0 h1, fun N n ↦ ?_⟩⟩, fun r ↦ ⟨fun n ↦ ?_, fun s h ↦ ?_, and_assoc.1 ⟨?_, fun M h ↦ ?_⟩⟩⟩
  · simp only [partialSum, LSeries.term_add_apply, sum_add_distrib]
    rw [← sum_subset (s₁ := {1, 2}) (by simp [insert_subset_iff]; omega) fun n _ ↦ C 1 n, B]
    simp [bump, Z]
  · unfold coefficient
    split <;> simp [W]
  · refine ((Nat.pow_right_injective le_rfl).hasSum_iff fun n h ↦ O fun e ↦ h ⟨_, e⟩).1 ?_
    simp only [Function.comp_def, D]
    refine H r ?_
    have := Complex.norm_natCast_cpow_of_pos two_pos (-s)
    simp at this
    rw [zvar, this]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 h)
  · have b := A analyticAt_const (F := 0) rfl (by simp)
    have c : 1 + zvar 1 ≠ 0 := by norm_num [Z]
    have d : AnalyticAt ℂ (fun s ↦ (3^r * (1 + zvar s))⁻¹) 1 := (analyticAt_const.mul (analyticAt_const.add Y)).inv (by simpa)
    rw [zero_add] at b
    rw [show value r = bump^r * fun s ↦ (3^r * (1 + zvar s))⁻¹ by ext; simp [value, generating, bump, div_eq_mul_inv, mul_pow]; ring]
    use (b.1.pow r).mul d
    rw [analyticOrderAt_mul (b.1.pow r) d, analyticOrderAt_pow b.1, b.2, d.analyticOrderAt_eq_zero.2 (by simpa)]
    simp
  · rw [P, ← E r M h, value, Z]
