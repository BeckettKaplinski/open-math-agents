import OMAStatements.S_mse_3290080

lemma R {a b : ℕ} (h : a ≤ b) (hb : 0 < b) : 100 * (b + 1) ^ a ≤ 272 * b ^ a := by
  have B : (0 : ℝ) < b := by positivity
  have H := (pow_le_pow_right₀ (show (1:ℝ) ≤ 1 + (b:ℝ)⁻¹ by simp) h).trans
    Real.one_add_inv_pow_le_exp
  have K := mul_le_mul_of_nonneg_right H (pow_pos B a).le
  rw [← mul_pow, add_mul, one_mul, inv_mul_cancel₀ B.ne'] at K
  exact_mod_cast (by nlinarith [Real.exp_one_lt_d9, pow_pos B a] : (100 : ℝ) * ((b : ℝ) + 1) ^ a ≤ 272 * b ^ a)

lemma Q {a c : ℕ} (ha : 3 ≤ a) (h : a ≤ c) : c ^ a ≤ a ^ c := by
  refine Nat.le_induction le_rfl (fun c h ih => ?_) c h
  rw [pow_succ]
  nlinarith [R h (by omega), Nat.mul_le_mul_left a ih, Nat.mul_le_mul_right (c ^ a) ha, Nat.zero_le (c ^ a)]

theorem OMA.solution : type_of% @OMA.S_mse_3290080.main := by
  intro a b ha hb hab
  refine ⟨fun e => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have T : ∀ n, 6 ≤ n → n ^ 2 + n + 2 < 2 ^ n := fun n hn =>
    Nat.le_induction (by norm_num) (fun n _ ih => by rw [pow_succ 2]; nlinarith) n hn
  obtain h | h := lt_or_ge a 3
  · interval_cases a
    · simp at e; omega
    · obtain h | h := lt_or_ge b 6
      · interval_cases b <;> simp_all
      · linarith [T b h]
  obtain g | g := lt_or_ge b 3
  · interval_cases b
    · simp at e; omega
    · obtain g | g := lt_or_ge a 6
      · interval_cases a <;> simp_all
      · linarith [T a g]
  obtain h2 | h2 := lt_or_gt_of_ne hab
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hb
    have hac : a ≤ c := by omega
    have : 9 ≤ c ^ 2 := by nlinarith
    have : 9 * c ≤ c ^ a := le_trans (by nlinarith) (Nat.pow_le_pow_right (by omega) h)
    rw [pow_succ] at e
    nlinarith [R hac (by omega), Nat.mul_le_mul h (Q h hac)]
  · linarith [Q g h2.le]
