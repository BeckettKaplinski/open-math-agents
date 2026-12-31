import OMAStatements.S_oeis_a000698_c2

open PowerSeries OMA.S_oeis_a000698_c2
noncomputable section

private def W : PowerSeries ℝ := mk fun n => (weight n : ℝ)
private def A : PowerSeries ℝ := mk fun n => (a (n+1) : ℝ)

private theorem conv : W - X * (A * W) = 1 := by
  ext n
  cases n with
  | zero => simp [W, weight, Nat.doubleFactorial]
  | succ n =>
    rw [map_sub, coeff_succ_X_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_one, if_neg (by omega)]
    simp only [W, A, coeff_mk]
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, show weight 0 = 1 by rfl, Int.cast_one, mul_one]
    rw [a.eq_2 n]
    rw [Finset.sum_attach (Finset.range n) (fun k => a (k+1) * weight (n-k))]
    push_cast
    ring

private def F : PowerSeries ℝ := expand 2 (by decide) W

private theorem inverse_relation : F * (1 + X * beta) = 1 := by
  have h := congrArg (expand 2 (by decide) (R := ℝ)) conv
  rw [map_sub, map_mul, map_mul, expand_X, map_one] at h
  unfold F beta
  unfold A at h
  linear_combination h

private theorem ode : X^2 * derivative ℝ (X * F) = F - 1 := by
  ext n
  rw [pow_two, mul_assoc, map_sub, coeff_one]
  match n with
  | 0 => simp [F, coeff_expand, W, weight, Nat.doubleFactorial]
  | 1 => simp [F, coeff_expand]
  | n+2 =>
    rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_derivative, coeff_succ_X_mul,
      if_neg (by omega), sub_zero]
    by_cases h : 2 ∣ n
    · obtain ⟨m, rfl⟩ := h
      rw [show 2*m+2 = 2*(m+1) by omega]
      simp only [F, coeff_expand_mul, W, coeff_mk, weight]
      rw [show 2*(m+1)-1 = 2*m+1 by omega, Nat.doubleFactorial_add_one]
      push_cast
      ring
    · simp [F, coeff_expand, h, show ¬2 ∣ n+2 by omega]

private theorem riccati : X * D 0 beta = -X + tAlpha * beta := by
  have hi := inverse_relation
  have hd := congrArg (derivative ℝ) hi
  have ho := ode
  simp only [Derivation.leibniz, smul_eq_mul, derivative_X, map_add,
    derivative_one, zero_add, mul_one] at hd ho
  unfold D tAlpha
  rw [Int.cast_zero]
  apply mul_left_cancel₀ (X_ne_zero (R := ℝ))
  linear_combination
    (1 + X * beta)^2 * ho - X^3 * (1 + X * beta) * hd +
    ((1 - X^2) * (1 + X * beta) + X^3 * (beta + X * derivative ℝ beta)) * hi

theorem OMA.solution : type_of% @OMA.S_oeis_a000698_c2.main := by
  refine ⟨riccati, ?_⟩
  intro m f
  have h := riccati
  unfold outerFactor innerFactor
  unfold D tAlpha at *
  rw [map_sub, Derivation.leibniz (derivative ℝ) beta f, smul_eq_mul, smul_eq_mul]
  rw [Int.cast_zero] at h
  linear_combination -f * h

end
