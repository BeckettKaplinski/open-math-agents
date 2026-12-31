import OMAStatements.S_oeis_a217539

-- Problem: A217539: Number of Dyck paths of semilength n which satisfy the condition: number of returns + number of hills < number of peaks.
-- Upstream: formal-conjectures statements/oeis-a217539.lean:0 (declaration OMA.S_oeis_a217539.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

open PowerSeries

-- A square root of a quadratic satisfies a three-term recurrence.
private theorem squareStep (F : ℚ⟦X⟧) (u v : ℚ)
    (h : F^2 = 1 + C u*X + C v*X^2) (j : ℕ) :
    2*(j+2 : ℚ)*coeff (j+2) F + u*(2*j+1)*coeff (j+1) F
      + v*(2*j-2)*coeff j F = 0 := by
  let P : ℚ⟦X⟧ := 1 + C u*X + C v*X^2
  have eq : F^2 = P := h
  have d : 2*P*d⁄dX ℚ F = d⁄dX ℚ P * F := by rw [← eq]; simp; ring
  have e := congrArg (coeff (j+1)) d
  have z : coeff j (X*d⁄dX ℚ F) = j * coeff j F := by
    cases j <;> simp [coeff_derivative, mul_comm]
  simp [P, add_mul, mul_assoc, ← map_ofNat C, pow_succ, z, coeff_derivative] at e
  linear_combination e

theorem OMA.solution : type_of% @OMA.S_oeis_a217539.main := by
  intro S T c m hs s0 ht t0 hc hm a ha0 ha n hn
  have sc (j : ℕ) : 2 * coeff (j+1) c = -coeff (j+2) S := by
    simpa [mul_assoc, ← map_ofNat C] using congrArg (coeff (j+2)) hc
  have tm (j : ℕ) : 2 * coeff j m = -coeff (j+2) T := by
    simpa [mul_assoc, pow_succ, ← map_ofNat C, coeff_X] using congrArg (coeff (j+2)) hm
  have expr (j : ℕ) :
      a j = (-coeff (j+1) S + (j-1 : ℚ)*coeff j T + coeff (j+1) T)/2 := by
    rcases j with _|_|j
    · have h := congrArg (coeff 1) hs
      have g := congrArg (coeff 1) ht
      simp [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, ← map_ofNat C, s0, t0, coeff_X] at h g
      simp [ha0, t0]
      linarith only [h, g]
    · rw [ha 1 (by omega)]
      have h := tm 0
      norm_num at h ⊢
      linear_combination (sc 0 - h)/2
    · rw [ha (j+2) (by omega)]
      simp
      linear_combination (sc (j+1) - (j+1 : ℚ)*tm j - tm (j+1))/2
  have s := squareStep S (-4) 0 (by simp [hs, map_ofNat, sub_eq_add_neg])
  have t := squareStep T (-2) (-3) (by simp [ht, map_ofNat, sub_eq_add_neg])
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have s₁ := s (k+1)
  have s₂ := s (k+2)
  have s₃ := s (k+3)
  have t₁ := t (k+1)
  have t₂ := t (k+2)
  have t₃ := t (k+3)
  push_cast at s₁ s₂ s₃ t₁ t₂ t₃
  simp [expr]
  linear_combination ((2+2*k : ℚ)*(t₃-s₃) + (3+7*k : ℚ)*s₂ + 15*s₁ - (9*k : ℚ)*s k
    + (1-k+2*k^2 : ℚ)*t₂ - (26+22*k+11*k^2 : ℚ)*t₁ + (6*k+12*k^2 : ℚ)*t k)/4
