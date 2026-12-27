import OMAStatements.S_oeis_a218185

-- Problem: A218185: Number of rows with the value true in the truth tables of all bracketed formulas with n distinct propositions p_1, ..., p_n connected by the binary connective of m-implication (case 3).
-- Upstream: formal-conjectures statements/oeis-a218185.lean:0 (declaration OMA.S_oeis_a218185.main)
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

theorem OMA.solution : type_of% @OMA.S_oeis_a218185.main := by
  intro T W G ht _ hw _ hg _ n hn
  have t := squareStep T (-8) 0 (by simp [ht, sub_eq_add_neg, map_ofNat])
  have w := squareStep W (-4) 0 (by simp [hw, sub_eq_add_neg, map_ofNat])
  have p := squareStep (T*W) (-12) 32 (by rw [mul_pow, ht, hw]; simp [map_ofNat]; ring)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have t₁ := t (k+1)
  have t₂ := t (k+2)
  have t₃ := t (k+3)
  have w₁ := w (k+1)
  have w₂ := w (k+2)
  have w₃ := w (k+3)
  have p₁ := p (k+1)
  have p₂ := p (k+2)
  have p₃ := p (k+3)
  push_cast at t₁ t₂ t₃ w₁ w₂ w₃ p₁ p₂ p₃
  have expr (j : ℕ) :
      coeff (j+1) G = (-coeff (j+1) T + coeff (j+1) (T*W)
        + coeff (j+1) W + 4*coeff (j+1) X)/4 := by
    have e := congrArg (coeff (j+1)) hg
    simp only [← map_ofNat (C (R := ℚ)) 4, coeff_mul_C, map_add, map_sub, map_neg,
      coeff_one, Nat.succ_ne_zero, if_false, neg_zero, zero_sub, coeff_C_mul] at e
    linear_combination e/4
  -- The only boundary term comes from the isolated monomial 4X.
  have boundary : (k : ℚ)*coeff (k+1) X = 0 := by cases k <;> simp [coeff_X]
  have tail (j : ℕ) : coeff (j+2) (X : ℚ⟦X⟧) = 0 := by simp [coeff_X]
  simp [expr, tail]
  linear_combination (
    (12+7*k+k^2 : ℚ)*(p₃-t₃+w₃)
    - (54+54*k+12*k^2 : ℚ)*p₂ + (24+64*k+32*k^2 : ℚ)*p₁
    + (96+80*k+16*k^2 : ℚ)*t₂ - (180+256*k+80*k^2 : ℚ)*t₁
    + (192*k+128*k^2 : ℚ)*t k
    - (138+106*k+20*k^2 : ℚ)*w₂ + (360+448*k+128*k^2 : ℚ)*w₁
    - (384*k+256*k^2 : ℚ)*w k)/8
    + (768+2048*k+1024*k^2 : ℚ)*boundary
