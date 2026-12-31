import OMAStatements.S_oeis_a254835_c2

open PowerSeries OMA.S_oeis_a254835_c2

/-- 乘上分母后，23 次项的系数恰是第 23 项减去递推式右端。 -/
private theorem coeff_denominator (a : ℕ → ℤ) :
    coeff 23 (PowerSeries.mk a * ((X - 1)^2 * (X^2 + 1))) =
      a 23 - (2 * a 22 - 2 * a 21 + 2 * a 20 - a 19) := by
  have expand (f : PowerSeries ℤ) :
      f * ((X - 1)^2 * (X^2 + 1)) =
        f - (f + f) * X^1 + (f + f) * X^2 - (f + f) * X^3 + f * X^4 := by
    ring
  rw [expand, map_add, map_sub, map_add, map_sub,
    coeff_mul_X_pow _ 1 22, coeff_mul_X_pow _ 2 21,
    coeff_mul_X_pow _ 3 20, coeff_mul_X_pow _ 4 19]
  simp only [map_add, coeff_mk]
  ring

private theorem coeff_numerator : coeff 23 (-X * numerator) = -2 := by
  rw [neg_mul, map_neg, ← pow_one (X : PowerSeries ℤ), coeff_X_pow_mul numerator 1 22]
  simp only [numerator, map_add, map_sub, coeff_C_mul_X_pow, coeff_X_pow, coeff_C]
  norm_num

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a254835_c2.main) := by
  rintro ⟨recurrence, gf⟩
  have hz : coeff 23 (PowerSeries.mk nonagons * ((X - 1)^2 * (X^2 + 1))) = 0 := by
    rw [coeff_denominator]
    exact sub_eq_zero.mpr (recurrence 23 (by decide))
  rw [gf, coeff_numerator] at hz
  exact (by decide : (-2 : ℤ) ≠ 0) hz
