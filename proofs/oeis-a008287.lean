import OMAStatements.S_oeis_a008287

-- Credit: @Rosary-mom

open Polynomial Finset OMA.S_oeis_a008287
theorem OMA.solution : type_of% @OMA.S_oeis_a008287.main := fun n k _ => by
  rw [T, show (1 + X + X^2 + X^3 : ℤ[X]) =
      X * (C (-2) * (1+X)) + (1+X)^3 by simp; ring, add_pow, finsetSum_coeff]
  simp_rw [mul_pow, ← C_pow, mul_assoc, coeff_X_pow_mul']
  apply sum_congr_of_eq_on_inter
  · exact fun j _ hj => if_neg (by simp_all)
  · exact fun j _ hj => by simp [Nat.choose_eq_zero_of_lt (by simpa using hj : n<j)]
  · intro j hj hk
    rw [if_pos (by simp_all), coeff_C_mul, ← mul_assoc, ← pow_mul,
      ← pow_add, ← C_eq_natCast, coeff_mul_C, coeff_one_add_X_pow,
      show j + 3*(n-j) = 3*n-2*j by simp at hj; omega]
    ring
