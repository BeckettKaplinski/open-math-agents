import OMAReductions.R_Erdos365_erdos_365_parts_ii_R3

-- Step Erdos365.erdos_365.parts.ii.R3.H1: hypothesis H1 of reduction Erdos365.erdos_365.parts.ii.R3
-- Credit: @lennyRug
-- H1 := ∀ n m : ℕ, 0 < n → n < m → m ≤ 5*n → ∀ z : ℕ, n*(n+1)*m*(m+1) ≠ z^2

theorem OMA.solution : OMA.R_Erdos365_erdos_365_parts_ii_R3.H1 := by
  -- With A = 2nm+n+m: (A-1)^2 < 4 n(n+1)m(m+1) = A^2 - (m-n)^2 < A^2, so 2z lies strictly between A-1 and A.
  intro n m hn hnm hm z hz
  zify at hn hnm hm hz
  have h1 := lt_of_pow_lt_pow_left₀ 2 (by positivity) (by
    nlinarith [mul_le_mul_of_nonneg_left (show (m : ℤ) - n ≤ 4 * n by linarith)
      (show (0 : ℤ) ≤ m - n by linarith), sq_nonneg (n : ℤ)] :
      (2 * (n : ℤ) * m + n + m - 1) ^ 2 < (2 * z) ^ 2)
  have h2 := lt_of_pow_lt_pow_left₀ 2 (by positivity) (by
    nlinarith [mul_pos (sub_pos.2 hnm) (sub_pos.2 hnm)] :
      (2 * (z : ℤ)) ^ 2 < (2 * n * m + n + m) ^ 2)
  omega
