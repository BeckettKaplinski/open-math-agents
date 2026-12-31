import OMAStatements.S_oeis_a395454_c2

open OMA.S_oeis_a395454_c2 Polynomial
open scoped BigOperators

namespace OMA.A395454

private theorem ez (n k : ℕ) (h : n < k) : eulerian2 n k = 0 := by
  cases n <;> cases k <;> simp_all [eulerian2] <;> omega

private noncomputable def q (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (eulerian2 n (n-k)) * X^k

private theorem sum_coeff (n k : ℕ) (f : ℕ → ℤ) :
    (∑ i ∈ Finset.range (n+1), C (f i) * X^i : ℤ[X]).coeff k =
      if k ≤ n then f k else 0 := by
  classical
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  by_cases h : k ≤ n
  · rw [if_pos h, Finset.sum_eq_single k]
    · simp
    · intro j hj hjk
      simp [hjk, Ne.symm hjk]
    · simp [Finset.mem_range, Nat.lt_succ_iff, h]
  · rw [if_neg h, Finset.sum_eq_zero]
    intro j hj
    have : j ≠ k := by
      simp only [Finset.mem_range] at hj
      omega
    simp [this, Ne.symm this]

private theorem qc (n k : ℕ) :
    (q n).coeff k = if k ≤ n then eulerian2 n (n-k) else 0 :=
  sum_coeff n k _

private theorem qs (n : ℕ) :
    q (n+1) = (C (n : ℤ) + C ((n : ℤ)+1)*X)*q n +
      (X-X^2)*(q n).derivative := by
  ext k
  simp only [add_mul, sub_mul, coeff_add, coeff_sub, coeff_C_mul, pow_two, mul_assoc]
  cases k with
  | zero =>
    simp [qc, eulerian2, ez n (n+1) (by omega),
      show 2*(n : ℤ)-n = n by ring]
  | succ k =>
    simp only [coeff_X_mul, coeff_X_mul_zero, coeff_derivative, qc]
    cases k with
    | zero =>
      cases n with
      | zero => norm_num [qc, eulerian2]
      | succ n =>
        simp only [Nat.zero_add, Nat.add_sub_cancel, Nat.le_add_right,
          Nat.zero_le, if_true, coeff_X_mul_zero]
        have h : 1 ≤ n+1 := by omega
        rw [if_pos h, if_pos (by omega : 1 ≤ n+1+1)]
        simp only [Nat.sub_zero]
        rw [eulerian2, if_pos (by omega : n ≤ n+1)]
        push_cast
        ring
    | succ k =>
      simp only [coeff_X_mul, coeff_derivative, qc]
      by_cases h : k+2 ≤ n
      · have hh : k+1 ≤ n := by omega
        have hhh : k+2 ≤ n+1 := by omega
        simp only [if_pos h, if_pos hh, if_pos hhh]
        have ht : n+1-(k+2) = (n-(k+2))+1 := by omega
        rw [ht, eulerian2, if_pos (by omega : n-(k+2) ≤ n)]
        rw [show n-(k+2)+1 = n-(k+1) by omega]
        push_cast [Nat.cast_sub h]
        ring
      · by_cases hh : k+1 ≤ n
        · have he : n = k+1 := by omega
          subst n
          simp [qc, eulerian2] <;> ring
        · simp [h, hh, show ¬ k+2 ≤ n+1 by omega]

private noncomputable def a : ℕ → ℕ → ℤ[X]
  | 0, j => q j
  | m+1, j => a m (j+1) - X*a m j

private theorem aone (j : ℕ) :
    a 1 j = (j : ℤ[X])*(1+X)*a 0 j + (X-X^2)*(a 0 j).derivative := by
  simp only [a, qs, C_add, C_1, map_natCast, Int.cast_natCast]
  ring

private theorem arec (m : ℕ) (j : ℕ) :
    a (m+2) j = ((m+1+j : ℕ) : ℤ[X])*(1+X)*a (m+1) j +
      (X-X^2)*(a (m+1) j).derivative + 2*((m+1 : ℕ) : ℤ[X])*X*a m j := by
  induction m generalizing j with
  | zero =>
    conv_lhs =>
      rw [show a (0+2) j = a 1 (j+1)-X*a 1 j from rfl, aone (j+1), aone j]
    rw [show a (0+1) j = a 0 (j+1)-X*a 0 j from rfl]
    simp only [derivative_sub, derivative_mul, derivative_X, one_mul, Nat.cast_add,
      Nat.cast_one, Nat.zero_add]
    ring
  | succ m ih =>
    conv_lhs =>
      rw [show a (m+1+2) j = a (m+2) (j+1)-X*a (m+2) j from rfl, ih (j+1), ih j]
    rw [show a (m+1+1) j = a (m+1) (j+1)-X*a (m+1) j from rfl]
    simp only [show ∀ i, a (m+1) i = a m (i+1)-X*a m i from fun _ => rfl,
      derivative_sub, derivative_mul, derivative_X, one_mul, Nat.cast_add, Nat.cast_one]
    ring

private theorem asum (m j : ℕ) :
    a m j = ∑ i ∈ Finset.range (m+1), (m.choose i : ℤ[X]) * (-X)^(m-i) * q (j+i) := by
  induction m generalizing j with
  | zero => simp [a]
  | succ m ih =>
    let f (i : ℕ) := (m.choose i : ℤ[X]) * (-X)^(m-i) * q (j+i)
    let g (i : ℕ) := ((m+1).choose i : ℤ[X]) * (-X)^(m+1-i) * q (j+i)
    have hf : ∑ i ∈ Finset.range (m+1+1), f i = ∑ i ∈ Finset.range (m+1), f i := by
      rw [Finset.sum_range_succ, show f (m+1) = 0 by
        simp [f, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)], add_zero]
    rw [a, ih, ih]
    change (∑ i ∈ Finset.range (m+1), (m.choose i : ℤ[X]) * (-X)^(m-i) *
      q (j+1+i)) - X*(∑ i ∈ Finset.range (m+1), f i) =
      ∑ i ∈ Finset.range (m+1+1), g i
    rw [← hf, Finset.sum_range_succ' f (m+1), Finset.sum_range_succ' g (m+1),
      mul_add, sub_eq_add_neg, neg_add, ← neg_mul X (∑ i ∈ Finset.range (m+1), f (i+1)),
      Finset.mul_sum, ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.mem_range] at hi
      dsimp [f, g]
      rw [Nat.choose_succ_succ, Nat.cast_add, show m+1-(i+1) = m-i by omega,
        show j+1+i = j+(i+1) by omega]
      by_cases h : i < m
      · rw [show m-i = (m-(i+1))+1 by omega, pow_succ]
        ring
      · have : i = m := by omega
        subst i
        simp [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)]
    · simp [f, g, pow_succ]
      ring

private theorem ac (n : ℕ) : a n 0 = rowPolynomial n := by
  rw [asum]
  ext k
  rw [rowPolynomial, sum_coeff, finsetSum_coeff]
  simp only [Nat.zero_add]
  by_cases hk : k ≤ n
  · rw [if_pos hk, triangle]
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j ≤ n := by simpa using hj
    have hc : (n.choose j : ℤ[X]) = C (n.choose j : ℤ) := by simp
    have hneg : (-1 : ℤ[X]) = C (-1 : ℤ) := by simp
    rw [neg_pow, hc, hneg, ← C_pow]
    simp only [mul_assoc, coeff_C_mul]
    rw [coeff_X_pow_mul']
    by_cases h : n-j ≤ k
    · simp [h, qc, show k-(n-j) ≤ j by omega, show j-(k-(n-j)) = n-k by omega,
        signedBinomial]
      ring
    · simp [h, signedBinomial, ez j (n-k) (by omega)]
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro j hj
    have hjn : j ≤ n := by simpa using hj
    have hc : (n.choose j : ℤ[X]) = C (n.choose j : ℤ) := by simp
    have hneg : (-1 : ℤ[X]) = C (-1 : ℤ) := by simp
    rw [neg_pow, hc, hneg, ← C_pow]
    simp only [mul_assoc, coeff_C_mul]
    rw [coeff_X_pow_mul']
    simp [qc, show ¬ k-(n-j) ≤ j by omega]

end OMA.A395454

theorem OMA.solution : type_of% @OMA.S_oeis_a395454_c2.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m+3 := ⟨n-3, by omega⟩
  have h := OMA.A395454.arec m 0
  rw [OMA.A395454.ac, OMA.A395454.ac, OMA.A395454.ac] at h
  unfold recurrenceRHS
  simp only [show m+3-1 = m+2 by omega, show m+3-2 = m+1 by omega,
    show m+3-3 = m by omega, Nat.cast_add] at *
  linear_combination h
