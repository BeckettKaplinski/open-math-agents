import OMAStatements.S_oeis_a065919_c2

/-!
Proof for oeis-a065919-c2.

Known result: see the header of the statement; @chalu72 published a Lean proof (https://github.com/lefttosolve2/open-math-agents/issues/213340).
This proof was written independently.

Idea: let P, Q be numerator and denominator and S the series of A059304. The three-term recurrence of a(n) says Q' = P and
(1 - 8X) P' = 4 P + Q, and that of the central binomials says (1 - 8X) S' = 4 S. Hence (1 - 8X) S^2 - 1 and (1 - 8X) P^2 - Q^2 have
derivative 0, so both vanish. So P^2 = S^2 Q^2, and P = S Q because P + S Q has constant term 2.
-/

open OMA.S_oeis_a065919_c2

namespace OMA.P_oeis_a065919_c2

open PowerSeries

/-- The summand, over the rationals. -/
def T (n k : ℕ) : ℚ := if k ≤ n then ((n + k).factorial : ℚ) / ((n - k).factorial * k.factorial) * 2 ^ k else 0

lemma a_T (n : ℕ) : (a n : ℚ) = ∑ k ∈ Finset.range (n + 1), T n k := by
  unfold a
  push_cast
  refine Finset.sum_congr rfl fun k hk => ?_
  have h : k ≤ n := by have := Finset.mem_range.mp hk; omega
  have d : (n - k).factorial * k.factorial ∣ (n + k).factorial := by
    rw [mul_comm]
    exact (Nat.factorial_mul_factorial_dvd_factorial h).trans (Nat.factorial_dvd_factorial (by omega))
  rw [T, if_pos h, Nat.cast_div d (by positivity)]
  push_cast; rfl

lemma T_step (n k : ℕ) (hk : k ≤ n + 1) : T (n + 2) (k + 1) = 4 * (2 * n + 3) * T (n + 1) k + T n (k + 1) := by
  unfold T
  rw [if_pos (by omega), if_pos hk]
  by_cases h : k + 1 ≤ n
  · obtain ⟨j, rfl⟩ : ∃ j, n = k + 1 + j := ⟨n - (k + 1), by omega⟩
    rw [if_pos h, show k + 1 + j + 2 - (k + 1) = j + 2 by omega, show k + 1 + j + 1 - k = j + 2 by omega, show k + 1 + j - (k + 1) = j by omega,
      show k + 1 + j + 2 + (k + 1) = 2 * k + j + 2 + 1 + 1 by ring, show k + 1 + j + 1 + k = 2 * k + j + 2 by ring,
      show k + 1 + j + (k + 1) = 2 * k + j + 2 by ring]
    simp only [Nat.factorial_succ]
    have := Nat.factorial_ne_zero j
    have := Nat.factorial_ne_zero k
    have := Nat.factorial_ne_zero (2 * k + j)
    push_cast
    field_simp
    ring
  · rw [if_neg h, add_zero]
    obtain rfl | rfl : k = n ∨ k = n + 1 := by omega
    · rw [show k + 2 - (k + 1) = 1 by omega, show k + 1 - k = 1 by omega, show k + 2 + (k + 1) = 2 * k + 1 + 1 + 1 by ring,
        show k + 1 + k = 2 * k + 1 by ring]
      simp only [Nat.factorial_succ, Nat.factorial_zero]
      have := Nat.factorial_ne_zero k
      have := Nat.factorial_ne_zero (2 * k)
      push_cast
      field_simp
      ring
    · rw [show n + 2 - (n + 1 + 1) = 0 by omega, Nat.sub_self, show n + 2 + (n + 1 + 1) = 2 * n + 2 + 1 + 1 by ring,
        show n + 1 + (n + 1) = 2 * n + 2 by ring]
      simp only [Nat.factorial_succ, Nat.factorial_zero]
      have := Nat.factorial_ne_zero n
      have := Nat.factorial_ne_zero (2 * n)
      push_cast
      field_simp
      ring

lemma T_zero (n : ℕ) : T n 0 = 1 := by
  have : (n.factorial : ℚ) ≠ 0 := by positivity
  simp [T, this]

lemma a_step (n : ℕ) : (a (n + 2) : ℚ) = 4 * (2 * n + 3) * a (n + 1) + a n := by
  have z : ∀ k, n < k → T n k = 0 := fun k hk => if_neg (by omega)
  have e : (a n : ℚ) = ∑ k ∈ Finset.range (n + 1 + 1 + 1), T n k := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, z _ (by omega), z _ (by omega), add_zero, add_zero, a_T]
  rw [e, a_T (n + 2), a_T (n + 1), Finset.sum_range_succ' _ (n + 1 + 1), Finset.sum_range_succ' (T n), T_zero, T_zero, Finset.mul_sum, ← add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k hk => T_step n k (by have := Finset.mem_range.mp hk; omega)

lemma A_eq (n : ℕ) : A059304 n = 2 ^ n * n.centralBinom := by
  have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rw [show 2 * n - n = n by omega, ← Nat.centralBinom_eq_two_mul_choose] at h
  rw [A059304, ← h, show 2 ^ n * (n.centralBinom * n.factorial * n.factorial) = 2 ^ n * n.centralBinom * n.factorial ^ 2 by ring]
  exact Nat.mul_div_cancel _ (by positivity)

noncomputable def P : ℚ⟦X⟧ := mk fun n => (a n : ℚ) / (n.factorial : ℚ)
noncomputable def Q : ℚ⟦X⟧ := 1 + X * mk fun n => (a n : ℚ) / ((n + 1).factorial : ℚ)
noncomputable def S : ℚ⟦X⟧ := mk fun n => (A059304 n : ℚ)

lemma a0 : a 0 = 1 := by decide
lemma a1 : a 1 = 5 := by decide

lemma Q_succ (n : ℕ) : coeff (n + 1) Q = (a n : ℚ) / ((n + 1).factorial : ℚ) := by
  rw [Q, map_add, coeff_succ_X_mul, coeff_mk, coeff_one, if_neg (by omega), zero_add]

lemma Q_zero : coeff 0 Q = 1 := by simp [Q]

/-- `(1 - 8 X) f' = g`, coefficient by coefficient. -/
lemma ode (f g : ℚ⟦X⟧) (h0 : coeff 1 f = coeff 0 g) (h : ∀ n : ℕ, coeff (n + 2) f * (n + 2) - 8 * (coeff (n + 1) f * (n + 1)) = coeff (n + 1) g) :
    (1 - 8 * X) * derivative ℚ f = g := by
  have e : (1 - 8 * X) * derivative ℚ f = derivative ℚ f - C 8 * (X * derivative ℚ f) := by
    rw [show (C 8 : ℚ⟦X⟧) = 8 from map_ofNat C 8]; ring
  rw [e]
  ext n
  rw [map_sub, coeff_C_mul]
  rcases n with _ | n
  · rw [coeff_zero_X_mul, coeff_derivative]; simp only [Nat.cast_zero]; rw [← h0]; ring
  · rw [coeff_succ_X_mul, coeff_derivative, coeff_derivative, ← h n]; push_cast; ring

lemma dQ : derivative ℚ Q = P := by
  ext n
  rw [coeff_derivative, Q_succ, P, coeff_mk, Nat.factorial_succ]
  have : (n.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

lemma dP : (1 - 8 * X) * derivative ℚ P = 4 * P + Q := by
  refine ode _ _ ?_ fun n => ?_
  · rw [map_add, Q_zero, show (4 : ℚ⟦X⟧) = C 4 from (map_ofNat C 4).symm, coeff_C_mul]
    simp only [P, coeff_mk, a0, a1]; norm_num
  · rw [map_add, Q_succ, show (4 : ℚ⟦X⟧) = C 4 from (map_ofNat C 4).symm, coeff_C_mul]
    simp only [P, coeff_mk, a_step, Nat.factorial_succ]
    have : (n.factorial : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

lemma dS : (1 - 8 * X) * derivative ℚ S = 4 * S := by
  have r : ∀ n : ℕ, ((n : ℚ) + 1) * A059304 (n + 1) = 4 * (2 * n + 1) * A059304 n := fun n => by
    have h : ((n + 1 : ℕ) : ℚ) * (n + 1).centralBinom = (2 * (2 * n + 1) : ℕ) * n.centralBinom := by exact_mod_cast Nat.succ_mul_centralBinom_succ n
    rw [A_eq, A_eq, pow_succ]; push_cast at h ⊢; linear_combination (2 ^ n * 2) * h
  refine ode _ _ ?_ fun n => ?_
  · rw [show (4 : ℚ⟦X⟧) = C 4 from (map_ofNat C 4).symm, coeff_C_mul]
    have := r 0
    simp only [S, coeff_mk]; push_cast at this; linarith
  · rw [show (4 : ℚ⟦X⟧) = C 4 from (map_ofNat C 4).symm, coeff_C_mul]
    have := r (n + 1)
    simp only [S, coeff_mk]; push_cast at this ⊢; linarith

lemma dW : derivative ℚ (1 - 8 * X : ℚ⟦X⟧) = -8 := by
  rw [show (8 : ℚ⟦X⟧) = C 8 from (map_ofNat C 8).symm, map_sub, Derivation.leibniz, derivative_C, derivative_X, Derivation.map_one_eq_zero]
  simp

lemma cP : constantCoeff P = 1 := by rw [← coeff_zero_eq_constantCoeff_apply, P, coeff_mk, a0]; norm_num
lemma cQ : constantCoeff Q = 1 := by rw [← coeff_zero_eq_constantCoeff_apply, Q_zero]
lemma cS : constantCoeff S = 1 := by rw [← coeff_zero_eq_constantCoeff_apply, S, coeff_mk, A_eq]; norm_num

lemma SS : (1 - 8 * X) * S ^ 2 = 1 := by
  refine derivative.ext ?_ (by simp [cS])
  rw [Derivation.leibniz, Derivation.leibniz_pow, dW, Derivation.map_one_eq_zero]
  simp only [smul_eq_mul, nsmul_eq_mul]
  linear_combination (2 * S) * dS

lemma PQ : (1 - 8 * X) * P ^ 2 = Q ^ 2 := by
  refine derivative.ext ?_ (by simp [cP, cQ])
  rw [Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow, dW, dQ]
  simp only [smul_eq_mul, nsmul_eq_mul]
  linear_combination (2 * P) * dP

lemma P_eq : P = S * Q := by
  have h : (P - S * Q) * (P + S * Q) = 0 := by linear_combination S ^ 2 * PQ - P ^ 2 * SS
  rcases mul_eq_zero.mp h with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have := congrArg constantCoeff h
    rw [map_add, map_mul, cP, cS, cQ, map_zero] at this
    norm_num at this

theorem result :
    PowerSeries.mk (fun n => (a n : ℚ) / (n.factorial : ℚ)) *
        (1 + PowerSeries.X * PowerSeries.mk (fun n => (a n : ℚ) / ((n + 1).factorial : ℚ)))⁻¹ =
      PowerSeries.mk (fun n => (A059304 n : ℚ)) := by
  show P * Q⁻¹ = S
  rw [P_eq, mul_assoc, PowerSeries.mul_inv_cancel _ (by rw [cQ]; norm_num), mul_one]

end OMA.P_oeis_a065919_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a065919_c2.main :=
  OMA.P_oeis_a065919_c2.result
