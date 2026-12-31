import OMAStatements.S_oeis_a192754

def OMA.u : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | n+1 => ((u n).1 + (u n).2, (u n).1 + 5*n+6)

open Polynomial OMA OMA.S_oeis_a192754 in
theorem OMA.solution : type_of% @OMA.S_oeis_a192754.main := by
  have A (n : ℕ) : a n = (u n).2 := by
    have ⟨s, hs⟩ : ∃ s, p n = C (u n).1 * X + C (u n).2 + (X^2-X-1)*s := by
      induction n with
      | zero => exact ⟨0, by simp [p, u]⟩
      | succ n ih =>
        obtain ⟨s, hs⟩ := ih
        exact ⟨X*s + C (u n).1, by simp [p, u, hs]; ring⟩
    rw [a, reduce,
      (div_modByMonic_unique s _ (by monicity!) ⟨hs.symm,
        degree_linear_lt.trans_eq (Eq.symm (by compute_degree!))⟩).2]
    simp [-eq_intCast]
  have K (n : ℕ) : (u n).1 = Nat.fib (n+4) + 4*Nat.fib (n+3) - 5*n - 11 ∧
      (u n).2 = Nat.fib (n+3) + 4*Nat.fib (n+2) - 5 := by
    induction n with
    | zero => simp [u, Nat.fib]
    | succ n ih =>
      simp [u, Nat.fib_add_two] at *
      constructor <;> linarith
  have B (k : ℕ) : A022095 k = Nat.fib (k+1) + 4*Nat.fib k := by
    induction k using Nat.twoStepInduction with
    | zero | one => decide
    | more n i j => simp [A022095, Nat.fib_add_two] at *; omega
  refine ⟨?_, fun n => ?_, fun n => ?_⟩
  · rw [G, PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
    ext (_ | _ | _ | n) <;>
    simp [pow_succ, mul_sub, mul_add, sub_mul, add_mul, ← mul_assoc, PowerSeries.coeff_succ_mul_X,
      PowerSeries.coeff_X, PowerSeries.coeff_mul_C, ← map_ofNat (PowerSeries.C : ℚ →+* _), A, u]
      <;> ring
  · induction n with
    | zero => simp [A, u, A022095]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih, A, A, (K _).2, (K _).2, B]
      simp [Nat.fib_add_two]
      ring
  · rw [A, (K n).2, A000071, A000071]
    ring
