import OMAStatements.S_oeis_a251421
import Mathlib

open PowerSeries OMA.S_oeis_a251421 in
theorem OMA.solution : type_of% @OMA.S_oeis_a251421.main := by
  have tw : ∀ k x y o, (completions (2*k) x y o : ℚ) = (2^(2*k) + (if o then -1 else 1) * 2^k) / 2 := by
    intro k
    induction k with
    | zero => intro x y o; cases o <;> norm_num [completions]
    | succ k ih =>
      intro x y o
      cases x <;> cases y <;> cases o <;> simp [completions, nonconstant, mul_add, ih, pow_succ] <;> ring
  have E (j : ℕ) : (a (2*j+2) : ℚ) = 2^(j+2) + 2^(2*j+3) := by
    rw [show 2*j+2 = 2*(j+1) from rfl]
    simp [a, countedWords, tw]
    ring
  have O (j : ℕ) : (a (2*j+1) : ℚ) = 2^(2*j+2) - 2^(j+1) := by
    simp [a, countedWords, completions, nonconstant, tw]
    ring
  have R (k : ℕ) : ((a (k+4) : ℕ) : ℤ) = 2 * a (k+3) + 2 * a (k+2) - 4 * a (k+1) := by
    qify
    obtain ⟨j, rfl | rfl⟩ := k.even_or_odd' <;> have := E j <;> have := E (j+1) <;>
      have := O j <;> have := O (j+1) <;> have := O (j+2) <;> ring_nf at * <;> linarith
  refine ⟨?_, fun n h0 h => ?_, fun n h0 h => ?_⟩
  · rw [mul_comm _ (mk _)]
    ring_nf
    ext (_|_|_|_|n) <;>
      simp [← map_ofNat C, -eq_intCast, coeff_mul_X_pow', coeff_X_pow, coeff_X]
    rotate_right
    · linear_combination R n
    all_goals decide
  · obtain ⟨j, rfl⟩ : ∃ j, n = 2*j+2 := ⟨n/2-1, by omega⟩
    rw [← @Nat.cast_inj ℚ, E, show (2*j+2)/2 = j+1 by omega]
    push_cast
    ring
  · obtain ⟨j, rfl⟩ : ∃ j, n = 2*j+1 := ⟨n/2, by omega⟩
    rw [← @Nat.cast_inj ℚ, O, show (2*j+1)/2 = j by omega]
    push_cast [Nat.cast_sub (Nat.pow_le_pow_right two_pos (by omega : j ≤ 2*j+1))]
    ring
