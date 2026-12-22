import OMAReductions.R_mo_232574_R1_H2_R1
import Mathlib

open Polynomial

theorem OMA.solution :
    OMA.R_mo_232574_R1_H2_R1.H1 := by
  intro f hdeg hlc _ ε hε
  let a : ℤ := f.coeff 2
  let b : ℤ := f.coeff 1
  let c : ℤ := f.coeff 0
  have ha : a < 0 := by
    dsimp [a]
    rwa [← hdeg]
  have heval : ∀ x : ℤ, f.eval x = a * x ^ 2 + b * x + c := by
    intro x
    rw [Polynomial.eval_eq_sum_range, hdeg]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, mul_one,
      zero_add, pow_one]
    dsimp [a, b, c]
    ring
  let B : ℕ := (b ^ 2 - 4 * a * c).natAbs
  have hbound : ∀ x : ℤ, f.eval x ≤ (B : ℤ) := by
    intro x
    rw [heval x]
    have hid : 4 * (-a) * (a * x ^ 2 + b * x + c) =
        (b ^ 2 - 4 * a * c) - (2 * a * x + b) ^ 2 := by ring
    have hsq : 0 ≤ (2 * a * x + b) ^ 2 := sq_nonneg _
    have hleB : b ^ 2 - 4 * a * c ≤ (B : ℤ) := le_trans (le_abs_self _) (by simp [B])
    have h4 : 4 * (a * x ^ 2 + b * x + c) ≤ 4 * (B : ℤ) := by nlinarith
    omega
  refine ⟨1, zero_lt_one, 2 * B + 1, by omega, fun n hn => ?_⟩
  dsimp only
  have hempty : {p : ℤ × ℤ | f.eval p.1 + f.eval p.2 = (n : ℤ)} = ∅ := by
    ext ⟨x, y⟩
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    have hx := hbound x
    have hy := hbound y
    omega
  rw [hempty, Set.ncard_empty, Nat.cast_zero, one_mul]
  exact ⟨Set.finite_empty, Real.rpow_nonneg (Nat.cast_nonneg n) ε⟩
