import OMAReductions.R_oeis_a365368_R1_H1_R1_H4_R1

-- Credit: @billylubanski (Codex, gpt-6.3-astra)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/163825 (EtienneLefranc)
-- Adapted from our own A365367 proof https://lefttosolve.com/r/196297
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/164011 (EtienneLefranc)
-- Round the orbit to naturals. A shift by 3^(j+1) preserves the j-th
-- rounded value modulo 3, so the certificates lift to every quotient.

open OMA.S_oeis_a365368

private def jump (x : ℕ) : ℕ := (5 * x + 1) / 3

private theorem round_jump (x : ℕ) : round ((5 : ℚ) / 3 * x) = (jump x : ℤ) := by
  have hl : (3 : ℚ) * jump x ≤ 5 * x + 1 := by
    exact_mod_cast (show 3 * jump x ≤ 5 * x + 1 by unfold jump; omega)
  have hu : (5 : ℚ) * x ≤ 3 * jump x + 1 := by
    exact_mod_cast (show 5 * x ≤ 3 * jump x + 1 by unfold jump; omega)
  rw [round_eq_iff, Set.mem_Ico, Int.cast_natCast]
  constructor <;> linarith

private theorem round_iter (n j : ℕ) :
    round (orb n j) = (jump^[j] n : ℤ) := by
  induction j with
  | zero => exact round_natCast n
  | succ j ih =>
    rw [orb, Function.iterate_succ_apply', ih, Int.cast_natCast, round_jump]

private theorem reach (n j : ℕ) (hn : 1 ≤ n) (hj : jump^[j] n % 3 = 0) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ (n : ℤ) < m := by
  have grow (t : ℕ) : t ≤ jump t := by unfold jump; omega
  have hle : n ≤ jump^[j] n := by
    clear hj
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (grow _)
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hj
  refine ⟨j + 1, Nat.succ_pos _, ((5 * k : ℕ) : ℤ), ?_, ?_⟩
  · rw [orb, round_iter, Int.cast_natCast, hk]
    push_cast
    ring
  · exact_mod_cast (show n < 5 * k by omega)

private theorem jump_shift (r t : ℕ) : jump (r + 3 * t) = jump r + 5 * t := by
  unfold jump
  omega

private theorem iter_shift (j r q : ℕ) :
    jump^[j] (r + 3 ^ (j + 1) * q) % 3 = jump^[j] r % 3 := by
  induction j generalizing r q with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      show 3 ^ (j + 1 + 1) * q = 3 * (3 ^ (j + 1) * q) by rw [pow_succ]; ac_rfl,
      jump_shift, show 5 * (3 ^ (j + 1) * q) = 3 ^ (j + 1) * (5 * q) by ac_rfl]
    exact ih (jump r) (5 * q)

private theorem lift_hit (n j : ℕ) (hj : j < 8)
    (h : jump^[j] (n % 6561) % 3 = 0) : jump^[j] n % 3 = 0 := by
  have hx : n % 6561 + 3 ^ (j + 1) * (3 ^ (7 - j) * (n / 6561)) = n := by
    rw [← mul_assoc (3 ^ (j + 1)), ← pow_add, show j + 1 + (7 - j) = 8 by omega]
    exact Nat.mod_add_div n 6561
  have e := iter_shift j (n % 6561) (3 ^ (7 - j) * (n / 6561))
  rw [hx] at e
  exact e.trans h

private def goodLifts : Finset ℕ :=
  ({94, 175, 256, 337, 418, 499, 580, 661,
      742, 823, 904, 985, 1066, 1147, 1228, 1390,
      1633, 1714, 1795, 1876, 2038, 2119, 2200, 2281,
      2362, 2443, 2524, 2605, 2767, 2848, 2929, 3091,
      3172, 3253, 3334, 3415, 3577, 3739, 3820, 3901,
      3982, 4063, 4144, 4306, 4468, 4549, 4630, 4711,
      4792, 4954, 5035, 5116, 5278, 5359, 5440, 5521,
      5602, 5683, 5764, 5845, 6007, 6088, 6169, 6250,
      6493} : Finset ℕ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem hit_table (r : ℕ) (hr : r ∈ goodLifts) :
    ∃ j : ℕ, j < 8 ∧ jump^[j] r % 3 = 0 := by
  have cert : ∀ a ∈ goodLifts, ∃ j ∈ Finset.range 8, jump^[j] a % 3 = 0 := by
    decide +kernel
  obtain ⟨j, hj, h⟩ := cert r hr
  exact ⟨j, Finset.mem_range.mp hj, h⟩

theorem OMA.solution : OMA.R_oeis_a365368_R1_H1_R1_H4_R1.H1 := by
  intro n hn _ hr
  obtain ⟨j, hj, h⟩ := hit_table (n % 6561) hr
  exact reach n j hn (lift_hit n j hj h)
