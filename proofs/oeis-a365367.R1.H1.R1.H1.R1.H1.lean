import OMAReductions.R_oeis_a365367_R1_H1_R1_H1_R1

-- Credit: @billylubanski (Codex, gpt-6.3-astra)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/164011 (EtienneLefranc)
-- Round the orbit to naturals. A shift by 3^(j+1) preserves the j-th
-- rounded value modulo 3, so the certificates lift to every quotient.

open OMA.S_oeis_a365367

private def jump (x : ℕ) : ℕ := (5 * x + 1) / 3

private theorem round_jump (x : ℕ) : round ((5 : ℚ) / 3 * x) = (jump x : ℤ) := by
  have hl : (3 : ℚ) * jump x ≤ 5 * x + 1 := by
    exact_mod_cast (show 3 * jump x ≤ 5 * x + 1 by unfold jump; omega)
  have hu : (5 : ℚ) * x ≤ 3 * jump x + 1 := by
    exact_mod_cast (show 5 * x ≤ 3 * jump x + 1 by unfold jump; omega)
  rw [round_eq_iff, Set.mem_Ico, Int.cast_natCast]
  constructor <;> linarith

private theorem round_iter (n j : ℕ) :
    round (f^[j] (n : ℚ)) = (jump^[j] n : ℤ) := by
  induction j with
  | zero => exact round_natCast n
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', f, ih,
      Int.cast_natCast, round_jump]

private theorem reach (n j : ℕ) (hn : 1 ≤ n) (hj : jump^[j] n % 3 = 0) :
    ∃ m : ℕ, (f^[m] (n : ℚ)).den = 1 ∧ (n : ℚ) < f^[m] (n : ℚ) := by
  have grow (t : ℕ) : t ≤ jump t := by unfold jump; omega
  have hle : n ≤ jump^[j] n := by
    clear hj
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (grow _)
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hj
  refine ⟨j + 1, ?_⟩
  rw [Function.iterate_succ_apply', f, round_iter, Int.cast_natCast, hk]
  have he : (5 : ℚ) / 3 * ↑(3 * k) = ↑(5 * k) := by push_cast; ring
  rw [he, Rat.den_natCast]
  exact ⟨rfl, by exact_mod_cast (show n < 5 * k by omega)⟩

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
  ({86, 167, 248, 329, 410, 491, 572, 653,
      815, 896, 977, 1139, 1220, 1301, 1382, 1463,
      1625, 1787, 1868, 1949, 2030, 2111, 2192, 2354,
      2516, 2597, 2678, 2759, 2840, 3002, 3083, 3164,
      3326, 3407, 3488, 3569, 3650, 3731, 3812, 3893,
      4055, 4136, 4217, 4298, 4541, 4703, 4784, 4865,
      4946, 5027, 5108, 5189, 5270, 5351, 5432, 5513,
      5594, 5675, 5756, 5837, 5999, 6242, 6323, 6404,
      6485} : Finset ℕ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem hit_table (r : ℕ) (hr : r ∈ goodLifts) :
    ∃ j : ℕ, j < 8 ∧ jump^[j] r % 3 = 0 := by
  have cert : ∀ a ∈ goodLifts, ∃ j ∈ Finset.range 8, jump^[j] a % 3 = 0 := by
    decide +kernel
  obtain ⟨j, hj, h⟩ := cert r hr
  exact ⟨j, Finset.mem_range.mp hj, h⟩

theorem OMA.solution : OMA.R_oeis_a365367_R1_H1_R1_H1_R1.H1 := by
  intro n hn _ hr
  obtain ⟨j, hj, h⟩ := hit_table (n % 6561) hr
  exact reach n j hn (lift_hit n j hj h)
