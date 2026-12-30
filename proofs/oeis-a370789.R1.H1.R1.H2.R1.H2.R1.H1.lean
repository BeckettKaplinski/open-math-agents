import OMAReductions.R_oeis_a370789_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Divisors

-- Credit: @mikkolaaks0
-- Source: https://oeis.org/A370789 and https://oeis.org/A061652
-- Uniformly exclude both types of odd number up to 1024.

open Finset ArithmeticFunction

-- Each small divisor contributes itself and its partner above the square root.
-- The strict comparison counts the middle divisor of a square just once.
private def divisorSweep (n r : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => divisorSweep n r d +
      if n % d = 0 then d + (if r < n / d then n / d else 0) else 0

private def pairedSum (n : ℕ) : ℕ :=
  divisorSweep n n.sqrt (n.sqrt + 1)

private lemma sweep_eq (n r k : ℕ) :
    divisorSweep n r k =
      ∑ d ∈ (range k).filter (fun d => d ∣ n), (d + if r < n/d then n/d else 0) := by
  rw [sum_filter]
  induction k with
  | zero => simp [divisorSweep]
  | succ k ih =>
    rw [divisorSweep, sum_range_succ, ih]
    simp only [Nat.dvd_iff_mod_eq_zero]

private lemma pairedSum_eq (n : ℕ) (hn : 0 < n) :
    pairedSum n = ArithmeticFunction.sigma 1 n := by
  let low := fun d : ℕ => if d ≤ n.sqrt then d else 0
  let high := fun d : ℕ => if n.sqrt < d then d else 0
  unfold pairedSum
  rw [sweep_eq, sigma_one_apply]
  calc
    _ = ∑ d ∈ (range (n.sqrt+1)).filter (fun d => d ∣ n), (low d + high (n/d)) := by
      apply sum_congr rfl
      intro d hd
      have h := mem_range.mp (mem_filter.mp hd).1
      simp only [low, high, if_pos (Nat.le_of_lt_succ h)]
    _ = ∑ d ∈ n.divisors, (low d + high (n/d)) := by
      apply sum_subset
      · intro d hd
        exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hn.ne'⟩
      · intro d hd out
        have dv := Nat.dvd_of_mem_divisors hd
        have big : ¬ d ≤ n.sqrt :=
          fun h => out (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h),dv⟩)
        have small : n/d ≤ n.sqrt :=
          (Nat.le_sqrt_of_eq_mul (Nat.mul_div_cancel' dv).symm).resolve_left big
        simp only [low, high, if_neg big, if_neg (not_lt_of_ge small), add_zero]
    _ = ∑ d ∈ n.divisors, d := by
      rw [sum_add_distrib, Nat.sum_div_divisors n high, ← sum_add_distrib]
      apply sum_congr rfl
      intro d _
      rcases le_or_gt d n.sqrt with h | h
      · simp [low, h, not_lt_of_ge h]
      · simp [low, h, not_le_of_gt h]

-- One sweep for each input and one for its divisor sum.
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private lemma oddChecks :
    (List.range 512).all (fun i =>
      let n := 2*i+1
      let s := pairedSum n
      decide (s ≠ 2*n ∧ pairedSum s ≠ 2*n)) = true := by
  decide +kernel

private theorem oddSigma (n : ℕ) (h : Odd n) (bound : n ≤ 1024) :
    ¬ n.Perfect ∧ ArithmeticFunction.sigma 1 (ArithmeticFunction.sigma 1 n) ≠ 2*n := by
  obtain ⟨i,rfl⟩ := h
  have hit := List.all_eq_true.mp oddChecks i (List.mem_range.mpr (by omega))
  have test : pairedSum (2*i+1) ≠ 2*(2*i+1) ∧
      pairedSum (pairedSum (2*i+1)) ≠ 2*(2*i+1) := of_decide_eq_true hit
  have pos : 0 < 2*i+1 := Nat.succ_pos _
  rw [pairedSum_eq _ pos, pairedSum_eq _ (sigma_pos 1 _ pos.ne')] at test
  refine ⟨fun hp => test.1 ?_, test.2⟩
  rw [sigma_one_apply]
  exact (Nat.perfect_iff_sum_divisors_eq_two_mul pos).mp hp

theorem OMA.solution : OMA.R_oeis_a370789_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n _ hi hOdd hp
  exact ((oddSigma n hOdd (by omega)).1 hp).elim
