import OMAStatements.S_oeis_a000579

-- Source: https://oeis.org/A000579
-- Credit: @Rosary-mom

open Finset OMA.S_oeis_a000579

private def c (n s r : ℕ) := if s ≤ n then (n - s + r).choose (2 * r) else 0

private lemma s0 (n r : ℕ) :
    ∑ x ∈ range (n + 1), (n - x + r).choose (2 * r) = (n + r + 1).choose (2 * r + 1) := by
  induction n with
  | zero => cases r <;> simp [Nat.choose_eq_zero_of_lt, two_mul]
  | succ n ih =>
    rw [sum_range_succ', Nat.sub_zero]; simp only [Nat.succ_sub_succ, ih]
    rw [add_right_comm, add_comm, ← Nat.choose_succ_succ']

private lemma s1 (n r : ℕ) :
    ∑ x ∈ range (n + 1), x * (n - x + r).choose (2 * r) = (n + r + 1).choose (2 * r + 2) := by
  induction n with
  | zero => simp [Nat.choose_eq_zero_of_lt (by omega : r + 1 < 2 * r + 2)]
  | succ n ih =>
    rw [sum_range_succ']
    simp only [zero_mul, add_zero, Nat.succ_sub_succ, add_one_mul, sum_add_distrib, ih, s0]
    rw [add_right_comm, add_comm, ← Nat.choose_succ_succ']

private lemma step (n s r : ℕ) : ∑ x ∈ range (n + 1), x * c n (s + x) r = c n s (r + 1) := by
  unfold c; split_ifs with h
  · rw [← Nat.add_assoc, Nat.mul_add, ← s1 (n - s) r, ← sum_subset (range_mono (by omega : n - s + 1 ≤ n + 1))]
    · exact sum_congr rfl fun x hx => by rw [if_pos (by simp at hx; omega), Nat.sub_add_eq]
    · exact fun x _ hx => by rw [if_neg (by simp at hx; omega), mul_zero]
  · exact sum_eq_zero fun _ _ => by rw [if_neg (by omega), mul_zero]

theorem OMA.solution : type_of% @OMA.S_oeis_a000579.main := fun n => by
  have h k l m : (if k + l + m ≤ n then k * l * m else 0) =
      k * (l * (m * c n (k + l + m) 0)) := by unfold c; split_ifs <;> simp [mul_assoc]
  simp_rw [weightedTripleSimplexSum, h, ← mul_sum, step]
  simpa [c] using (step n 0 2).symm
