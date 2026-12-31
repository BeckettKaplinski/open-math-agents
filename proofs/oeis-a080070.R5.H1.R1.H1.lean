import OMAReductions.R_oeis_a080070_R5_H1_R1

/-!
# A080070. Initial mark counts

Count marks incrementally. One recursive Boolean checks the lower and
upper bounds simultaneously at every index from 18 through 512.
-/

open OMA.S_oeis_a080070 OMA.S_oeis_a080070.BT

namespace InitialCounts

private def count : ℕ → ℕ
  | 0 => 0
  | n+1 => count n + if ((seqT (n+1)).refl matches node leaf _) then 1 else 0

private def check : ℕ → Bool
  | 0 => true
  | n+1 => check n && (decide (n+1 < 18) ||
      (decide (n+1 ≤ 5 * count (n+1)) && decide (3 * count (n+1) ≤ n+1)))

private theorem count_eq (n : ℕ) :
    count n = ((Finset.range (n+1)).filter (fun i => (seqT i).refl matches node leaf _)).card := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [count, ih, Finset.range_add_one (n := n+1), Finset.filter_insert]
    by_cases h : ((seqT (n+1)).refl matches node leaf _) = true
    · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem]
      exact fun h => Nat.lt_irrefl _ (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
    · simp only [if_neg h, Nat.add_zero]

private theorem sound (r : ℕ) (ok : check r = true) (n : ℕ) (lo : 18 ≤ n) (hi : n ≤ r) :
    n ≤ 5 * count n ∧ 3 * count n ≤ n := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [check, Bool.and_eq_true] at ok
    rcases Nat.eq_or_lt_of_le hi with e|lt
    · subst n
      simpa [show ¬ r+1 < 18 by omega] using ok.2
    · exact ih ok.1 (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem checked : check 512 = true := by decide +kernel

theorem both (n : ℕ) (lo : 18 ≤ n) (hi : n ≤ 512) :
    let b := ((Finset.range (n+1)).filter (fun i => (seqT i).refl matches node leaf _)).card
    n ≤ 5 * b ∧ 3 * b ≤ n := by
  have h := sound 512 checked n lo hi
  rwa [count_eq] at h

end InitialCounts

theorem OMA.solution : OMA.R_oeis_a080070_R5_H1_R1.H1 := by
  exact fun n lo hi => (InitialCounts.both n lo hi).1
