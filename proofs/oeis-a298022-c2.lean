import OMAStatements.S_oeis_a298022_c2

open OMA.S_oeis_a298022_c2 PowerSeries

namespace CountRows

private def width (n : ℕ) (k : ℤ) : ℤ :=
  if k < 0 then n + k
  else if k = 0 then max ((n : ℤ) - 2) (min 1 (n / 2 : ℤ))
  else if k = 1 then max ((n : ℤ) - 3) (min 1 ((n : ℤ) / 3))
  else (n : ℤ) - k

private def inside (n : ℕ) (k i : ℤ) : Prop :=
  - (n : ℤ) ≤ k ∧ k ≤ n ∧
  -width n k - max 0 ((k+2)/3) ≤ i ∧ i ≤ width n k + max 0 ((-k)/3)

set_option maxHeartbeats 4000000 in
private theorem rows (n : ℕ) (k i : ℤ) : reach n k i ↔ inside n k i := by
  induction n generalizing k i with
  | zero =>
    rw [reach]
    by_cases h : k = 0
    · subst k; norm_num [inside, width]; omega
    · unfold inside; omega
  | succ n ih =>
    simp only [reach, ih, inside, width]
    rcases show k ≤ -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 ∨ k ≥ 3 by omega with h|h|h|h|h|h
    · simp only [if_pos (show k < 0 by omega), if_pos (show k-1 < 0 by omega),
        if_pos (show k+1 < 0 by omega)]
      omega
    · subst k; norm_num; omega
    · subst k; norm_num; omega
    · subst k; norm_num; omega
    · subst k; norm_num; omega
    · simp only [if_neg (show ¬ k < 0 by omega), if_neg (show ¬ k-1 < 0 by omega),
        if_neg (show ¬ k+1 < 0 by omega), if_neg (show k ≠ 0 by omega),
        if_neg (show k-1 ≠ 0 by omega), if_neg (show k+1 ≠ 0 by omega),
        if_neg (show k ≠ 1 by omega), if_neg (show k-1 ≠ 1 by omega),
        if_neg (show k+1 ≠ 1 by omega)]
      omega


private theorem row_eq (n : ℕ) (k : ℤ) (hl : -(n : ℤ) ≤ k) (hr : k ≤ n) :
    row n k = 2 * width n k + max 0 ((k+2)/3) + max 0 ((-k)/3) + 1 := by
  have he : {i | reach n k i} = ↑(Finset.Icc
      (-width n k - max 0 ((k+2)/3)) (width n k + max 0 ((-k)/3))) := by
    ext i
    simp [rows, inside, hl, hr]
  unfold row
  rw [he, Set.ncard_coe_finset, Int.card_Icc]
  have hw : 0 ≤ width n k := by unfold width; split_ifs <;> omega
  omega

private theorem growth (n : ℕ) (hn : 4 ≤ n) (k : ℤ) (hl : -(n : ℤ) ≤ k) (hr : k ≤ n) :
    row (n+1) k = row n k + 2 := by
  rw [row_eq _ _ (by omega) (by omega), row_eq _ _ hl hr]
  unfold width
  split_ifs <;> omega

private theorem sphere (n : ℕ) (hn : 4 ≤ n) :
    a (n+1) = 4 * (n : ℤ) + 4 + ((n : ℤ)+3)/3 + ((n : ℤ)+1)/3 := by
  have hs : (∑ j ∈ Finset.range n, (row (n+1) (↑j+1) + row (n+1) (-(↑j+1)))) =
      (∑ j ∈ Finset.range n, (row n (↑j+1) + row n (-(↑j+1)))) + 4 * (n : ℤ) := by
    calc
      _ = ∑ j ∈ Finset.range n, (row n (↑j+1) + row n (-(↑j+1)) + 4) := by
        apply Finset.sum_congr rfl
        intro j hj
        have := Finset.mem_range.mp hj
        rw [growth n hn (↑j+1) (by omega) (by omega),
          growth n hn (-(↑j+1)) (by omega) (by omega)]
        ring
      _ = _ := by rw [Finset.sum_add_distrib]; simp [mul_comm]
  rw [a, ball, ball, Finset.sum_range_succ, hs, growth n hn 0 (by omega) (by omega),
    row_eq (n+1) (↑n+1) (by omega) (by omega),
    row_eq (n+1) (-(↑n+1)) (by omega) (by omega)]
  unfold width
  split_ifs <;> omega

private theorem formula (n : ℕ) (hn : 4 < n) :
    9 * a n = 42 * (n : ℤ) + 3 * periodThree (n+2) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [sphere n (by omega)]
    unfold periodThree
    rw [show (n+1+2)%3 = n%3 by omega]
    rcases show n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2 by omega with h|h|h <;>
      rw [h] <;> norm_num <;> omega

private theorem rec_eq (n : ℕ) (hn : 8 < n) :
    a n = a (n-1) + a (n-3) - a (n-4) := by
  have step (m : ℕ) (hm : 7 < m) : a m = a (m-3) + 14 := by
    have h := formula m (by omega)
    have h' := formula (m-3) (by omega)
    have he : periodThree (m+2) = periodThree (m-3+2) := by
      unfold periodThree
      rw [show (m+2)%3 = (m-3+2)%3 by omega]
    rw [he] at h
    omega
  have h := step n (by omega)
  have h' := step (n-1) (by omega)
  rw [show n-1-3 = n-4 by omega] at h'
  omega

private theorem row_all (n : ℕ) (k : ℤ) :
    row n k = if -(n : ℤ) ≤ k ∧ k ≤ n then
      2 * width n k + max 0 ((k+2)/3) + max 0 ((-k)/3) + 1 else 0 := by
  split
  · exact row_eq _ _ (by omega) (by omega)
  · have he : {i | reach n k i} = ∅ := by
      ext i
      simp only [Set.mem_ofPred_eq, rows, inside, Set.notMem_empty, iff_false]
      omega
    simp [row, he]

set_option maxHeartbeats 1000000 in
private theorem small : a 0 = 1 ∧ a 1 = 3 ∧ a 2 = 7 ∧ a 3 = 12 ∧ a 4 = 17 := by
  norm_num [a, ball, Finset.sum_range_succ, row_all, width]

end CountRows

open CountRows

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a298022_c2.main := by
  refine ⟨?_, rec_eq, formula⟩
  have hleft : mk a * ((1 - X)^2 * (1 + X + X^2)) =
      mk a - mk a * X^1 - mk a * X^3 + mk a * X^4 := by ring
  have hright : (1 + 2*X + 4*X^2 + 4*X^3 + 3*X^4 + 2*X^5 - 2*X^8 : PowerSeries ℤ) =
      1 + X^1 + X^1 + X^2 + X^2 + X^2 + X^2 + X^3 + X^3 + X^3 + X^3 +
      X^4 + X^4 + X^4 + X^5 + X^5 - X^8 - X^8 := by ring
  rw [hleft, hright]
  ext n
  simp only [map_add, map_sub, coeff_mul_X_pow', coeff_X_pow, coeff_one, coeff_mk]
  by_cases hn : n ≤ 8
  · obtain ⟨h0,h1,h2,h3,h4⟩ := small
    have h5 := sphere 4 (by decide)
    have h6 := sphere 5 (by decide)
    have h7 := sphere 6 (by decide)
    have h8 := sphere 7 (by decide)
    norm_num at h5 h6 h7 h8
    interval_cases n <;> norm_num [h0,h1,h2,h3,h4,h5,h6,h7,h8]
  · have hr := rec_eq n (by omega)
    simp (disch := omega) only [if_pos, if_neg]
    omega
