import OMAStatements.S_oeis_a219367_c2

open OMA.S_oeis_a219367_c2


private def stateRows : List (List ℕ) := [
  [512, 515, 517, 519, 522, 525, 527, 532, 535, 542],
  [0, 3, 5, 7, 10, 13, 15, 20, 23, 30, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63, 69, 71, 73, 75, 77, 79, 81, 83, 85, 87, 89, 91, 93, 95, 103, 105, 107, 109, 111, 113, 115, 117, 119, 121, 123, 125, 127],
  [],
  [209, 217, 241, 249],
  [170, 173, 175, 180, 183, 190, 205, 207, 211, 213, 215, 219, 221, 223, 239, 243, 245, 247, 251, 253, 255],
  [377],
  [379],
  [340, 343, 350, 375, 381, 383],
  [510],
  [0, 3, 5, 7, 10, 13, 15, 20, 23, 30, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63, 69, 71, 73, 75, 77, 79, 81, 83, 85, 87, 89, 91, 93, 95, 103, 105, 107, 109, 111, 113, 115, 117, 119, 121, 123, 125, 127, 137, 139, 141, 143, 145, 147, 149, 151, 153, 155, 157, 159, 170, 173, 175, 177, 180, 183, 185, 190, 205, 207, 209, 211, 213, 215, 217, 219, 221, 223, 239, 241, 243, 245, 247, 249, 251, 253, 255, 273, 275, 277, 279, 281, 283, 285, 287, 313, 340, 343, 345, 350, 375, 377, 379, 381, 383, 409, 411, 413, 415, 510],
  [171, 173, 175, 179, 181, 183, 187, 189, 191, 205, 207, 211, 213, 215, 219, 221, 223, 239, 243, 245, 247, 251, 253, 255, 307, 309, 311, 315, 317, 319, 341, 343, 347, 349, 351, 375, 379, 381, 383, 443, 445, 447, 477, 479, 511],
  [341, 343, 349, 351, 375, 381, 383, 477, 479, 511],
  [511],
  [273, 275, 277, 279, 281, 283, 285, 287, 409, 411, 413, 415],
  [209, 217, 241, 249, 313, 345, 377],
  [170, 173, 175, 180, 183, 190, 205, 207, 211, 213, 215, 219, 221, 223, 239, 243, 245, 247, 251, 253, 255, 307, 309, 311, 315, 317, 319, 340, 343, 347, 350, 375, 379, 381, 383, 443, 445, 447, 510],
  [409, 411, 413, 415],
  [443, 445, 447],
  [340, 343, 350, 375, 381, 383, 477, 479, 510],
  [171, 173, 175, 177, 179, 181, 183, 185, 187, 189, 191, 205, 207, 209, 211, 213, 215, 217, 219, 221, 223, 239, 241, 243, 245, 247, 249, 251, 253, 255, 307, 309, 311, 313, 315, 317, 319, 341, 343, 345, 347, 349, 351, 375, 377, 379, 381, 383, 443, 445, 447, 477, 479, 511],
  [341, 343, 345, 347, 349, 351, 375, 377, 379, 381, 383, 477, 479, 511],
  [177, 185, 209, 217, 241, 249, 313, 345, 377],
  [345, 377],
  [341, 343, 347, 349, 351, 375, 379, 381, 383, 477, 479, 511],
  [347, 379],
  [307, 309, 311, 313, 315, 317, 319, 443, 445, 447],
  [477, 479],
  [313],
  [307, 309, 311, 315, 317, 319, 443, 445, 447]
]

private def edgeRows : List (List (Fin 29)) := [
  [1, 2, 2, 2, 3, 4, 2, 2, 5, 6, 7, 2, 2, 2, 2, 8],
  [9, 10, 11, 12, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
  [13, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
  [2, 2, 2, 2, 14, 15, 11, 12, 2, 2, 2, 2, 2, 2, 2, 2],
  [16, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
  [2, 2, 2, 2, 2, 17, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
  [2, 2, 2, 2, 2, 2, 2, 2, 5, 6, 18, 12, 2, 2, 2, 2],
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 8],
  [9, 10, 11, 12, 19, 15, 11, 12, 20, 6, 18, 12, 12, 2, 2, 8],
  [2, 2, 2, 2, 21, 10, 11, 12, 22, 23, 11, 12, 2, 12, 12, 12],
  [2, 2, 2, 2, 2, 2, 2, 2, 22, 24, 11, 12, 2, 2, 12, 12],
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 12],
  [13, 2, 2, 2, 25, 2, 2, 2, 20, 2, 2, 2, 12, 2, 2, 2],
  [13, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
  [2, 2, 2, 2, 14, 15, 11, 12, 22, 23, 18, 12, 2, 12, 2, 8],
  [16, 2, 2, 2, 17, 2, 2, 2, 26, 2, 2, 2, 12, 2, 2, 2],
  [2, 2, 2, 2, 2, 17, 2, 2, 2, 26, 2, 2, 2, 12, 2, 2],
  [2, 2, 2, 2, 2, 2, 2, 2, 5, 6, 18, 12, 2, 2, 12, 8],
  [13, 2, 2, 2, 21, 10, 11, 12, 22, 23, 11, 12, 2, 12, 12, 12],
  [16, 2, 2, 2, 2, 17, 2, 2, 22, 24, 11, 12, 2, 2, 12, 12],
  [13, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
  [16, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
  [2, 2, 2, 2, 2, 17, 2, 2, 22, 24, 11, 12, 2, 2, 12, 12],
  [2, 2, 2, 2, 2, 17, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
  [16, 2, 2, 2, 27, 28, 2, 2, 22, 23, 2, 2, 2, 12, 2, 2],
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 26, 2, 2, 2, 12, 2],
  [16, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
  [2, 2, 2, 2, 27, 28, 2, 2, 22, 23, 2, 2, 2, 12, 2, 2]
]

private def valueRows : List (List ℤ) := [
  [4, 4, 0, 1, 3, 1, 1, 2, 1, 13, 9, 4, 1, 4, 1, 8, 4, 3, 4, 10, 6, 1, 1, 5, 1, 4, 2, 1, 3],
  [13, 27, 0, 4, 14, 4, 3, 7, 1, 64, 29, 9, 1, 15, 4, 27, 10, 6, 9, 33, 16, 4, 4, 12, 3, 15, 3, 4, 11],
  [60, 103, 0, 15, 41, 10, 6, 17, 1, 204, 72, 19, 1, 47, 15, 69, 20, 10, 19, 87, 35, 15, 10, 25, 6, 42, 4, 10, 32],
  [193, 296, 0, 47, 104, 20, 10, 36, 1, 535, 165, 38, 1, 125, 47, 161, 35, 15, 38, 212, 68, 47, 20, 48, 10, 98, 5, 20, 78],
  [514, 739, 0, 125, 247, 35, 15, 69, 1, 1270, 361, 71, 1, 292, 125, 356, 56, 21, 71, 486, 121, 125, 35, 86, 15, 202, 6, 35, 167],
  [1231, 1703, 0, 292, 553, 56, 21, 122, 1, 2827, 754, 124, 1, 616, 292, 748, 84, 28, 124, 1046, 201, 292, 56, 145, 21, 380, 7, 56, 324],
  [2748, 3706, 0, 616, 1165, 84, 28, 202, 1, 5974, 1500, 204, 1, 1198, 616, 1493, 120, 36, 204, 2116, 316, 616, 84, 232, 28, 666, 8, 84, 582],
  [5802, 7679, 0, 1198, 2314, 120, 36, 317, 1, 12044, 2845, 319, 1, 2181, 1198, 2837, 165, 45, 319, 4043, 475, 1198, 120, 355, 36, 1103, 9, 120, 983],
  [11665, 15209, 0, 2181, 4355, 165, 45, 476, 1, 23242, 5161, 478, 1, 3760, 2181, 5152, 220, 55, 478, 7342, 688, 2181, 165, 523, 45, 1744, 10, 165, 1579],
  [22432, 28882, 0, 3760, 7812, 220, 55, 689, 1, 43069, 8991, 691, 1, 6193, 3760, 8981, 286, 66, 691, 12751, 966, 3760, 220, 746, 55, 2653, 11, 220, 2433],
  [41419, 52752, 0, 6193, 13433, 286, 66, 967, 1, 76891, 15104, 969, 1, 9813, 6193, 15093, 364, 78, 969, 21297, 1321, 6193, 286, 1035, 66, 3906, 12, 286, 3620]
]

private def st (i : Fin 29) : States := (stateRows.getD i.val []).toFinset
private def edge (i : Fin 29) (d : Fin 16) : Fin 29 :=
  (edgeRows.getD i.val []).getD d.val 0
private def val (n : ℕ) (i : Fin 29) : ℤ :=
  (valueRows.getD n []).getD i.val 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem start : initial = st 0 := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem edge_correct (i : Fin 29) (d : Fin 16) :
    advance (st i) d = st (edge i d) := by
  revert d
  fin_cases i <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem base (i : Fin 29) : finalCount (st i) = val 0 i := by
  fin_cases i <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem step (n : Fin 10) (i : Fin 29) :
    val (n.val+1) i = ∑ d : Fin 16, val n.val (edge i d) := by
  revert i
  fin_cases n <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem table_sound (n : ℕ) (hn : n ≤ 10) (i : Fin 29) :
    tails n (st i) = val n i := by
  induction n generalizing i with
  | zero => exact base i
  | succ n ih =>
    have hs := step ⟨n, by omega⟩ i
    change val (n+1) i = _ at hs
    rw [tails, hs]
    apply Finset.sum_congr rfl
    intro d _
    rw [edge_correct, ih (by omega)]

private def mix (f : ℕ → ℤ) : ℤ :=
  f 0 - 9*f 1 + 36*f 2 - 84*f 3 + 126*f 4 - 126*f 5 +
    84*f 6 - 36*f 7 + 9*f 8 - f 9

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem seed (i : Fin 29) : mix (fun d => val (10-d) i) = 0 := by
  fin_cases i <;> decide

private theorem mix_sum (f : Fin 16 → ℕ → ℤ) :
    mix (fun j => ∑ d : Fin 16, f d j) = ∑ d : Fin 16, mix (f d) := by
  simp only [mix, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem vanish (k : ℕ) (i : Fin 29) :
    mix (fun d => tails (k+(10-d)) (st i)) = 0 := by
  induction k generalizing i with
  | zero =>
    convert seed i using 1
    simp only [mix, Nat.zero_add]
    rw [table_sound 10 (by decide), table_sound 9 (by decide),
      table_sound 8 (by decide), table_sound 7 (by decide),
      table_sound 6 (by decide), table_sound 5 (by decide),
      table_sound 4 (by decide), table_sound 3 (by decide),
      table_sound 2 (by decide), table_sound 1 (by decide)]
  | succ k ih =>
    have h (j : ℕ) : tails (k.succ+(10-j)) (st i) =
        ∑ d : Fin 16, tails (k+(10-j)) (st (edge i d)) := by
      rw [Nat.succ_add, tails]
      simp only [edge_correct]
    simp only [h, mix_sum, ih, Finset.sum_const_zero]

private def smallSeq : ℕ → ℤ
  | 0 => 0
  | n+1 => val n 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem small_eq (n : ℕ) (hn : n ≤ 10) : sequence n = smallSeq n := by
  cases n with
  | zero => rfl
  | succ n =>
    change tails n initial = val n 0
    rw [start]
    exact table_sound n (by omega) 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem small (n : Fin 11) :
    mix (fun d => if d ≤ n.val then smallSeq (n.val-d) else 0) = numerator n.val := by
  fin_cases n <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem rec_zero (k : ℕ) : mix (fun d => sequence (k+11-d)) = 0 := by
  have hs (d : ℕ) (hd : d ≤ 9) :
      sequence (k+11-d) = tails (k+(10-d)) initial := by
    have he : k+11-d = (k+(10-d))+1 := by omega
    rw [he]
    rfl
  have hz := vanish k 0
  rw [← start] at hz
  simp (disch := decide) only [mix, hs]
  exact hz

theorem OMA.solution : type_of% @OMA.S_oeis_a219367_c2.main := by
  constructor
  · intro n
    change mix (fun d => lag d n) = numerator n
    by_cases h : n ≤ 10
    · have hl (d : ℕ) : lag d n = if d ≤ n then smallSeq (n-d) else 0 := by
        simp only [lag, small_eq (n-d) (by omega)]
      simpa only [mix, hl] using small ⟨n, by omega⟩
    · obtain ⟨k, rfl⟩ : ∃ k, n = k+11 := ⟨n-11, by omega⟩
      have hl (d : ℕ) (hd : d ≤ 9) : lag d (k+11) = sequence (k+11-d) :=
        if_pos (by omega)
      have hn : numerator (k+11) = 0 := by
        unfold numerator
        split <;> try omega
        all_goals repeat' (split <;> try omega)
      simpa (disch := decide) only [mix, hl, hn] using rec_zero k
  · intro k
    have he (d : ℕ) (hd : d ≤ 9) : k+11-d = k+(11-d) := by omega
    have hz := rec_zero k
    simp (disch := decide) only [mix, he] at hz
    linarith only [hz]
