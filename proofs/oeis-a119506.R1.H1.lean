import OMAReductions.R_oeis_a119506_R1

open OMA.S_oeis_a119506

private lemma d_bounds (k : ℕ) : 1 ≤ d k ∧ d k ≤ 10 := by
  unfold d
  set r := ⌊Real.exp 1 * 10 ^ (k - 1)⌋₊ % 10
  have hr : r < 10 := Nat.mod_lt _ (by omega)
  by_cases h0 : r = 0
  · rw [if_pos h0]; omega
  · rw [if_neg h0]; omega

private lemma nat_floor_eq {x : ℝ} {m : ℕ} (hpos : 0 ≤ x) (hlo : (m : ℝ) ≤ x) (hhi : x < (m : ℝ) + 1) :
    ⌊x⌋₊ = m :=
  (Nat.floor_eq_iff hpos).mpr ⟨hlo, hhi⟩

private lemma d_of_floor {k m : ℕ} (hf : ⌊Real.exp 1 * 10 ^ (k - 1)⌋₊ = m) :
    d k = if m % 10 = 0 then 10 else m % 10 := by
  unfold d; rw [hf]

theorem OMA.solution : OMA.R_oeis_a119506_R1.H1 := by
  have hgt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hlt : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hd1 : d 1 = 2 := by
    rw [d_of_floor (m := 2) (nat_floor_eq (by positivity) (by norm_num; linarith) (by norm_num; linarith))]; decide
  have hd2 : d 2 = 7 := by
    rw [d_of_floor (m := 27) (nat_floor_eq (by positivity) (by norm_num; linarith) (by norm_num; linarith))]; decide
  have hd3 : d 3 = 1 := by
    rw [d_of_floor (m := 271) (nat_floor_eq (by positivity) (by norm_num; linarith) (by norm_num; linarith))]; decide
  have hd4 : d 4 = 8 := by
    rw [d_of_floor (m := 2718) (nat_floor_eq (by positivity) (by norm_num; linarith) (by norm_num; linarith))]; decide
  have hd5 : d 5 = 2 := by
    rw [d_of_floor (m := 27182) (nat_floor_eq (by positivity) (by norm_num; linarith) (by norm_num; linarith))]; decide
  have hd6 : d 6 = 8 := by
    rw [d_of_floor (m := 271828) (nat_floor_eq (by positivity) (by norm_num; linarith) (by norm_num; linarith))]; decide
  have hd7 : d 7 = 1 := by
    rw [d_of_floor (m := 2718281) (nat_floor_eq (by positivity) (by norm_num; linarith) (by norm_num; linarith))]; decide
  have hd8 : d 8 = 8 := by
    rw [d_of_floor (m := 27182818) (nat_floor_eq (by positivity) (by norm_num; linarith) (by norm_num; linarith))]; decide
  have hd9 : d 9 = 2 := by
    rw [d_of_floor (m := 271828182) (nat_floor_eq (by positivity) (by norm_num; linarith) (by norm_num; linarith))]; decide
  have hd10 : d 10 = 8 := by
    rw [d_of_floor (m := 2718281828) (nat_floor_eq (by positivity) (by norm_num; linarith) (by norm_num; linarith))]; decide
  have hrange : ∀ n : ℕ, a n ∈ ({1, 2, 7, 8} : Finset ℕ) := by
    intro n
    unfold a
    obtain ⟨hlo, hhi⟩ := d_bounds n
    have hc : d n = 1 ∨ d n = 2 ∨ d n = 3 ∨ d n = 4 ∨ d n = 5 ∨
        d n = 6 ∨ d n = 7 ∨ d n = 8 ∨ d n = 9 ∨ d n = 10 := by omega
    rcases hc with h | h | h | h | h | h | h | h | h | h <;>
      rw [h] <;> simp [hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10]
  have ha1 : a 1 = 7 := by unfold a; rw [hd1, hd2]
  have ha2 : a 2 = 1 := by unfold a; rw [hd2, hd7]
  have ha3 : a 3 = 2 := by unfold a; rw [hd3, hd1]
  have ha4 : a 4 = 8 := by unfold a; rw [hd4, hd8]
  exact ⟨d_bounds, ⟨hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10⟩, hrange, ⟨ha1, ha2, ha3, ha4⟩⟩
