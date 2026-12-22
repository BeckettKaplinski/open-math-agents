import OMAReductions.R_oeis_a141781_R1

open OMA.S_oeis_a141781

private lemma nth_prime_at {k p : ℕ} (hp : p.Prime)
    (hcnt : ((Finset.range p).filter Nat.Prime).card = k) :
    Nat.nth Nat.Prime k = p := by
  rw [← hcnt, ← Nat.count_eq_card_filter_range, Nat.nth_count hp]

theorem OMA.solution : OMA.R_oeis_a141781_R1.H1 := by
  have p0 : Nat.nth Nat.Prime 0 = 2 := nth_prime_at (by norm_num) (by decide)
  have p1 : Nat.nth Nat.Prime 1 = 3 := nth_prime_at (by norm_num) (by decide)
  have p2 : Nat.nth Nat.Prime 2 = 5 := nth_prime_at (by norm_num) (by decide)
  have ha1 : A120292 1 = 2 := by
    unfold A120292
    rw [Matrix.det_fin_one]
    simp [p0]; norm_num
  have ha2 : A120292 2 = 1 := by
    unfold A120292
    rw [Matrix.det_fin_two]
    simp [p0, p1]; norm_num
  have ha3 : A120292 3 = 1 := by
    unfold A120292
    rw [Matrix.det_fin_three]
    simp [p0, p1, p2]; norm_num
  refine ⟨ha1, ha2, ha3, fun n hn1 hn3 hgt1 hnpr => ?_⟩
  have hc : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hc with rfl | rfl | rfl
  · rw [ha1] at hnpr; norm_num at hnpr
  · rw [ha2] at hgt1; omega
  · rw [ha3] at hgt1; omega
