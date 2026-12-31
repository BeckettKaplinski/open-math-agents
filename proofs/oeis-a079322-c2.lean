import OMAStatements.S_oeis_a079322_c2

private theorem composite_of_factor (d m : ℕ) (h : 1 < d ∧ d < m ∧ d ∣ m) :
    ¬ Nat.Prime m := by
  intro hp
  rcases (Nat.dvd_prime hp).mp h.2.2 with e | e
  · exact (ne_of_gt h.1) e
  · exact (ne_of_lt h.2.1) e

theorem OMA.solution : type_of% @OMA.S_oeis_a079322_c2.main := by
  intro n hn
  by_cases h : 11 ≤ n
  · have hpos : 0 < ∏ k ∈ Finset.Icc 1 n, k ^ k := by
      exact Finset.prod_pos fun k hk => pow_pos (Finset.mem_Icc.mp hk).1 _
    have hd : 11 ∣ ∏ k ∈ Finset.Icc 1 n, k ^ k := by
      apply dvd_trans (show 11 ∣ (11 : ℕ) ^ 11 by decide)
      exact Finset.dvd_prod_of_mem (fun k : ℕ => k ^ k)
        (Finset.mem_Icc.mpr ⟨by decide, h⟩)
    exact composite_of_factor 11 _ ⟨by decide, by omega, dvd_add hd (dvd_refl _)⟩
  · have hn' : n ≤ 10 := by omega
    interval_cases n
    · exact composite_of_factor 2 _ (by decide)
    · exact composite_of_factor 3 _ (by decide)
    · exact composite_of_factor 7 _ (by decide)
    · exact composite_of_factor 17 _ (by decide)
    · exact composite_of_factor 19 _ (by decide)
    · exact composite_of_factor 13 _ (by decide)
    · exact composite_of_factor 17 _ (by decide)
    · exact composite_of_factor 17 _ (by decide)
    · exact composite_of_factor 310361 _ (by decide)
    · exact composite_of_factor 17 _ (by decide)
