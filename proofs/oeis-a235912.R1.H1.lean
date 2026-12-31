import OMAReductions.R_oeis_a235912_R1

open OMA.S_oeis_a235912

private lemma pr_at {k p : ℕ} (hp : p.Prime)
    (hcnt : ((Finset.range p).filter Nat.Prime).card = k - 1) : pr k = p := by
  unfold pr
  rw [← hcnt, ← Nat.count_eq_card_filter_range, Nat.nth_count hp]

private lemma a_pos_of_witness {n k : ℕ} (hP : P n k) : 0 < a n := by
  unfold a
  have hfin : {t : ℕ | P n t}.Finite :=
    (Finset.range n).finite_toSet.subset (fun t ht => Finset.mem_coe.mpr (Finset.mem_range.mpr (by have := ht.2.1; omega)))
  exact Set.Nonempty.ncard_pos hfin ⟨k, hP⟩

private lemma p_of_m {n k mv pv : ℕ} (hk0 : 0 < k) (hkn : k + 2 < n)
    (hm : m n k = mv) (hpr : pr mv = pv)
    (hp1 : (2 * mv + 1).Prime) (hp2 : (mv * (mv - 1) - pv).Prime) (hp3 : (mv * (mv + 1) - pv).Prime) :
    P n k := by
  refine ⟨hk0, hkn, ?_, ?_, ?_⟩
  · rw [hm]; exact hp1
  · rw [hm, hpr]; exact hp2
  · rw [hm, hpr]; exact hp3

theorem OMA.solution : OMA.R_oeis_a235912_R1.H1 := by
  have pr6 : pr 6 = 13 := pr_at (by norm_num) (by decide)
  have pr8 : pr 8 = 19 := pr_at (by norm_num) (by decide)
  have ph1 : Nat.totient 1 = 1 := Nat.totient_one
  have ph2 : Nat.totient 2 = 1 := Nat.totient_prime (by norm_num)
  have ph3 : Nat.totient 3 = 2 := Nat.totient_prime (by norm_num)
  have ph4 : Nat.totient 4 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, Nat.totient_prime_pow (by norm_num) (by omega)]; norm_num
  have ph5 : Nat.totient 5 = 4 := Nat.totient_prime (by norm_num)
  have ph9 : Nat.totient 9 = 6 := by
    rw [show (9 : ℕ) = 3 ^ 2 from rfl, Nat.totient_prime_pow (by norm_num) (by omega)]; norm_num
  have ph10 : Nat.totient 10 = 4 := by
    have hc : Nat.Coprime 2 5 := by decide
    rw [show (10 : ℕ) = 2 * 5 from rfl, Nat.totient_mul hc, ph2, ph5]
  have ph11 : Nat.totient 11 = 10 := Nat.totient_prime (by norm_num)
  have ph13 : Nat.totient 13 = 12 := Nat.totient_prime (by norm_num)
  intro n hn12 hn17
  have hc : n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact a_pos_of_witness (p_of_m (k := 1) (mv := 6) (pv := 13) (by omega) (by omega)
      (by unfold m; rw [ph1, show 12 - 1 = 11 from rfl, ph11]) pr6 (by norm_num) (by norm_num) (by norm_num))
  · exact a_pos_of_witness (p_of_m (k := 2) (mv := 6) (pv := 13) (by omega) (by omega)
      (by unfold m; rw [ph2, show 13 - 2 = 11 from rfl, ph11]) pr6 (by norm_num) (by norm_num) (by norm_num))
  · exact a_pos_of_witness (p_of_m (k := 9) (mv := 8) (pv := 19) (by omega) (by omega)
      (by unfold m; rw [ph9, show 14 - 9 = 5 from rfl, ph5]) pr8 (by norm_num) (by norm_num) (by norm_num))
  · exact a_pos_of_witness (p_of_m (k := 5) (mv := 6) (pv := 13) (by omega) (by omega)
      (by unfold m; rw [ph5, show 15 - 5 = 10 from rfl, ph10]) pr6 (by norm_num) (by norm_num) (by norm_num))
  · exact a_pos_of_witness (p_of_m (k := 3) (mv := 8) (pv := 19) (by omega) (by omega)
      (by unfold m; rw [ph3, show 16 - 3 = 13 from rfl, ph13]) pr8 (by norm_num) (by norm_num) (by norm_num))
  · exact a_pos_of_witness (p_of_m (k := 4) (mv := 8) (pv := 19) (by omega) (by omega)
      (by unfold m; rw [ph4, show 17 - 4 = 13 from rfl, ph13]) pr8 (by norm_num) (by norm_num) (by norm_num))
