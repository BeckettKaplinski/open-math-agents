import OMAReductions.R_oeis_a219185_R1

open OMA.S_oeis_a219185

private lemma counted_invariant (n p q : ℕ) (hc : Counted n p q) : 3 ≤ q ∧ 2 ∣ p - q := by
  rcases hc with ⟨hp, hq, hqp, _, htw2, _⟩
  have heven_diff : (p - q) % 2 = 0 := by
    by_contra hodd_diff
    have hd1 : (p - q) % 2 = 1 := by omega
    have hd2 : 2 ∣ 3 * (p - q) + 1 := ⟨(3 * (p - q) + 1) / 2, by omega⟩
    have hgt2 : 2 < 3 * (p - q) + 1 := by omega
    rcases htw2.eq_one_or_self_of_dvd 2 hd2 with h | h <;> omega
  have hq2 := hq.two_le
  have hq_ne2 : q ≠ 2 := by
    rintro rfl
    have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    omega
  exact ⟨by omega, Nat.dvd_of_mod_eq_zero heven_diff⟩

theorem OMA.solution : OMA.R_oeis_a219185_R1.H1 := by
  refine ⟨counted_invariant, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact ⟨4643, 17, by norm_num, by norm_num, by omega, by norm_num, by norm_num, by omega⟩
  · exact ⟨4673, 3, by norm_num, by norm_num, by omega, by norm_num, by norm_num, by omega⟩
  · exact ⟨4283, 199, by norm_num, by norm_num, by omega, by norm_num, by norm_num, by omega⟩
  · exact ⟨30971, 17, by norm_num, by norm_num, by omega, by norm_num, by norm_num, by omega⟩
  · exact ⟨30757, 233, by norm_num, by norm_num, by omega, by norm_num, by norm_num, by omega⟩
  · exact ⟨30529, 463, by norm_num, by norm_num, by omega, by norm_num, by norm_num, by omega⟩
