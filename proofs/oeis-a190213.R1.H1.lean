import OMAReductions.R_oeis_a190213_R1

open OMA.S_oeis_a190213

private lemma not_inSeq_9 : ¬ InSeq 9 := by
  rintro ⟨_, hmod⟩
  set E := (2 ^ 9 - 1 - 1) * (1 + (2 ^ 9 - 1) * (9 - 1))
  have hEne : E ≠ 0 := by norm_num [E]
  have hd7_pow : 7 ∣ (9 - 2) ^ E := dvd_pow_self 7 hEne
  have hd7_511 : 7 ∣ 2 ^ 9 - 1 := by norm_num
  have hd7_mod : 7 ∣ (9 - 2) ^ E % (2 ^ 9 - 1) := (Nat.dvd_mod_iff hd7_511).mpr hd7_pow
  rw [hmod] at hd7_mod
  omega

private lemma not_inSeq_15 : ¬ InSeq 15 := by
  rintro ⟨hdvd, _⟩
  norm_num at hdvd

theorem OMA.solution : OMA.R_oeis_a190213_R1.H1 := by
  refine ⟨not_inSeq_9, not_inSeq_15, fun m hm1 hm19 hne11 hodd hseq => ?_⟩
  obtain ⟨k, rfl⟩ := hodd
  have hkc : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
  rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact absurd hseq not_inSeq_9
  · norm_num
  · exact absurd hseq not_inSeq_15
  · norm_num
  · norm_num
