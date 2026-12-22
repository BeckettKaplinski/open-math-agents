import OMAReductions.R_oeis_a120334_R1

open OMA.S_oeis_a120334

private lemma all_three {p : ℕ} (h1 : IsNearPower p) (h2 : MersenneExp p) (h3 : WagstaffExp p) :
    (IsNearPower p ∧ MersenneExp p → WagstaffExp p) ∧
    (MersenneExp p ∧ WagstaffExp p → IsNearPower p) ∧
    (WagstaffExp p ∧ IsNearPower p → MersenneExp p) :=
  ⟨fun _ => h3, fun _ => h1, fun _ => h2⟩

private lemma not_nearPower_11 : ¬ IsNearPower 11 := by
  rintro ⟨k, hk0, hcases⟩
  have hkle3 : k ≤ 3 := by
    by_contra hgt
    have hk4 : 4 ≤ k := by omega
    have h2 : 16 ≤ 2 ^ k := le_trans (by norm_num : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by omega) hk4)
    have h4 : 256 ≤ 4 ^ k := le_trans (by norm_num : 256 ≤ 4 ^ 4) (Nat.pow_le_pow_right (by omega) hk4)
    rcases hcases with h | h | h | h <;> omega
  have hkc : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hkc with rfl | rfl | rfl <;> norm_num at hcases

private lemma not_mersenne_11 : ¬ MersenneExp 11 := by
  unfold MersenneExp
  intro hp
  have hd : 23 ∣ 2 ^ 11 - 1 := by norm_num
  rcases hp.eq_one_or_self_of_dvd 23 hd with h | h <;> norm_num at h

theorem OMA.solution : OMA.R_oeis_a120334_R1.H1 := by
  intro p hle19 hodd hp
  have hge2 := hp.two_le
  have hc : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨
      p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 ∨ p = 16 ∨ p = 17 ∨ p = 18 ∨ p = 19 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso; exact (by decide : ¬ Odd 2) hodd
  · exact all_three ⟨2, by omega, Or.inr (Or.inl rfl)⟩ (by unfold MersenneExp; norm_num) (by unfold WagstaffExp; norm_num)
  · norm_num at hp
  · exact all_three ⟨2, by omega, Or.inl rfl⟩ (by unfold MersenneExp; norm_num) (by unfold WagstaffExp; norm_num)
  · norm_num at hp
  · exact all_three ⟨3, by omega, Or.inr (Or.inl rfl)⟩ (by unfold MersenneExp; norm_num) (by unfold WagstaffExp; norm_num)
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨fun h => absurd h.1 not_nearPower_11, fun h => absurd h.1 not_mersenne_11, fun h => absurd h.2 not_nearPower_11⟩
  · norm_num at hp
  · exact all_three ⟨2, by omega, Or.inr (Or.inr (Or.inr rfl))⟩ (by unfold MersenneExp; norm_num) (by unfold WagstaffExp; norm_num)
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact all_three ⟨4, by omega, Or.inl rfl⟩ (by unfold MersenneExp; norm_num) (by unfold WagstaffExp; norm_num)
  · norm_num at hp
  · exact all_three ⟨2, by omega, Or.inr (Or.inr (Or.inl rfl))⟩ (by unfold MersenneExp; norm_num) (by unfold WagstaffExp; norm_num)
