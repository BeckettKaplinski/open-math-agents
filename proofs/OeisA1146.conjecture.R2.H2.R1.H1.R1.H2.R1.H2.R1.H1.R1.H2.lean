import OMAReductions.R_OeisA1146_conjecture_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

-- Step OeisA1146.conjecture.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction OeisA1146.conjecture.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1
-- Credit: @BeckettKaplinski
-- H2 := ∀ k t : ℕ, 900 < k → k ≤ 1200 → 7 ≤ t → 1 < k →     orderOf (2 : ZMod (k - 1)) = 2 ^ t →     2 ^ t ∣ k →     255 ∣ k - 1 →     ¬ 257 ∣ k - 1 →     k - 1 ∣ 2 ^ 2 ^ t - 1 →     k - 1 < 2 ^ 2 ^ t - 1 →     (∃ q : ℕ, q.Prime ∧ q ∣ k - 1 ∧ q ∣ 2 ^ 2 ^ (t - 1) + 1 ∧ 2 ^ (t + 1) ∣ q - 1) →     orderOf (2 : ZMod (k + 1)) ∣ k →     orderOf (2 : ZMod (k ^ 2 + 1)) ∣ k →     False

theorem OMA.solution : OMA.R_OeisA1146_conjecture_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro k t hlo hhi ht _ _ hpow h255
  obtain ⟨a, ha⟩ := h255
  have hk : k = 1021 := by omega
  have heven : 2 ∣ k := dvd_trans (dvd_pow_self 2 (by omega : t ≠ 0)) hpow
  omega
