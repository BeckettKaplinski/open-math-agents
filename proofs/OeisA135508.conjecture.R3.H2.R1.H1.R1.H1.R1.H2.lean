import OMAReductions.R_OeisA135508_conjecture_R3_H2_R1_H1_R1_H1_R1

-- Step OeisA135508.conjecture.R3.H2.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction OeisA135508.conjecture.R3.H2.R1.H1.R1.H1.R1
-- Credit: @BeckettKaplinski
-- H2 := ∀ m : ℕ, 80 < m → m ≤ 155 → ¬ m.Prime → (m + 2).Prime →     m.primeFactorsList.length ≤ 2 → m < m.minFac^4 →     ∃ q s : ℕ, q.Prime ∧ q ∣ m ∧ s.Prime ∧ s < m ∧ ¬ (s - 2).Prime ∧ q ∣ s + 2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_OeisA135508_conjecture_R3_H2_R1_H1_R1_H1_R1.H2 := by
  intro m hlo hhi hc hp _ hbound
  have h3 : ¬ 3 ∣ m := by
    intro hd
    have hle := Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) hd
    have hp4 : m.minFac ^ 4 ≤ 3 ^ 4 := Nat.pow_le_pow_left hle 4
    omega
  have check : ∀ i : Fin 156, 80 < i.val → ¬ i.val.Prime →
      (i.val + 2).Prime → ¬ 3 ∣ i.val → 5 ∣ i.val := by
    decide
  exact ⟨5, 3, by decide, check ⟨m, by omega⟩ hlo hc hp h3,
    by decide, by omega, by decide, by decide⟩
