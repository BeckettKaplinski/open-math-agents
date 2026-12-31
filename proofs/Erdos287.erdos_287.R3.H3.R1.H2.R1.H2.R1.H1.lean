import OMAReductions.R_Erdos287_erdos_287_R3_H3_R1_H2_R1_H2_R1

-- Step Erdos287.erdos_287.R3.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos287.erdos_287.R3.H3.R1.H2.R1.H2.R1
-- Credit: @J3FaRR
-- H1 := ∀ B : ℕ, 676 < B → B ≤ 1352 → 1000 * B ≤ 1059 * 2 ^ 10835 → ∃ x : ℕ, x + 1 ≤ B ∧ 1000 * B ≤ 2718 * x ∧ ...

/-! One witness serves the whole range: `x = 502 = 2 * 251` and `x + 1 = 503` (prime).
For `502` take `p = 251`, `K = 5`, `D = 60` (`6 * 251 = 1506 > 1352`, `60 + 30 + 20 + 15 + 12 = 137 < 251`);
for `503` take `p = 503`, `K = 2`, `D = 2` (`3 * 503 = 1509 > 1352`, `2 + 1 = 3 < 503`).
Also `503 ≤ 677 ≤ B` and `1000 * 1352 ≤ 2718 * 502`. Same witness pattern as the merged sibling step
`Erdos287.erdos_287.R3.H3.R1.H2.R1.H1`, with a new witness for this range. -/

theorem OMA.solution : OMA.R_Erdos287_erdos_287_R3_H3_R1_H2_R1_H2_R1.H1 := by
  intro B hlo hhi _
  refine ⟨502, by omega, by omega, ?_⟩
  intro n hn
  rcases hn with rfl | rfl
  · exact ⟨251, 5, 60, by norm_num, ⟨2, by norm_num⟩, by omega, by omega, by decide, by decide⟩
  · exact ⟨503, 2, 2, by norm_num, dvd_refl 503, by omega, by omega, by decide, by decide⟩
