import OMAReductions.R_OeisA229969_conjecture_4_R2_H2_R1_H4_R1_H2_R1_H2_R1

-- Explicit witnesses for OeisA229969.conjecture_4.R2.H2.R1.H4.R1.H2.R1.H2.R1.H1.
private abbrev Row (i : ℕ) : Prop :=
  let n := 5 * i + 3
  ∃ y : ℕ, 0 < y ∧ y < n - 6 ∧ (2 * y + 1).Prime ∧ (12 * y * (n - 6 - y) - 1).Prime ∧ (12 * y * (n - 6 - y) + 1).Prime

set_option maxHeartbeats 2000000 in
section
set_option maxRecDepth 4096 in
section
private theorem cases450 (i : ℕ) (lo : 450 ≤ i) (hi : i ≤ 464) : Row i := by
  interval_cases i
  exacts [⟨1, by norm_num⟩, ⟨26, by norm_num⟩, ⟨36, by norm_num⟩, ⟨41, by norm_num⟩, ⟨5, by norm_num⟩, ⟨41, by norm_num⟩, ⟨26, by norm_num⟩, ⟨21, by norm_num⟩, ⟨6, by norm_num⟩, ⟨366, by norm_num⟩, ⟨11, by norm_num⟩, ⟨6, by norm_num⟩, ⟨81, by norm_num⟩, ⟨2, by norm_num⟩, ⟨1, by norm_num⟩]

private theorem cases465 (i : ℕ) (lo : 465 ≤ i) (hi : i ≤ 479) : Row i := by
  interval_cases i
  exacts [⟨51, by norm_num⟩, ⟨176, by norm_num⟩, ⟨36, by norm_num⟩, ⟨2, by norm_num⟩, ⟨11, by norm_num⟩, ⟨596, by norm_num⟩, ⟨11, by norm_num⟩, ⟨26, by norm_num⟩, ⟨141, by norm_num⟩, ⟨65, by norm_num⟩, ⟨6, by norm_num⟩, ⟨11, by norm_num⟩, ⟨1, by norm_num⟩, ⟨95, by norm_num⟩, ⟨146, by norm_num⟩]

private theorem cases480 (i : ℕ) (lo : 480 ≤ i) (hi : i ≤ 494) : Row i := by
  interval_cases i
  exacts [⟨1, by norm_num⟩, ⟨15, by norm_num⟩, ⟨20, by norm_num⟩, ⟨41, by norm_num⟩, ⟨11, by norm_num⟩, ⟨15, by norm_num⟩, ⟨21, by norm_num⟩, ⟨315, by norm_num⟩, ⟨2, by norm_num⟩, ⟨6, by norm_num⟩, ⟨5, by norm_num⟩, ⟨21, by norm_num⟩, ⟨575, by norm_num⟩, ⟨30, by norm_num⟩, ⟨15, by norm_num⟩]

private theorem cases495 (i : ℕ) (lo : 495 ≤ i) (hi : i ≤ 509) : Row i := by
  interval_cases i
  exacts [⟨65, by norm_num⟩, ⟨15, by norm_num⟩, ⟨215, by norm_num⟩, ⟨35, by norm_num⟩, ⟨11, by norm_num⟩, ⟨5, by norm_num⟩, ⟨1, by norm_num⟩, ⟨6, by norm_num⟩, ⟨11, by norm_num⟩, ⟨11, by norm_num⟩, ⟨36, by norm_num⟩, ⟨15, by norm_num⟩, ⟨6, by norm_num⟩, ⟨140, by norm_num⟩, ⟨1, by norm_num⟩]
end
end

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 450 ≤ i) (hi : i ≤ 509) : Row i := by
  by_cases hb450 : i ≤ 464
  · exact cases450 i (by omega) hb450
  by_cases hb465 : i ≤ 479
  · exact cases465 i (by omega) hb465
  by_cases hb480 : i ≤ 494
  · exact cases480 i (by omega) hb480
  exact cases495 i (by omega) hi

theorem OMA.solution : OMA.R_OeisA229969_conjecture_4_R2_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu h0
  have h := allCases (n / 5) (by omega) (by omega)
  unfold Row at h
  rwa [← show n = 5 * (n / 5) + 3 by omega] at h
