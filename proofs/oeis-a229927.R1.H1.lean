import OMAReductions.R_oeis_a229927_R1
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

theorem OMA.solution : OMA.R_oeis_a229927_R1.H1 := by
  intro n h7 h1
  interval_cases n
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by norm_num⟩
