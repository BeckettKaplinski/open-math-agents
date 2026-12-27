import OMAReductions.R_OeisA34693_exists_k_R1_H2_R2_H1_R1

namespace OMA.Sol_OeisA34693_exists_k_R1_H2_R2_H1_R1_H1

theorem ckm1 (ν0 ν1 : _) (h : ∀ m : ℕ, ν0 ≤ m → m ≤ ν1 → m % 2 = 1 → 
    ∃ j : ℕ, 2 * j < m ∧ (2 * m * j + 1).Prime := by
    intro m h1 h2 x0
    interval_cases m <;> first | (exfalso; revert x0; decide; done) | (refine ⟨1, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨3, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨2, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨5, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨4, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨6, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨7, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨8, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨9, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨10, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨12, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨11, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨15, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨14, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨13, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨16, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨23, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨18, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨17, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨30, ?_, ?_⟩ <;> norm_num; done)) :
    ∀ m : ℕ, ν0 ≤ m → m ≤ ν1 → m % 2 = 1 → 
    ∃ j : ℕ, 2 * j < m ∧ (2 * m * j + 1).Prime := h

set_option maxRecDepth 100000 in
section
set_option maxHeartbeats 0 in
section
def C2001 := ckm1 2001 2500
def C2501 := ckm1 2501 3000
def C3001 := ckm1 3001 3500
def C3501 := ckm1 3501 4000
end
end

end OMA.Sol_OeisA34693_exists_k_R1_H2_R2_H1_R1_H1

open OMA.Sol_OeisA34693_exists_k_R1_H2_R2_H1_R1_H1 in
theorem OMA.solution : OMA.R_OeisA34693_exists_k_R1_H2_R2_H1_R1.H1 := by
  intro m h1 h2 x0
  by_cases c2001 : m ≤ 2500
  · exact C2001 m (by omega) c2001 x0
  by_cases c2501 : m ≤ 3000
  · exact C2501 m (by omega) c2501 x0
  by_cases c3001 : m ≤ 3500
  · exact C3001 m (by omega) c3001 x0
  exact C3501 m (by omega) h2 x0
