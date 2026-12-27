import OMAReductions.R_OeisA34693_exists_k_R1_H2_R2_H1_R1

namespace OMA.Sol_OeisA34693_exists_k_R1_H2_R2_H1_R1_H2

theorem ckm1 (ν0 ν1 : _) (h : ∀ m : ℕ, ν0 ≤ m → m ≤ ν1 → m % 2 = 1 → 
    ∃ j : ℕ, 2 * j < m ∧ (2 * m * j + 1).Prime := by
    intro m h1 h2 x0
    interval_cases m <;> first | (exfalso; revert x0; decide; done) | (refine ⟨1, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨3, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨2, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨4, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨5, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨6, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨7, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨9, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨8, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨11, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨12, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨10, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨14, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨13, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨15, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨18, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨20, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨17, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨16, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨24, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨42, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨38, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨29, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨26, ?_, ?_⟩ <;> norm_num; done)) :
    ∀ m : ℕ, ν0 ≤ m → m ≤ ν1 → m % 2 = 1 → 
    ∃ j : ℕ, 2 * j < m ∧ (2 * m * j + 1).Prime := h

set_option maxRecDepth 100000 in
section
set_option maxHeartbeats 0 in
section
def C4001 := ckm1 4001 4500
def C4501 := ckm1 4501 5000
def C5001 := ckm1 5001 5500
def C5501 := ckm1 5501 6000
end
end

end OMA.Sol_OeisA34693_exists_k_R1_H2_R2_H1_R1_H2

open OMA.Sol_OeisA34693_exists_k_R1_H2_R2_H1_R1_H2 in
theorem OMA.solution : OMA.R_OeisA34693_exists_k_R1_H2_R2_H1_R1.H2 := by
  intro m h1 h2 x0
  by_cases c4001 : m ≤ 4500
  · exact C4001 m (by omega) c4001 x0
  by_cases c4501 : m ≤ 5000
  · exact C4501 m (by omega) c4501 x0
  by_cases c5001 : m ≤ 5500
  · exact C5001 m (by omega) c5001 x0
  exact C5501 m (by omega) h2 x0
