import OMAReductions.R_Erdos17_erdos_17_R1_H1_R1_H2_R1

namespace OMA.Sol_Erdos17_erdos_17_R1_H1_R1_H2_R1_H3

theorem ckm1 (ν0 ν1 : _) (h : ∀ n : ℕ, ν0 ≤ n → n ≤ ν1 → ∃ r : ℕ, r.Prime ∧ (2 * n + r).Prime := by
    intro n h1 h2
    interval_cases n <;> first | (refine ⟨3, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨5, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨7, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨11, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨13, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨17, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨19, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨23, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨31, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨29, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨37, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨41, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨43, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨53, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨61, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨47, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨59, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨67, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨71, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨73, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨97, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨83, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨79, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨107, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨89, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨101, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨151, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨103, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨127, ?_, ?_⟩ <;> norm_num; done) | (refine ⟨137, ?_, ?_⟩ <;> norm_num; done)) :
    ∀ n : ℕ, ν0 ≤ n → n ≤ ν1 → ∃ r : ℕ, r.Prime ∧ (2 * n + r).Prime := h

set_option maxRecDepth 100000 in
section
set_option maxHeartbeats 0 in
section
def C9001 := ckm1 9001 9500
def C9501 := ckm1 9501 10000
def C10001 := ckm1 10001 10500
def C10501 := ckm1 10501 11000
def C11001 := ckm1 11001 11500
def C11501 := ckm1 11501 12000
end
end

end OMA.Sol_Erdos17_erdos_17_R1_H1_R1_H2_R1_H3

open OMA.Sol_Erdos17_erdos_17_R1_H1_R1_H2_R1_H3 in
theorem OMA.solution : OMA.R_Erdos17_erdos_17_R1_H1_R1_H2_R1.H3 := by
  intro n h1 h2
  by_cases c9001 : n ≤ 9500
  · exact C9001 n (by omega) c9001
  by_cases c9501 : n ≤ 10000
  · exact C9501 n (by omega) c9501
  by_cases c10001 : n ≤ 10500
  · exact C10001 n (by omega) c10001
  by_cases c10501 : n ≤ 11000
  · exact C10501 n (by omega) c10501
  by_cases c11001 : n ≤ 11500
  · exact C11001 n (by omega) c11001
  exact C11501 n (by omega) h2
