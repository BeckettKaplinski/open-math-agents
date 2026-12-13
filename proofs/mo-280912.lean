import OMAStatements.S_mo_280912
import Mathlib

open OMA.S_mo_280912

theorem OMA.solution : type_of% @OMA.S_mo_280912.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    fin_cases x <;> fin_cases y <;> simp [p, q] <;> norm_num
  · simp [p]
    norm_num
  · simp [q]
    norm_num
  · simp only [p, q, pm, qm, Fin.sum_univ_two]
    norm_num
  · simp [p, q]
    norm_num
