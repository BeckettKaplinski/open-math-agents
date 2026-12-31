import OMAStatements.S_mo_263432
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_263432.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y h
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · intro x1 y1 x2 y2 hx1 hx1' hy1 hy1' hx2 hx2' hy2 hy2'
    have h1 : (x1 - x2) ^ 2 ≤ 1 := by nlinarith
    have h2 : (y1 - y2) ^ 2 ≤ 1 := by nlinarith
    linarith
  · norm_num
