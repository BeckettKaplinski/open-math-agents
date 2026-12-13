import OMAStatements.S_mo_280908
import Mathlib

open OMA.S_mo_280908

theorem OMA.solution : type_of% @OMA.S_mo_280908.main := by
  intro a b c d hac hbd had hbc
  simp only [cr]
  field_simp
