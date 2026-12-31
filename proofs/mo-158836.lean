import OMAStatements.S_mo_158836

theorem OMA.solution : type_of% @OMA.S_mo_158836.main := by
  intro p k hp hk x
  haveI : Fact p.Prime := ⟨hp⟩
  simp [Algebra.trace_self, hk.ne']
