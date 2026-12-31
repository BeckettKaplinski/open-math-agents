import OMAStatements.S_mo_262346_c2

theorem OMA.solution : type_of% @OMA.S_mo_262346_c2.main := by
  intro K m q hK hm hq
  let Iq : Matrix (Fin q) (Fin q) ℝ := 1
  let f : Fin m × Fin q → Fin q := Prod.snd
  let R := Iq.submatrix f f
  have hr : R.rank = q := by
    let g : Fin q → Fin m × Fin q := fun j => (⟨0, by omega⟩, j)
    have hsub : R.submatrix g g = Iq := rfl
    have hi : Iq.rank = q := by simp [Iq, Matrix.rank_one]
    exact le_antisymm ((Iq.rank_submatrix_le f f).trans_eq hi)
      (by simpa only [hsub, hi] using R.rank_submatrix_le g g)
  refine ⟨R, (show Iq.PosSemidef from Matrix.PosSemidef.one).submatrix f,
    ?_, hr, ?_, ?_⟩
  · intro i
    simp [R, Iq]
  · rw [hr]
    exact Nat.mul_le_mul_right q hm
  · intro i
    refine ⟨?_, by rw [Nat.mul_comm K m]; exact Nat.mul_le_mul_left m hq, ?_⟩
    · rw [Finset.card_filter, Fintype.sum_prod_type]
      simp [R, Iq, f, Matrix.one_apply]
    · intro a ha _
      rw [Fintype.sum_prod_type]
      simp [R, Iq, f, Matrix.one_apply, apply_ite abs, ite_pow, Real.zero_rpow ha.ne']
