import OMAStatements.S_mo_503767

-- Problem: mo-503767
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_503767.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k L _ _ _ σ d m B A
    refine ⟨(σ.map_det B).symm, ?_⟩
    have h : (A.map (algebraMap k L)).det = algebraMap k L A.det :=
      ((algebraMap k L).map_det A).symm
    rw [h, map_pow, σ.commutes]
  · intro G _ N _ _ I K hI hK g C
    refine ⟨congrArg₂ (· + ·) (hI g K C) (hI g C C), ?_⟩
    simpa only [hK g] using hI g K C
  · intro ρ0 k0 ρ Ksq steps hρ hK hstep hpos
    have inv (t : ℕ) (ht : t ≤ steps) :
        1 ≤ ρ t ∧ ρ t + t = ρ0 ∧ Ksq t = k0 + (t : ℤ) := by
      induction t with
      | zero => simp [hρ, hK, hpos]
      | succ t ih =>
        obtain ⟨hp, hr, hk⟩ := hstep t ht
        obtain ⟨_, hr', hk'⟩ := ih (Nat.le_of_succ_le ht)
        exact ⟨hp, by omega, by omega⟩
    obtain ⟨hp, hr, hk⟩ := inv steps le_rfl
    exact ⟨by omega, hk⟩
  · intro p _ k a
    exact ZMod.pow_card_pow a
