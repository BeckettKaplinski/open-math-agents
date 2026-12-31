import OMAReductions.R_mo_121967_R1

-- Step mo-121967.R1.H2: hypothesis H2 of reduction mo-121967.R1
-- Credit: @qixingyiguan

/-- On a compact domain the isometry to bounded maps preserves the
compact-open topology. The whole codomain supplies a common compact range. -/
theorem OMA.solution : OMA.R_mo_121967_R1.H2 := by
  intro X _ _ K hK
  let e := (ContinuousMap.isometryEquivBoundedOfCompact X X).toHomeomorph
  rw [← e.isCompact_image, e.image_closure]
  apply BoundedContinuousFunction.arzela_ascoli Set.univ isCompact_univ _
    (fun _ _ _ => Set.mem_univ _)
  let back : ↥(e '' K) → K := fun g => ⟨e.symm g.val, by
    obtain ⟨f,hf,hfg⟩ := g.property
    rw [← hfg, e.symm_apply_apply]
    exact hf⟩
  exact hK.comp back
