import OMAStatements.S_mo_420726_c2

open UpperHalfPlane ModularGroup Set Topology Matrix.SpecialLinearGroup
open scoped MatrixGroups Modular Manifold

theorem OMA.solution : type_of% @OMA.S_mo_420726_c2.main := by
  intro J h
  obtain ⟨hd, horb, hρ, hI, cusp⟩ := h
  have inv (g : SL(2, ℤ)) (z : ℍ) : J (g • z) = J z := (horb _ _).2 ⟨g, rfl⟩
  have cont := hd.continuous
  have op : IsOpenMap J := by
    have ha := (UpperHalfPlane.mdifferentiable_iff.mp hd).analyticOnNhd isOpen_upperHalfPlaneSet
    rcases ha.is_constant_or_isOpen
        (Complex.isConnected_of_upperHalfPlane subset_rfl (by grind)).isPreconnected with
      ⟨c, hc⟩ | ho
    · have he := (hc ρ ρ.im_pos).trans (hc I I.im_pos).symm
      simp only [Function.comp_apply, ofComplex_apply, hρ, hI] at he
      exact (zero_ne_one he).elim
    intro U hU
    have hu := ho (((↑) : ℍ → ℂ) '' U) (by rintro _ ⟨z, _, rfl⟩; exact z.im_pos)
      (isOpenEmbedding_coe.isOpenMap U hU)
    rw [image_image] at hu
    simpa only [Function.comp_apply, ofComplex_apply] using hu
  -- Bounded values have representatives in a compact truncation.
  have closed : IsClosed (range J) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro w hw
    obtain ⟨Y, hY⟩ := cusp (‖w‖ + 1)
    have hk := ((isCompact_truncatedFundamentalDomain Y).image cont).isClosed
    have hn : w ∉ J '' truncatedFundamentalDomain Y :=
      fun h ↦ hw (image_subset_range _ _ h)
    filter_upwards [hk.isOpen_compl.mem_nhds hn,
      (isOpen_lt continuous_norm (continuous_const (y := ‖w‖ + 1))).mem_nhds
        (show ‖w‖ < ‖w‖ + 1 by linarith)] with v hv hlt
    rintro ⟨z, rfl⟩
    obtain ⟨g, hg⟩ := exists_smul_mem_fd z
    apply hv
    refine ⟨g • z, ⟨hg, le_of_not_gt fun hy ↦ ?_⟩, inv g z⟩
    have hh := hY _ hy
    rw [inv] at hh
    exact (not_lt_of_ge hh.le) hlt
  have surj : Function.Surjective J :=
    range_eq_univ.mp (IsClopen.eq_univ ⟨closed, op.isOpen_range⟩ (range_nonempty J))
  refine ⟨surj, IsCoveringMapOn.isCoveringMap_restrictPreimage _ ?_⟩
  -- Work with the effective action so that the central signs disappear.
  let φ := MulAction.toPermHom SL(2, ℤ) ℍ
  let G := φ.range
  let liftG (g : SL(2, ℤ)) : G := ⟨φ g, g, rfl⟩
  have rep (a : G) : ∃ g : SL(2, ℤ), liftG g = a := by
    obtain ⟨g, hg⟩ := a.property
    exact ⟨g, Subtype.ext hg⟩
  let : ContinuousConstSMul G ℍ := ⟨by
    intro a
    obtain ⟨g, rfl⟩ := rep a
    exact continuous_const_smul (mapGL ℝ g)⟩
  have fibers {z w : ℍ} : J z = J w ↔ z ∈ MulAction.orbit G w := by
    rw [horb]
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨liftG g, rfl⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨g, rfl⟩ := rep a
      exact ⟨g, rfl⟩
  have sep (z : ℍ) : ∃ U ∈ 𝓝 z, ∀ a : G, ((a • ·) '' U ∩ U).Nonempty → a • z = z := by
    obtain ⟨U, hz, hU⟩ := ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self 𝒮ℒ z
    refine ⟨U, hz, fun a ↦ ?_⟩
    obtain ⟨g, rfl⟩ := rep a
    exact hU ⟨mapGL ℝ g, g, rfl⟩
  apply ((op.isQuotientMap cont surj).isCoveringMapOn_of_smul_disjoint fibers sep).mono
  intro w hw
  obtain ⟨z, rfl⟩ := surj w
  obtain ⟨g, hg⟩ := exists_smul_mem_fd z
  refine ⟨g • z, ?_, inv g z⟩
  change MulAction.stabilizer G (g • z) = ⊥
  apply eq_bot_iff.mpr
  intro a ha
  obtain ⟨b, rfl⟩ := rep a
  have hn : J (g • z) ≠ 0 ∧ J (g • z) ≠ 1 := by rw [inv]; exact hw
  have ht : J ((1 : ℝ) +ᵥ ρ) = 0 := by rw [← modular_T_smul, inv, hρ]
  have hb := stabilizer_of_ne (g := b) hg ha
    (fun e ↦ hn.2 ((congrArg J e).trans hI))
    (fun e ↦ hn.1 ((congrArg J e).trans hρ))
    (fun e ↦ hn.1 ((congrArg J e).trans ht))
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  apply Equiv.ext
  intro x
  change b • x = x
  rcases hb with rfl | rfl <;> simp only [SL_neg_smul, one_smul]
