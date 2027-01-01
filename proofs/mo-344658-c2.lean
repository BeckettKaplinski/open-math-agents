import OMAStatements.S_mo_344658_c2

open Filter Set OMA.S_mo_344658_c2

theorem OMA.solution : type_of% @OMA.S_mo_344658_c2.main := by
  classical
  intro E _ _ _ C f hC hf hls hs hsurj hinv
  have support (x : E) (hx : x ∈ interior C) (z : E) (hz : z ∈ C) :
      fderiv ℝ f x (z - x) ≤ f z - f x := by
    have hd := ((hs x hx).differentiableAt (by norm_num)).hasFDerivAt
    let l : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x z
    have h0 : (0 : ℝ) ∈ l ⁻¹' C := by
      simpa [l] using interior_subset hx
    have h1 : (1 : ℝ) ∈ l ⁻¹' C := by
      simpa [l] using hz
    have hl : HasDerivAt l (z - x) 0 := AffineMap.hasDerivAt_lineMap
    have hv : l 0 = x := AffineMap.lineMap_apply_zero _ _
    have hd' := HasFDerivAt.comp_hasDerivAt_of_eq 0 hd hl hv.symm
    have hb := (hf.comp_affineMap l).le_slope_of_hasDerivWithinAt_Ioi h0 h1
      (by norm_num) hd'.hasDerivWithinAt
    simpa [slope_def_field, Function.comp_apply, l] using hb
  have greatest (y : E →L[ℝ] ℝ) (x : E) (hx : x ∈ interior C)
      (he : fderiv ℝ f x = y) :
      IsGreatest ((fun z => y z - f z) '' C) (y x - f x) := by
    refine ⟨⟨x, interior_subset hx, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have h := support x hx z hz
    rw [he, map_sub] at h
    linarith
  have value (y : E →L[ℝ] ℝ) (x : E) (hx : x ∈ interior C)
      (he : fderiv ℝ f x = y) : conjugate C f y = y x - f x :=
    (greatest y x hx he).csSup_eq
  refine ⟨fun y => ?_, ?_⟩
  · obtain ⟨x, hx, he⟩ := hsurj y
    rw [value y x hx he]
    exact greatest y x hx he
  have smooth : ContDiff ℝ 3 (conjugate C f) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    obtain ⟨x, hx, rfl⟩ := hsurj y
    obtain ⟨H, hH⟩ := hinv x hx
    have hg : ContDiffAt ℝ 3 (fderiv ℝ f) x :=
      (hs x hx).fderiv_right_succ
    have hn : (3 : WithTop ℕ∞) ≠ 0 := by norm_num
    let g := hg.localInverse hH hn
    have hi : ContDiffAt ℝ 3 g (fderiv ℝ f x) := hg.to_localInverse hH hn
    have hix : g (fderiv ℝ f x) = x := hg.localInverse_apply_image hH hn
    have hmem : ∀ᶠ z in nhds (fderiv ℝ f x), g z ∈ interior C := by
      apply hi.continuousAt.eventually
      exact isOpen_interior.mem_nhds (hix.symm ▸ hx)
    have hr : ∀ᶠ z in nhds (fderiv ℝ f x), fderiv ℝ f (g z) = z :=
      (hg.hasStrictFDerivAt' hH hn).eventually_right_inverse
    have he : conjugate C f =ᶠ[nhds (fderiv ℝ f x)] (fun z => z (g z) - f (g z)) := by
      filter_upwards [hmem, hr] with z hz hz'
      exact value z (g z) hz hz'
    have hcomp : ContDiffAt ℝ 3 (fun z => f (g z)) (fderiv ℝ f x) := by
      have hs' : ContDiffAt ℝ 3 f (g (fderiv ℝ f x)) := by
        rw [hix]
        exact (hs x hx).of_le (by norm_num)
      exact hs'.comp _ hi
    exact ((contDiffAt_id.clm_apply hi).sub hcomp).congr_of_eventuallyEq he
  refine ⟨smooth.of_le (by norm_num), ?_⟩
  have hd : ContDiff ℝ 2 (fderiv ℝ (conjugate C f)) :=
    smooth.fderiv_right (by norm_num)
  exact ContDiff.locallyLipschitz (hd.fderiv_right (m := 1) (by norm_num))
