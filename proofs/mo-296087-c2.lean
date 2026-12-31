import OMAStatements.S_mo_296087_c2

open MeasureTheory Set OMA.S_mo_296087_c2
open scoped ENNReal

private theorem measurable_simplex : MeasurableSet simplex := by
  have h₁ : MeasurableSet {w : ℝ × ℝ × ℝ | 0 ≤ w.1} :=
    measurableSet_le measurable_const measurable_fst
  have h₂ : MeasurableSet {w : ℝ × ℝ × ℝ | 0 ≤ w.2.1} :=
    measurableSet_le measurable_const measurable_snd.fst
  have h₃ : MeasurableSet {w : ℝ × ℝ × ℝ | 0 ≤ w.2.2} :=
    measurableSet_le measurable_const measurable_snd.snd
  have h₄ : MeasurableSet {w : ℝ × ℝ × ℝ | w.1 + w.2.1 + w.2.2 ≤ 1} :=
    measurableSet_le (measurable_fst.add measurable_snd.fst |>.add measurable_snd.snd)
      measurable_const
  exact h₁.inter (h₂.inter (h₃.inter h₄))

private theorem mass : volume simplex ≠ 0 ∧ volume simplex ≠ ∞ := by
  constructor
  · let U : Set (ℝ × ℝ × ℝ) := Ioo 0 (1/4) ×ˢ Ioo 0 (1/4) ×ˢ Ioo 0 (1/4)
    have ho : IsOpen U := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
    have hn : U.Nonempty := ⟨(1/8,1/8,1/8), by norm_num [U]⟩
    refine ne_of_gt ((ho.measure_pos volume hn).trans_le (measure_mono ?_))
    rintro ⟨t,a,b⟩ ⟨⟨ht,ht'⟩,⟨ha,ha'⟩,hb,hb'⟩
    exact ⟨ht.le,ha.le,hb.le,by dsimp at *; linarith⟩
  · have sub : simplex ⊆ Icc ((0,0,0) : ℝ × ℝ × ℝ) (1,1,1) := by
      rintro ⟨t,a,b⟩ ⟨ht,ha,hb,h⟩
      dsimp at *
      exact ⟨⟨ht,ha,hb⟩,by exact ⟨by linarith,by linarith,by linarith⟩⟩
    exact ((measure_mono sub).trans_lt isCompact_Icc.measure_lt_top).ne

private def region (s : Set (ℝ × ℝ)) : Set (ℝ × ℝ × ℝ) :=
  {q | q.2 ∈ s ∧ max 0 (q.2.1 + q.2.2 - 1) ≤ q.1 ∧ q.1 ≤ min q.2.1 q.2.2}

private theorem slices (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) :
    volume (phi ⁻¹' s ∩ simplex) =
      ∫⁻ p in s, ENNReal.ofReal (min p.1 p.2 - max 0 (p.1 + p.2 - 1)) := by
  have hr : MeasurableSet (region s) := by
    unfold region
    exact (measurable_snd hs).inter
      ((measurableSet_le (by fun_prop) measurable_fst).inter
        (measurableSet_le measurable_fst (by fun_prop)))
  have hp : Measurable phi := by unfold phi; fun_prop
  have he : volume (phi ⁻¹' s ∩ simplex) = volume (region s) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply ((hp hs).inter measurable_simplex),
      Measure.prod_apply hr]
    refine lintegral_congr fun t => ?_
    rw [← measure_preimage_add volume ((t,t) : ℝ × ℝ) (Prod.mk t ⁻¹' region s)]
    congr 1
    ext ⟨a,b⟩
    simp only [mem_preimage, mem_inter_iff, simplex, phi, region, mem_ofPred_eq,
      Prod.fst_add, Prod.snd_add, max_le_iff, le_min_iff]
    constructor
    · rintro ⟨h,ht,ha,hb,hsum⟩
      exact ⟨h,⟨ht,by linarith⟩,by linarith,by linarith⟩
    · rintro ⟨h,⟨ht,hsum⟩,ha,hb⟩
      exact ⟨h,ht,by linarith,by linarith,by linarith⟩
  rw [he, Measure.volume_eq_prod, Measure.prod_apply_symm hr, ← lintegral_indicator hs]
  refine lintegral_congr fun p => ?_
  by_cases h : p ∈ s
  · rw [indicator_of_mem h]
    have hi : (fun t : ℝ => (t,p)) ⁻¹' region s =
        Icc (max 0 (p.1 + p.2 - 1)) (min p.1 p.2) := by
      ext t
      simp [region,h]
    rw [hi, Real.volume_Icc]
  · simp [region,h]

theorem OMA.solution : type_of% @OMA.S_mo_296087_c2.main := by
  obtain ⟨hz,hf⟩ := mass
  have hi : (volume simplex)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hf
  have ht : (volume simplex)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hz
  refine ⟨⟨?_⟩, ?_, ?_, ?_⟩
  · rw [uniform, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hz hf]
  · have hp : Measurable phi := by unfold phi; fun_prop
    ext s hs
    rw [Measure.map_apply hp hs, uniform, Measure.smul_apply,
      Measure.restrict_apply (hp hs), smul_eq_mul, slices s hs, withDensity_apply _ hs]
    unfold density
    rw [lintegral_const_mul _ (by fun_prop)]
  · rintro ⟨x,y⟩
    simp only [density, ENNReal.mul_pos_iff, pos_iff_ne_zero.mpr hi, true_and,
      ENNReal.ofReal_pos, sub_pos, max_lt_iff, lt_min_iff]
    constructor
    · rintro ⟨⟨hx,hy⟩,h1,h2⟩
      exact ⟨hx,by linarith,h1,by linarith⟩
    · rintro ⟨hx,hx',hy,hy'⟩
      exact ⟨⟨hx,by linarith⟩,hy,by linarith⟩
  · rintro ⟨x,y⟩ h
    apply ENNReal.mul_lt_mul_right hi ht
    apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2
    change min x y - max 0 (x + y - 1) < min (1/2 : ℝ) (1/2) - max 0 (1/2 + 1/2 - 1)
    norm_num
    by_contra! hn
    apply h
    have h1 := min_le_left x y
    have h2 := min_le_right x y
    have h3 := le_max_left (0 : ℝ) (x + y - 1)
    have h4 := le_max_right (0 : ℝ) (x + y - 1)
    exact Prod.ext (by dsimp; linarith) (by dsimp; linarith)
