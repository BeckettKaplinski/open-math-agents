import OMAStatements.S_mo_463707_c2

open Bundle Manifold Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology NNReal

namespace OMA.S_mo_463707_c2

noncomputable section

section Geometry

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M N : Type} [EMetricSpace M] [EMetricSpace N]
  [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [RiemannianBundle (fun y : N => TangentSpace 𝓘(ℝ, E) y)]
  {f : M → N} {ε : ℝ}

private def Bounds (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M N : Type} [EMetricSpace M] [EMetricSpace N]
    [ChartedSpace E M] [ChartedSpace E N]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    [RiemannianBundle (fun y : N => TangentSpace 𝓘(ℝ, E) y)]
    (f : M → N) (ε : ℝ) : Prop :=
  ∀ x : M, ∀ v : TangentSpace 𝓘(ℝ, E) x,
    (1 - ε) * ‖v‖ ≤ ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x v‖ ∧
    ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x v‖ ≤ (1 + ε) * ‖v‖

/-- 在两端的坐标图中使用逆函数定理。 -/
private theorem inverseCharts [FiniteDimensional ℝ E]
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 f) (hdf : Bounds E f ε) (he : ε < 1) (x : M) :
    ∃ e : OpenPartialHomeomorph M N, x ∈ e.source ∧ EqOn f e e.source ∧
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 e.symm (f x) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let A := chartAt E x
  let B := chartAt E (f x)
  let F : E → E := B ∘ f ∘ A.symm
  have ha : x ∈ A.source := mem_chart_source _ _
  have hb : f x ∈ B.source := mem_chart_source _ _
  have hF : ContDiffAt ℝ 1 F (A x) := by
    have h := (contMDiffAt_iff.mp (hf x)).2
    rw [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at h
    exact h
  have hD : HasFDerivAt F (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x : E →L[ℝ] E) (A x) := by
    have h := ((hf x).mdifferentiableAt one_ne_zero).hasMFDerivAt.2
    rw [modelWithCornersSelf_coe, range_id] at h
    apply hasFDerivWithinAt_univ.mp
    exact h
  have hi : Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    by_contra hv'
    have h := (hdf x v).1
    rw [hv, norm_zero] at h
    exact (mul_pos (sub_pos.mpr he) (norm_pos_iff.mpr hv')).not_ge h
  let D : E →ₗ[ℝ] E := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x).toLinearMap
  have hbij : Function.Bijective D := ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  let L := (LinearEquiv.ofBijective D hbij).toContinuousLinearEquiv
  have hd : HasFDerivAt F (L : E →L[ℝ] E) (A x) := hD
  let P := hF.toOpenPartialHomeomorph F hd one_ne_zero
  have hp : A x ∈ P.source := hF.mem_toOpenPartialHomeomorph_source hd one_ne_zero
  have hpx : P (A x) = B (f x) := by
    change B (f (A.symm (A x))) = _
    rw [A.left_inv ha]
  let e := A.trans (P.trans B.symm)
  refine ⟨e.restrOpen (f ⁻¹' B.source) (B.open_source.preimage hf.continuous),
    ⟨⟨ha, hp, ?_⟩, hb⟩, ?_, ?_⟩
  · change P (A x) ∈ B.target
    rw [hpx]
    exact B.map_source hb
  · intro y hy
    change f y = B.symm (B (f (A.symm (A y))))
    rw [A.left_inv hy.1.1, B.left_inv hy.2]
  · have hP : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 P.symm (B (f x)) := by
      rw [← hpx, contMDiffAt_iff_contDiffAt]
      exact hF.to_localInverse hd one_ne_zero
    have hB : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 B (f x) :=
      contMDiffOn_chart.contMDiffAt (B.open_source.mem_nhds hb)
    have hA : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 A.symm (P.symm (B (f x))) := by
      rw [← hpx, P.left_inv hp]
      exact contMDiffOn_chart_symm.contMDiffAt (A.open_target.mem_nhds (A.map_source ha))
    exact hA.comp (f := P.symm ∘ B) (f x) (hP.comp _ hB)

omit [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] in
private theorem distortion (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 f) (hdf : Bounds E f ε)
    (he : 0 < ε) (he' : ε < 1) {a b : ℝ} {c : ℝ → M}
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 c (Icc a b)) :
    ENNReal.ofReal (1 - ε) * pathELength 𝓘(ℝ, E) c a b ≤ pathELength 𝓘(ℝ, E) (f ∘ c) a b ∧
    pathELength 𝓘(ℝ, E) (f ∘ c) a b ≤ ENNReal.ofReal (1 + ε) * pathELength 𝓘(ℝ, E) c a b := by
  simp only [pathELength_eq_lintegral_mfderiv_Ioo,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  constructor
  · apply setLIntegral_mono' measurableSet_Ioo
    intro t ht
    have hct := (hc.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero
    rw [mfderiv_comp_apply t ((hf _).mdifferentiableAt one_ne_zero) hct]
    simpa only [ENNReal.ofReal_mul (sub_nonneg.mpr he'.le), ofReal_norm] using
      ENNReal.ofReal_le_ofReal (hdf (c t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c t 1)).1
  · apply setLIntegral_mono' measurableSet_Ioo
    intro t ht
    have hct := (hc.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero
    rw [mfderiv_comp_apply t ((hf _).mdifferentiableAt one_ne_zero) hct]
    simpa only [ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + ε), ofReal_norm] using
      ENNReal.ofReal_le_ofReal (hdf (c t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c t 1)).2

variable [FiniteDimensional ℝ E] [IsRiemannianManifold 𝓘(ℝ, E) M]

/-- 连续提升在原路径光滑处也光滑。由微分下界可用原路径长度控制提升的端点距离。 -/
private theorem liftEstimate (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 f) (hdf : Bounds E f ε)
    (he : 0 < ε) (he' : ε < 1) {c : ℝ → M} {d : ℝ → N} {a b : ℝ}
    (hab : a ≤ b) (hc : ContinuousOn c (Icc a b))
    (hd : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 d (Icc a b)) (hl : EqOn (f ∘ c) d (Icc a b)) :
    ENNReal.ofReal (1 - ε) * edist (c a) (c b) ≤ pathELength 𝓘(ℝ, E) d a b := by
  have hsc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 c (Icc a b) := by
    intro t ht
    obtain ⟨e, hm, hfe, hs⟩ := inverseCharts hf hdf he' (c t)
    have hft : f (c t) = d t := hl ht
    rw [hft] at hs
    have hloc : ∀ᶠ u in 𝓝[Icc a b] t, c u = (e.symm ∘ d) u := by
      filter_upwards [self_mem_nhdsWithin, (hc t ht) (e.open_source.mem_nhds hm)] with u hu he
      change c u = e.symm (d u)
      rw [← hl hu, Function.comp_apply, hfe he, e.left_inv he]
    exact (hs.comp_contMDiffWithinAt t (hd t ht)).congr_of_eventuallyEq hloc
      (hloc.self_of_nhdsWithin ht)
  rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E)), ← pathELength_congr hl]
  exact (mul_le_mul_right (riemannianEDist_le_pathELength hsc rfl rfl hab) _).trans
    (distortion hf hdf he he' hsc).1

end Geometry

section Continuation

variable {M N : Type} [EMetricSpace M] [EMetricSpace N] {f : M → N}

private def LiftTo (f : M → N) (d : ℝ → N) (x : M) (t : ℝ) (c : ℝ → M) : Prop :=
  c 0 = x ∧ ContinuousOn c (Icc 0 t) ∧ EqOn (f ∘ c) d (Icc 0 t)

omit [EMetricSpace N] in
private theorem splice {d : ℝ → N} {x : M} {s t : ℝ} {c g : ℝ → M}
    (hs : 0 ≤ s) (hst : s ≤ t) (hc : LiftTo f d x s c)
    (hg : ContinuousOn g (Icc s t)) (hl : EqOn (f ∘ g) d (Icc s t)) (he : c s = g s) :
    ∃ u, LiftTo f d x t u := by
  let u := fun z => if z ≤ s then c z else g z
  have hu : EqOn u c (Icc 0 s) := fun _ hz => if_pos hz.2
  have hv : EqOn u g (Icc s t) := by
    intro z hz
    rcases hz.1.eq_or_lt with rfl | h
    · simpa [u] using he
    · exact if_neg h.not_ge
  refine ⟨u, (hu (left_mem_Icc.mpr hs)).trans hc.1, ?_, ?_⟩
  · rw [← Icc_union_Icc_eq_Icc hs hst]
    exact (hc.2.1.congr hu).union_of_isClosed (hg.congr hv) isClosed_Icc isClosed_Icc
  · intro z hz
    change f (u z) = d z
    rcases le_total z s with h | h
    · rw [hu ⟨hz.1, h⟩]
      exact hc.2.2 ⟨hz.1, h⟩
    · rw [hv ⟨h, hz.2⟩]
      exact hl ⟨h, hz.2⟩


/-- 若所有局部提升都有统一的速度上界，完备性保证提升可延拓到整个闭区间。 -/
private theorem continueLift [CompleteSpace M] {d : ℝ → N} {x : M}
    (h : IsLocalHomeomorph f) (hd : ContinuousOn d (Icc 0 1)) (hx : f x = d 0)
    (K : ℝ≥0)
    (control : ∀ (c : ℝ → M) (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ 1 →
      ContinuousOn c (Icc s t) → EqOn (f ∘ c) d (Icc s t) →
      edist (c s) (c t) ≤ K * edist s t) :
    ∃ c, LiftTo f d x 1 c := by
  let S : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ ∃ c, LiftTo f d x t c}
  have hz : 0 ∈ S := by
    refine ⟨⟨le_rfl, zero_le_one⟩, fun _ => x, rfl, continuousOn_const, ?_⟩
    intro z hZ
    rw [Icc_self, mem_singleton_iff] at hZ
    subst z
    exact hx
  have sub : S ⊆ Icc 0 1 := fun _ ht => ht.1
  have htop : ∀ t ∈ S, t ≤ 1 := fun _ ht => (sub ht).2
  have hb : BddAbove S := ⟨1, fun _ ht => htop _ ht⟩
  have hne : S.Nonempty := ⟨0, hz⟩
  let b := sSup S
  have hb0 : 0 ≤ b := le_csSup hb hz
  have hb1 : b ≤ 1 := csSup_le hne htop
  choose c hc using fun t : S => t.property.2
  let g : S → M := fun t => c t t
  have proj (t : S) : f (g t) = d t :=
    (hc t).2.2 (right_mem_Icc.mpr (sub t.property).1)
  have cmp (s t : S) (hst : s ≤ t) : edist (g s) (g t) ≤ K * edist s t := by
    have h0 := (sub s.property).1
    have incl : Icc (0 : ℝ) s.val ⊆ Icc 0 t.val := Icc_subset_Icc le_rfl hst
    have eq : EqOn (c s) (c t) (Icc 0 s.val) :=
      (T2Space.isSeparatedMap f).eqOn_of_comp_eqOn h.isLocallyInjective
        isPreconnected_Icc (hc s).2.1 ((hc t).2.1.mono incl)
        ((hc s).2.2.trans ((hc t).2.2.mono incl).symm)
        (left_mem_Icc.mpr h0) ((hc s).1.trans (hc t).1.symm)
    change edist (c s s) (c t t) ≤ _
    rw [eq (right_mem_Icc.mpr h0)]
    exact control (c t) s t h0 hst (htop _ t.property)
      ((hc t).2.1.mono (Icc_subset_Icc h0 le_rfl))
      ((hc t).2.2.mono (Icc_subset_Icc h0 le_rfl))
  have hg : LipschitzWith K g := by
    intro s t
    rcases le_total s t with hst | hst
    · exact cmp s t hst
    · rw [edist_comm, edist_comm s t]
      exact cmp t s hst
  obtain ⟨u, -, hu, huS⟩ := exists_seq_tendsto_sSup hne hb
  let v : ℕ → S := fun n => ⟨u n, huS n⟩
  have hvc : CauchySeq v := by
    apply Metric.cauchySeq_iff.mpr
    exact (Metric.cauchySeq_iff (u := u)).mp hu.cauchySeq
  have hgc : CauchySeq (g ∘ v) := by
    unfold CauchySeq at *
    rw [← Filter.map_map]
    exact hvc.map hg.uniformContinuous
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hgc
  have hyb : f y = d b := by
    have ht : Tendsto u atTop (𝓝[Icc 0 1] b) :=
      tendsto_nhdsWithin_iff.mpr ⟨hu, Eventually.of_forall fun n => sub (huS n)⟩
    apply tendsto_nhds_unique (h.continuous.continuousAt.tendsto.comp hy)
    exact ((hd b ⟨hb0, hb1⟩).tendsto.comp ht).congr' (Eventually.of_forall fun n => (proj (v n)).symm)
  -- 在极限点选局部逆，接续一条已充分接近上确界的提升。
  let e := h.localInverseAt y
  have hys : d b ∈ e.source := hyb ▸ h.apply_self_mem_localInverseAt_source
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hd b ⟨hb0, hb1⟩).preimage_mem_nhdsWithin (e.open_source.mem_nhds hys))
  obtain ⟨n, hn, hn'⟩ := ((hu.eventually (lt_mem_nhds (sub_lt_self b hδ))).and
    (hy.eventually (e.open_target.mem_nhds h.self_mem_localInverseAt_target))).exists
  let t := min 1 (b + δ / 2)
  have hbt : b ≤ t := le_min hb1 (by linarith)
  have ht1 : t ≤ 1 := min_le_left _ _
  have hst : u n ≤ t := (le_csSup hb (huS n)).trans hbt
  have h0 := (sub (huS n)).1
  have hmaps : MapsTo d (Icc (u n) t) e.source := by
    intro z hz'
    apply hball
    refine ⟨?_, h0.trans hz'.1, hz'.2.trans ht1⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hzt := hz'.2.trans (min_le_right (1 : ℝ) (b + δ / 2))
    have hnu : b - δ < u n := hn
    constructor <;> linarith [hz'.1]
  have hglue : c (v n) (u n) = (e ∘ d) (u n) := by
    apply h.injOn_localInverseAt_target hn' (e.map_source (hmaps (left_mem_Icc.mpr hst)))
    exact (proj (v n)).trans (h.apply_localInverseAt_of_mem (hmaps (left_mem_Icc.mpr hst))).symm
  have htS : t ∈ S := by
    refine ⟨⟨h0.trans hst, ht1⟩, splice h0 hst (hc (v n))
      (e.continuousOn.comp (hd.mono (Icc_subset_Icc h0 ht1)) hmaps) ?_ hglue⟩
    exact fun _ hz' => h.apply_localInverseAt_of_mem (hmaps hz')
  have htb : t ≤ b := le_csSup hb htS
  have heq : t = 1 := by
    by_contra hne'
    have hlt : b < 1 := lt_of_le_of_lt hbt (lt_of_le_of_ne ht1 hne')
    exact (lt_min hlt (by linarith : b < b + δ / 2)).not_ge htb
  rw [heq] at htS
  exact htS.2

end Continuation

section Comparison

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type} [EMetricSpace M] [EMetricSpace N] [CompleteSpace M]
  [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [RiemannianBundle (fun y : N => TangentSpace 𝓘(ℝ, E) y)]
  [IsRiemannianManifold 𝓘(ℝ, E) M]
  {f : M → N} {ε : ℝ}

private theorem radialLift (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 f) (hdf : Bounds E f ε)
    (he : 0 < ε) (he' : ε < 1) (h : IsLocalHomeomorph f)
    {d : ℝ → N} {x : M} {L : ℝ≥0∞} (hL : L ≠ ⊤)
    (hx : d 0 = f x) (hd : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 d (Icc 0 1))
    (len : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → pathELength 𝓘(ℝ, E) d s t = L * edist s t) :
    ∃ c, LiftTo f d x 1 c ∧ ENNReal.ofReal (1 - ε) * edist x (c 1) ≤ L := by
  let k := ENNReal.ofReal (1 - ε)
  have hk : k ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr he')).ne'
  have hkt : k ≠ ⊤ := ENNReal.ofReal_ne_top
  have hK : L / k ≠ ⊤ := ENNReal.div_ne_top hL hk
  have existsLift : ∃ c, LiftTo f d x 1 c := by
    apply continueLift h hd.continuousOn hx.symm (L / k).toNNReal
    intro c s t hs hst ht hc hl
    have hest := liftEstimate hf hdf he he' hst hc (hd.mono (Icc_subset_Icc hs ht)) hl
    rw [len s t hs hst ht] at hest
    rw [ENNReal.coe_toNNReal hK, ← ENNReal.mul_div_right_comm,
      ENNReal.le_div_iff_mul_le (Or.inl hk) (Or.inl hkt), mul_comm]
    exact hest
  obtain ⟨c, hc⟩ := existsLift
  refine ⟨c, hc, ?_⟩
  have hb := liftEstimate hf hdf he he' zero_le_one hc.2.1 hd hc.2.2
  rw [hc.1, len 0 1 le_rfl zero_le_one le_rfl] at hb
  simpa [edist_dist, Real.dist_eq] using hb


omit [CompleteSpace M] in
private theorem endpoints_eq {x y : M} (he' : ε < 1)
    (hl : ENNReal.ofReal (1 - ε) * edist x y ≤ 0) : x = y := by
  by_contra hne
  have hv : 0 < edist x y := pos_iff_ne_zero.mpr (mt edist_eq_zero.mp hne)
  exact (mul_ne_zero (ENNReal.ofReal_pos.mpr (sub_pos.mpr he')).ne' hv.ne') (le_bot_iff.mp hl)

/-- 将径向线段从 γ(a) 一起提升。由唯一性，提升的端点组成的连续曲线就是 γ。 -/
private theorem comparison (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 f) (hdf : Bounds E f ε)
    (he : 0 < ε) (he' : ε < 1) {γ : ℝ → M} {a b r : ℝ}
    (hab : a ≤ b) (hc : ContinuousOn γ (Icc a b))
    (hrad : HasRadials E (f (γ a)) r)
    (hball : ∀ t ∈ Icc a b, edist (f (γ a)) (f (γ t)) < ENNReal.ofReal r) :
    ENNReal.ofReal (1 - ε) * edist (γ a) (γ b) ≤ edist (f (γ a)) (f (γ b)) := by
  have h : IsLocalHomeomorph f := by
    apply IsLocalHomeomorph.mk
    intro x
    obtain ⟨e, hx, heq, -⟩ := inverseCharts hf hdf he' x
    exact ⟨e, hx, heq⟩
  obtain ⟨H, hH, hradial⟩ := hrad
  let A := Icc a b
  let σ : A → N := fun t => f (γ t)
  have hγ : Continuous (fun t : A => γ t) := continuousOn_iff_continuous_domRestrict.mp hc
  have hσ : Continuous σ := h.continuous.comp hγ
  have hd (t : A) := hradial (σ t) (hball t t.property)
  have hlen (t : A) : edist (f (γ a)) (σ t) ≠ ⊤ :=
    (hball t t.property).ne_top
  choose c hc' bound using fun t : A =>
    radialLift hf hdf he he' h (hlen t) (hd t).1 (hd t).2.2.1 (hd t).2.2.2
  let F : C(unitInterval × A, N) :=
    ⟨fun z => H z.1 (σ z.2), hH.comp_continuous
      (continuous_fst.prodMk (hσ.comp continuous_snd)) (fun z => ⟨trivial, hball _ z.2.property⟩)⟩
  let G : unitInterval × A → M := fun z => c z.2 z.1
  have hG : Continuous G := by
    apply h.continuous_lift (T2Space.isSeparatedMap f) F
    · exact funext fun z => (hc' z.2).2.2 z.1.property
    · exact continuous_const.congr (fun t => (hc' t).1.symm)
    · exact fun t => continuousOn_iff_continuous_domRestrict.mp (hc' t).2.1
  let g : A → M := fun t => c t 1
  have hg : Continuous g := hG.comp (Continuous.prodMk_right 1)
  have hfg : f ∘ g = f ∘ (fun t : A => γ t) := by
    funext t
    exact ((hc' t).2.2 (right_mem_Icc.mpr zero_le_one)).trans (hd t).2.1
  let a' : A := ⟨a, left_mem_Icc.mpr hab⟩
  let b' : A := ⟨b, right_mem_Icc.mpr hab⟩
  have hstart : g a' = γ a := by
    symm
    apply endpoints_eq he'
    have ha := bound a'
    change ENNReal.ofReal (1 - ε) * edist (γ a) (g a') ≤ edist (f (γ a)) (f (γ a)) at ha
    rwa [edist_self] at ha
  have : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have heq : g = (fun t : A => γ t) :=
    (T2Space.isSeparatedMap f).eq_of_comp_eq h.isLocallyInjective hg hγ hfg a' hstart
  have hb := bound b'
  change ENNReal.ofReal (1 - ε) * edist (γ a) (g b') ≤ edist (f (γ a)) (f (γ b)) at hb
  rw [heq] at hb
  exact hb

end Comparison

end

end OMA.S_mo_463707_c2

open OMA.S_mo_463707_c2

theorem OMA.solution : type_of% @OMA.S_mo_463707_c2.main := by
  intro E _ _ _ M N _ _ _ _ _ _ _ _ _ _ _ _ _ ε r he hsmall f hf hdf a b hab γ hγ hrad hshort
  have he' : ε < 1 := lt_of_lt_of_le hsmall (min_le_left _ _)
  have hf1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 f := hf.of_le (by simp)
  have hγ1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc a b) := hγ.of_le (by simp)
  have hd : Bounds E f ε := hdf
  have hs : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (f ∘ γ) (Icc a b) :=
    hf1.comp_contMDiffOn hγ1
  have hball : ∀ t ∈ Icc a b, edist (f (γ a)) (f (γ t)) < ENNReal.ofReal r := by
    intro t ht
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
    have hst := hs.mono (Icc_subset_Icc le_rfl ht.2)
    exact (riemannianEDist_le_pathELength hst rfl rfl ht.1).trans_lt
      ((pathELength_mono le_rfl ht.2).trans_lt hshort)
  have hcomp := comparison hf1 hd he he' hab.le hγ.continuousOn hrad hball
  have heq : f (γ a) = f (γ b) ↔ γ a = γ b := by
    refine ⟨fun h => endpoints_eq he' ?_, congrArg f⟩
    rwa [h, edist_self] at hcomp
  refine ⟨hcomp, heq, fun hmin => ⟨?_, ?_⟩⟩
  · have hu := (distortion hf1 hd he he' hγ1).2
    rw [hmin] at hu
    exact (mul_le_mul_right hu _).trans (by
      rw [mul_left_comm]
      exact mul_le_mul_right hcomp _)
  · intro hpos
    have hl := (distortion hf1 hd he he' hγ1).1
    have hprod := mul_ne_zero (ENNReal.ofReal_pos.mpr (sub_pos.mpr he')).ne' hpos.ne'
    refine ⟨(pos_iff_ne_zero.mpr hprod).trans_le hl, ?_⟩
    intro hloop
    rw [hmin, heq.mp hloop, edist_self] at hpos
    exact lt_irrefl _ hpos
