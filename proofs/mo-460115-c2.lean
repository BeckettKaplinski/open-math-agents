import OMAStatements.S_mo_460115_c2

open Set Filter Topology
namespace Saddle

private lemma vertical {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (fun p : ℝ × ℝ => deriv (deriv (fun t => f (p.1, t))) p.2) := by
  let v : ℝ × ℝ := (0,1)
  let g := fun p => fderiv ℝ f p v
  have hg : ContDiff ℝ 1 g :=
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have line (u : ℝ × ℝ → ℝ) (hu : Differentiable ℝ u) (x : ℝ) :
      deriv (fun t => u (x,t)) = fun t => fderiv ℝ u (x,t) v := by
    funext t
    have hd : HasDerivAt (fun a : ℝ => (x,a)) v t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id' t)
    exact ((hu (x,t)).hasFDerivAt.comp_hasDerivAt t hd).deriv
  have he (x : ℝ) : deriv (fun t => f (x,t)) = fun t => g (x,t) :=
    line f (hf.differentiable (by norm_num)) x
  simp_rw [he, line g (hg.differentiable (by norm_num))]
  exact (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const

private lemma selectRoot {U : Set ℝ} {r : ℝ} {P : ℝ × ℝ → Prop}
    (hc : IsClosed {p | P p})
    (hex : ∀ x ∈ U, ∃! t, t ∈ Icc (-r) r ∧ P (x,t)) :
    ∃ y : ℝ → ℝ, ContinuousOn y U ∧ ∀ x ∈ U, y x ∈ Icc (-r) r ∧ P (x,y x) := by
  choose! y hy using fun x hx => (hex x hx).exists
  refine ⟨y, ?_, hy⟩
  intro x hx
  apply tendsto_def.mpr
  intro s hs
  obtain ⟨w, hws, hw, hxw⟩ := mem_nhds_iff.mp hs
  let K := Icc (-r) r
  let A : Set (ℝ × K) := {p | P (p.1,p.2.val) ∧ p.2.val ∉ w}
  have hA : IsClosed A :=
    (hc.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).inter
      (hw.isClosed_compl.preimage (continuous_subtype_val.comp continuous_snd))
  have hB : IsClosed (Prod.fst '' A) := isClosedMap_fst_of_compactSpace A hA
  have hn : x ∉ Prod.fst '' A := by
    rintro ⟨⟨z,t⟩, ⟨ht, hn⟩, rfl⟩
    exact hn (((hex z hx).unique (hy z hx) ⟨t.property, ht⟩) ▸ hxw)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hB.isOpen_compl.mem_nhds hn), self_mem_nhdsWithin]
    with z hz hzU
  apply hws
  by_contra h
  exact hz ⟨(z, ⟨y z, (hy z hzU).1⟩), ⟨(hy z hzU).2, h⟩, rfl⟩

private lemma minimum {S : Set ℝ} {g : ℝ → ℝ}
    (hg : StrictConvexOn ℝ S g) (h : (0 : ℝ) ∈ S) (h0 : g 0 = 0)
    (hd : HasDerivAt g 0 0) {t : ℝ} (ht : t ∈ S) (hne : t ≠ 0) : 0 < g t := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have a := hg.slope_lt_of_hasDerivAt ht h hlt hd
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hlt), h0] at a
    linarith
  · have a := hg.lt_slope_of_hasDerivAt h ht hgt hd
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hgt), h0] at a
    linarith

private lemma below {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (h0 : g 0 = 0) (hd : HasDerivAt g 0 0) (hn : deriv (deriv g) 0 < 0) :
    ∀ᶠ x in 𝓝 (0 : ℝ), x ≠ 0 → g x < 0 := by
  have h1 : ContDiff ℝ 1 (deriv g) := hg.deriv'
  have h2 := (h1.continuous_deriv le_rfl).continuousAt.eventually (gt_mem_nhds hn)
  obtain ⟨a,b,hab,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp h2
  have hc : StrictConcaveOn ℝ (Ioo a b) g :=
    strictConcaveOn_of_deriv2_neg' (convex_Ioo a b) hg.continuous.continuousOn
      (fun _ hx => hsub hx)
  filter_upwards [Ioo_mem_nhds hab.1 hab.2] with x hx hne
  simpa using minimum hc.neg hab (by simp [h0]) (by simpa using hd.neg) hx hne

private lemma uniqueSide {S : Set ℝ} {g : ℝ → ℝ} {c a b : ℝ}
    (hg : StrictConvexOn ℝ S g) (hc : c ∈ S) (hn : g c < 0)
    (ha : a ∈ S) (hb : b ∈ S) (hga : g a = 0) (hgb : g b = 0)
    (hs : (a ≤ c ∧ b ≤ c) ∨ (c ≤ a ∧ c ≤ b)) : a = b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hb ha hgb hga (by tauto) (le_of_not_ge hab)).symm
  by_contra h
  rcases hs with hl | hr
  · have hbc : b < c := hl.2.lt_of_ne (by rintro rfl; linarith)
    have hsl := hg.slope_strict_mono_adjacent ha hc (hab.lt_of_ne h) hbc
    rw [hga, hgb, sub_self, zero_div, lt_div_iff₀ (sub_pos.mpr hbc)] at hsl
    linarith
  · have hca : c < a := hr.1.lt_of_ne (by rintro rfl; linarith)
    have hsl := hg.slope_strict_mono_adjacent hc hb hca (hab.lt_of_ne h)
    rw [hga, hgb, sub_self, zero_div, div_lt_iff₀ (sub_pos.mpr hca)] at hsl
    linarith

private theorem positive {f : ℝ × ℝ → ℝ} {m : ℝ} (hf : ContDiff ℝ 2 f)
    (h0 : f (0,0) = 0) (hd : fderiv ℝ f (0,0) = 0)
    (hv : 0 < deriv (deriv (fun t : ℝ => f (0,t))) 0)
    (hm : deriv (deriv (fun t : ℝ => f (t,m*t))) 0 < 0) :
    ∃ (U : Set ℝ) (lo hi : ℝ → ℝ), IsOpen U ∧ 0 ∈ U ∧
      ContinuousOn lo U ∧ ContinuousOn hi U ∧ lo 0 = 0 ∧ hi 0 = 0 ∧
      ∀ x ∈ U, f (x, lo x) = 0 ∧ f (x, hi x) = 0 ∧
        (x ≠ 0 → lo x < m * x ∧ m * x < hi x) := by
  have df := (hf.differentiable (by norm_num) (0,0)).hasFDerivAt
  rw [hd] at df
  have dv : HasDerivAt (fun t : ℝ => f (0,t)) 0 0 :=
    df.comp_hasDerivAt 0 ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id' 0))
  have dm : HasDerivAt (fun t : ℝ => f (t,m*t)) 0 0 :=
    df.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id' (0 : ℝ)).prodMk
      ((hasDerivAt_id' (0 : ℝ)).const_mul m)) (by simp)
  have neg := below (g := fun t : ℝ => f (t,m*t)) (hf.comp (by fun_prop))
    (by simpa using h0) dm hm
  have hp : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), 0 < deriv (deriv (fun t => f (p.1,t))) p.2 :=
    (vertical hf).continuousAt.eventually (lt_mem_nhds hv)
  obtain ⟨V,hV,W,hW,hVW⟩ := mem_nhds_prod_iff.mp hp
  obtain ⟨r,hr,hrW⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hW
  rw [Real.closedBall_zero_eq_Icc] at hrW
  let K := Icc (-r) r
  have hK : (0 : ℝ) ∈ K := ⟨by linarith, hr.le⟩
  have hc (x : ℝ) : Continuous (fun t => f (x,t)) :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  have cv (x : ℝ) (hx : x ∈ V) : StrictConvexOn ℝ K (fun t => f (x,t)) :=
    strictConvexOn_of_deriv2_pos' (convex_Icc _ _) (hc x).continuousOn
      (fun t ht => hVW (show (x,t) ∈ V ×ˢ W from ⟨hx,hrW ht⟩))
  have pos {t : ℝ} (ht : t ∈ K) (hne : t ≠ 0) : 0 < f (0,t) := minimum (cv 0 (mem_of_mem_nhds hV)) hK h0 dv ht hne
  have hl : -r ≤ r := by linarith
  have ends (a : ℝ) (ha : a ∈ K) (hne : a ≠ 0) : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < f (x,a) :=
    (hf.continuous.comp (continuous_id.prodMk (continuous_const (y := a)))).continuousAt.eventually
      (lt_mem_nhds (pos ha hne))
  have mid : ∀ᶠ x in 𝓝 (0 : ℝ), m*x ∈ K :=
    (show Continuous (fun x : ℝ => m*x) by fun_prop).continuousAt.eventually
      (show K ∈ 𝓝 (m*0) by rw [mul_zero]; exact Icc_mem_nhds (by linarith) hr)
  have good : ∀ᶠ x in 𝓝 (0 : ℝ), x ∈ V ∧ m*x ∈ K ∧ 0 < f (x,-r) ∧
      0 < f (x,r) ∧ (x ≠ 0 → f (x,m*x) < 0) :=
    (eventually_mem_set.mpr hV).and (mid.and ((ends (-r) (left_mem_Icc.mpr hl)
      (by linarith)).and ((ends r (right_mem_Icc.mpr hl) hr.ne').and neg)))
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp good
  have data (x : ℝ) (hx : x ∈ U) :
      x ∈ V ∧ m*x ∈ K ∧ 0 < f (x,-r) ∧ 0 < f (x,r) ∧ (x ≠ 0 → f (x,m*x) < 0) :=
    hU hx
  have base (t : ℝ) (ht : t ∈ K) (hz : f (0,t) = 0) : t = 0 := by
    by_contra h
    exact (pos ht h).ne' hz
  have nonpos (x : ℝ) (hx : x ∈ U) : f (x,m*x) ≤ 0 := by
    by_cases h : x = 0
    · simp [h,h0]
    exact ((data x hx).2.2.2.2 h).le
  have uniq (x : ℝ) (hx : x ∈ U) (a b : ℝ) (ha : a ∈ K) (hb : b ∈ K)
      (za : f (x,a) = 0) (zb : f (x,b) = 0)
      (hs : (a ≤ m*x ∧ b ≤ m*x) ∨ (m*x ≤ a ∧ m*x ≤ b)) : a = b := by
    by_cases h : x = 0
    · subst x
      exact (base a ha za).trans (base b hb zb).symm
    obtain ⟨hxV,hcK,_,_,hn⟩ := data x hx
    exact uniqueSide (cv x hxV) hcK (hn h) ha hb za zb hs
  have cl : IsClosed {p : ℝ × ℝ | f p = 0} := isClosed_eq hf.continuous continuous_const
  have cm : Continuous (fun p : ℝ × ℝ => m*p.1) := by fun_prop
  obtain ⟨lo,hlo,L⟩ := selectRoot (U := U) (r := r)
    (P := fun p => f p = 0 ∧ p.2 ≤ m*p.1)
    (cl.inter (isClosed_le continuous_snd cm)) (by
      intro x hx
      obtain ⟨_,hmid,hneg,_,_⟩ := data x hx
      obtain ⟨t,ht,hz⟩ := intermediate_value_Icc' hmid.1 (hc x).continuousOn
        (show (0 : ℝ) ∈ Icc (f (x,m*x)) (f (x,-r)) from ⟨nonpos x hx,hneg.le⟩)
      have htK : t ∈ K := ⟨ht.1,ht.2.trans hmid.2⟩
      exact ⟨t,⟨htK,hz,ht.2⟩,fun b hb =>
        uniq x hx b t hb.1 htK hb.2.1 hz (.inl ⟨hb.2.2,ht.2⟩)⟩)
  obtain ⟨hi,hhi,H⟩ := selectRoot (U := U) (r := r)
    (P := fun p => f p = 0 ∧ m*p.1 ≤ p.2)
    (cl.inter (isClosed_le cm continuous_snd)) (by
      intro x hx
      obtain ⟨_,hmid,_,hpos,_⟩ := data x hx
      obtain ⟨t,ht,hz⟩ := intermediate_value_Icc hmid.2 (hc x).continuousOn
        (show (0 : ℝ) ∈ Icc (f (x,m*x)) (f (x,r)) from ⟨nonpos x hx,hpos.le⟩)
      have htK : t ∈ K := ⟨hmid.1.trans ht.1,ht.2⟩
      exact ⟨t,⟨htK,hz,ht.1⟩,fun b hb =>
        uniq x hx b t hb.1 htK hb.2.1 hz (.inr ⟨hb.2.2,ht.1⟩)⟩)
  refine ⟨U,lo,hi,ho,hu,hlo,hhi,base _ (L 0 hu).1 (L 0 hu).2.1,
    base _ (H 0 hu).1 (H 0 hu).2.1, ?_⟩
  intro x hx
  obtain ⟨_,zl,sl⟩ := L x hx
  obtain ⟨_,zh,sh⟩ := H x hx
  refine ⟨zl,zh,fun hn => ?_⟩
  have ne := ((data x hx).2.2.2.2 hn).ne
  exact ⟨sl.lt_of_ne (fun e => ne (e ▸ zl)), sh.lt_of_ne (fun e => ne (e.symm ▸ zh))⟩

end Saddle

theorem OMA.solution : type_of% @OMA.S_mo_460115_c2.main := by
  intro f m hf h0 hd h
  rcases mul_neg_iff.mp h with hp | hn
  · exact Saddle.positive hf h0 hd hp.1 hp.2
  · have dneg (g : ℝ → ℝ) :
        deriv (deriv (fun t => -g t)) 0 = -deriv (deriv g) 0 := by
      change deriv (deriv (-g)) 0 = _
      rw [deriv.neg', show (fun x => -deriv g x) = -deriv g from rfl, deriv.neg]
    have v := dneg (fun t => f (0,t))
    have w := dneg (fun t => f (t,m*t))
    obtain ⟨U,l,u,ho,hu,hl,hh,hl0,hh0,hr⟩ := Saddle.positive (f := -f) (m := m)
      hf.neg (by simp [h0]) (by simp [fderiv_neg,hd])
      (v.symm ▸ neg_pos.mpr hn.1) (w.symm ▸ neg_lt_zero.mpr hn.2)
    refine ⟨U,l,u,ho,hu,hl,hh,hl0,hh0,fun x hx => ?_⟩
    simpa using hr x hx
