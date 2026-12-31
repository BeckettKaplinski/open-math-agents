import OMAStatements.S_mo_230176_c2

open OMA.S_mo_230176_c2 Set

private theorem compactTest (D : Set ℝ) {ι : Type} (P : ι → (ℝ → ℝ) → Prop)
    (hc : ∀ i, IsClosed {v | P i v}) :
    (∃ f : ℝ → ℝ, (∃ a ∈ D, ∃ b ∈ D, f a ≠ f b) ∧ ∀ i, P i f) ↔ FiniteTest D P := by
  constructor
  · rintro ⟨f, ⟨a, ha, b, hb, hn⟩, hf⟩
    choose B hB using fun x => exists_nat_gt |f x|
    refine ⟨B, a, b, dist (f a) (f b), ha, hb, dist_pos.mpr hn, fun F =>
      ⟨f, fun x => abs_le.mp (hB x).le, le_rfl, fun i _ => hf i⟩⟩
  · rintro ⟨B, a, b, δ, ha, hb, hd, hF⟩
    let K := univ.pi (fun x => Icc (-(B x : ℝ)) (B x : ℝ))
    have hk : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hs : IsClosed {v : ℝ → ℝ | δ ≤ dist (v a) (v b)} :=
      isClosed_le continuous_const ((continuous_apply a).dist (continuous_apply b))
    obtain ⟨f, ⟨_, hsep⟩, hf⟩ := (hk.inter_right hs).inter_iInter_nonempty
      (fun i => {v | P i v}) hc (by
        intro F
        obtain ⟨v, hv, hdv, hp⟩ := hF F
        exact ⟨v, ⟨mem_pi.mpr (fun x _ => hv x), hdv⟩, mem_iInter₂.mpr hp⟩)
    exact ⟨f, ⟨a, ha, b, hb, dist_pos.mp (hd.trans_le hsep)⟩, mem_iInter.mp hf⟩

private theorem contLabels {D : Set ℝ} (s : sums D) :
    Continuous (fun v : ℝ → ℝ => labels v s) := by
  unfold labels
  fun_prop

private theorem realization (D A U) (f : ℝ → ℝ) :
    Realizes D A U f ↔ (∃ a ∈ D, ∃ b ∈ D, f a ≠ f b) ∧
      ∀ s : sums D, labels f s ∈ graph A U := by
  exact and_congr_right fun _ => ⟨fun h s =>
    h _ s.property.1 _ s.property.2.1 s.property.2.2,
    fun h x hx y hy hxy => h ⟨(x,y), hx, hy, hxy⟩⟩

private theorem boxes (D A U) :
    (∃ f, Realizes D A U f) ↔ BoxTest D (graph A U) := by
  let G := graph A U
  let I := sums D × (↥(Gᶜ))
  have aux (r : I → ℝ) := compactTest D (fun i v => r i ≤ dist (labels v i.1) i.2.val)
    (fun i => isClosed_le continuous_const ((contLabels i.1).dist continuous_const))
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨hne, hg⟩ := (realization D A U f).mp hf
    let r : I → ℝ := fun i => dist (labels f i.1) i.2.val
    refine ⟨r, fun i => dist_pos.mpr ?_, (aux r).mp ⟨f, hne, fun _ => le_rfl⟩⟩
    exact fun he => i.2.property (he ▸ hg i.1)
  · rintro ⟨r, hr, h⟩
    obtain ⟨f, hne, hf⟩ := (aux r).mpr h
    refine ⟨f, (realization D A U f).mpr ⟨hne, fun s => ?_⟩⟩
    by_contra hn
    have hpos : 0 < dist (labels f s) (labels f s) :=
      (hr (s, ⟨labels f s, hn⟩)).trans_le (hf _)
    simp at hpos

theorem OMA.solution : type_of% @OMA.S_mo_230176_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro D A U _
    refine ⟨boxes D A U, fun hc => ?_, ?_⟩
    · simp only [realization]
      exact compactTest D (fun s : sums D => fun v => labels v s ∈ graph A U)
        (fun s => hc.preimage (contLabels s))
    intro f hf hd h0 df hn du x hx y hy hs
    have chain (a : ℝ) (ha : a ∈ D) (b : ℝ) (hb : b ∈ D) (hab : a + b ∈ D) :
        deriv f (a + b) = deriv (U (f a)) (f b) * deriv f b := by
      have hu := du _ _ (hf.2 a ha b hb hab).1
      have hc : Continuous (fun t : ℝ => a + t) := continuous_const.add continuous_id
      apply ((df _ hab).hasDerivAt.comp_const_add a b).unique
      apply (hu.hasDerivAt.comp b (df b hb).hasDerivAt).congr_of_eventuallyEq
      filter_upwards [hd.mem_nhds hb, hc.continuousAt (hd.mem_nhds hab)] with t ht hat
      exact (hf.2 a ha t ht hat).2
    have axis (a : ℝ) (ha : a ∈ D) :
        deriv f a = deriv (U (f a)) (f 0) * deriv f 0 := by
      simpa only [add_zero] using chain a ha 0 h0 (by simpa using ha)
    rw [← (hf.2 x hx y hy hs).2]
    apply mul_right_cancel₀ hn
    rw [← axis _ hs, mul_assoc, ← axis _ hy, chain x hx y hy hs]
  · refine ⟨⟨0, by simp, Real.pi / 4, ?_, by simp [Real.tan_pi_div_four]⟩, ?_⟩
    · change Real.cos (Real.pi / 4) ≠ 0
      rw [Real.cos_pi_div_four]
      positivity
    intro x hx y hy hs
    change Real.cos x ≠ 0 at hx
    change Real.cos y ≠ 0 at hy
    change Real.cos (x + y) ≠ 0 at hs
    have h : 1 - Real.tan x * Real.tan y =
        Real.cos (x + y) / (Real.cos x * Real.cos y) := by
      rw [Real.cos_add, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
      field_simp
    have hn := div_ne_zero hs (mul_ne_zero hx hy)
    refine ⟨show 1 - Real.tan x * Real.tan y ≠ 0 from h.symm ▸ hn, ?_⟩
    dsimp only
    rw [h, eq_div_iff hn, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos,
      Real.tan_eq_sin_div_cos, Real.sin_add]
    field_simp
  · rintro ⟨f, ⟨a, _, b, _, hab⟩, hf⟩
    have law (x y : ℝ) := (hf x trivial y trivial trivial).2
    have he : f 0 ≠ 0 := by
      intro hz
      have z (x : ℝ) : f x = 0 := by simpa [hz] using law x 0
      exact hab ((z a).trans (z b).symm)
    have nz (x : ℝ) : f x ≠ 0 := by
      intro hz
      exact he (by simpa [hz] using law x (-x))
    have iden (x : ℝ) : 1 = f 0 * (f x + f 0) := by
      apply mul_left_cancel₀ (nz x)
      simpa only [add_zero, mul_one, mul_assoc] using law x 0
    exact hab (add_right_cancel (mul_left_cancel₀ he ((iden a).symm.trans (iden b))))
