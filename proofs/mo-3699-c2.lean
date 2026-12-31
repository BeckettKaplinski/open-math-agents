import OMAStatements.S_mo_3699_c2

open Real OMA.S_mo_3699_c2 intervalIntegral

private theorem unboundedTime (B : ℝ) :
    ∃ θ ∈ W 2 2 (fun x => x - 1) 0, T 2 2 θ < B := by
  let n := 1 - 4 * B
  let θ := fun x : ℝ => π + arctan (n * (x - 1))
  have hd : ContDiff ℝ 1 θ :=
    contDiff_const.add (contDiff_arctan.comp (contDiff_const.mul
      (contDiff_id.sub contDiff_const)))
  have hc (x : ℝ) : cos (θ x) = -(1 / √(1 + (n * (x - 1)) ^ 2)) := by
    simp [θ, cos_add, cos_arctan]
  have hn (x : ℝ) : 2 * cos (θ x) < 0 := by
    rw [hc]
    exact mul_neg_of_pos_of_neg (by norm_num) (neg_neg_of_pos (by positivity))
  refine ⟨θ, ⟨hd.contDiffOn, fun x _ => (hn x).ne, ?_⟩, ?_⟩
  · let f := fun x : ℝ => (2 * sin (θ x) + (x - 1)) / (2 * cos (θ x))
    have hr : (fun x => f (2 - x)) = fun x => -f x := by
      funext x
      simp only [f, θ, show n * (2 - x - 1) = -(n * (x - 1)) by ring,
        arctan_neg, sin_add, cos_add, sin_pi, cos_pi, sin_neg, cos_neg]
      ring
    have h := integral_comp_sub_left (a := 0) (b := 2) f 2
    rw [hr, integral_neg, sub_self, sub_zero] at h
    change (∫ x in (0 : ℝ)..2, f x) = 0
    linarith
  · let g := fun x : ℝ => 1 / (2 * cos (θ x))
    have hg : Continuous g :=
      continuous_const.div (continuous_const.mul (Real.continuous_cos.comp hd.continuous)) (fun x => (hn x).ne)
    change (∫ x in (0 : ℝ)..2, g x) < B
    rw [← integral_add_adjacent_intervals (hg.intervalIntegrable 0 1)
      (hg.intervalIntegrable 1 2)]
    have hl : (∫ x in (0 : ℝ)..1, g x) ≤ ∫ _ in (0 : ℝ)..1, (0 : ℝ) :=
      integral_mono_on zero_le_one (hg.intervalIntegrable _ _) intervalIntegrable_const
        (fun x _ => (div_neg_of_pos_of_neg one_pos (hn x)).le)
    have hu : (∫ x in (1 : ℝ)..2, g x) ≤ ∫ x in (1 : ℝ)..2, (-n / 2) * (x - 1) := by
      apply integral_mono_on (by norm_num) (hg.intervalIntegrable _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      intro x _
      have h : n * (x - 1) ≤ √(1 + (n * (x - 1)) ^ 2) :=
        le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith))
      dsimp [g]
      rw [hc]
      simp only [one_div, mul_inv_rev, inv_neg, inv_inv]
      linarith
    rw [integral_const_mul, integral_sub ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _)
      intervalIntegrable_const, integral_id, integral_const] at hu
    rw [integral_const] at hl
    norm_num [smul_eq_mul, n] at hu hl
    linarith

private theorem calibration {s k w a b : ℝ} (hs : 0 < s) (hp : 0 < 1 - k * w)
    (ha : 0 < cos a) (hb : 0 < cos b) (he : sin a = k * s / (1 - k * w)) :
    1 / (s * cos a) - k * ((s * sin a + w) / (s * cos a)) ≤
    1 / (s * cos b) - k * ((s * sin b + w) / (s * cos b)) := by
  have h (t : ℝ) (ht : 0 < cos t) :
      1 / (s * cos t) - k * ((s * sin t + w) / (s * cos t)) =
      (1 - k * w) * (1 - sin a * sin t) / (s * cos t) := by
    rw [he]
    field_simp
    ring
  rw [h a ha, h b hb, show 1 - sin a * sin a = cos a * cos a by
    nlinarith [sin_sq_add_cos_sq a]]
  have hcos := cos_le_one (a - b)
  rw [cos_sub] at hcos
  have hh : cos a * cos b ≤ 1 - sin a * sin b := by linarith
  calc
    _ = (1 - k * w) * (cos a * cos b) / (s * cos b) := by field_simp
    _ ≤ _ := by gcongr

theorem OMA.solution : type_of% @OMA.S_mo_3699_c2.main := by
  refine ⟨unboundedTime, ?_⟩
  intro L s y k v hL hs hv hk hy
  let r := fun x => k * s / (1 - k * v x)
  have hp (x) (hx : x ∈ Set.Icc 0 L) : 0 < 1 - k * v x :=
    lt_of_le_of_lt (abs_nonneg _) (hk x hx)
  have hr (x) (hx : x ∈ Set.Icc 0 L) : -1 < r x ∧ r x < 1 := by
    apply abs_lt.mp
    dsimp [r]
    rw [abs_div, abs_of_pos (hp x hx), div_lt_iff₀ (hp x hx), one_mul]
    exact hk x hx
  have hd : ContDiffOn ℝ 1 r (Set.Icc 0 L) :=
    contDiffOn_const.div (contDiffOn_const.sub (contDiffOn_const.mul hv))
      (fun x hx => (hp x hx).ne')
  have ha : angle s k v ∈ forward L s v y := by
    have hc (x) (hx : x ∈ Set.Icc 0 L) : 0 < cos (angle s k v x) := by
      change 0 < cos (arcsin (r x))
      rw [cos_arcsin]
      apply Real.sqrt_pos_of_pos
      obtain ⟨h₁, h₂⟩ := hr x hx
      nlinarith
    refine ⟨⟨?_, fun x hx => (mul_pos hs (hc x hx)).ne', hy⟩, hc⟩
    intro x hx
    obtain ⟨h₁, h₂⟩ := hr x hx
    exact (contDiffAt_arcsin h₁.ne' h₂.ne).comp_contDiffWithinAt x (hd x hx)
  refine ⟨ha, ?_⟩
  intro θ hθ
  let t := fun (u : ℝ → ℝ) x => 1 / (s * cos (u x))
  let c := fun (u : ℝ → ℝ) x => (s * sin (u x) + v x) / (s * cos (u x))
  have hi (u) (hu : u ∈ forward L s v y) :
      IntervalIntegrable (t u) MeasureTheory.volume 0 L ∧
      IntervalIntegrable (c u) MeasureTheory.volume 0 L := by
    have h := hu.1.1.continuousOn
    have hden := continuousOn_const (c := s) |>.mul (Real.continuous_cos.comp_continuousOn h)
    exact ⟨ContinuousOn.intervalIntegrable_of_Icc hL.le
      (continuousOn_const.div hden hu.1.2.1),
      ContinuousOn.intervalIntegrable_of_Icc hL.le
        (((continuousOn_const.mul (Real.continuous_sin.comp_continuousOn h)).add
          hv.continuousOn).div hden hu.1.2.1)⟩
  obtain ⟨ht, hc⟩ := hi (angle s k v) ha
  obtain ⟨ht', hc'⟩ := hi θ hθ
  have hm := integral_mono_on hL.le (ht.sub (hc.const_mul k)) (ht'.sub (hc'.const_mul k))
    (fun x hx => calibration hs (hp x hx) (ha.2 x hx) (hθ.2 x hx)
      (sin_arcsin (hr x hx).1.le (hr x hx).2.le))
  rw [integral_sub ht (hc.const_mul k), integral_sub ht' (hc'.const_mul k),
    integral_const_mul, integral_const_mul] at hm
  change T L s (angle s k v) - k * C L s v (angle s k v) ≤
    T L s θ - k * C L s v θ at hm
  rw [hy, hθ.1.2.2] at hm
  exact (sub_le_sub_iff_right _).mp hm
