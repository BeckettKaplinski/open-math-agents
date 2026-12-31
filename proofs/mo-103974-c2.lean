import OMAStatements.S_mo_103974_c2

open OMA.S_mo_103974_c2

private lemma rounding (t u : ℝ) (hu : 0 < u) :
    |(⌊t * u⌋ : ℝ) / u - t| ≤ 1 / u := by
  rw [div_sub' hu.ne', abs_div, abs_of_pos hu]
  apply div_le_div_of_nonneg_right _ hu.le
  rw [abs_le]
  constructor <;> linarith [Int.floor_le (t * u), Int.lt_floor_add_one (t * u)]

private lemma approxGrid (z : ℂ) (hz : 0 ≤ z.re) (n : ℕ) (hn : 0 < (n : ℝ)) :
    ∃ i j : ℤ, 0 ≤ i ∧ ‖grid n i j - z‖ ≤ 2 / n := by
  refine ⟨⌊z.re * n⌋, ⌊z.im * n⌋, Int.floor_nonneg.mpr (mul_nonneg hz hn.le), ?_⟩
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  exact (add_le_add (rounding z.re n hn) (rounding z.im n hn)).trans (by apply le_of_eq; ring)

private lemma expDiff (u v : ℂ) (h : ‖u - v‖ ≤ 1) :
    ‖Complex.exp u - Complex.exp v‖ ≤ 2 * ‖u - v‖ * ‖Complex.exp v‖ := by
  have e : Complex.exp u - Complex.exp v =
      (Complex.exp (u - v) - 1) * Complex.exp v := by
    rw [sub_mul, ← Complex.exp_add, sub_add_cancel, one_mul]
  rw [e, norm_mul]
  exact mul_le_mul_of_nonneg_right (Complex.norm_exp_sub_one_le h) (norm_nonneg _)

private lemma makeCert (a b c : ℂ) (k R : ℝ) (hr : 0 ≤ R)
    (h : ∀ z, value a b c k z = 0 → z.re < 0) : certificate a b c k R := by
  let S := Metric.closedBall (0 : ℂ) (R + 1) ∩ {z : ℂ | 0 ≤ z.re}
  have hs : IsCompact S := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const Complex.continuous_re)
  have h0 : (0 : ℂ) ∈ S := ⟨Metric.mem_closedBall_self (by linarith), by simp⟩
  have hc : Continuous (fun z => ‖value a b c k z‖) := by unfold value; fun_prop
  obtain ⟨x, hx, hmin⟩ := hs.exists_isMinOn ⟨0, h0⟩ hc.continuousOn
  have hp : 0 < ‖value a b c k x‖ := norm_pos_iff.mpr fun e => (h x e).not_ge hx.2
  obtain ⟨n, hn⟩ := exists_nat_gt (max (max 2 (2 * |k|)) (2 * bound b c k R / ‖value a b c k x‖))
  obtain ⟨h12, h3⟩ := max_lt_iff.mp hn
  obtain ⟨h1, h2⟩ := max_lt_iff.mp h12
  refine ⟨n, h1.le, h2.le, fun i j hi hij => ?_⟩
  have hg : grid n i j ∈ S := by
    refine ⟨by simpa [Metric.mem_closedBall] using hij, ?_⟩
    change 0 ≤ (i : ℝ) / n
    positivity
  apply lt_of_lt_of_le _ (hmin hg)
  rw [div_lt_iff₀ (by linarith : 0 < (n : ℝ)), mul_comm _ (n : ℝ)]
  exact (div_lt_iff₀ hp).mp h3

private lemma negExp (z : ℂ) (hz : 0 ≤ z.re) : ‖Complex.exp (-z)‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.neg_re]
  exact neg_nonpos.mpr hz

private lemma scaledExp (z : ℂ) (k R : ℝ) (hz : 0 ≤ z.re) (hr : ‖z‖ ≤ R) :
    ‖Complex.exp (-((k : ℂ) * z))‖ ≤ Real.exp (max 0 (-k) * R) := by
  rw [Complex.norm_exp, Real.exp_le_exp, Complex.neg_re, Complex.re_ofReal_mul, ← neg_mul]
  exact mul_le_mul (le_max_right _ _) ((Complex.re_le_norm z).trans hr) hz (le_max_left _ _)

private lemma exclude (a b c : ℂ) (k R : ℝ) (hc : certificate a b c k R)
    (z : ℂ) (hz : 0 ≤ z.re) (hr : ‖z‖ ≤ R) (he : value a b c k z = 0) : False := by
  obtain ⟨n, hn, hk, test⟩ := hc
  have hp : 0 < (n : ℝ) := by linarith
  obtain ⟨i, j, hi, hd⟩ := approxGrid z hz n hp
  let w := grid n i j
  change ‖w - z‖ ≤ 2 / n at hd
  have hd1 : ‖w - z‖ ≤ 1 := hd.trans ((div_le_iff₀ hp).mpr (by linarith))
  have hw : ‖w‖ ≤ R + 1 := by
    calc
      _ = ‖z + (w - z)‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hr hd1)
  have hb : ‖Complex.exp (-w) - Complex.exp (-z)‖ ≤ 2 * (2 / n) := by
    have e : ‖-w - -z‖ = ‖w - z‖ := by rw [show -w - -z = -(w - z) by ring, norm_neg]
    apply (expDiff _ _ (e.le.trans hd1)).trans
    rw [e]
    simpa using mul_le_mul (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2))
      (negExp z hz) (norm_nonneg _) (by positivity)

  have hck : ‖-((k : ℂ) * w) - -((k : ℂ) * z)‖ ≤ |k| * (2 / n) := by
    rw [show -((k : ℂ) * w) - -((k : ℂ) * z) = -((k : ℂ) * (w - z)) by ring,
        norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)
  have hk1 : |k| * (2 / (n : ℝ)) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ hp]
    linarith
  have hce : ‖Complex.exp (-((k : ℂ) * w)) - Complex.exp (-((k : ℂ) * z))‖ ≤
      2 * (|k| * (2 / n)) * Real.exp (max 0 (-k) * R) :=
    (expDiff _ _ (hck.trans hk1)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hck (by norm_num)) (scaledExp z k R hz hr)
        (norm_nonneg _) (by positivity))
  apply (test i j hi hw).not_ge
  change ‖value a b c k w‖ ≤ _
  have eq : value a b c k w = w - z + b * (Complex.exp (-w) - Complex.exp (-z)) +
      c * (Complex.exp (-((k : ℂ) * w)) - Complex.exp (-((k : ℂ) * z))) := by
    calc
      _ = value a b c k w - value a b c k z := by rw [he, sub_zero]
      _ = _ := by unfold value; ring
  rw [eq]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  rw [norm_mul, norm_mul]
  apply (add_le_add (add_le_add hd (mul_le_mul_of_nonneg_left hb (norm_nonneg b)))
    (mul_le_mul_of_nonneg_left hce (norm_nonneg c))).trans
  unfold bound
  apply le_of_eq
  ring

theorem OMA.solution : type_of% @OMA.S_mo_103974_c2.main := by
  intro a b c k
  change (∀ z : ℂ, value a b c k z = 0 → z.re < 0) ↔ _
  constructor
  · intro h
    split
    · exact makeCert a b c k _ (by positivity) h
    · intro m
      exact makeCert a b c k _ (by positivity) h
  · intro hc z he
    by_contra! hz
    split at hc
    · rename_i hk
      apply exclude a b c k _ hc z hz _ he
      have hz' : z = -(a + b * Complex.exp (-z) + c * Complex.exp (-((k : ℂ) * z))) := by
        apply eq_neg_of_add_eq_zero_left
        unfold value at he
        simpa only [add_assoc] using he
      have h1 : ‖Complex.exp (-((k : ℂ) * z))‖ ≤ 1 := by
        apply negExp
        rw [Complex.re_ofReal_mul]
        exact mul_nonneg hk hz
      calc
        ‖z‖ = ‖a + b * Complex.exp (-z) + c * Complex.exp (-((k : ℂ) * z))‖ :=
          (congrArg norm hz').trans (norm_neg _)
        _ ≤ _ := by
          apply (norm_add_le _ _).trans
          apply add_le_add
          · apply (norm_add_le _ _).trans
            rw [norm_mul]
            exact add_le_add le_rfl (mul_le_of_le_one_right (norm_nonneg _) (negExp z hz))
          · rw [norm_mul]
            exact mul_le_of_le_one_right (norm_nonneg _) h1
    · obtain ⟨m, hm⟩ := exists_nat_gt ‖z‖
      exact exclude a b c k m (hc m) z hz hm.le he
