import OMAStatements.S_mo_254138_c2

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
open OMA.S_mo_254138_c2

private lemma criterion (x : ℝ≥0 → ℝ) (T : ℝ≥0) (hx : Continuous x) :
    positiveVariation x T ≠ ∞ ↔ BoundedVariationOn x (Icc 0 T) := by
  constructor
  · intro h
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
      hx.continuousOn
    simp only [Real.norm_eq_abs] at hC
    apply ne_of_lt
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := 2 * (positiveVariation x T).toReal + 2*C))
    apply iSup_le
    rintro ⟨n, u, hu, hs⟩
    let d := fun i : ℕ => x (u (i+1)) - x (u i)
    have hp : ∑ i ∈ Finset.range n, max (d i) 0 ≤ (positiveVariation x T).toReal := by
      apply (ENNReal.ofReal_le_iff_le_toReal h).mp
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => le_max_right _ _)]
      exact le_iSup_of_le (f := fun p : ℕ × {v : ℕ → ℝ≥0 // Monotone v ∧ ∀ i, v i ∈ Icc 0 T} =>
        ∑ i ∈ Finset.range p.1, ENNReal.ofReal (max (x (p.2.1 (i+1)) - x (p.2.1 i)) 0))
        ⟨n, u, hu, hs⟩ le_rfl
    simp only [edist_dist, Real.dist_eq]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      ∑ i ∈ Finset.range n, |d i| =
          ∑ i ∈ Finset.range n, (2 * max (d i) 0 - d i) := by
            apply Finset.sum_congr rfl
            intro i _
            rcases le_total 0 (d i) with hi | hi
            · rw [abs_of_nonneg hi, max_eq_left hi]; ring
            · rw [abs_of_nonpos hi, max_eq_right hi]; ring
      _ ≤ _ := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        have ht : ∑ i ∈ Finset.range n, d i = x (u n) - x (u 0) :=
          Finset.sum_range_sub (fun i => x (u i)) n
        linarith [(abs_le.mp (hC _ (hs n))).1, (abs_le.mp (hC _ (hs 0))).2]
  · intro h
    apply ne_of_lt
    refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr h)
    apply iSup_le
    rintro ⟨n, u, hu, hs⟩
    refine le_trans ?_ (eVariationOn.sum_le (f := x) (n := n) hu hs)
    apply Finset.sum_le_sum
    intro i _
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (max_le (le_abs_self _) (abs_nonneg _))

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

private noncomputable def grid (T : ℝ≥0) (n i : ℕ) : ℝ≥0 := i * T / (n : ℝ≥0)^2

omit [IsProbabilityMeasure P] in
private lemma scaled (h : IsPreBrownianReal W P) (n : ℕ) (hn : 0 < n) (i : ℕ) :
    HasLaw (fun ω => (n : ℝ) * (W (grid T n (i+1)) ω - W (grid T n i) ω))
      (gaussianReal 0 T) P := by
  have hv : NNReal.mk ((n : ℝ)^2) (sq_nonneg _) *
      nndist (grid T n (i+1) : ℝ) (grid T n i : ℝ) = T := by
    apply NNReal.eq
    simp only [NNReal.coe_mul, coe_nndist, Real.dist_eq, grid, NNReal.coe_div,
      NNReal.coe_add, NNReal.coe_one, NNReal.coe_pow, NNReal.coe_natCast, Nat.cast_add, Nat.cast_one]
    rw [← sub_div, show ((i : ℝ)+1)*T - i*T = (T : ℝ) by ring,
      abs_of_nonneg (by positivity)]
    change (n : ℝ)^2 * ((T : ℝ) / (n : ℝ)^2) = T
    field_simp
  have hz := gaussianReal_const_mul (h.hasLaw_sub (grid T n (i+1)) (grid T n i)) (n : ℝ)
  erw [hv, mul_zero] at hz
  exact hz

private noncomputable def inc (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n i : ℕ) (ω : Ω) : ℝ :=
  |W (grid T n (i+1)) ω - W (grid T n i) ω|

/- 若所有网格上的绝对增量和在事件 A 上都不超过 K，且 P(A) > 0，
取零点邻域 U 使 N(0,T)(U) < P(A)。在 n² 等分下，每个增量乘 n
都服从 N(0,T)，所以每个绝对增量在 A 上的积分至少是 c/n，
其中 c > 0 与 n 无关。求和后与 K P(A) 矛盾。 -/
private lemma unbounded (h : IsPreBrownianReal W P) (hT : 0 < T) (K : ℕ) :
    ∀ᵐ ω ∂P, ¬ ∀ n : ℕ, 0 < n → ∑ i ∈ Finset.range (n^2), inc W T n i ω ≤ (K : ℝ) := by
  rw [ae_iff]
  simp only [not_not]
  let A := {ω | ∀ n : ℕ, 0 < n → ∑ i ∈ Finset.range (n^2), inc W T n i ω ≤ (K : ℝ)}
  change P A = 0
  by_contra ha
  let G := gaussianReal 0 T
  have : NullSingletonClass G := nullSingletonClass_gaussianReal hT.ne'
  obtain ⟨U, hU, ho, hm⟩ := Set.exists_isOpen_lt_of_lt (μ := G) ({0} : Set ℝ) (P A)
    (by simpa using pos_of_ne_zero ha)
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp ho 0 (hU (by simp))
  have hd : 0 < P.real A - G.real U :=
    sub_pos.mpr ((ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr hm)
  obtain ⟨n, hn⟩ := exists_nat_gt (P.real A * K / (r * (P.real A - G.real U)))
  have hn' : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  have hn0 : 0 < n := by exact_mod_cast hn'
  let Q := P.restrict A
  have hint (i : ℕ) : Integrable (inc W T n i) Q :=
    ((h.integrable_eval _).sub (h.integrable_eval _)).abs.restrict
  have lower (i : ℕ) : r / n * (P.real A - G.real U) ≤ ∫ ω, inc W T n i ω ∂Q := by
    let Z := fun ω => (n : ℝ) * (W (grid T n (i+1)) ω - W (grid T n i) ω)
    have hz : P.real {ω | Z ω ∈ U} = G.real U :=
      (scaled (T := T) h n hn0 i).measureReal_eq (p := fun x => x ∈ U) ho.measurableSet
    let B := {ω | r / n ≤ inc W T n i ω}
    have sub : univ ⊆ {ω | Z ω ∈ U} ∪ B := by
      intro ω _
      by_cases hw : r / n ≤ inc W T n i ω
      · exact Or.inr hw
      left
      apply hb
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      dsimp [Z]
      rw [abs_mul, abs_of_pos hn', mul_comm]
      exact (lt_div_iff₀ hn').mp (lt_of_not_ge hw)
    have hq : Q.real {ω | Z ω ∈ U} ≤ G.real U := by
      rw [← hz]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_le_self _)
    have hu := (measureReal_mono (μ := Q) sub).trans (measureReal_union_le _ _)
    have he : Q.real univ = P.real A := measureReal_restrict_apply_univ _
    refine le_trans (mul_le_mul_of_nonneg_left (show P.real A - G.real U ≤ Q.real B by
      linarith) (by positivity : 0 ≤ r / (n : ℝ))) ?_
    exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hint i) _
  have hi := integrable_finsetSum (Finset.range (n^2)) (fun i _ => hint i)
  have upper : (∫ ω, ∑ i ∈ Finset.range (n^2), inc W T n i ω ∂Q) ≤ ∫ _ω, (K : ℝ) ∂Q := by
    apply integral_mono_ae hi (integrable_const _)
    apply (ae_restrict_iff₀ (nullMeasurableSet_le hi.aemeasurable aemeasurable_const)).mpr
    exact ae_of_all _ fun ω hw => hw n hn0
  rw [integral_finsetSum _ (fun i _ => hint i), integral_const, smul_eq_mul,
    show Q.real univ = P.real A from measureReal_restrict_apply_univ _] at upper
  have bound := (Finset.sum_le_sum (s := Finset.range (n^2)) (fun i _ => lower i)).trans upper
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow] at bound
  have bad := (div_lt_iff₀ (mul_pos hr hd)).mp hn
  apply (not_lt_of_ge bound)
  convert bad using 1
  field_simp

/- 把布朗运动的网格变差控制在 X 的总变差与漂移绝对值积分之和以内，
再除以波动率的绝对值。 -/
private lemma pathBound (x w : ℝ≥0 → ℝ) (μ : ℝ → ℝ → ℝ) (σ : ℝ)
    (hx : BoundedVariationOn x (Icc 0 T))
    (hf : IntervalIntegrable (fun s : ℝ => μ s (x s.toNNReal)) volume 0 T)
    (he : ∀ t ∈ Icc 0 T, x t = x 0 + drift μ x t + σ * w t)
    (n : ℕ) (hn : 0 < n) :
    |σ| * (∑ i ∈ Finset.range (n^2), |w (grid T n (i+1)) - w (grid T n i)|) ≤
      (eVariationOn x (Icc 0 T)).toReal +
        ∫ s in (0 : ℝ)..(T : ℝ), |μ s (x s.toNNReal)| := by
  let u := grid T n
  have hu : Monotone u := by
    intro i j hij
    dsimp [u, grid]
    gcongr
  have h0 : u 0 = 0 := by simp [u, grid]
  have ht : u (n^2) = T := by
    simp only [u, grid, Nat.cast_pow]
    rw [mul_comm, mul_div_cancel_right₀ _ (by positivity)]
  have hs (i : ℕ) (hi : i ≤ n^2) : u i ∈ Icc 0 T :=
    ⟨bot_le, (hu hi).trans_eq ht⟩
  have hv : ∑ i ∈ Finset.range (n^2), |x (u (i+1)) - x (u i)| ≤
      (eVariationOn x (Icc 0 T)).toReal := by
    apply (ENNReal.ofReal_le_iff_le_toReal hx).mp
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
    simpa only [edist_dist, Real.dist_eq] using
      (eVariationOn.sum_le_of_monotoneOn_Iic (f := x) (hu.monotoneOn _) hs)
  let f := fun s : ℝ => μ s (x s.toNNReal)
  let F := fun t : ℝ≥0 => ∫ s in (0 : ℝ)..(t : ℝ), |f s|
  have step (a b : ℝ≥0) (hab : a ≤ b) (hb : b ≤ T) :
      |drift μ x b - drift μ x a| ≤ F b - F a := by
    have ha : IntervalIntegrable f volume 0 a := hf.mono_set (by
      rw [uIcc_of_le (by positivity), uIcc_of_le (by positivity)]
      exact Icc_subset_Icc le_rfl (by exact_mod_cast hab.trans hb))
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    have hi : IntervalIntegrable f volume a b := hf.mono_set (by
      rw [uIcc_of_le hab', uIcc_of_le (by positivity)]
      exact Icc_subset_Icc a.coe_nonneg (by exact_mod_cast hb))
    have e := intervalIntegral.integral_add_adjacent_intervals ha hi
    have e' := intervalIntegral.integral_add_adjacent_intervals ha.abs hi.abs
    change |(∫ s in (0 : ℝ)..(b : ℝ), f s) - (∫ s in (0 : ℝ)..(a : ℝ), f s)| ≤ _
    unfold F
    rw [← e, ← e', add_sub_cancel_left, add_sub_cancel_left]
    exact intervalIntegral.abs_integral_le_integral_abs hab'
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ Finset.range (n^2), (|x (u (i+1)) - x (u i)| + (F (u (i+1)) - F (u i))) := by
      apply Finset.sum_le_sum
      intro i hi
      have h1 := hs (i+1) (Finset.mem_range.mp hi)
      have h2 := hs i (Nat.le_of_lt (Finset.mem_range.mp hi))
      rw [← abs_mul]
      have eq : σ * (w (u (i+1)) - w (u i)) =
          (x (u (i+1)) - x (u i)) - (drift μ x (u (i+1)) - drift μ x (u i)) := by
        linarith [he _ h1, he _ h2]
      change |σ * (w (u (i+1)) - w (u i))| ≤ _
      rw [eq]
      exact (abs_sub _ _).trans (add_le_add le_rfl (step _ _ (hu (Nat.le_succ i)) h1.2))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_range_sub (fun i => F (u i)), h0, ht,
        show F 0 = 0 by simp [F], sub_zero]
      exact add_le_add hv le_rfl

theorem OMA.solution : type_of% @OMA.S_mo_254138_c2.main := by
  refine ⟨criterion, ?_⟩
  intro Ω m P p W X μ σ T hw hσ ht hs
  filter_upwards [hs, ae_all_iff.mpr (unbounded hw.toIsPreBrownianReal ht)] with ω hx hu
  by_contra hfin
  have bv := (criterion _ T hx.1).mp hfin
  obtain ⟨K, hK⟩ := exists_nat_gt (((eVariationOn (X · ω) (Icc 0 T)).toReal +
    ∫ s in (0 : ℝ)..(T : ℝ), |μ s (X s.toNNReal ω)|) / |σ|)
  apply hu K
  intro n hn
  apply le_trans _ hK.le
  rw [le_div_iff₀ (abs_pos.mpr hσ), mul_comm]
  exact pathBound (X · ω) (W · ω) μ σ bv hx.2.1 hx.2.2 n hn
