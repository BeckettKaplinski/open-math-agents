import OMAStatements.S_mo_121134_c2

open MeasureTheory Set Filter Asymptotics OMA.S_mo_121134_c2
open scoped Topology

private theorem bessel : ∀ᶠ x in 𝓝 (0 : ℝ), J₀ x ≠ 0 := by
  have hc : Continuous J₀ := by
    unfold J₀
    apply Continuous.div_const
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x θ : ℝ => Real.cos (x * Real.sin θ)) (by unfold Function.uncurry; fun_prop) _ _
  exact hc.continuousAt.eventually_ne (by simp [J₀, Real.pi_ne_zero])

private theorem sine {a : ℝ} : ∀ᶠ x in 𝓝[≠] a, Real.sin x ≠ 0 := by
  by_cases h : Real.sin a = 0
  · have ht : Tendsto (fun x : ℝ => x - a) (𝓝[≠] a) (𝓝 0) := by
      simpa using (continuousWithinAt_id (s := {a}ᶜ) (x := a)).sub_const a
    filter_upwards [ht.eventually (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos),
      self_mem_nhdsWithin] with x hx hn
    intro he
    apply sub_ne_zero.mpr (show x ≠ a from hn)
    exact (Real.sin_eq_zero_iff_of_lt_of_lt hx.1 hx.2).mp (by simp [Real.sin_sub, he, h])
  · exact (Real.continuous_sin.continuousAt.eventually_ne h).filter_mono nhdsWithin_le_nhds

private theorem diverges {f : ℝ → ℂ} {p : ℝ} {A : ℂ} (ha : A ≠ 0)
    (ht : Tendsto (fun k : ℝ => ((k - p : ℝ) : ℂ) * f k) (𝓝[≠] p) (𝓝 A)) :
    ¬ Integrable f := by
  intro hi
  apply not_intervalIntegrable_of_sub_inv_isBigO_punctured (f := f) (c := p)
    (a := p) (b := p + 1) _ (by linarith) left_mem_uIcc (hi.intervalIntegrable)
  refine isBigO_iff.mpr ⟨(‖A‖ / 2)⁻¹, ?_⟩
  have hp := norm_pos_iff.mpr ha
  filter_upwards [ht.norm.eventually (lt_mem_nhds (show ‖A‖ / 2 < ‖A‖ by linarith)),
    self_mem_nhdsWithin] with k hk hn
  change ‖A‖ / 2 < ‖((k - p : ℝ) : ℂ) * f k‖ at hk
  rw [norm_mul, Complex.norm_real] at hk
  rw [norm_inv, le_inv_mul_iff₀ (by positivity), ← div_eq_mul_inv,
    div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (show k ≠ p from hn))), mul_comm ‖f k‖]
  exact hk.le

/-- Scaling the shrinking interval to [1,2] keeps the limit integrand continuous. -/
private theorem dyadic {f G : ℝ → ℂ} {p : ℝ} (hc : Continuous G)
    (h : ∀ k > p, G k = ((k - p : ℝ) : ℂ) * f k) :
    Tendsto (fun t : ℝ => ∫ k in p + t..p + 2 * t, f k)
      (𝓝[>] 0) (𝓝 ((Real.log 2 : ℂ) * G p)) := by
  let H := fun t x : ℝ => (((max 1 x)⁻¹ : ℝ) : ℂ) * G (p + t * x)
  have hu : Continuous (Function.uncurry H) := by
    have hn (x : ℝ × ℝ) : max 1 x.2 ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
    unfold Function.uncurry H
    fun_prop (disch := exact hn _)
  have ht := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := H) hu 1 2).continuousWithinAt (x := 0) (s := Ioi 0)
  have he : (∫ x in (1 : ℝ)..2, H 0 x) = (Real.log 2 : ℂ) * G p := by
    calc
      _ = ∫ x in (1 : ℝ)..2, ((x⁻¹ : ℝ) : ℂ) * G p := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hx
        simp [H, max_eq_right hx.1]
      _ = _ := by
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
          integral_inv_of_pos (by norm_num) (by norm_num), div_one]
  rw [← he]
  apply ht.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht'
  change 0 < t at ht'
  have sub := intervalIntegral.smul_integral_comp_add_mul (a := 1) (b := 2) f t p
  rw [mul_one, mul_comm t 2] at sub
  rw [← sub, ← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hx
  have hx' : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
  dsimp only [H]
  rw [max_eq_right hx.1, h _ (by nlinarith), add_sub_cancel_left, Complex.real_smul,
    ← mul_assoc, ← Complex.ofReal_mul, mul_comm t x, inv_mul_cancel_left₀ hx'.ne']

private theorem pole (R r L z ω c ρ p : ℝ) (hp : 0 < p)
    (he : ρ ^ 2 + p ^ 2 = (ω / c) ^ 2) (hr : 0 < ρ) (hl : L ≠ 0)
    (hR : J₀ (ρ * R) ≠ 0) (hb : J₀ (ρ * r) ≠ 0) (hs : Real.sin (L * p / 2) ≠ 0) :
    ∃ A : ℂ, A ≠ 0 ∧ Tendsto
      (fun k : ℝ => ((k - p : ℝ) : ℂ) * kernel R r L z ω c ρ k) (𝓝[≠] p) (𝓝 A) ∧
      Tendsto (fun t : ℝ => ∫ k in p + t..p + 2 * t, kernel R r L z ω c ρ k)
        (𝓝[>] 0) (𝓝 ((Real.log 2 : ℂ) * A)) := by
  let N := fun k : ℝ =>
    (((1 / (2 * Real.pi)) ^ 2 * J₀ (ρ * R) * J₀ (ρ * r) *
      L * Real.sinc (L * k / 2) * ρ : ℝ) : ℂ) * Complex.exp (Complex.I * k * z)
  have hN : Continuous N := by unfold N; fun_prop
  have hpp : ((-(p + p) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast neg_ne_zero.mpr (by linarith : p + p ≠ 0)
  have cancel (k : ℝ) (hk : k ≠ p) :
      N k / ((-(k + p) : ℝ) : ℂ) = ((k - p : ℝ) : ℂ) * kernel R r L z ω c ρ k := by
    have hn : ((k - p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hk)
    change N k / ((-(k + p) : ℝ) : ℂ) = _ * (N k / _)
    rw [← he, show ρ ^ 2 + p ^ 2 - (ρ ^ 2 + k ^ 2) = (k - p) * -(k + p) by ring,
      Complex.ofReal_mul, ← mul_div_assoc, mul_div_mul_left _ _ hn]

  refine ⟨N p / ((-(p + p) : ℝ) : ℂ), div_ne_zero ?_ hpp, ?_, ?_⟩
  · unfold N
    rw [Real.sinc_of_ne_zero (by exact div_ne_zero (mul_ne_zero hl hp.ne') two_ne_zero)]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by
      have := Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) hR) hb) hl) (div_ne_zero hs (by positivity))) hr.ne'))
      (Complex.exp_ne_zero _)
  · have ht : ContinuousAt (fun k : ℝ => N k / ((-(k + p) : ℝ) : ℂ)) p :=
      hN.continuousAt.div (by fun_prop) hpp
    apply (ht.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with k hk
    exact cancel k hk
  · let G := fun k : ℝ => N k / ((-max p (k + p) : ℝ) : ℂ)
    have hG : Continuous G := by
      apply hN.div (by fun_prop)
      intro k
      exact Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr (lt_of_lt_of_le hp (le_max_left _ _)).ne')
    have hv : G p = N p / ((-(p + p) : ℝ) : ℂ) := by
      unfold G
      rw [max_eq_right (by linarith : p ≤ p + p)]
    rw [← hv]
    apply dyadic hG
    intro k hk
    unfold G
    rw [max_eq_right (by linarith : p ≤ k + p)]
    exact cancel k hk.ne'

theorem OMA.solution : type_of% @OMA.S_mo_121134_c2.main := by
  intro R r L z ω c hw hc hl
  let q := (ω / c) ^ 2
  have hq : 0 < q := sq_pos_of_ne_zero (div_ne_zero hw hc)
  let p := fun x : ℝ => Real.sqrt (q - x ^ 2)
  let a := fun x : ℝ => L * p x / 2
  have ha : Tendsto a (𝓝[>] 0) (𝓝[≠] (a 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(show Continuous a by unfold a p; fun_prop).continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin, (show Continuous (fun x : ℝ => x ^ 2) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.eventually (gt_mem_nhds (by simpa using hq : (0 : ℝ) ^ 2 < q))] with x hx hlt
    change 0 < x at hx
    change x ^ 2 < q at hlt
    intro he
    change L * p x / 2 = L * p 0 / 2 at he
    have he' : p x = p 0 := mul_left_cancel₀ hl (by linarith)
    unfold p at he'
    have hh := Real.sq_sqrt (sub_nonneg.mpr hlt.le)
    rw [he'] at hh
    simp [Real.sq_sqrt hq.le] at hh
    nlinarith
  have ht (b : ℝ) : Tendsto (fun x : ℝ => x * b) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuousWithinAt_id (s := Ioi (0 : ℝ)) (x := 0)).tendsto.mul_const b
  have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < p x ∧ J₀ (x * R) ≠ 0 ∧ J₀ (x * r) ≠ 0 ∧
      Real.sin (a x) ≠ 0 := by
    have hp0 : 0 < p 0 := by simpa [p] using Real.sqrt_pos.mpr hq
    exact ((show Continuous p by unfold p; fun_prop).continuousWithinAt.eventually
      (lt_mem_nhds hp0)).and (((ht R).eventually bessel).and
        (((ht r).eventually bessel).and (ha.eventually sine)))
  obtain ⟨δ, hd, hδ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  suffices H : ∀ x ∈ Ioo 0 δ, (∃ t : ℝ, 0 < t ∧ x ^ 2 + t ^ 2 = q ∧
      ∃ A : ℂ, A ≠ 0 ∧ Tendsto (fun k : ℝ => ((k - t : ℝ) : ℂ) * kernel R r L z ω c x k)
        (𝓝[≠] t) (𝓝 A) ∧
      Tendsto (fun u : ℝ => ∫ k in t + u..t + 2 * u, kernel R r L z ω c x k)
        (𝓝[>] 0) (𝓝 ((Real.log 2 : ℂ) * A))) ∧ ¬ Integrable (kernel R r L z ω c x) by
    refine ⟨⟨δ, hd, H⟩, fun hi => ?_⟩
    obtain ⟨x, hx, hi'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (show volume (Ioo 0 δ) ≠ 0 from ((Measure.measure_Ioo_pos volume).mpr hd).ne')
      (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hi.prod_right_ae)
    exact (H x hx).2 hi'
  intro x hx
  obtain ⟨hp, hR, hr, hs⟩ := hδ hx
  have he : x ^ 2 + p x ^ 2 = q := by
    unfold p at *
    rw [Real.sq_sqrt (Real.sqrt_pos.mp hp).le]
    ring
  obtain ⟨A, hA, hT, hD⟩ := pole R r L z ω c x (p x) hp he hx.1 hl hR hr hs
  exact ⟨⟨p x, hp, he, A, hA, hT, hD⟩, diverges hA hT⟩
