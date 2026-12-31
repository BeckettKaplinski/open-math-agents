import OMAStatements.S_mo_110960_c2

/-! # Proof of `mo-110960-c2` -/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace OMA.P_mo_110960_c2

open OMA.S_mo_110960_c2

/-! ### 1. The Esseen (Fejer) smoothing kernel -/

/-- The normalized Esseen/Fejer kernel `K_T(x) = (1 - cos(T x)) / (π T x²)` with `K_T(0) = T / (2π)`. -/
noncomputable def esseenKernel (T x : ℝ) : ℝ :=
  if x = 0 then T / (2 * Real.pi)
  else (1 - Real.cos (T * x)) / (Real.pi * T * x ^ 2)

lemma esseenKernel_nonneg {T : ℝ} (hT : 0 < T) (x : ℝ) : 0 ≤ esseenKernel T x := by
  unfold esseenKernel
  split_ifs with hx
  · positivity
  · apply div_nonneg
    · linarith [Real.cos_le_one (T * x)]
    · positivity

lemma esseenKernel_neg (T x : ℝ) : esseenKernel T (-x) = esseenKernel T x := by
  unfold esseenKernel
  by_cases hx : x = 0
  · simp [hx]
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    simp [hx, hnx, mul_neg, Real.cos_neg]

lemma esseenKernel_le_two_div {T x : ℝ} (hT : 0 < T) (hx : x ≠ 0) :
    esseenKernel T x ≤ 2 / (Real.pi * T * x ^ 2) := by
  unfold esseenKernel
  rw [if_neg hx]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [Real.neg_one_le_cos (T * x)]

lemma esseenKernel_le_top {T : ℝ} (hT : 0 < T) (x : ℝ) :
    esseenKernel T x ≤ T / (2 * Real.pi) := by
  unfold esseenKernel
  split_ifs with hx
  · exact le_rfl
  · have hcos : 1 - Real.cos (T * x) ≤ (T * x) ^ 2 / 2 := by
      have h1 : 1 - Real.cos (T * x) = 2 * Real.sin (T * x / 2) ^ 2 := by
        have := Real.cos_two_mul (T * x / 2)
        have hsq := Real.sin_sq_add_cos_sq (T * x / 2)
        ring_nf at this hsq ⊢
        linarith
      have h2 : |Real.sin (T * x / 2)| ≤ |T * x / 2| := Real.abs_sin_le_abs
      have h3 : Real.sin (T * x / 2) ^ 2 ≤ (T * x / 2) ^ 2 := by
        simpa [sq_abs] using sq_le_sq.mpr h2
      linarith
    have hden : 0 < Real.pi * T * x ^ 2 := by positivity
    calc (1 - Real.cos (T * x)) / (Real.pi * T * x ^ 2)
        ≤ ((T * x) ^ 2 / 2) / (Real.pi * T * x ^ 2) :=
          div_le_div_of_nonneg_right hcos hden.le
      _ = T / (2 * Real.pi) := by
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp [hT.ne', hx, hpi]

lemma esseenKernel_continuous {T : ℝ} (hT : 0 < T) : Continuous (esseenKernel T) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hlim : Tendsto (fun y : ℝ => (1 - Real.cos (T * y)) / (Real.pi * T * y ^ 2))
        (𝓝[≠] 0) (𝓝 (T / (2 * Real.pi))) := by
      have hsin : Tendsto (fun u : ℝ => Real.sin u / u) (𝓝[≠] 0) (𝓝 1) := by
        have hd : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
        have := hd.tendsto_slope_zero
        refine this.congr fun u => ?_
        simp [smul_eq_mul, div_eq_inv_mul]
      have hhalf : Tendsto (fun y : ℝ => T * y / 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hc : Continuous (fun y : ℝ => T * y / 2) := by fun_prop
          simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with y hy
          intro h0
          apply hy
          change T * y / 2 = 0 at h0
          have hT0 : T ≠ 0 := hT.ne'
          have : T * y = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left hT0
      have hcomp := (hsin.comp hhalf).pow 2
      have hmul : Tendsto (fun y : ℝ => (T / (2 * Real.pi)) * (Real.sin (T * y / 2) / (T * y / 2)) ^ 2)
          (𝓝[≠] 0) (𝓝 (T / (2 * Real.pi))) := by
        simpa using hcomp.const_mul (T / (2 * Real.pi))
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy0 : y ≠ 0 := hy
      have h1 : 1 - Real.cos (T * y) = 2 * Real.sin (T * y / 2) ^ 2 := by
        have := Real.cos_two_mul (T * y / 2)
        have hsq := Real.sin_sq_add_cos_sq (T * y / 2)
        ring_nf at this hsq ⊢
        linarith
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      rw [h1]
      field_simp [hT.ne', hy0, hpi]
    have hlim' : Tendsto (esseenKernel T) (𝓝[≠] 0) (𝓝 (esseenKernel T 0)) := by
      have heq : esseenKernel T 0 = T / (2 * Real.pi) := by simp [esseenKernel]
      rw [heq]
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp [esseenKernel, if_neg (show y ≠ 0 from hy)]
    have hlt := Metric.tendsto_nhdsWithin_nhds.mp hlim' ε hε
    rcases hlt with ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun y hy => ?_⟩
    by_cases hy0 : y = 0
    · simpa [hy0] using hε
    · exact h hy0 hy
  · have hev : esseenKernel T =ᶠ[𝓝 x] fun y => (1 - Real.cos (T * y)) / (Real.pi * T * y ^ 2) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      simp [esseenKernel, if_neg hy]
    refine ContinuousAt.congr ?_ hev.symm
    have hden : Real.pi * T * x ^ 2 ≠ 0 := by positivity
    exact (continuousAt_const.sub (Real.continuous_cos.continuousAt.comp
      (continuousAt_const.mul continuousAt_id))).div
      ((continuousAt_const.mul (continuousAt_id.pow 2))) hden

/-- Fourier representation of the Esseen kernel:
`(1 / (2π)) ∫_{-T}^T (1 - |t|/T) e^{-itx} dt = K_T(x)`. -/
lemma esseenKernel_fourier {T : ℝ} (hT : 0 < T) (x : ℝ) :
    (1 / (2 * Real.pi) : ℂ) *
      (∫ t : ℝ in Icc (-T) T,
        ((1 - |t| / T : ℝ) : ℂ) * Complex.exp (-Complex.I * ((t * x : ℝ) : ℂ))) =
    (esseenKernel T x : ℂ) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hint_eq :
      (∫ t : ℝ in Icc (-T) T,
        ((1 - |t| / T : ℝ) : ℂ) * Complex.exp (-Complex.I * ((t * x : ℝ) : ℂ))) =
      ∫ t : ℝ in (-T)..T,
        ((1 - |t| / T : ℝ) : ℂ) * Complex.exp (-Complex.I * ((t * x : ℝ) : ℂ)) := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
  rw [hint_eq]
  have hcont : Continuous (fun t : ℝ =>
      ((1 - |t| / T : ℝ) : ℂ) * Complex.exp (-Complex.I * ((t * x : ℝ) : ℂ))) := by
    fun_prop
  have hsplit :
      (∫ t : ℝ in (-T)..T,
        ((1 - |t| / T : ℝ) : ℂ) * Complex.exp (-Complex.I * ((t * x : ℝ) : ℂ))) =
      (∫ t : ℝ in (-T)..0,
        ((1 - |t| / T : ℝ) : ℂ) * Complex.exp (-Complex.I * ((t * x : ℝ) : ℂ))) +
      (∫ t : ℝ in (0 : ℝ)..T,
        ((1 - |t| / T : ℝ) : ℂ) * Complex.exp (-Complex.I * ((t * x : ℝ) : ℂ))) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  rw [hsplit]
  have hneg :
      (∫ t : ℝ in (-T)..0,
        ((1 - |t| / T : ℝ) : ℂ) * Complex.exp (-Complex.I * ((t * x : ℝ) : ℂ))) =
      ∫ t : ℝ in (0 : ℝ)..T,
        ((1 - t / T : ℝ) : ℂ) * Complex.exp (Complex.I * ((t * x : ℝ) : ℂ)) := by
    have := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := T)
      (f := fun t : ℝ => ((1 - |t| / T : ℝ) : ℂ) * Complex.exp (-Complex.I * ((t * x : ℝ) : ℂ)))
    rw [neg_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hT.le] at ht
    rw [abs_neg, abs_of_nonneg ht.1]
    congr 1
    push_cast
    ring_nf
  have hpos :
      (∫ t : ℝ in (0 : ℝ)..T,
        ((1 - |t| / T : ℝ) : ℂ) * Complex.exp (-Complex.I * ((t * x : ℝ) : ℂ))) =
      ∫ t : ℝ in (0 : ℝ)..T,
        ((1 - t / T : ℝ) : ℂ) * Complex.exp (-Complex.I * ((t * x : ℝ) : ℂ)) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hT.le] at ht
    rw [abs_of_nonneg ht.1]
  rw [hneg, hpos]
  have hc1 : Continuous (fun t : ℝ =>
      ((1 - t / T : ℝ) : ℂ) * Complex.exp (Complex.I * ((t * x : ℝ) : ℂ))) := by fun_prop
  have hc2 : Continuous (fun t : ℝ =>
      ((1 - t / T : ℝ) : ℂ) * Complex.exp (-Complex.I * ((t * x : ℝ) : ℂ))) := by fun_prop
  rw [← intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  have hcos :
      (∫ t : ℝ in (0 : ℝ)..T,
        (((1 - t / T : ℝ) : ℂ) * Complex.exp (Complex.I * ((t * x : ℝ) : ℂ)) +
         ((1 - t / T : ℝ) : ℂ) * Complex.exp (-Complex.I * ((t * x : ℝ) : ℂ)))) =
      ((2 * ∫ t : ℝ in (0 : ℝ)..T, (1 - t / T) * Real.cos (t * x) : ℝ) : ℂ) := by
    have hpt : ∀ t : ℝ,
        ((1 - t / T : ℝ) : ℂ) * Complex.exp (Complex.I * ((t * x : ℝ) : ℂ)) +
        ((1 - t / T : ℝ) : ℂ) * Complex.exp (-Complex.I * ((t * x : ℝ) : ℂ)) =
        ((2 * ((1 - t / T) * Real.cos (t * x)) : ℝ) : ℂ) := by
      intro t
      have h1 : Complex.exp (Complex.I * ((t * x : ℝ) : ℂ)) +
          Complex.exp (-Complex.I * ((t * x : ℝ) : ℂ)) = 2 * (Real.cos (t * x) : ℂ) := by
        rw [show Complex.I * ((t * x : ℝ) : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I by ring,
            show -Complex.I * ((t * x : ℝ) : ℂ) = ((-(t * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
            Real.cos_neg, Real.sin_neg]
        push_cast
        ring
      calc ((1 - t / T : ℝ) : ℂ) * Complex.exp (Complex.I * ((t * x : ℝ) : ℂ)) +
            ((1 - t / T : ℝ) : ℂ) * Complex.exp (-Complex.I * ((t * x : ℝ) : ℂ))
          = ((1 - t / T : ℝ) : ℂ) * (Complex.exp (Complex.I * ((t * x : ℝ) : ℂ)) +
              Complex.exp (-Complex.I * ((t * x : ℝ) : ℂ))) := by ring
        _ = ((1 - t / T : ℝ) : ℂ) * (2 * (Real.cos (t * x) : ℂ)) := by rw [h1]
        _ = ((2 * ((1 - t / T) * Real.cos (t * x)) : ℝ) : ℂ) := by push_cast; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
  rw [hcos]
  have hreal : (1 / (2 * Real.pi)) * (2 * ∫ t : ℝ in (0 : ℝ)..T, (1 - t / T) * Real.cos (t * x)) =
      esseenKernel T x := by
    by_cases hx : x = 0
    · subst hx
      simp only [mul_zero, Real.cos_zero, mul_one, esseenKernel, ↓reduceIte]
      have hd : ∀ t ∈ uIcc (0 : ℝ) T,
          HasDerivAt (fun s : ℝ => s - s ^ 2 / (2 * T)) (1 - t / T) t := by
        intro t _
        have h := (hasDerivAt_id t).sub (((hasDerivAt_pow 2 t).div_const (2 * T)))
        exact h.congr_deriv (by
          simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
          field_simp [hT.ne'])
      have hint_lin := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.sub (continuous_id.div_const T)).intervalIntegrable _ _)
      rw [hint_lin]
      have hT0 : T ≠ 0 := hT.ne'
      field_simp [hT0, hpi]
      ring
    · simp only [esseenKernel, if_neg hx]
      have hd : ∀ t ∈ uIcc (0 : ℝ) T,
          HasDerivAt (fun s : ℝ => (1 - s / T) * Real.sin (s * x) / x - Real.cos (s * x) / (T * x ^ 2))
            ((1 - t / T) * Real.cos (t * x)) t := by
        intro t _
        have hlin : HasDerivAt (fun s : ℝ => 1 - s / T) (-1 / T) t :=
          ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).div_const T)).congr_deriv (by ring)
        have htx : HasDerivAt (fun s : ℝ => s * x) x t := by
          simpa using (hasDerivAt_id t).mul_const x
        have hsin : HasDerivAt (fun s : ℝ => Real.sin (s * x)) (Real.cos (t * x) * x) t := by
          simpa [Function.comp_def] using (Real.hasDerivAt_sin (t * x)).comp t htx
        have hcos' : HasDerivAt (fun s : ℝ => Real.cos (s * x)) (-Real.sin (t * x) * x) t := by
          simpa [Function.comp_def] using (Real.hasDerivAt_cos (t * x)).comp t htx
        have hcomb := ((hlin.mul hsin).div_const x).sub (hcos'.div_const (T * x ^ 2))
        exact hcomb.congr_deriv (by
          have hT0 : T ≠ 0 := hT.ne'
          field_simp [hT0, hx]
          ring)
      have hint_cos := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (((continuous_const.sub (continuous_id.div_const T)).mul
          (Real.continuous_cos.comp (continuous_id.mul continuous_const))).intervalIntegrable _ _)
      rw [hint_cos]
      simp only [div_self hT.ne', sub_self, zero_mul, zero_div, zero_sub, mul_zero,
        Real.sin_zero, Real.cos_zero, sub_neg_eq_add]
      field_simp [hT.ne', hx, hpi]
      ring
  calc (1 / (2 * Real.pi) : ℂ) * ((2 * ∫ t : ℝ in (0 : ℝ)..T, (1 - t / T) * Real.cos (t * x) : ℝ) : ℂ)
      = (((1 / (2 * Real.pi)) * (2 * ∫ t : ℝ in (0 : ℝ)..T, (1 - t / T) * Real.cos (t * x)) : ℝ) : ℂ) := by
          push_cast; ring
    _ = (esseenKernel T x : ℂ) := by rw [hreal]

/-- `∫_0^∞ s e^{-sx} ds = 1 / x²` for `x > 0`. -/
lemma integral_Ioi_mul_exp_neg {x : ℝ} (hx : 0 < x) :
    ∫ s : ℝ in Ioi (0 : ℝ), s * Real.exp (-(s * x)) = 1 / x ^ 2 := by
  let G : ℝ → ℝ := fun u => -(u / x + 1 / x ^ 2) * Real.exp (-(u * x))
  have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivAt G (s * Real.exp (-(s * x))) s := by
    intro s _
    have h1 : HasDerivAt (fun u : ℝ => -(u / x + 1 / x ^ 2)) (-(1 / x)) s := by
      have hf : (fun u : ℝ => -(u / x + 1 / x ^ 2)) = fun u => (-1 / x) * u - 1 / x ^ 2 := by
        ext u; ring
      rw [hf]
      exact (((hasDerivAt_id s).const_mul (-1 / x)).sub_const (1 / x ^ 2)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-(u * x))) (Real.exp (-(s * x)) * (-x)) s := by
      have hlin : HasDerivAt (fun u : ℝ => -(u * x)) (-x) s := by
        have hf : (fun u : ℝ => -(u * x)) = fun u => u * (-x) := by ext u; ring
        rw [hf]
        exact ((hasDerivAt_id s).mul_const (-x)).congr_deriv (by ring)
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-(s * x))).comp s hlin
    exact (h1.mul h2).congr_deriv (by
      have hx0 : x ≠ 0 := hx.ne'
      field_simp [hx0]
      ring)
  have hlim : Tendsto G atTop (𝓝 0) := by
    have hmul_top : Tendsto (fun u : ℝ => u * x) atTop atTop :=
      tendsto_id.atTop_mul_const hx
    have h1 : Tendsto (fun u : ℝ => (u * x) * Real.exp (-(u * x))) atTop (𝓝 0) := by
      have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hmul_top
      refine h0.congr fun u => by simp
    have h2 : Tendsto (fun u : ℝ => Real.exp (-(u * x))) atTop (𝓝 0) := by
      have h0 := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hmul_top)
      exact h0.congr fun u => rfl
    have h3 : Tendsto (fun u : ℝ => -(1 / x ^ 2) * ((u * x) * Real.exp (-(u * x))) -
        (1 / x ^ 2) * Real.exp (-(u * x))) atTop (𝓝 0) := by
      have ht := (h1.const_mul (-(1 / x ^ 2))).sub (h2.const_mul (1 / x ^ 2))
      rw [mul_zero, mul_zero, sub_zero] at ht
      exact ht
    refine h3.congr fun u => ?_
    dsimp only [G]
    have hx0 : x ≠ 0 := hx.ne'
    field_simp [hx0]
    ring
  have hint : IntegrableOn (fun s : ℝ => s * Real.exp (-(s * x))) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg
      (g := G) (g' := fun s : ℝ => s * Real.exp (-(s * x))) (a := (0 : ℝ)) (l := (0 : ℝ))
      (hd 0 (mem_Ici.mpr (le_refl 0))).continuousAt.continuousWithinAt
      (fun s hs => hd s (mem_Ici.mpr (le_of_lt hs)))
      (fun s hs => mul_nonneg (le_of_lt hs) (Real.exp_pos _).le)
      hlim
  have := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim
  rw [this]
  simp [G]

/-- `∫_0^∞ (1 - cos x) e^{-sx} dx = 1 / (s (s² + 1))` for `s > 0`. -/
lemma integral_Ioi_one_sub_cos_mul_exp_neg {s : ℝ} (hs : 0 < s) :
    ∫ x : ℝ in Ioi (0 : ℝ), (1 - Real.cos x) * Real.exp (-(s * x)) = 1 / (s * (s ^ 2 + 1)) := by
  let F : ℝ → ℝ := fun x =>
    (-1 / s + (s * Real.cos x - Real.sin x) / (s ^ 2 + 1)) * Real.exp (-(s * x))
  have hd : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt F ((1 - Real.cos x) * Real.exp (-(s * x))) x := by
    intro x _
    have htrig : HasDerivAt (fun u : ℝ => -1 / s + (s * Real.cos u - Real.sin u) / (s ^ 2 + 1))
        ((s * (-Real.sin x) - Real.cos x) / (s ^ 2 + 1)) x :=
      ((hasDerivAt_const x (-1 / s)).add
        ((((Real.hasDerivAt_cos x).const_mul s).sub (Real.hasDerivAt_sin x)).div_const
          (s ^ 2 + 1))).congr_deriv (by ring)
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (-(s * u)))
        (Real.exp (-(s * x)) * (-s)) x := by
      have hlin : HasDerivAt (fun u : ℝ => -(s * u)) (-s) x := by
        have hf : (fun u : ℝ => -(s * u)) = fun u => (-s) * u := by ext u; ring
        rw [hf]
        exact ((hasDerivAt_id x).const_mul (-s)).congr_deriv (by ring)
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-(s * x))).comp x hlin
    exact (htrig.mul hexp).congr_deriv (by
      have hden : s ^ 2 + 1 ≠ 0 := by positivity
      have hs0 : s ≠ 0 := hs.ne'
      field_simp [hs0, hden]
      ring)
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hbnd : ∀ x : ℝ, ‖F x‖ ≤ (1 / s + (s + 1) / (s ^ 2 + 1)) * Real.exp (-(s * x)) := by
      intro x
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      gcongr
      calc |-1 / s + (s * Real.cos x - Real.sin x) / (s ^ 2 + 1)|
          ≤ |-1 / s| + |(s * Real.cos x - Real.sin x) / (s ^ 2 + 1)| := abs_add_le _ _
        _ = 1 / s + |s * Real.cos x - Real.sin x| / (s ^ 2 + 1) := by
            have h1 : 0 < 1 / s := by positivity
            have h2 : 0 < s ^ 2 + 1 := by positivity
            rw [neg_div, abs_neg, abs_of_pos h1, abs_div, abs_of_pos h2]
        _ ≤ 1 / s + (s + 1) / (s ^ 2 + 1) := by
            gcongr
            calc |s * Real.cos x - Real.sin x|
                ≤ |s * Real.cos x| + |Real.sin x| := abs_sub _ _
              _ = s * |Real.cos x| + |Real.sin x| := by rw [abs_mul, abs_of_pos hs]
              _ ≤ s * 1 + 1 := by
                  gcongr
                  · exact Real.abs_cos_le_one x
                  · exact Real.abs_sin_le_one x
              _ = s + 1 := by ring
    have he : Tendsto (fun x : ℝ => (1 / s + (s + 1) / (s ^ 2 + 1)) * Real.exp (-(s * x)))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ => Real.exp (-(s * x))) atTop (𝓝 0) := by
        have hmul_top : Tendsto (fun x : ℝ => s * x) atTop atTop :=
          tendsto_id.const_mul_atTop hs
        exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hmul_top)
      simpa using h0.const_mul (1 / s + (s + 1) / (s ^ 2 + 1))
    exact squeeze_zero_norm hbnd he
  have hint : IntegrableOn (fun x : ℝ => (1 - Real.cos x) * Real.exp (-(s * x))) (Ioi 0) := by
    have he : IntegrableOn (fun x : ℝ => 2 * Real.exp (-(s * x))) (Ioi 0) := by
      have h := integrableOn_exp_mul_Ioi (a := -s) (c := (0 : ℝ)) (by linarith)
      exact IntegrableOn.congr_fun (h.const_mul 2) (fun x _ => by ring_nf) measurableSet_Ioi
    refine he.mono' ?_ ?_
    · exact ((continuous_const.sub Real.continuous_cos).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [Real.cos_le_one x])
        (Real.exp_pos _).le)]
      gcongr
      linarith [Real.neg_one_le_cos x]
  have := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim
  rw [this]
  have hden : s ^ 2 + 1 ≠ 0 := by positivity
  simp only [F, mul_zero, Real.cos_zero, mul_one, Real.sin_zero, sub_zero, neg_zero, Real.exp_zero]
  field_simp [hs.ne', hden]
  ring

/-- `∫_0^∞ (1 - cos x) / x² dx = π / 2` via Tonelli. -/
lemma lintegral_Ioi_one_sub_cos_div_sq :
    ∫⁻ x : ℝ in Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.cos x) / x ^ 2) =
      ENNReal.ofReal (Real.pi / 2) := by
  have hpt : ∀ x ∈ Ioi (0 : ℝ),
      ENNReal.ofReal ((1 - Real.cos x) / x ^ 2) =
        ∫⁻ s : ℝ in Ioi (0 : ℝ),
          ENNReal.ofReal ((1 - Real.cos x) * (s * Real.exp (-(s * x)))) := by
    intro x hx
    have hx0 : 0 < x := hx
    have hnn : ∀ s : ℝ, s ∈ Ioi 0 → 0 ≤ s * Real.exp (-(s * x)) := fun s hs =>
      mul_nonneg (le_of_lt hs) (Real.exp_pos _).le
    have hint_s : IntegrableOn (fun s : ℝ => s * Real.exp (-(s * x))) (Ioi 0) := by
      have hd_dom : IntegrableOn (fun s : ℝ => (2 / x) * Real.exp (-(s * (x / 2)))) (Ioi 0) :=
        IntegrableOn.congr_fun
          ((integrableOn_exp_mul_Ioi (a := -(x / 2)) (c := (0 : ℝ)) (by linarith)).const_mul (2 / x))
          (fun s _ => by ring_nf) measurableSet_Ioi
      refine hd_dom.mono' ?_ ?_
      · exact (continuous_id.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const).neg)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        have hs0 : 0 < s := hs
        have hpos_sx : 0 ≤ s * x / 2 := by positivity
        have hexp_ge : s * x / 2 ≤ Real.exp (s * x / 2) := by
          linarith [Real.add_one_le_exp (s * x / 2)]
        have hle : s * Real.exp (-(s * x)) ≤ (2 / x) * Real.exp (-(s * (x / 2))) := by
          have hx0 : x ≠ 0 := hx.ne'
          have hmul : s * Real.exp (-(s * x / 2)) ≤ 2 / x := by
            rw [Real.exp_neg]
            have hp : 0 < Real.exp (s * x / 2) := Real.exp_pos _
            calc s * (Real.exp (s * x / 2))⁻¹
                = s / Real.exp (s * x / 2) := div_eq_mul_inv _ _ |>.symm
              _ ≤ 2 / x := by
                  rw [div_le_div_iff₀ hp hx]
                  linarith
          calc s * Real.exp (-(s * x))
              = (s * Real.exp (-(s * x / 2))) * Real.exp (-(s * (x / 2))) := by
                  rw [mul_assoc, ← Real.exp_add]; congr 2; ring
            _ ≤ (2 / x) * Real.exp (-(s * (x / 2))) :=
                  mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
        rw [Real.norm_eq_abs, abs_of_nonneg (hnn s hs)]
        exact hle
    have hval := integral_Ioi_mul_exp_neg hx
    have hl : ∫⁻ s : ℝ in Ioi 0, ENNReal.ofReal (s * Real.exp (-(s * x))) =
        ENNReal.ofReal (1 / x ^ 2) := by
      rw [← hval, ofReal_integral_eq_lintegral_ofReal hint_s]
      exact (ae_restrict_mem measurableSet_Ioi).mono fun s hs => hnn s hs
    have hc : 0 ≤ 1 - Real.cos x := by linarith [Real.cos_le_one x]
    calc ENNReal.ofReal ((1 - Real.cos x) / x ^ 2)
        = ENNReal.ofReal (1 - Real.cos x) * ENNReal.ofReal (1 / x ^ 2) := by
            rw [← ENNReal.ofReal_mul hc, mul_one_div]
      _ = ENNReal.ofReal (1 - Real.cos x) *
            ∫⁻ s : ℝ in Ioi 0, ENNReal.ofReal (s * Real.exp (-(s * x))) := by rw [hl]
      _ = ∫⁻ s : ℝ in Ioi 0,
            ENNReal.ofReal (1 - Real.cos x) * ENNReal.ofReal (s * Real.exp (-(s * x))) := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ∫⁻ s : ℝ in Ioi 0, ENNReal.ofReal ((1 - Real.cos x) * (s * Real.exp (-(s * x)))) := by
            refine lintegral_congr fun s => ?_
            rw [← ENNReal.ofReal_mul hc]
  rw [setLIntegral_congr_fun measurableSet_Ioi hpt]
  have hmeas : AEMeasurable
      (fun p : ℝ × ℝ => ENNReal.ofReal ((1 - Real.cos p.1) * (p.2 * Real.exp (-(p.2 * p.1)))))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine (ENNReal.continuous_ofReal.comp ?_).aemeasurable
    fun_prop
  rw [lintegral_lintegral_swap hmeas]
  have hinner : ∀ s ∈ Ioi (0 : ℝ),
      (∫⁻ x : ℝ in Ioi (0 : ℝ),
        ENNReal.ofReal ((1 - Real.cos x) * (s * Real.exp (-(s * x))))) =
      ENNReal.ofReal ((1 + s ^ 2)⁻¹) := by
    intro s hs
    have hs0 : 0 < s := hs
    have hint_x : IntegrableOn (fun x : ℝ => (1 - Real.cos x) * Real.exp (-(s * x))) (Ioi 0) := by
      have he : IntegrableOn (fun x : ℝ => 2 * Real.exp (-(s * x))) (Ioi 0) := by
        have h := integrableOn_exp_mul_Ioi (a := -s) (c := (0 : ℝ)) (by linarith)
        exact IntegrableOn.congr_fun (h.const_mul 2) (fun x _ => by ring_nf) measurableSet_Ioi
      refine he.mono' ?_ ?_
      · exact ((continuous_const.sub Real.continuous_cos).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [Real.cos_le_one x])
          (Real.exp_pos _).le)]
        gcongr
        linarith [Real.neg_one_le_cos x]
    have hval := integral_Ioi_one_sub_cos_mul_exp_neg hs
    have hl : ∫⁻ x : ℝ in Ioi 0, ENNReal.ofReal ((1 - Real.cos x) * Real.exp (-(s * x))) =
        ENNReal.ofReal (1 / (s * (s ^ 2 + 1))) := by
      rw [← hval, ofReal_integral_eq_lintegral_ofReal hint_x
        (ae_of_all _ fun x => mul_nonneg (by linarith [Real.cos_le_one x]) (Real.exp_pos _).le)]
    calc ∫⁻ x : ℝ in Ioi 0, ENNReal.ofReal ((1 - Real.cos x) * (s * Real.exp (-(s * x))))
        = ∫⁻ x : ℝ in Ioi 0,
            ENNReal.ofReal s * ENNReal.ofReal ((1 - Real.cos x) * Real.exp (-(s * x))) := by
            refine lintegral_congr fun x => ?_
            rw [← ENNReal.ofReal_mul hs.le]
            ring_nf
      _ = ENNReal.ofReal s *
            ∫⁻ x : ℝ in Ioi 0, ENNReal.ofReal ((1 - Real.cos x) * Real.exp (-(s * x))) := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal s * ENNReal.ofReal (1 / (s * (s ^ 2 + 1))) := by rw [hl]
      _ = ENNReal.ofReal ((1 + s ^ 2)⁻¹) := by
            rw [← ENNReal.ofReal_mul hs.le]
            congr 1
            have hden : s ^ 2 + 1 ≠ 0 := by positivity
            field_simp [hs0.ne', hden]
            ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
  have hint_sq : IntegrableOn (fun s : ℝ => (1 + s ^ 2)⁻¹) (Ioi 0) :=
    integrable_inv_one_add_sq.integrableOn
  have hsq_nn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun s : ℝ => (1 + s ^ 2)⁻¹ :=
    ae_of_all _ fun s => by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint_sq hsq_nn, integral_Ioi_inv_one_add_sq]
  simp

lemma integrable_one_sub_cos_div_sq_Ioi :
    IntegrableOn (fun u : ℝ => (1 - Real.cos u) / u ^ 2) (Ioi 0) := by
  refine ⟨((continuous_const.sub Real.continuous_cos).measurable.div
      (measurable_id.pow_const 2)).aestronglyMeasurable, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun u => div_nonneg
      (by linarith [Real.cos_le_one u]) (sq_nonneg u)), lintegral_Ioi_one_sub_cos_div_sq]
    exact ENNReal.ofReal_lt_top

lemma integrable_esseenKernel {T : ℝ} (hT : 0 < T) : Integrable (esseenKernel T) := by
  have hcont := esseenKernel_continuous hT
  have hIoc : IntegrableOn (esseenKernel T) (Ioc 0 1) :=
    hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hinv_int : IntegrableOn (fun x : ℝ => 2 / (Real.pi * T * x ^ 2)) (Ioi 1) := by
    have h1 : IntegrableOn (fun x : ℝ => x ^ (-2 : ℝ)) (Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (a := -2) (c := (1 : ℝ)) (by norm_num) (by norm_num)
    refine IntegrableOn.congr_fun (h1.const_mul (2 / (Real.pi * T))) ?_ measurableSet_Ioi
    intro x hx
    have hx_pos : 0 < x := lt_trans (by norm_num) hx
    dsimp only
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx_pos.le, Real.rpow_natCast]
    field_simp [Real.pi_ne_zero, hT.ne', hx_pos.ne']
  have hIoi1 : IntegrableOn (esseenKernel T) (Ioi 1) := by
    refine hinv_int.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (esseenKernel_nonneg hT x)]
    exact esseenKernel_le_two_div hT (ne_of_gt (lt_trans (by norm_num) hx))
  have hpos : IntegrableOn (esseenKernel T) (Ioi 0) := by
    rw [show Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 from (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm]
    exact hIoc.union hIoi1
  have hneg : IntegrableOn (esseenKernel T) (Iio 0) := by
    have h := hpos.comp_neg
    have heq : (-Ioi (0 : ℝ)) = Iio 0 := by ext x; simp
    rw [heq] at h
    exact IntegrableOn.congr_fun h (fun x _ => esseenKernel_neg T x) measurableSet_Iio
  rw [← integrableOn_univ]
  have huniv : (univ : Set ℝ) = Iio 0 ∪ ({0} ∪ Ioi 0) := by
    ext x; simp only [mem_univ, mem_union, mem_Iio, mem_singleton_iff, mem_Ioi, true_iff]
    exact lt_trichotomy x 0
  rw [huniv]
  exact hneg.union ((hcont.continuousOn.integrableOn_compact isCompact_singleton).union hpos)

lemma integral_esseenKernel {T : ℝ} (hT : 0 < T) : ∫ x : ℝ, esseenKernel T x = 1 := by
  have hint := integrable_esseenKernel hT
  have hcos_val : ∫ u : ℝ in Ioi (0 : ℝ), (1 - Real.cos u) / u ^ 2 = Real.pi / 2 := by
    have hof := ofReal_integral_eq_lintegral_ofReal integrable_one_sub_cos_div_sq_Ioi
      (ae_of_all _ fun u => div_nonneg (by linarith [Real.cos_le_one u]) (sq_nonneg u))
    rw [lintegral_Ioi_one_sub_cos_div_sq] at hof
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun u => div_nonneg (by linarith [Real.cos_le_one u]) (sq_nonneg u))
      (by positivity)).mp hof
  have hpos : ∫ x : ℝ in Ioi 0, esseenKernel T x = 1 / 2 := by
    have hpt : EqOn (esseenKernel T) (fun x => (T / Real.pi) * ((1 - Real.cos (T * x)) / (T * x) ^ 2)) (Ioi 0) := by
      intro x hx
      have hx0 : x ≠ 0 := ne_of_gt hx
      rw [esseenKernel, if_neg hx0]
      field_simp [hT.ne', hx0, Real.pi_ne_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul]
    have hcomp := integral_comp_mul_left_Ioi
      (fun u : ℝ => (1 - Real.cos u) / u ^ 2) (0 : ℝ) hT
    simp only [mul_zero, smul_eq_mul] at hcomp
    rw [hcomp, hcos_val]
    field_simp [hT.ne', Real.pi_ne_zero]
  have hneg : ∫ x : ℝ in Iio 0, esseenKernel T x = 1 / 2 := by
    have h := integral_comp_neg_Ioi (0 : ℝ) (esseenKernel T)
    rw [neg_zero] at h
    rw [← integral_Iic_eq_integral_Iio, ← h]
    simpa [esseenKernel_neg] using hpos
  have hunion : (∫ x : ℝ, esseenKernel T x) =
      (∫ x : ℝ in Iio 0, esseenKernel T x) + (∫ x : ℝ in Ioi 0, esseenKernel T x) := by
    have hsplit := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hint
    rw [← hsplit, add_comm]
    congr 1
    rw [compl_Ioi, integral_Iic_eq_integral_Iio]
  rw [hunion, hneg, hpos]
  norm_num

lemma esseenKernel_tail_bound {T a : ℝ} (hT : 0 < T) (ha : 0 < a) :
    ∫ x : ℝ in {x : ℝ | a < |x|}, esseenKernel T x ≤ 4 / (Real.pi * T * a) := by
  have hint := integrable_esseenKernel hT
  have hset : {x : ℝ | a < |x|} = Iio (-a) ∪ Ioi a := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi, lt_abs, lt_neg]
    tauto
  have hdisj : Disjoint (Iio (-a)) (Ioi a) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    linarith [mem_Iio.mp h1, mem_Ioi.mp h2]
  rw [hset, setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn]
  have hinv : ∫ x : ℝ in Ioi a, x ^ (-2 : ℝ) = a⁻¹ := by
    have := integral_Ioi_rpow_of_lt (a := -2) (c := a) (by norm_num) ha
    convert this using 1
    rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    ring
  have hinv_int : IntegrableOn (fun x : ℝ => 2 / (Real.pi * T * x ^ 2)) (Ioi a) := by
    have h1 := integrableOn_Ioi_rpow_of_lt (a := -2) (c := a) (by norm_num) ha
    refine IntegrableOn.congr_fun (h1.const_mul (2 / (Real.pi * T))) ?_ measurableSet_Ioi
    intro x hx
    dsimp only
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt (ha.trans hx)),
      Real.rpow_natCast]
    field_simp [Real.pi_ne_zero, hT.ne', (ha.trans hx).ne']
  have hpos : ∫ x : ℝ in Ioi a, esseenKernel T x ≤ 2 / (Real.pi * T * a) := by
    calc ∫ x : ℝ in Ioi a, esseenKernel T x
        ≤ ∫ x : ℝ in Ioi a, 2 / (Real.pi * T * x ^ 2) := by
            refine setIntegral_mono_on hint.integrableOn hinv_int measurableSet_Ioi fun x hx => ?_
            exact esseenKernel_le_two_div hT (ne_of_gt (ha.trans hx))
      _ = (2 / (Real.pi * T)) * ∫ x : ℝ in Ioi a, x ^ (-2 : ℝ) := by
            rw [← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
              Real.rpow_neg (le_of_lt (ha.trans hx)), Real.rpow_natCast]
            field_simp [Real.pi_ne_zero, hT.ne', (ha.trans hx).ne']
      _ = 2 / (Real.pi * T * a) := by
            rw [hinv]
            field_simp [Real.pi_ne_zero, hT.ne', ha.ne']
  have hneg : ∫ x : ℝ in Iio (-a), esseenKernel T x = ∫ x : ℝ in Ioi a, esseenKernel T x := by
    have h := integral_comp_neg_Ioi a (esseenKernel T)
    rw [← integral_Iic_eq_integral_Iio, ← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => esseenKernel_neg T x
  have h4 : 2 / (Real.pi * T * a) + 2 / (Real.pi * T * a) = 4 / (Real.pi * T * a) := by ring
  linarith

lemma esseenKernel_mass_Icc {T : ℝ} (hT : 0 < T) :
    5 / 6 ≤ ∫ x : ℝ in Icc (-(8 / T)) (8 / T), esseenKernel T x := by
  have hint := integrable_esseenKernel hT
  have ha : 0 < 8 / T := by positivity
  have hcompl : (Icc (-(8 / T)) (8 / T))ᶜ = {x : ℝ | 8 / T < |x|} := by
    ext x
    simp only [mem_compl_iff, mem_Icc, mem_ofPred_eq, not_and_or, not_le, lt_abs]
    constructor <;> intro h <;> rcases h with h | h
    · right; linarith
    · left; linarith
    · right; linarith
    · left; linarith
  have hsplit := integral_add_compl (s := Icc (-(8 / T)) (8 / T)) measurableSet_Icc hint
  rw [integral_esseenKernel hT, hcompl] at hsplit
  have htail := esseenKernel_tail_bound hT ha
  have hbound : 4 / (Real.pi * T * (8 / T)) ≤ 1 / 6 := by
    have heq : 4 / (Real.pi * T * (8 / T)) = 1 / (2 * Real.pi) := by
      field_simp [hT.ne', Real.pi_ne_zero]
      ring
    rw [heq]
    have hpi : 3 < Real.pi := Real.pi_gt_three
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

/-! ### 2. Riemann-Lebesgue helper on compact intervals -/

lemma tendsto_Icc_exp_neg_mul_I {T : ℝ} (f : ℝ → ℂ)
    (_hf : Integrable f (volume.restrict (Icc (-T) T))) :
    Tendsto (fun x : ℝ => ∫ t : ℝ in Icc (-T) T,
        f t * Complex.exp (-Complex.I * ((t * x : ℝ) : ℂ))) atBot (𝓝 0) := by
  let g : ℝ → ℂ := (Icc (-T) T).indicator f
  have hrl := Real.tendsto_integral_exp_smul_cocompact g
  have hscale : Tendsto (fun x : ℝ => x / (2 * Real.pi)) atBot (cocompact ℝ) := by
    have h1 : Tendsto (fun x : ℝ => x / (2 * Real.pi)) atBot atBot :=
      tendsto_id.atBot_div_const (by positivity)
    exact h1.mono_right atBot_le_cocompact
  have hcomp := hrl.comp hscale
  refine hcomp.congr fun x => ?_
  change (∫ v : ℝ, Real.fourierChar (-(v * (x / (2 * Real.pi)))) • g v) = _
  rw [← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [g, Set.indicator_apply]
  split_ifs with ht
  · rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm]
    congr 1
    congr 1
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
  · simp

/-! ### 3. Segment Fourier factor `∫_{a}^{b} e^{-itw} dw` -/

noncomputable def segFactor (a b t : ℝ) : ℂ :=
  if t = 0 then ((b - a : ℝ) : ℂ)
  else (Complex.exp (-Complex.I * ((t * b : ℝ) : ℂ)) -
        Complex.exp (-Complex.I * ((t * a : ℝ) : ℂ))) / (-Complex.I * (t : ℂ))

lemma integral_exp_neg_mul_I (a b t : ℝ) :
    (∫ w : ℝ in Ioc a b, Complex.exp (-Complex.I * ((t * w : ℝ) : ℂ))) =
      if a ≤ b then segFactor a b t else 0 := by
  split_ifs with hab
  · rw [← intervalIntegral.integral_of_le hab]
    by_cases ht : t = 0
    · subst ht
      simp [segFactor]
    · simp only [segFactor, if_neg ht]
      have hd : ∀ w ∈ uIcc a b,
          HasDerivAt (fun u : ℝ => Complex.exp (-Complex.I * ((t * u : ℝ) : ℂ)) /
            (-Complex.I * (t : ℂ)))
            (Complex.exp (-Complex.I * ((t * w : ℝ) : ℂ))) w := by
        intro w _
        have hlin : HasDerivAt (fun u : ℝ => -Complex.I * ((t * u : ℝ) : ℂ))
            (-Complex.I * (t : ℂ)) w := by
          have hr : HasDerivAt (fun u : ℝ => t * u) t w := by
            simpa using (hasDerivAt_id w).const_mul t
          have hc : HasDerivAt (fun u : ℝ => ((t * u : ℝ) : ℂ)) (t : ℂ) w := hr.ofReal_comp
          simpa using hc.const_mul (-Complex.I)
        have hexp := (Complex.hasDerivAt_exp _).comp w hlin
        have hden : -Complex.I * (t : ℂ) ≠ 0 :=
          mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr ht)
        have hdiv := hexp.div_const (-Complex.I * (t : ℂ))
        exact hdiv.congr_deriv (by rw [mul_div_cancel_right₀ _ hden])
      have hc : Continuous (fun w : ℝ => Complex.exp (-Complex.I * ((t * w : ℝ) : ℂ))) := by
        fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
      ring
  · have : Ioc a b = ∅ := Ioc_eq_empty (by linarith)
    simp [this]

lemma norm_segFactor_le {a b t : ℝ} (hab : a ≤ b) :
    ‖segFactor a b t‖ ≤ b - a := by
  have h := integral_exp_neg_mul_I a b t
  rw [if_pos hab] at h
  rw [← h]
  calc ‖∫ w : ℝ in Ioc a b, Complex.exp (-Complex.I * ((t * w : ℝ) : ℂ))‖
      ≤ ∫ w : ℝ in Ioc a b, ‖Complex.exp (-Complex.I * ((t * w : ℝ) : ℂ))‖ :=
          norm_integral_le_integral_norm _
    _ = ∫ _w : ℝ in Ioc a b, (1 : ℝ) := by
          refine setIntegral_congr_fun measurableSet_Ioc fun w _ => ?_
          rw [show -Complex.I * ((t * w : ℝ) : ℂ) = ((-(t * w) : ℝ) : ℂ) * Complex.I by
            push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
    _ = b - a := by
          rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-! ### 4. One-dimensional Esseen smoothing inequality -/

noncomputable def conv1 (μ : Measure ℝ) (T x : ℝ) : ℝ :=
  ∫ u : ℝ, cdf1 μ (x - u) * esseenKernel T u

lemma cdf1_nonneg (μ : Measure ℝ) (x : ℝ) : 0 ≤ cdf1 μ x :=
  ENNReal.toReal_nonneg

lemma cdf1_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) : cdf1 μ x ≤ 1 := by
  unfold cdf1
  have h : μ (Iic x) ≤ μ univ := measure_mono (subset_univ _)
  rw [measure_univ] at h
  exact (ENNReal.toReal_mono ENNReal.one_ne_top h).trans_eq ENNReal.toReal_one

lemma cdf1_mono (μ : Measure ℝ) [IsFiniteMeasure μ] : Monotone (cdf1 μ) := by
  intro x y hxy
  unfold cdf1
  exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Iic_subset_Iic.mpr hxy))

lemma cdf1_measurable (μ : Measure ℝ) [IsFiniteMeasure μ] : Measurable (cdf1 μ) :=
  (cdf1_mono μ).measurable

lemma cdf1_tendsto_atBot (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Tendsto (cdf1 μ) atBot (𝓝 0) := by
  have hsub : Tendsto (fun n : ℕ => μ (Iic (-(n : ℝ)))) atTop (𝓝 (μ (⋂ n : ℕ, Iic (-(n : ℝ))))) :=
    tendsto_measure_iInter_atTop
      (fun n => (measurableSet_Iic).nullMeasurableSet)
      (fun m n hmn => Iic_subset_Iic.mpr (by exact_mod_cast (neg_le_neg (Nat.cast_le.mpr hmn))))
      ⟨0, measure_ne_top μ _⟩
  have hempty : (⋂ n : ℕ, Iic (-(n : ℝ))) = ∅ := by
    ext x
    simp only [mem_iInter, mem_Iic, mem_empty_iff_false, iff_false, not_forall, not_le]
    obtain ⟨n, hn⟩ := exists_nat_gt (-x)
    exact ⟨n, by linarith⟩
  rw [hempty, measure_empty] at hsub
  have htoReal : Tendsto (fun n : ℕ => cdf1 μ (-(n : ℝ))) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hsub
    simpa [cdf1, Function.comp_def] using h
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htoReal) ε hε
  filter_upwards [Iic_mem_atBot (-(N : ℝ))] with x hx
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (cdf1_nonneg μ x)]
  have hle : cdf1 μ x ≤ cdf1 μ (-(N : ℝ)) := cdf1_mono μ hx
  have hN' := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (cdf1_nonneg μ _)] at hN'
  linarith

lemma integrable_conv1_integrand (μ : Measure ℝ) [IsFiniteMeasure μ] {T : ℝ} (hT : 0 < T) (x : ℝ) :
    Integrable (fun u : ℝ => cdf1 μ (x - u) * esseenKernel T u) := by
  have hm : 0 ≤ (μ univ).toReal := ENNReal.toReal_nonneg
  refine ((integrable_esseenKernel hT).const_mul (μ univ).toReal).mono' ?_ ?_
  · exact (((cdf1_measurable μ).comp (measurable_const.sub measurable_id)).mul
      (esseenKernel_continuous hT).measurable).aestronglyMeasurable
  · refine ae_of_all _ fun u => ?_
    have hnn := esseenKernel_nonneg hT u
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (cdf1_nonneg μ _) hnn)]
    gcongr
    exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (subset_univ _))

lemma conv1_nonneg (μ : Measure ℝ) {T : ℝ} (hT : 0 < T) (x : ℝ) : 0 ≤ conv1 μ T x :=
  integral_nonneg fun u => mul_nonneg (cdf1_nonneg μ _) (esseenKernel_nonneg hT u)

lemma conv1_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] {T : ℝ} (hT : 0 < T) (x : ℝ) :
    conv1 μ T x ≤ 1 := by
  calc conv1 μ T x
      ≤ ∫ u : ℝ, esseenKernel T u := by
          refine integral_mono (integrable_conv1_integrand μ hT x) (integrable_esseenKernel hT)
            fun u => ?_
          simpa using mul_le_mul_of_nonneg_right (cdf1_le_one μ (x - u)) (esseenKernel_nonneg hT u)
    _ = 1 := integral_esseenKernel hT

lemma conv1_tendsto_atBot (μ : Measure ℝ) [IsFiniteMeasure μ] {T : ℝ} (hT : 0 < T) :
    Tendsto (conv1 μ T) atBot (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence
    (F := fun x u : ℝ => cdf1 μ (x - u) * esseenKernel T u)
    (f := fun _ : ℝ => (0 : ℝ))
    (fun u : ℝ => (μ univ).toReal * esseenKernel T u)
    (Eventually.of_forall fun x =>
      (((cdf1_measurable μ).comp (measurable_const.sub measurable_id)).mul
        (esseenKernel_continuous hT).measurable).aestronglyMeasurable)
    (Eventually.of_forall fun x => ae_of_all _ fun u => by
      have hnn := esseenKernel_nonneg hT u
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (cdf1_nonneg μ _) hnn)]
      gcongr
      exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (subset_univ _)))
    ((integrable_esseenKernel hT).const_mul (μ univ).toReal)
    (ae_of_all _ fun u => by
      have hshift : Tendsto (fun x : ℝ => x - u) atBot atBot :=
        tendsto_atBot_add_const_right _ (-u) tendsto_id
      simpa using ((cdf1_tendsto_atBot μ).comp hshift).mul_const (esseenKernel T u))
  rw [integral_zero] at h
  exact h

lemma conv1_sub_eq_fourier (μ : Measure ℝ) [IsFiniteMeasure μ] {T a b : ℝ}
    (hT : 0 < T) (hab : a ≤ b) :
    ((conv1 μ T b - conv1 μ T a : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ in Icc (-T) T,
          ((1 - |t| / T : ℝ) : ℂ) * charFun1 μ t * segFactor a b t := by
  have hdiff_real : conv1 μ T b - conv1 μ T a =
      ∫ z : ℝ, (∫ w : ℝ in Ioc a b, esseenKernel T (w - z)) ∂μ := by
    have h1 : conv1 μ T b - conv1 μ T a =
        ∫ u : ℝ, (cdf1 μ (b - u) - cdf1 μ (a - u)) * esseenKernel T u := by
      unfold conv1
      rw [← integral_sub (integrable_conv1_integrand μ hT b) (integrable_conv1_integrand μ hT a)]
      refine integral_congr_ae (ae_of_all _ fun u => by ring)
    rw [h1]
    have hind : ∀ u : ℝ, cdf1 μ (b - u) - cdf1 μ (a - u) =
        ∫ z : ℝ, (Ioc a b).indicator (fun _ => (1 : ℝ)) (z + u) ∂μ := by
      intro u
      have hsub : Iic (a - u) ⊆ Iic (b - u) := Iic_subset_Iic.mpr (by linarith)
      have hsdiff : Iic (b - u) \ Iic (a - u) = Ioc (a - u) (b - u) := by
        ext z; simp [Ioc, Iic, and_comm]
      have hto : cdf1 μ (b - u) - cdf1 μ (a - u) = (μ (Ioc (a - u) (b - u))).toReal := by
        unfold cdf1
        rw [← ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top μ _),
          ← measure_sdiff hsub measurableSet_Iic.nullMeasurableSet (measure_ne_top μ _), hsdiff]
      rw [hto]
      have hmem : ∀ z : ℝ, z + u ∈ Ioc a b ↔ z ∈ Ioc (a - u) (b - u) := by
        intro z; simp only [mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      have hfn : (fun z : ℝ => (Ioc a b).indicator (fun _ => (1 : ℝ)) (z + u)) =
          (Ioc (a - u) (b - u)).indicator (fun _ => (1 : ℝ)) := by
        ext z; simp only [Set.indicator_apply, hmem]
      rw [hfn, integral_indicator_const _ measurableSet_Ioc, smul_eq_mul, mul_one, Measure.real_def]
    simp_rw [hind]
    have hpull : ∀ u : ℝ,
        (∫ z : ℝ, (Ioc a b).indicator (fun _ => (1 : ℝ)) (z + u) ∂μ) * esseenKernel T u =
        ∫ z : ℝ, (Ioc a b).indicator (fun _ => esseenKernel T u) (z + u) ∂μ := by
      intro u
      rw [← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp [Set.indicator_apply]
    simp_rw [hpull]
    have hfub_int : Integrable
        (fun p : ℝ × ℝ => (Ioc a b).indicator (fun _ => esseenKernel T p.1) (p.2 + p.1))
        (volume.prod μ) := by
      have hdom : Integrable (fun p : ℝ × ℝ => esseenKernel T p.1 * (1 : ℝ)) (volume.prod μ) :=
        (integrable_esseenKernel hT).mul_prod (integrable_const (1 : ℝ))
      refine hdom.mono' ?_ ?_
      · have hm_ind : Measurable
            (fun p : ℝ × ℝ => (Ioc a b).indicator (fun _ => esseenKernel T p.1) (p.2 + p.1)) := by
          exact ((esseenKernel_continuous hT).measurable.comp measurable_fst).indicator
            (measurableSet_Ioc.preimage (measurable_snd.add measurable_fst))
        exact hm_ind.aestronglyMeasurable
      · refine ae_of_all _ fun p => ?_
        have hnn := esseenKernel_nonneg hT p.1
        simp only [Set.indicator_apply, mul_one, Real.norm_eq_abs]
        split_ifs
        · rw [abs_of_nonneg hnn]
        · rw [abs_zero]; exact hnn
    rw [integral_integral_swap hfub_int]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have hshift := integral_add_right_eq_self (μ := volume)
      (fun w : ℝ => (Ioc a b).indicator (fun x => esseenKernel T (x - z)) w) z
    have hcongr : (fun u : ℝ => (Ioc a b).indicator (fun _ => esseenKernel T u) (z + u)) =
        (fun u : ℝ => (Ioc a b).indicator (fun x => esseenKernel T (x - z)) (u + z)) := by
      ext u
      rw [add_comm z u]
      simp only [Set.indicator_apply, add_sub_cancel_right]
    dsimp only
    rw [hcongr, hshift, integral_indicator measurableSet_Ioc]
  rw [hdiff_real, ← integral_complex_ofReal]
  have hf_k : ∀ z : ℝ,
      ((∫ w : ℝ in Ioc a b, esseenKernel T (w - z) : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ in Icc (-T) T,
          ((1 - |t| / T : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((t * z : ℝ) : ℂ)) * segFactor a b t := by
    intro z
    rw [← integral_complex_ofReal]
    have hpt : ∀ w : ℝ, (esseenKernel T (w - z) : ℂ) =
        (1 / (2 * Real.pi) : ℂ) *
          ∫ t : ℝ in Icc (-T) T,
            ((1 - |t| / T : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ((t * (w - z) : ℝ) : ℂ)) :=
      fun w => (esseenKernel_fourier hT (w - z)).symm
    simp_rw [hpt, integral_const_mul]
    congr 1
    have hcont : Continuous (fun p : ℝ × ℝ =>
        ((1 - |p.2| / T : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((p.2 * (p.1 - z) : ℝ) : ℂ))) := by fun_prop
    have hfub : Integrable (fun p : ℝ × ℝ =>
        ((1 - |p.2| / T : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((p.2 * (p.1 - z) : ℝ) : ℂ)))
        ((volume.restrict (Ioc a b)).prod (volume.restrict (Icc (-T) T))) := by
      have : IsFiniteMeasure (volume.restrict (Ioc a b)) := ⟨by simp [Real.volume_Ioc]⟩
      have : IsFiniteMeasure (volume.restrict (Icc (-T) T)) := ⟨by simp [Real.volume_Icc]⟩
      have hdom : Integrable (fun _p : ℝ × ℝ => (1 : ℝ))
          ((volume.restrict (Ioc a b)).prod (volume.restrict (Icc (-T) T))) :=
        integrable_const (1 : ℝ)
      refine hdom.mono' hcont.aestronglyMeasurable ?_
      filter_upwards [(Measure.quasiMeasurePreserving_snd
        (μ := volume.restrict (Ioc a b))
        (ν := volume.restrict (Icc (-T) T))).ae
        (ae_restrict_mem (μ := volume) measurableSet_Icc)] with p hp2
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |1 - |p.2| / T| ≤ 1 := by
        rw [abs_of_nonneg]
        · have : 0 ≤ |p.2| / T := by positivity
          linarith
        · have hle : |p.2| ≤ T := abs_le.mpr hp2
          rw [sub_nonneg, div_le_one hT]
          exact hle
      have h2 : ‖Complex.exp (-Complex.I * ((p.2 * (p.1 - z) : ℝ) : ℂ))‖ = 1 := by
        rw [show -Complex.I * ((p.2 * (p.1 - z) : ℝ) : ℂ) =
          ((-(p.2 * (p.1 - z)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [h2, mul_one]
      exact h1
    rw [integral_integral_swap hfub]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    have hsplit_w : ∀ w : ℝ,
        ((1 - |t| / T : ℝ) : ℂ) * Complex.exp (-Complex.I * ((t * (w - z) : ℝ) : ℂ)) =
        (((1 - |t| / T : ℝ) : ℂ) * Complex.exp (Complex.I * ((t * z : ℝ) : ℂ))) *
          Complex.exp (-Complex.I * ((t * w : ℝ) : ℂ)) := by
      intro w
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    simp_rw [hsplit_w, integral_const_mul]
    rw [integral_exp_neg_mul_I a b t, if_pos hab]
  simp_rw [hf_k, integral_const_mul]
  congr 1
  have hfub2 : Integrable (fun p : ℝ × ℝ =>
      ((1 - |p.2| / T : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((p.2 * p.1 : ℝ) : ℂ)) * segFactor a b p.2)
      (μ.prod (volume.restrict (Icc (-T) T))) := by
    have hdom : Integrable (fun _p : ℝ × ℝ => b - a)
        (μ.prod (volume.restrict (Icc (-T) T))) := integrable_const (b - a)
    refine hdom.mono' ?_ ?_
    · have hm : Measurable (fun p : ℝ × ℝ =>
          ((1 - |p.2| / T : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((p.2 * p.1 : ℝ) : ℂ)) * segFactor a b p.2) := by
        have hm1 : Measurable (fun p : ℝ × ℝ => ((1 - |p.2| / T : ℝ) : ℂ)) := by fun_prop
        have hm2 : Measurable (fun p : ℝ × ℝ =>
            Complex.exp (Complex.I * ((p.2 * p.1 : ℝ) : ℂ))) := by fun_prop
        have hm3 : Measurable (fun t : ℝ => segFactor a b t) := by
          unfold segFactor
          exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)
        exact (hm1.mul hm2).mul (hm3.comp measurable_snd)
      exact hm.aestronglyMeasurable
    · filter_upwards [(Measure.quasiMeasurePreserving_snd
        (μ := μ)
        (ν := volume.restrict (Icc (-T) T))).ae
        (ae_restrict_mem (μ := volume) measurableSet_Icc)] with p hp2
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |1 - |p.2| / T| ≤ 1 := by
        rw [abs_of_nonneg]
        · linarith [div_nonneg (abs_nonneg p.2) hT.le]
        · rw [sub_nonneg, div_le_one hT]; exact abs_le.mpr hp2
      have h2 : ‖Complex.exp (Complex.I * ((p.2 * p.1 : ℝ) : ℂ))‖ = 1 := by
        rw [show Complex.I * ((p.2 * p.1 : ℝ) : ℂ) = ((p.2 * p.1 : ℝ) : ℂ) * Complex.I by ring]
        exact Complex.norm_exp_ofReal_mul_I _
      have h3 := norm_segFactor_le (t := p.2) hab
      rw [h2, mul_one]
      calc |1 - |p.2| / T| * ‖segFactor a b p.2‖
          ≤ 1 * (b - a) := mul_le_mul h1 h3 (norm_nonneg _) (by norm_num)
        _ = b - a := one_mul _
  rw [integral_integral_swap hfub2]
  refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
  have hfactor : ∀ z : ℝ,
      ((1 - |t| / T : ℝ) : ℂ) * Complex.exp (Complex.I * ((t * z : ℝ) : ℂ)) * segFactor a b t =
      Complex.exp (Complex.I * ((t * z : ℝ) : ℂ)) *
        (((1 - |t| / T : ℝ) : ℂ) * segFactor a b t) := fun z => by ring
  simp_rw [hfactor, integral_mul_const]
  unfold charFun1
  ring

lemma conv1_abs_le (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {T : ℝ} (hT : 0 < T)
    (hint : Integrable (fun t : ℝ => ‖charFun1 μ t - charFun1 ν t‖ / |t|)
      (volume.restrict (Icc (-T) T)))
    (x : ℝ) :
    |conv1 μ T x - conv1 ν T x| ≤
      1 / (2 * Real.pi) *
        ∫ t : ℝ in Icc (-T) T, ‖charFun1 μ t - charFun1 ν t‖ / |t| := by
  let h : ℝ → ℂ := fun t =>
    ((1 - |t| / T : ℝ) : ℂ) * (charFun1 μ t - charFun1 ν t) / (-Complex.I * (t : ℂ))
  have hh_meas : Measurable h := by
    have hc_char : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ], Continuous (charFun1 ρ) := by
      intro ρ _
      refine continuous_of_dominated (bound := fun _ : ℝ => (1 : ℝ))
        (fun t => by fun_prop)
        (fun t => ae_of_all _ fun z => by
          rw [show Complex.I * ((t * z : ℝ) : ℂ) = ((t * z : ℝ) : ℂ) * Complex.I by ring]
          exact (Complex.norm_exp_ofReal_mul_I _).le)
        (integrable_const 1)
        (ae_of_all _ fun z => by fun_prop)
    have h1 : Measurable (fun t : ℝ => ((1 - |t| / T : ℝ) : ℂ)) := by fun_prop
    have h2 : Measurable (fun t : ℝ => charFun1 μ t - charFun1 ν t) :=
      ((hc_char μ).sub (hc_char ν)).measurable
    have h3 : Measurable (fun t : ℝ => -Complex.I * (t : ℂ)) := by fun_prop
    exact (h1.mul h2).div h3
  have hh_bnd : ∀ᵐ t : ℝ ∂(volume.restrict (Icc (-T) T)),
      ‖h t‖ ≤ ‖charFun1 μ t - charFun1 ν t‖ / |t| := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    unfold h
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_neg,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |1 - |t| / T| ≤ 1 := by
      rw [abs_of_nonneg]
      · linarith [div_nonneg (abs_nonneg t) hT.le]
      · rw [sub_nonneg, div_le_one hT]; exact abs_le.mpr ht
    gcongr
    simpa using mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have hh_int : Integrable h (volume.restrict (Icc (-T) T)) :=
    hint.mono' hh_meas.aestronglyMeasurable hh_bnd
  have hterm_int : ∀ y : ℝ,
      Integrable (fun t : ℝ => h t * Complex.exp (-Complex.I * ((t * y : ℝ) : ℂ)))
        (volume.restrict (Icc (-T) T)) := by
    intro y
    refine hint.mono' (hh_meas.mul (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards [hh_bnd] with t ht
    rw [norm_mul, show -Complex.I * ((t * y : ℝ) : ℂ) = ((-(t * y) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact ht
  have heq_sub : ∀ a : ℝ, a ≤ x →
      (((conv1 μ T x - conv1 ν T x) - (conv1 μ T a - conv1 ν T a) : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℂ) *
        ((∫ t : ℝ in Icc (-T) T, h t * Complex.exp (-Complex.I * ((t * x : ℝ) : ℂ))) -
         (∫ t : ℝ in Icc (-T) T, h t * Complex.exp (-Complex.I * ((t * a : ℝ) : ℂ)))) := by
    intro a hax
    have hμ := conv1_sub_eq_fourier μ hT hax
    have hν := conv1_sub_eq_fourier ν hT hax
    have hsub_lhs : (((conv1 μ T x - conv1 ν T x) - (conv1 μ T a - conv1 ν T a) : ℝ) : ℂ) =
        ((conv1 μ T x - conv1 μ T a : ℝ) : ℂ) - ((conv1 ν T x - conv1 ν T a : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsub_lhs, hμ, hν, ← mul_sub]
    congr 1
    have hcont_c : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ], Continuous (charFun1 ρ) := by
      intro ρ _
      refine continuous_of_dominated (bound := fun _ : ℝ => (1 : ℝ))
        (fun t => by fun_prop)
        (fun t => ae_of_all _ fun z => by
          rw [show Complex.I * ((t * z : ℝ) : ℂ) = ((t * z : ℝ) : ℂ) * Complex.I by ring]
          exact (Complex.norm_exp_ofReal_mul_I _).le)
        (integrable_const 1)
        (ae_of_all _ fun z => by fun_prop)
    have hi_ρ : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
        Integrable (fun t : ℝ => ((1 - |t| / T : ℝ) : ℂ) * charFun1 ρ t * segFactor a x t)
          (volume.restrict (Icc (-T) T)) := by
      intro ρ _
      refine (integrable_const (x - a)).mono' ?_ ?_
      · have hm3 : Measurable (fun t : ℝ => segFactor a x t) := by
          unfold segFactor
          exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)
        exact (((by fun_prop : Measurable (fun t : ℝ => ((1 - |t| / T : ℝ) : ℂ))).mul
          (hcont_c ρ).measurable).mul hm3).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1 : |1 - |t| / T| ≤ 1 := by
          rw [abs_of_nonneg]
          · linarith [div_nonneg (abs_nonneg t) hT.le]
          · rw [sub_nonneg, div_le_one hT]; exact abs_le.mpr ht
        have h2 : ‖charFun1 ρ t‖ ≤ 1 := by
          calc ‖charFun1 ρ t‖
              ≤ ∫ z : ℝ, ‖Complex.exp (Complex.I * ((t * z : ℝ) : ℂ))‖ ∂ρ :=
                  norm_integral_le_integral_norm _
            _ = ∫ _z : ℝ, (1 : ℝ) ∂ρ := integral_congr_ae (ae_of_all _ fun z => by
                  dsimp only
                  rw [show Complex.I * ((t * z : ℝ) : ℂ) = ((t * z : ℝ) : ℂ) * Complex.I by ring]
                  exact Complex.norm_exp_ofReal_mul_I _)
            _ ≤ 1 := by simp
        have h3 := norm_segFactor_le (t := t) hax
        calc |1 - |t| / T| * ‖charFun1 ρ t‖ * ‖segFactor a x t‖
            ≤ 1 * 1 * (x - a) :=
                mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)) h3
                  (norm_nonneg _) (by norm_num)
          _ = x - a := by ring
    rw [← integral_sub (hi_ρ μ) (hi_ρ ν), ← integral_sub (hterm_int x) (hterm_int a)]
    refine integral_congr_ae ?_
    have hne : ∀ᵐ t : ℝ ∂(volume.restrict (Icc (-T) T)), t ≠ 0 := by
      have : volume ({0} : Set ℝ) = 0 := Real.volume_singleton
      exact ae_restrict_of_ae (compl_mem_ae_iff.mpr this)
    filter_upwards [hne] with t ht
    simp only [h, segFactor, if_neg ht]
    ring
  have hlhs_tend : Tendsto
      (fun a : ℝ => (((conv1 μ T x - conv1 ν T x) - (conv1 μ T a - conv1 ν T a) : ℝ) : ℂ))
      atBot (𝓝 ((conv1 μ T x - conv1 ν T x : ℝ) : ℂ)) := by
    have h1 := (conv1_tendsto_atBot μ hT).sub (conv1_tendsto_atBot ν hT)
    have h2 : Tendsto (fun a : ℝ => (conv1 μ T x - conv1 ν T x) - (conv1 μ T a - conv1 ν T a))
        atBot (𝓝 (conv1 μ T x - conv1 ν T x)) := by
      simpa using tendsto_const_nhds.sub h1
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp h2
  have hrhs_tend : Tendsto
      (fun a : ℝ => (1 / (2 * Real.pi) : ℂ) *
        ((∫ t : ℝ in Icc (-T) T, h t * Complex.exp (-Complex.I * ((t * x : ℝ) : ℂ))) -
         (∫ t : ℝ in Icc (-T) T, h t * Complex.exp (-Complex.I * ((t * a : ℝ) : ℂ)))))
      atBot (𝓝 ((1 / (2 * Real.pi) : ℂ) *
        (∫ t : ℝ in Icc (-T) T, h t * Complex.exp (-Complex.I * ((t * x : ℝ) : ℂ))))) := by
    have hrl := tendsto_Icc_exp_neg_mul_I h hh_int
    simpa using (tendsto_const_nhds.sub hrl).const_mul (1 / (2 * Real.pi) : ℂ)
  have hev : (fun a : ℝ => (((conv1 μ T x - conv1 ν T x) - (conv1 μ T a - conv1 ν T a) : ℝ) : ℂ))
      =ᶠ[atBot]
      (fun a : ℝ => (1 / (2 * Real.pi) : ℂ) *
        ((∫ t : ℝ in Icc (-T) T, h t * Complex.exp (-Complex.I * ((t * x : ℝ) : ℂ))) -
         (∫ t : ℝ in Icc (-T) T, h t * Complex.exp (-Complex.I * ((t * a : ℝ) : ℂ))))) := by
    filter_upwards [Iic_mem_atBot x] with a ha
    exact heq_sub a ha
  have hfinal := tendsto_nhds_unique hlhs_tend (hrhs_tend.congr' hev.symm)
  have hnorm := congrArg norm hfinal
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul] at hnorm
  rw [hnorm]
  have hc_norm : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hc_norm]
  gcongr
  calc ‖∫ t : ℝ in Icc (-T) T, h t * Complex.exp (-Complex.I * ((t * x : ℝ) : ℂ))‖
      ≤ ∫ t : ℝ in Icc (-T) T, ‖h t * Complex.exp (-Complex.I * ((t * x : ℝ) : ℂ))‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ in Icc (-T) T, ‖charFun1 μ t - charFun1 ν t‖ / |t| := by
          refine integral_mono_ae (hterm_int x).norm hint ?_
          filter_upwards [hh_bnd] with t ht
          rw [norm_mul, show -Complex.I * ((t * x : ℝ) : ℂ) = ((-(t * x) : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact ht

lemma esseen_1d (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {L T : ℝ} (hL : 0 ≤ L) (hT : 0 < T)
    (hlip : ∀ x x' : ℝ, |cdf1 ν x' - cdf1 ν x| ≤ L * |x' - x|)
    (hint : Integrable (fun t : ℝ => ‖charFun1 μ t - charFun1 ν t‖ / |t|)
      (volume.restrict (Icc (-T) T)))
    (x : ℝ) :
    |cdf1 μ x - cdf1 ν x| ≤
      3 / (4 * Real.pi) * (∫ t : ℝ in Icc (-T) T, ‖charFun1 μ t - charFun1 ν t‖ / |t|) +
      24 * L / T := by
  let S : Set ℝ := Set.range (fun y : ℝ => |cdf1 μ y - cdf1 ν y|)
  have hSbdd : BddAbove S := ⟨2, by
    rintro _ ⟨y, rfl⟩
    calc |cdf1 μ y - cdf1 ν y| ≤ |cdf1 μ y| + |cdf1 ν y| := abs_sub _ _
      _ = cdf1 μ y + cdf1 ν y := by rw [abs_of_nonneg (cdf1_nonneg μ _), abs_of_nonneg (cdf1_nonneg ν _)]
      _ ≤ 1 + 1 := add_le_add (cdf1_le_one μ _) (cdf1_le_one ν _)
      _ = 2 := by norm_num⟩
  have hSne : S.Nonempty := ⟨|cdf1 μ x - cdf1 ν x|, x, rfl⟩
  let Δ := sSup S
  let M := 1 / (2 * Real.pi) * ∫ t : ℝ in Icc (-T) T, ‖charFun1 μ t - charFun1 ν t‖ / |t|
  have hM : ∀ y : ℝ, |conv1 μ T y - conv1 ν T y| ≤ M := fun y => conv1_abs_le μ ν hT hint y
  let a := 8 / T
  have ha : 0 < a := by positivity
  let q := ∫ u : ℝ in Icc (-a) a, esseenKernel T u
  have hq_lo : 5 / 6 ≤ q := esseenKernel_mass_Icc hT
  have hq_hi : q ≤ 1 := by
    calc q ≤ ∫ u : ℝ, esseenKernel T u :=
          setIntegral_le_integral (integrable_esseenKernel hT) (ae_of_all _ (esseenKernel_nonneg hT))
      _ = 1 := integral_esseenKernel hT
  have hΔ_bd : ∀ y : ℝ, |cdf1 μ y - cdf1 ν y| ≤ Δ := fun y => le_csSup hSbdd ⟨y, rfl⟩
  have hΔ_nn : 0 ≤ Δ := (abs_nonneg _).trans (hΔ_bd x)
  have hstep : Δ ≤ (3 / 2) * M + 24 * L / T := by
    by_contra hlt
    push Not at hlt
    set ε := (Δ - ((3 / 2) * M + 24 * L / T)) / 2 with hε_def
    have hε : 0 < ε := by linarith
    obtain ⟨_, ⟨y₀, rfl⟩, hy₀⟩ := exists_lt_of_lt_csSup hSne (show Δ - ε < Δ by linarith)
    have hkern_int := integrable_esseenKernel hT
    have hdiff_int : ∀ y : ℝ, Integrable (fun u : ℝ => (cdf1 μ (y - u) - cdf1 ν (y - u)) * esseenKernel T u) := by
      intro y
      exact ((integrable_conv1_integrand μ hT y).sub (integrable_conv1_integrand ν hT y)).congr
        (ae_of_all _ fun u => by dsimp only [Pi.sub_apply]; ring)
    have hconv_eq : ∀ y : ℝ, conv1 μ T y - conv1 ν T y =
        ∫ u : ℝ, (cdf1 μ (y - u) - cdf1 ν (y - u)) * esseenKernel T u := by
      intro y
      unfold conv1
      rw [← integral_sub (integrable_conv1_integrand μ hT y) (integrable_conv1_integrand ν hT y)]
      exact integral_congr_ae (ae_of_all _ fun u => by ring)
    have htail_val : ∫ u : ℝ in (Icc (-a) a)ᶜ, esseenKernel T u = 1 - q := by
      have hsp := integral_add_compl (s := Icc (-a) a) measurableSet_Icc hkern_int
      rw [integral_esseenKernel hT] at hsp
      linarith
    dsimp only at hy₀
    have habs_cases : Δ - ε < cdf1 μ y₀ - cdf1 ν y₀ ∨ Δ - ε < cdf1 ν y₀ - cdf1 μ y₀ := by
      rcases le_or_gt 0 (cdf1 μ y₀ - cdf1 ν y₀) with h | h
      · left; rw [abs_of_nonneg h] at hy₀; exact hy₀
      · right; rw [abs_of_neg h] at hy₀; linarith
    have hineq : (2 * q - 1) * Δ - q * ε - 2 * q * a * L ≤ M := by
      rcases habs_cases with hpos | hneg
      · have hlo1 : ∀ u ∈ Icc (-a) a,
            (Δ - ε - 2 * a * L) * esseenKernel T u ≤
            (cdf1 μ (y₀ + a - u) - cdf1 ν (y₀ + a - u)) * esseenKernel T u := by
          intro u hu
          apply mul_le_mul_of_nonneg_right _ (esseenKernel_nonneg hT u)
          have hF : cdf1 μ y₀ ≤ cdf1 μ (y₀ + a - u) := cdf1_mono μ (by linarith [hu.2])
          have hG : cdf1 ν (y₀ + a - u) - cdf1 ν y₀ ≤ 2 * a * L := by
            have := hlip y₀ (y₀ + a - u)
            have habs_u : |(y₀ + a - u) - y₀| ≤ 2 * a := by
              rw [show (y₀ + a - u) - y₀ = a - u by ring, abs_le]
              constructor <;> linarith [hu.1, hu.2]
            calc cdf1 ν (y₀ + a - u) - cdf1 ν y₀
                ≤ |cdf1 ν (y₀ + a - u) - cdf1 ν y₀| := le_abs_self _
              _ ≤ L * |(y₀ + a - u) - y₀| := this
              _ ≤ L * (2 * a) := mul_le_mul_of_nonneg_left habs_u hL
              _ = 2 * a * L := by ring
          linarith
        have hlo2 : ∀ u ∈ (Icc (-a) a)ᶜ,
            (-Δ) * esseenKernel T u ≤
            (cdf1 μ (y₀ + a - u) - cdf1 ν (y₀ + a - u)) * esseenKernel T u := by
          intro u _
          apply mul_le_mul_of_nonneg_right _ (esseenKernel_nonneg hT u)
          linarith [(abs_le.mp (hΔ_bd (y₀ + a - u))).1]
        have hi1 : (Δ - ε - 2 * a * L) * q ≤
            ∫ u : ℝ in Icc (-a) a,
              (cdf1 μ (y₀ + a - u) - cdf1 ν (y₀ + a - u)) * esseenKernel T u := by
          calc (Δ - ε - 2 * a * L) * q
              = ∫ u : ℝ in Icc (-a) a, (Δ - ε - 2 * a * L) * esseenKernel T u := by
                  rw [integral_const_mul]
            _ ≤ _ := setIntegral_mono_on (hkern_int.const_mul _).integrableOn
                  (hdiff_int _).integrableOn measurableSet_Icc hlo1
        have hi2 : (-Δ) * (1 - q) ≤
            ∫ u : ℝ in (Icc (-a) a)ᶜ,
              (cdf1 μ (y₀ + a - u) - cdf1 ν (y₀ + a - u)) * esseenKernel T u := by
          calc (-Δ) * (1 - q)
              = ∫ u : ℝ in (Icc (-a) a)ᶜ, (-Δ) * esseenKernel T u := by
                  rw [integral_const_mul, htail_val]
            _ ≤ _ := setIntegral_mono_on (hkern_int.const_mul _).integrableOn
                  (hdiff_int _).integrableOn measurableSet_Icc.compl hlo2
        have hsp := integral_add_compl (s := Icc (-a) a) measurableSet_Icc (hdiff_int (y₀ + a))
        have hbd := (le_abs_self _).trans (hM (y₀ + a))
        rw [hconv_eq (y₀ + a), ← hsp] at hbd
        linarith
      · have hhi1 : ∀ u ∈ Icc (-a) a,
            (cdf1 μ (y₀ - a - u) - cdf1 ν (y₀ - a - u)) * esseenKernel T u ≤
            (-(Δ - ε - 2 * a * L)) * esseenKernel T u := by
          intro u hu
          apply mul_le_mul_of_nonneg_right _ (esseenKernel_nonneg hT u)
          have hF : cdf1 μ (y₀ - a - u) ≤ cdf1 μ y₀ := cdf1_mono μ (by linarith [hu.1])
          have hG : cdf1 ν y₀ - cdf1 ν (y₀ - a - u) ≤ 2 * a * L := by
            have := hlip (y₀ - a - u) y₀
            have habs_u : |y₀ - (y₀ - a - u)| ≤ 2 * a := by
              rw [show y₀ - (y₀ - a - u) = a + u by ring, abs_le]
              constructor <;> linarith [hu.1, hu.2]
            calc cdf1 ν y₀ - cdf1 ν (y₀ - a - u)
                ≤ |cdf1 ν y₀ - cdf1 ν (y₀ - a - u)| := le_abs_self _
              _ ≤ L * |y₀ - (y₀ - a - u)| := this
              _ ≤ L * (2 * a) := mul_le_mul_of_nonneg_left habs_u hL
              _ = 2 * a * L := by ring
          linarith
        have hhi2 : ∀ u ∈ (Icc (-a) a)ᶜ,
            (cdf1 μ (y₀ - a - u) - cdf1 ν (y₀ - a - u)) * esseenKernel T u ≤
            Δ * esseenKernel T u := by
          intro u _
          apply mul_le_mul_of_nonneg_right _ (esseenKernel_nonneg hT u)
          exact (abs_le.mp (hΔ_bd (y₀ - a - u))).2
        have hi1 : ∫ u : ℝ in Icc (-a) a,
              (cdf1 μ (y₀ - a - u) - cdf1 ν (y₀ - a - u)) * esseenKernel T u ≤
            (-(Δ - ε - 2 * a * L)) * q := by
          calc _ ≤ ∫ u : ℝ in Icc (-a) a, (-(Δ - ε - 2 * a * L)) * esseenKernel T u :=
                  setIntegral_mono_on (hdiff_int _).integrableOn
                    (hkern_int.const_mul _).integrableOn measurableSet_Icc hhi1
            _ = (-(Δ - ε - 2 * a * L)) * q := by rw [integral_const_mul]
        have hi2 : ∫ u : ℝ in (Icc (-a) a)ᶜ,
              (cdf1 μ (y₀ - a - u) - cdf1 ν (y₀ - a - u)) * esseenKernel T u ≤
            Δ * (1 - q) := by
          calc _ ≤ ∫ u : ℝ in (Icc (-a) a)ᶜ, Δ * esseenKernel T u :=
                  setIntegral_mono_on (hdiff_int _).integrableOn
                    (hkern_int.const_mul _).integrableOn measurableSet_Icc.compl hhi2
            _ = Δ * (1 - q) := by rw [integral_const_mul, htail_val]
        have hsp := integral_add_compl (s := Icc (-a) a) measurableSet_Icc (hdiff_int (y₀ - a))
        have hbd := (neg_le_abs _).trans (hM (y₀ - a))
        rw [hconv_eq (y₀ - a), ← hsp] at hbd
        linarith
    have h2q : 2 / 3 ≤ 2 * q - 1 := by linarith
    have haL : 2 * q * a * L ≤ 2 * a * L := by
      have : 0 ≤ a * L := mul_nonneg ha.le hL
      nlinarith
    have h2aL : 2 * a * L = 16 * L / T := by simp only [a]; ring
    have hqε : q * ε ≤ ε := by nlinarith
    have hΔ_ge : 2 / 3 * Δ ≤ (2 * q - 1) * Δ := mul_le_mul_of_nonneg_right h2q hΔ_nn
    have h16 : 16 * L / T = 2 / 3 * (24 * L / T) := by ring
    linarith
  calc |cdf1 μ x - cdf1 ν x| ≤ Δ := hΔ_bd x
    _ ≤ (3 / 2) * M + 24 * L / T := hstep
    _ = 3 / (4 * Real.pi) * (∫ t : ℝ in Icc (-T) T, ‖charFun1 μ t - charFun1 ν t‖ / |t|) +
          24 * L / T := by simp only [M]; ring

/-! ### 5. Two-dimensional Sadikova (1966) smoothing inequality -/

noncomputable def conv2 (μ : Measure (ℝ × ℝ)) (T x y : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, cdf2 μ (x - p.1) (y - p.2) * (esseenKernel T p.1 * esseenKernel T p.2)

lemma cdf2_nonneg (μ : Measure (ℝ × ℝ)) (x y : ℝ) : 0 ≤ cdf2 μ x y :=
  ENNReal.toReal_nonneg

lemma cdf2_le_univ (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] (x y : ℝ) :
    cdf2 μ x y ≤ (μ univ).toReal :=
  ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (subset_univ _))

lemma cdf2_mono (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] {x₁ x₂ y₁ y₂ : ℝ}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) : cdf2 μ x₁ y₁ ≤ cdf2 μ x₂ y₂ :=
  ENNReal.toReal_mono (measure_ne_top μ _)
    (measure_mono (prod_mono (Iic_subset_Iic.mpr hx) (Iic_subset_Iic.mpr hy)))

lemma cdf2_measurable (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] :
    Measurable (fun p : ℝ × ℝ => cdf2 μ p.1 p.2) := by
  have hm : ∀ q : ℝ, Measurable (fun x : ℝ => cdf2 μ x q) := fun q =>
    (show Monotone (fun x : ℝ => cdf2 μ x q) from fun _ _ h => cdf2_mono μ h le_rfl).measurable
  -- Direct measurability via right-continuity from rationals
  have hrc : ∀ x y : ℝ, Tendsto (fun n : ℕ => cdf2 μ (x + 1 / (n + 1 : ℝ)) (y + 1 / (n + 1 : ℝ)))
      atTop (𝓝 (cdf2 μ x y)) := by
    intro x y
    have hsub := tendsto_measure_iInter_atTop
      (μ := μ)
      (s := fun n : ℕ => Iic (x + 1 / (n + 1 : ℝ)) ×ˢ Iic (y + 1 / (n + 1 : ℝ)))
      (fun n => (measurableSet_Iic.prod measurableSet_Iic).nullMeasurableSet)
      (fun m n hmn => prod_mono
        (Iic_subset_Iic.mpr (by gcongr))
        (Iic_subset_Iic.mpr (by gcongr)))
      ⟨0, measure_ne_top μ _⟩
    have hinter : (⋂ n : ℕ, Iic (x + 1 / (n + 1 : ℝ)) ×ˢ Iic (y + 1 / (n + 1 : ℝ))) =
        Iic x ×ˢ Iic y := by
      ext ⟨a, b⟩
      simp only [mem_iInter, mem_prod, mem_Iic]
      constructor
      · intro h
        refine ⟨le_of_forall_pos_le_add fun ε hε => ?_,
                le_of_forall_pos_le_add fun ε hε => ?_⟩
        · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
          exact (h n).1.trans (by linarith)
        · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
          exact (h n).2.trans (by linarith)
      · intro ⟨ha, hb⟩ n
        exact ⟨ha.trans (by linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]),
               hb.trans (by linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity])⟩
    rw [hinter] at hsub
    exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp hsub
  -- Approximate from above by rational grid step functions
  let approx : ℕ → ℝ × ℝ → ℝ := fun n p =>
    cdf2 μ ((⌊p.1 * (n + 1 : ℝ)⌋ + 1 : ℤ) / (n + 1 : ℝ))
      ((⌊p.2 * (n + 1 : ℝ)⌋ + 1 : ℤ) / (n + 1 : ℝ))
  have hm_approx : ∀ n : ℕ, Measurable (approx n) := by
    intro n
    let g : ℤ × ℤ → ℝ := fun k => cdf2 μ ((k.1 + 1 : ℤ) / (n + 1 : ℝ)) ((k.2 + 1 : ℤ) / (n + 1 : ℝ))
    have hcomp : approx n = fun p : ℝ × ℝ => g (⌊p.1 * (n + 1 : ℝ)⌋, ⌊p.2 * (n + 1 : ℝ)⌋) := rfl
    rw [hcomp]
    have h1 : Measurable (fun p : ℝ × ℝ => (⌊p.1 * (n + 1 : ℝ)⌋, ⌊p.2 * (n + 1 : ℝ)⌋)) :=
      (Int.measurable_floor.comp (measurable_fst.mul_const _)).prodMk
        (Int.measurable_floor.comp (measurable_snd.mul_const _))
    exact measurable_of_countable g |>.comp h1
  have htend : ∀ p : ℝ × ℝ, Tendsto (fun n : ℕ => approx n p) atTop (𝓝 (cdf2 μ p.1 p.2)) := by
    intro p
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hrc p.1 p.2) ?_ ?_
    · intro n
      have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      refine cdf2_mono μ ?_ ?_
      · rw [le_div_iff₀ hpos]; push_cast; linarith [Int.lt_floor_add_one (p.1 * (n + 1 : ℝ))]
      · rw [le_div_iff₀ hpos]; push_cast; linarith [Int.lt_floor_add_one (p.2 * (n + 1 : ℝ))]
    · intro n
      have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      refine cdf2_mono μ ?_ ?_
      · rw [div_le_iff₀ hpos]; push_cast
        have := Int.floor_le (p.1 * (n + 1 : ℝ))
        field_simp [hpos.ne']
        linarith
      · rw [div_le_iff₀ hpos]; push_cast
        have := Int.floor_le (p.2 * (n + 1 : ℝ))
        field_simp [hpos.ne']
        linarith
  exact measurable_of_tendsto_metrizable hm_approx (tendsto_pi_nhds.mpr htend)

lemma integrable_prod_esseenKernel {T : ℝ} (hT : 0 < T) :
    Integrable (fun p : ℝ × ℝ => esseenKernel T p.1 * esseenKernel T p.2) :=
  (integrable_esseenKernel hT).mul_prod (integrable_esseenKernel hT)

lemma integral_prod_esseenKernel {T : ℝ} (hT : 0 < T) :
    ∫ p : ℝ × ℝ, esseenKernel T p.1 * esseenKernel T p.2 = 1 := by
  rw [Measure.volume_eq_prod, integral_prod_mul, integral_esseenKernel hT, mul_one]

lemma integrable_conv2_integrand (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    {T : ℝ} (hT : 0 < T) (x y : ℝ) :
    Integrable (fun p : ℝ × ℝ =>
      cdf2 μ (x - p.1) (y - p.2) * (esseenKernel T p.1 * esseenKernel T p.2)) := by
  refine ((integrable_prod_esseenKernel hT).const_mul (μ univ).toReal).mono' ?_ ?_
  · have hm : Measurable (fun p : ℝ × ℝ => (x - p.1, y - p.2)) :=
      (measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd)
    exact (((cdf2_measurable μ).comp hm).mul
      (((esseenKernel_continuous hT).comp continuous_fst).mul
       ((esseenKernel_continuous hT).comp continuous_snd)).measurable).aestronglyMeasurable
  · refine ae_of_all _ fun p => ?_
    have hnn := mul_nonneg (esseenKernel_nonneg hT p.1) (esseenKernel_nonneg hT p.2)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (cdf2_nonneg μ _ _) hnn)]
    exact mul_le_mul_of_nonneg_right (cdf2_le_univ μ _ _) hnn

lemma conv2_tendsto_fst_atBot (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    {T : ℝ} (hT : 0 < T) (y : ℝ) :
    Tendsto (fun x : ℝ => conv2 μ T x y) atBot (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence
    (F := fun x (p : ℝ × ℝ) =>
      cdf2 μ (x - p.1) (y - p.2) * (esseenKernel T p.1 * esseenKernel T p.2))
    (f := fun _ : ℝ × ℝ => (0 : ℝ))
    (fun p : ℝ × ℝ => (μ univ).toReal * (esseenKernel T p.1 * esseenKernel T p.2))
    (Eventually.of_forall fun x => by
      have hm : Measurable (fun p : ℝ × ℝ => (x - p.1, y - p.2)) :=
        (measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd)
      exact (((cdf2_measurable μ).comp hm).mul
        (((esseenKernel_continuous hT).comp continuous_fst).mul
         ((esseenKernel_continuous hT).comp continuous_snd)).measurable).aestronglyMeasurable)
    (Eventually.of_forall fun x => ae_of_all _ fun p => by
      have hnn := mul_nonneg (esseenKernel_nonneg hT p.1) (esseenKernel_nonneg hT p.2)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (cdf2_nonneg μ _ _) hnn)]
      exact mul_le_mul_of_nonneg_right (cdf2_le_univ μ _ _) hnn)
    ((integrable_prod_esseenKernel hT).const_mul (μ univ).toReal)
    (ae_of_all _ fun p => by
      have hfst : Tendsto (fun x : ℝ => cdf2 μ (x - p.1) (y - p.2)) atBot (𝓝 0) := by
        refine squeeze_zero (g := fun x : ℝ => cdf1 (μ.map Prod.fst) (x - p.1)) (fun x => cdf2_nonneg μ _ _) (fun x => ?_) ?_
        · rw [cdf1, Measure.map_apply measurable_fst measurableSet_Iic]
          exact ENNReal.toReal_mono (measure_ne_top μ _)
            (measure_mono (fun q hq => hq.1))
        · have h1 := (cdf1_tendsto_atBot (μ.map Prod.fst)).comp
            (tendsto_atBot_add_const_right _ (-p.1) tendsto_id)
          refine h1.congr fun x => ?_
          simp [cdf1, Measure.map_apply measurable_fst measurableSet_Iic, sub_eq_add_neg]
      simpa using hfst.mul_const (esseenKernel T p.1 * esseenKernel T p.2))
  simpa [conv2] using h

lemma conv2_tendsto_snd_atBot (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    {T : ℝ} (hT : 0 < T) (x : ℝ) :
    Tendsto (fun y : ℝ => conv2 μ T x y) atBot (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence
    (F := fun y (p : ℝ × ℝ) =>
      cdf2 μ (x - p.1) (y - p.2) * (esseenKernel T p.1 * esseenKernel T p.2))
    (f := fun _ : ℝ × ℝ => (0 : ℝ))
    (fun p : ℝ × ℝ => (μ univ).toReal * (esseenKernel T p.1 * esseenKernel T p.2))
    (Eventually.of_forall fun y => by
      have hm : Measurable (fun p : ℝ × ℝ => (x - p.1, y - p.2)) :=
        (measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd)
      exact (((cdf2_measurable μ).comp hm).mul
        (((esseenKernel_continuous hT).comp continuous_fst).mul
         ((esseenKernel_continuous hT).comp continuous_snd)).measurable).aestronglyMeasurable)
    (Eventually.of_forall fun y => ae_of_all _ fun p => by
      have hnn := mul_nonneg (esseenKernel_nonneg hT p.1) (esseenKernel_nonneg hT p.2)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (cdf2_nonneg μ _ _) hnn)]
      exact mul_le_mul_of_nonneg_right (cdf2_le_univ μ _ _) hnn)
    ((integrable_prod_esseenKernel hT).const_mul (μ univ).toReal)
    (ae_of_all _ fun p => by
      have hsnd : Tendsto (fun y : ℝ => cdf2 μ (x - p.1) (y - p.2)) atBot (𝓝 0) := by
        refine squeeze_zero (g := fun y : ℝ => cdf1 (μ.map Prod.snd) (y - p.2)) (fun y => cdf2_nonneg μ _ _) (fun y => ?_) ?_
        · rw [cdf1, Measure.map_apply measurable_snd measurableSet_Iic]
          exact ENNReal.toReal_mono (measure_ne_top μ _)
            (measure_mono (fun q hq => hq.2))
        · have h1 := (cdf1_tendsto_atBot (μ.map Prod.snd)).comp
            (tendsto_atBot_add_const_right _ (-p.2) tendsto_id)
          refine h1.congr fun y => ?_
          simp [cdf1, Measure.map_apply measurable_snd measurableSet_Iic, sub_eq_add_neg]
      simpa using hsnd.mul_const (esseenKernel T p.1 * esseenKernel T p.2))
  simpa [conv2] using h

lemma conv2_corner_eq_fourier (σ : Measure (ℝ × ℝ)) [IsFiniteMeasure σ]
    {T a b c d : ℝ} (hT : 0 < T) (hab : a ≤ b) (hcd : c ≤ d) :
    ((conv2 σ T b d - conv2 σ T a d - conv2 σ T b c + conv2 σ T a c : ℝ) : ℂ) =
      (1 / (2 * Real.pi) ^ 2 : ℂ) *
        ∫ q : ℝ × ℝ in Icc (-T) T ×ˢ Icc (-T) T,
          ((1 - |q.1| / T : ℝ) : ℂ) * ((1 - |q.2| / T : ℝ) : ℂ) *
            charFun2 σ q.1 q.2 * segFactor a b q.1 * segFactor c d q.2 := by
  have hrect : ∀ u v : ℝ,
      cdf2 σ (b - u) (d - v) - cdf2 σ (a - u) (d - v) -
        cdf2 σ (b - u) (c - v) + cdf2 σ (a - u) (c - v) =
      (σ (Ioc (a - u) (b - u) ×ˢ Ioc (c - v) (d - v))).toReal := by
    intro u v
    have h1 : Iic (a - u) ⊆ Iic (b - u) := Iic_subset_Iic.mpr (by linarith)
    have h2 : Iic (c - v) ⊆ Iic (d - v) := Iic_subset_Iic.mpr (by linarith)
    have hd1 : Iic (b - u) \ Iic (a - u) = Ioc (a - u) (b - u) := by ext z; simp
    have hd2 : Iic (d - v) \ Iic (c - v) = Ioc (c - v) (d - v) := by ext z; simp
    have hrow : ∀ y : ℝ, cdf2 σ (b - u) y - cdf2 σ (a - u) y =
        (σ (Ioc (a - u) (b - u) ×ˢ Iic y)).toReal := by
      intro y
      have hsub : Iic (a - u) ×ˢ Iic y ⊆ Iic (b - u) ×ˢ Iic y := prod_mono h1 Subset.rfl
      have hsd : (Iic (b - u) ×ˢ Iic y) \ (Iic (a - u) ×ˢ Iic y) =
          Ioc (a - u) (b - u) ×ˢ Iic y := by
        ext ⟨z₁, z₂⟩
        simp only [Set.mem_sdiff, mem_prod, mem_Iic, mem_Ioc, not_and_or, not_le]
        constructor
        · rintro ⟨⟨hz1, hz2⟩, h1' | h2'⟩
          · exact ⟨⟨h1', hz1⟩, hz2⟩
          · exact absurd hz2 (not_le_of_gt h2')
        · rintro ⟨⟨h1', hz1⟩, hz2⟩
          exact ⟨⟨hz1, hz2⟩, Or.inl h1'⟩
      unfold cdf2
      rw [← ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top σ _),
        ← measure_sdiff hsub (measurableSet_Iic.prod measurableSet_Iic).nullMeasurableSet
          (measure_ne_top σ _), hsd]
    have hsub2 : Ioc (a - u) (b - u) ×ˢ Iic (c - v) ⊆ Ioc (a - u) (b - u) ×ˢ Iic (d - v) :=
      prod_mono Subset.rfl h2
    have hsd2 : (Ioc (a - u) (b - u) ×ˢ Iic (d - v)) \ (Ioc (a - u) (b - u) ×ˢ Iic (c - v)) =
        Ioc (a - u) (b - u) ×ˢ Ioc (c - v) (d - v) := by
      ext ⟨z₁, z₂⟩
      simp only [Set.mem_sdiff, mem_prod, mem_Iic, mem_Ioc, not_and_or, not_le]
      constructor
      · rintro ⟨⟨hz1, hz2⟩, h1' | h2'⟩
        · rcases h1' with h1' | h1'
          · exact absurd hz1.1 h1'
          · exact absurd hz1.2 (not_le_of_gt h1')
        · exact ⟨hz1, h2', hz2⟩
      · rintro ⟨hz1, h2', hz2⟩
        exact ⟨⟨hz1, hz2⟩, Or.inr h2'⟩
    have hlhs : cdf2 σ (b - u) (d - v) - cdf2 σ (a - u) (d - v) -
        cdf2 σ (b - u) (c - v) + cdf2 σ (a - u) (c - v) =
        (cdf2 σ (b - u) (d - v) - cdf2 σ (a - u) (d - v)) -
        (cdf2 σ (b - u) (c - v) - cdf2 σ (a - u) (c - v)) := by ring
    rw [hlhs, hrow (d - v), hrow (c - v),
      ← ENNReal.toReal_sub_of_le (measure_mono hsub2) (measure_ne_top σ _),
      ← measure_sdiff hsub2 (measurableSet_Ioc.prod measurableSet_Iic).nullMeasurableSet
        (measure_ne_top σ _), hsd2]
  have hdiff_real :
      conv2 σ T b d - conv2 σ T a d - conv2 σ T b c + conv2 σ T a c =
      ∫ z : ℝ × ℝ,
        (∫ w₁ : ℝ in Ioc a b, esseenKernel T (w₁ - z.1)) *
        (∫ w₂ : ℝ in Ioc c d, esseenKernel T (w₂ - z.2)) ∂σ := by
    have hcomb : conv2 σ T b d - conv2 σ T a d - conv2 σ T b c + conv2 σ T a c =
        ∫ p : ℝ × ℝ,
          (σ (Ioc (a - p.1) (b - p.1) ×ˢ Ioc (c - p.2) (d - p.2))).toReal *
            (esseenKernel T p.1 * esseenKernel T p.2) := by
      unfold conv2
      have i1 := integrable_conv2_integrand σ hT b d
      have i2 := integrable_conv2_integrand σ hT a d
      have i3 := integrable_conv2_integrand σ hT b c
      have i4 := integrable_conv2_integrand σ hT a c
      have hs1 := integral_sub i1 i2
      have hs2 := integral_sub (i1.sub i2) i3
      have ha1 := integral_add ((i1.sub i2).sub i3) i4
      dsimp only [Pi.sub_apply, Pi.add_apply] at hs2 ha1
      rw [← hs1, ← hs2, ← ha1]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      dsimp only
      rw [← hrect p.1 p.2]; ring
    rw [hcomb]
    have hind : ∀ p : ℝ × ℝ,
        (σ (Ioc (a - p.1) (b - p.1) ×ˢ Ioc (c - p.2) (d - p.2))).toReal *
          (esseenKernel T p.1 * esseenKernel T p.2) =
        ∫ z : ℝ × ℝ, (Ioc a b ×ˢ Ioc c d).indicator
          (fun _ => esseenKernel T p.1 * esseenKernel T p.2) (z.1 + p.1, z.2 + p.2) ∂σ := by
      intro p
      have hmem : ∀ z : ℝ × ℝ, (z.1 + p.1, z.2 + p.2) ∈ Ioc a b ×ˢ Ioc c d ↔
          z ∈ Ioc (a - p.1) (b - p.1) ×ˢ Ioc (c - p.2) (d - p.2) := by
        intro z; simp only [mem_prod, mem_Ioc]; constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;>
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hfn : (fun z : ℝ × ℝ => (Ioc a b ×ˢ Ioc c d).indicator
          (fun _ => esseenKernel T p.1 * esseenKernel T p.2) (z.1 + p.1, z.2 + p.2)) =
          (Ioc (a - p.1) (b - p.1) ×ˢ Ioc (c - p.2) (d - p.2)).indicator
            (fun _ => esseenKernel T p.1 * esseenKernel T p.2) := by
        ext z; simp only [Set.indicator_apply, hmem]
      rw [hfn, integral_indicator_const _ (measurableSet_Ioc.prod measurableSet_Ioc),
        smul_eq_mul, Measure.real_def]
    simp_rw [hind]
    have hfub : Integrable (fun pz : (ℝ × ℝ) × (ℝ × ℝ) =>
        (Ioc a b ×ˢ Ioc c d).indicator
          (fun _ => esseenKernel T pz.1.1 * esseenKernel T pz.1.2)
          (pz.2.1 + pz.1.1, pz.2.2 + pz.1.2))
        (volume.prod σ) := by
      refine ((integrable_prod_esseenKernel hT).mul_prod (integrable_const (1 : ℝ))).mono' ?_ ?_
      · have hmk : Measurable (fun pz : (ℝ × ℝ) × (ℝ × ℝ) =>
            (pz.2.1 + pz.1.1, pz.2.2 + pz.1.2)) := by fun_prop
        have hkn : Measurable (fun pz : (ℝ × ℝ) × (ℝ × ℝ) =>
            esseenKernel T pz.1.1 * esseenKernel T pz.1.2) :=
          (((esseenKernel_continuous hT).comp (continuous_fst.comp continuous_fst)).mul
           ((esseenKernel_continuous hT).comp (continuous_snd.comp continuous_fst))).measurable
        exact (hkn.indicator ((measurableSet_Ioc.prod measurableSet_Ioc).preimage hmk)).aestronglyMeasurable
      · refine ae_of_all _ fun pz => ?_
        have hnn := mul_nonneg (esseenKernel_nonneg hT pz.1.1) (esseenKernel_nonneg hT pz.1.2)
        simp only [Set.indicator_apply, mul_one, Real.norm_eq_abs]
        split_ifs
        · rw [abs_of_nonneg hnn]
        · rw [abs_zero]; exact hnn
    rw [integral_integral_swap hfub]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have hsplit_p : ∀ p : ℝ × ℝ,
        (Ioc a b ×ˢ Ioc c d).indicator (fun _ => esseenKernel T p.1 * esseenKernel T p.2)
          (z.1 + p.1, z.2 + p.2) =
        (Ioc a b).indicator (fun _ => esseenKernel T p.1) (z.1 + p.1) *
        (Ioc c d).indicator (fun _ => esseenKernel T p.2) (z.2 + p.2) := by
      intro p
      simp only [Set.indicator_apply, mem_prod]
      by_cases h1 : z.1 + p.1 ∈ Ioc a b <;> by_cases h2 : z.2 + p.2 ∈ Ioc c d <;> simp [h1, h2]
    simp_rw [hsplit_p]
    change ∫ p : ℝ × ℝ,
      (Ioc a b).indicator (fun _ => esseenKernel T p.1) (z.1 + p.1) *
      (Ioc c d).indicator (fun _ => esseenKernel T p.2) (z.2 + p.2) ∂(volume.prod volume) = _
    rw [integral_prod_mul
      (f := fun u : ℝ => (Ioc a b).indicator (fun _ => esseenKernel T u) (z.1 + u))
      (g := fun v : ℝ => (Ioc c d).indicator (fun _ => esseenKernel T v) (z.2 + v))]
    congr 1
    · have := integral_add_right_eq_self (μ := volume)
        (fun w : ℝ => (Ioc a b).indicator (fun x => esseenKernel T (x - z.1)) w) z.1
      have hc : (fun u : ℝ => (Ioc a b).indicator (fun _ => esseenKernel T u) (z.1 + u)) =
          (fun u : ℝ => (Ioc a b).indicator (fun x => esseenKernel T (x - z.1)) (u + z.1)) := by
        ext u; rw [add_comm z.1 u]; simp only [Set.indicator_apply, add_sub_cancel_right]
      rw [hc, this, integral_indicator measurableSet_Ioc]
    · have := integral_add_right_eq_self (μ := volume)
        (fun w : ℝ => (Ioc c d).indicator (fun x => esseenKernel T (x - z.2)) w) z.2
      have hc : (fun u : ℝ => (Ioc c d).indicator (fun _ => esseenKernel T u) (z.2 + u)) =
          (fun u : ℝ => (Ioc c d).indicator (fun x => esseenKernel T (x - z.2)) (u + z.2)) := by
        ext u; rw [add_comm z.2 u]; simp only [Set.indicator_apply, add_sub_cancel_right]
      rw [hc, this, integral_indicator measurableSet_Ioc]
  rw [hdiff_real, ← integral_complex_ofReal]
  have hf_k1 : ∀ (x₁ x₂ z : ℝ), x₁ ≤ x₂ →
      ((∫ w : ℝ in Ioc x₁ x₂, esseenKernel T (w - z) : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ in Icc (-T) T,
          ((1 - |t| / T : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((t * z : ℝ) : ℂ)) * segFactor x₁ x₂ t := by
    intro x₁ x₂ z hx12
    rw [← integral_complex_ofReal]
    have hpt : ∀ w : ℝ, (esseenKernel T (w - z) : ℂ) =
        (1 / (2 * Real.pi) : ℂ) *
          ∫ t : ℝ in Icc (-T) T,
            ((1 - |t| / T : ℝ) : ℂ) * Complex.exp (-Complex.I * ((t * (w - z) : ℝ) : ℂ)) :=
      fun w => (esseenKernel_fourier hT (w - z)).symm
    simp_rw [hpt, integral_const_mul]
    congr 1
    have hcont : Continuous (fun p : ℝ × ℝ =>
        ((1 - |p.2| / T : ℝ) : ℂ) * Complex.exp (-Complex.I * ((p.2 * (p.1 - z) : ℝ) : ℂ))) := by
      fun_prop
    have hfub : Integrable (fun p : ℝ × ℝ =>
        ((1 - |p.2| / T : ℝ) : ℂ) * Complex.exp (-Complex.I * ((p.2 * (p.1 - z) : ℝ) : ℂ)))
        ((volume.restrict (Ioc x₁ x₂)).prod (volume.restrict (Icc (-T) T))) := by
      refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable ?_
      filter_upwards [(Measure.quasiMeasurePreserving_snd
        (μ := volume.restrict (Ioc x₁ x₂))
        (ν := volume.restrict (Icc (-T) T))).ae
        (ae_restrict_mem (μ := volume) measurableSet_Icc)] with p hp2
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        show -Complex.I * ((p.2 * (p.1 - z) : ℝ) : ℂ) = ((-(p.2 * (p.1 - z)) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one, abs_of_nonneg]
      · linarith [div_nonneg (abs_nonneg p.2) hT.le]
      · rw [sub_nonneg, div_le_one hT]; exact abs_le.mpr hp2
    rw [integral_integral_swap hfub]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    have hsp : ∀ w : ℝ,
        ((1 - |t| / T : ℝ) : ℂ) * Complex.exp (-Complex.I * ((t * (w - z) : ℝ) : ℂ)) =
        (((1 - |t| / T : ℝ) : ℂ) * Complex.exp (Complex.I * ((t * z : ℝ) : ℂ))) *
          Complex.exp (-Complex.I * ((t * w : ℝ) : ℂ)) := by
      intro w; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    simp_rw [hsp, integral_const_mul]
    rw [integral_exp_neg_mul_I x₁ x₂ t, if_pos hx12]
  have hz_eq : ∀ z : ℝ × ℝ,
      (((∫ w₁ : ℝ in Ioc a b, esseenKernel T (w₁ - z.1)) *
        (∫ w₂ : ℝ in Ioc c d, esseenKernel T (w₂ - z.2)) : ℝ) : ℂ) =
      (1 / (2 * Real.pi) ^ 2 : ℂ) *
        ∫ q : ℝ × ℝ in Icc (-T) T ×ˢ Icc (-T) T,
          ((1 - |q.1| / T : ℝ) : ℂ) * ((1 - |q.2| / T : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((q.1 * z.1 + q.2 * z.2 : ℝ) : ℂ)) *
            segFactor a b q.1 * segFactor c d q.2 := by
    intro z
    rw [Complex.ofReal_mul, hf_k1 a b z.1 hab, hf_k1 c d z.2 hcd]
    have hprod :
        ((∫ t : ℝ in Icc (-T) T,
            ((1 - |t| / T : ℝ) : ℂ) * Complex.exp (Complex.I * ((t * z.1 : ℝ) : ℂ)) *
              segFactor a b t) *
         (∫ t : ℝ in Icc (-T) T,
            ((1 - |t| / T : ℝ) : ℂ) * Complex.exp (Complex.I * ((t * z.2 : ℝ) : ℂ)) *
              segFactor c d t)) =
        ∫ q : ℝ × ℝ in Icc (-T) T ×ˢ Icc (-T) T,
          ((1 - |q.1| / T : ℝ) : ℂ) * ((1 - |q.2| / T : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((q.1 * z.1 + q.2 * z.2 : ℝ) : ℂ)) *
            segFactor a b q.1 * segFactor c d q.2 := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
        ← integral_prod_mul
          (f := fun t : ℝ => ((1 - |t| / T : ℝ) : ℂ) * Complex.exp (Complex.I * ((t * z.1 : ℝ) : ℂ)) * segFactor a b t)
          (g := fun t : ℝ => ((1 - |t| / T : ℝ) : ℂ) * Complex.exp (Complex.I * ((t * z.2 : ℝ) : ℂ)) * segFactor c d t)]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      have hexp : Complex.exp (Complex.I * ((q.1 * z.1 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((q.2 * z.2 : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((q.1 * z.1 + q.2 * z.2 : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      dsimp only
      rw [← hexp]; ring
    rw [← hprod]; ring
  simp_rw [hz_eq, integral_const_mul]
  congr 1
  have hfub2 : Integrable (fun zq : (ℝ × ℝ) × (ℝ × ℝ) =>
      ((1 - |zq.2.1| / T : ℝ) : ℂ) * ((1 - |zq.2.2| / T : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((zq.2.1 * zq.1.1 + zq.2.2 * zq.1.2 : ℝ) : ℂ)) *
        segFactor a b zq.2.1 * segFactor c d zq.2.2)
      (σ.prod (volume.restrict (Icc (-T) T ×ˢ Icc (-T) T))) := by
    have : IsFiniteMeasure (volume.restrict (Icc (-T) T ×ˢ Icc (-T) T)) :=
      ⟨by rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
    refine (integrable_const ((b - a) * (d - c))).mono' ?_ ?_
    · have hm_seg1 : Measurable (fun t : ℝ => segFactor a b t) := by
        unfold segFactor
        exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)
      have hm_seg2 : Measurable (fun t : ℝ => segFactor c d t) := by
        unfold segFactor
        exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)
      have hm : Measurable (fun zq : (ℝ × ℝ) × (ℝ × ℝ) =>
          ((1 - |zq.2.1| / T : ℝ) : ℂ) * ((1 - |zq.2.2| / T : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((zq.2.1 * zq.1.1 + zq.2.2 * zq.1.2 : ℝ) : ℂ)) *
            segFactor a b zq.2.1 * segFactor c d zq.2.2) :=
        ((((by fun_prop : Measurable (fun zq : (ℝ × ℝ) × (ℝ × ℝ) => ((1 - |zq.2.1| / T : ℝ) : ℂ))).mul
          (by fun_prop)).mul (by fun_prop)).mul
          (hm_seg1.comp (measurable_fst.comp measurable_snd))).mul
          (hm_seg2.comp (measurable_snd.comp measurable_snd))
      exact hm.aestronglyMeasurable
    · filter_upwards [(Measure.quasiMeasurePreserving_snd
        (μ := σ)
        (ν := volume.restrict (Icc (-T) T ×ˢ Icc (-T) T))).ae
        (ae_restrict_mem (μ := volume) (measurableSet_Icc.prod measurableSet_Icc))] with zq ⟨hq1, hq2⟩
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |1 - |zq.2.1| / T| ≤ 1 := by
        rw [abs_of_nonneg]
        · linarith [div_nonneg (abs_nonneg zq.2.1) hT.le]
        · rw [sub_nonneg, div_le_one hT]; exact abs_le.mpr hq1
      have h2 : |1 - |zq.2.2| / T| ≤ 1 := by
        rw [abs_of_nonneg]
        · linarith [div_nonneg (abs_nonneg zq.2.2) hT.le]
        · rw [sub_nonneg, div_le_one hT]; exact abs_le.mpr hq2
      have h3 : ‖Complex.exp (Complex.I * ((zq.2.1 * zq.1.1 + zq.2.2 * zq.1.2 : ℝ) : ℂ))‖ = 1 := by
        rw [show Complex.I * ((zq.2.1 * zq.1.1 + zq.2.2 * zq.1.2 : ℝ) : ℂ) =
          ((zq.2.1 * zq.1.1 + zq.2.2 * zq.1.2 : ℝ) : ℂ) * Complex.I by ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [h3, mul_one]
      have hs1 := norm_segFactor_le (t := zq.2.1) hab
      have hs2 := norm_segFactor_le (t := zq.2.2) hcd
      calc |1 - |zq.2.1| / T| * |1 - |zq.2.2| / T| * ‖segFactor a b zq.2.1‖ * ‖segFactor c d zq.2.2‖
          ≤ (1 * 1) * (b - a) * (d - c) :=
            mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num))
              hs1 (norm_nonneg _) (by norm_num)) hs2 (norm_nonneg _) (by linarith)
        _ = (b - a) * (d - c) := by ring
  rw [integral_integral_swap hfub2]
  refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun q _ => ?_
  have hfac : ∀ z : ℝ × ℝ,
      ((1 - |q.1| / T : ℝ) : ℂ) * ((1 - |q.2| / T : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((q.1 * z.1 + q.2 * z.2 : ℝ) : ℂ)) *
        segFactor a b q.1 * segFactor c d q.2 =
      Complex.exp (Complex.I * ((q.1 * z.1 + q.2 * z.2 : ℝ) : ℂ)) *
        (((1 - |q.1| / T : ℝ) : ℂ) * ((1 - |q.2| / T : ℝ) : ℂ) *
          segFactor a b q.1 * segFactor c d q.2) := fun z => by ring
  simp_rw [hfac, integral_mul_const]
  unfold charFun2
  ring

lemma charFun2_continuous (σ : Measure (ℝ × ℝ)) [IsFiniteMeasure σ] :
    Continuous (fun q : ℝ × ℝ => charFun2 σ q.1 q.2) :=
  continuous_of_dominated (bound := fun _ => (1 : ℝ))
    (fun q => by fun_prop)
    (fun q => ae_of_all _ fun z => by
      rw [show Complex.I * ((q.1 * z.1 + q.2 * z.2 : ℝ) : ℂ) =
        ((q.1 * z.1 + q.2 * z.2 : ℝ) : ℂ) * Complex.I by ring]
      exact (Complex.norm_exp_ofReal_mul_I _).le)
    (integrable_const 1)
    (ae_of_all _ fun z => by fun_prop)

lemma sadikova_conv2_abs_le (μ ν : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {T : ℝ} (hT : 0 < T)
    (hint2 : Integrable (fun q : ℝ × ℝ =>
        ‖sadikovaChar μ q.1 q.2 - sadikovaChar ν q.1 q.2‖ / |q.1 * q.2|)
      (volume.restrict (Icc (-T) T ×ˢ Icc (-T) T)))
    (x y : ℝ) :
    let μ₁ := μ.map Prod.fst; let μ₂ := μ.map Prod.snd
    let ν₁ := ν.map Prod.fst; let ν₂ := ν.map Prod.snd
    |(conv2 μ T x y - conv1 μ₁ T x * conv1 μ₂ T y) -
     (conv2 ν T x y - conv1 ν₁ T x * conv1 ν₂ T y)| ≤
      1 / (4 * Real.pi ^ 2) *
        ∫ q : ℝ × ℝ in Icc (-T) T ×ˢ Icc (-T) T,
          ‖sadikovaChar μ q.1 q.2 - sadikovaChar ν q.1 q.2‖ / |q.1 * q.2| := by
  intro μ₁ μ₂ ν₁ ν₂
  let σp : Measure (ℝ × ℝ) := μ + ν₁.prod ν₂
  let σm : Measure (ℝ × ℝ) := ν + μ₁.prod μ₂
  have hchar_prod : ∀ (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ] (s t : ℝ),
      charFun2 ((ρ.map Prod.fst).prod (ρ.map Prod.snd)) s t =
        charFun2 ρ s 0 * charFun2 ρ 0 t := by
    intro ρ _ s t
    unfold charFun2
    have hsplit : ∀ p : ℝ × ℝ,
        Complex.exp (Complex.I * ((s * p.1 + t * p.2 : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((s * p.1 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((t * p.2 : ℝ) : ℂ)) := by
      intro p; rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp_rw [hsplit]
    rw [integral_prod_mul
        (f := fun x : ℝ => Complex.exp (Complex.I * ((s * x : ℝ) : ℂ)))
        (g := fun y : ℝ => Complex.exp (Complex.I * ((t * y : ℝ) : ℂ))),
      integral_map measurable_fst.aemeasurable (by fun_prop),
      integral_map measurable_snd.aemeasurable (by fun_prop)]
    simp [zero_mul, add_zero, zero_add]
  have hchar_add : ∀ (ρ₁ ρ₂ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] (s t : ℝ),
      charFun2 (ρ₁ + ρ₂) s t = charFun2 ρ₁ s t + charFun2 ρ₂ s t := by
    intro ρ₁ ρ₂ _ _ s t
    unfold charFun2
    have hi : ∀ (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ],
        Integrable (fun p : ℝ × ℝ => Complex.exp (Complex.I * ((s * p.1 + t * p.2 : ℝ) : ℂ))) ρ := by
      intro ρ _
      exact (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun p => by
        rw [show Complex.I * ((s * p.1 + t * p.2 : ℝ) : ℂ) =
          ((s * p.1 + t * p.2 : ℝ) : ℂ) * Complex.I by ring]
        exact (Complex.norm_exp_ofReal_mul_I _).le)
    exact integral_add_measure (hi ρ₁) (hi ρ₂)
  have hcdf_prod : ∀ (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ] (u v : ℝ),
      cdf2 ((ρ.map Prod.fst).prod (ρ.map Prod.snd)) u v =
        cdf1 (ρ.map Prod.fst) u * cdf1 (ρ.map Prod.snd) v := by
    intro ρ _ u v
    unfold cdf2 cdf1
    rw [Measure.prod_prod, ENNReal.toReal_mul]
  have hconv_prod : ∀ (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ] (u v : ℝ),
      conv2 ((ρ.map Prod.fst).prod (ρ.map Prod.snd)) T u v =
        conv1 (ρ.map Prod.fst) T u * conv1 (ρ.map Prod.snd) T v := by
    intro ρ _ u v
    unfold conv2 conv1
    simp_rw [hcdf_prod ρ]
    have heq : (fun p : ℝ × ℝ =>
        cdf1 (ρ.map Prod.fst) (u - p.1) * cdf1 (ρ.map Prod.snd) (v - p.2) *
          (esseenKernel T p.1 * esseenKernel T p.2)) =
        (fun p : ℝ × ℝ =>
          (cdf1 (ρ.map Prod.fst) (u - p.1) * esseenKernel T p.1) *
          (cdf1 (ρ.map Prod.snd) (v - p.2) * esseenKernel T p.2)) := by ext p; ring
    rw [heq]
    exact integral_prod_mul
      (f := fun a : ℝ => cdf1 (ρ.map Prod.fst) (u - a) * esseenKernel T a)
      (g := fun b : ℝ => cdf1 (ρ.map Prod.snd) (v - b) * esseenKernel T b)
  have hconv_add : ∀ (ρ₁ ρ₂ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] (u v : ℝ),
      conv2 (ρ₁ + ρ₂) T u v = conv2 ρ₁ T u v + conv2 ρ₂ T u v := by
    intro ρ₁ ρ₂ _ _ u v
    unfold conv2
    rw [← integral_add (integrable_conv2_integrand ρ₁ hT u v) (integrable_conv2_integrand ρ₂ hT u v)]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only [Pi.add_apply]
    have hc : cdf2 (ρ₁ + ρ₂) (u - p.1) (v - p.2) =
        cdf2 ρ₁ (u - p.1) (v - p.2) + cdf2 ρ₂ (u - p.1) (v - p.2) := by
      unfold cdf2
      rw [Measure.add_apply, ENNReal.toReal_add (measure_ne_top ρ₁ _) (measure_ne_top ρ₂ _)]
    rw [hc]; ring
  let D : ℝ → ℝ → ℝ := fun u v => conv2 σp T u v - conv2 σm T u v
  have hD_eq : ∀ u v : ℝ,
      D u v = (conv2 μ T u v - conv1 μ₁ T u * conv1 μ₂ T v) -
        (conv2 ν T u v - conv1 ν₁ T u * conv1 ν₂ T v) := by
    intro u v
    change conv2 (μ + ν₁.prod ν₂) T u v - conv2 (ν + μ₁.prod μ₂) T u v = _
    rw [hconv_add, hconv_add, hconv_prod, hconv_prod]
    ring
  rw [← hD_eq x y]
  have hchar_diff : ∀ s t : ℝ,
      charFun2 σp s t - charFun2 σm s t = sadikovaChar μ s t - sadikovaChar ν s t := by
    intro s t
    change charFun2 (μ + ν₁.prod ν₂) s t - charFun2 (ν + μ₁.prod μ₂) s t = _
    rw [hchar_add, hchar_add, hchar_prod, hchar_prod]
    unfold sadikovaChar
    ring
  let H : ℝ × ℝ → ℂ := fun q =>
    ((1 - |q.1| / T : ℝ) : ℂ) * ((1 - |q.2| / T : ℝ) : ℂ) *
      (sadikovaChar μ q.1 q.2 - sadikovaChar ν q.1 q.2) /
      ((-Complex.I * (q.1 : ℂ)) * (-Complex.I * (q.2 : ℂ)))
  have hH_meas : Measurable H := by
    have hcm := charFun2_continuous μ
    have hcn := charFun2_continuous ν
    have hsm : Measurable (fun q : ℝ × ℝ => sadikovaChar μ q.1 q.2) :=
      (hcm.sub ((hcm.comp (continuous_fst.prodMk continuous_const)).mul
        (hcm.comp (continuous_const.prodMk continuous_snd)))).measurable
    have hsn : Measurable (fun q : ℝ × ℝ => sadikovaChar ν q.1 q.2) :=
      (hcn.sub ((hcn.comp (continuous_fst.prodMk continuous_const)).mul
        (hcn.comp (continuous_const.prodMk continuous_snd)))).measurable
    exact (((by fun_prop : Measurable (fun q : ℝ × ℝ => ((1 - |q.1| / T : ℝ) : ℂ))).mul
      (by fun_prop)).mul (hsm.sub hsn)).div (by fun_prop)
  let S2 : Set (ℝ × ℝ) := Icc (-T) T ×ˢ Icc (-T) T
  have : IsFiniteMeasure (volume.restrict S2) :=
    ⟨by rw [Measure.restrict_apply_univ]; simp only [S2, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
  have hH_bnd : ∀ᵐ q : ℝ × ℝ ∂(volume.restrict S2),
      ‖H q‖ ≤ ‖sadikovaChar μ q.1 q.2 - sadikovaChar ν q.1 q.2‖ / |q.1 * q.2| := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with q ⟨hq1, hq2⟩
    unfold H
    simp only [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_neg,
      Complex.norm_I, one_mul, abs_mul]
    have h1 : |1 - |q.1| / T| ≤ 1 := by
      rw [abs_of_nonneg]
      · linarith [div_nonneg (abs_nonneg q.1) hT.le]
      · rw [sub_nonneg, div_le_one hT]; exact abs_le.mpr hq1
    have h2 : |1 - |q.2| / T| ≤ 1 := by
      rw [abs_of_nonneg]
      · linarith [div_nonneg (abs_nonneg q.2) hT.le]
      · rw [sub_nonneg, div_le_one hT]; exact abs_le.mpr hq2
    gcongr
    calc |1 - |q.1| / T| * |1 - |q.2| / T| * ‖sadikovaChar μ q.1 q.2 - sadikovaChar ν q.1 q.2‖
        ≤ (1 * 1) * ‖sadikovaChar μ q.1 q.2 - sadikovaChar ν q.1 q.2‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)) (norm_nonneg _)
      _ = ‖sadikovaChar μ q.1 q.2 - sadikovaChar ν q.1 q.2‖ := by ring
  let I : ℝ → ℝ → ℂ := fun u v =>
    ∫ q : ℝ × ℝ in S2,
      H q * Complex.exp (-Complex.I * ((q.1 * u : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((q.2 * v : ℝ) : ℂ))
  have hI_int : ∀ u v : ℝ,
      Integrable (fun q : ℝ × ℝ =>
        H q * Complex.exp (-Complex.I * ((q.1 * u : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((q.2 * v : ℝ) : ℂ)))
        (volume.restrict S2) := by
    intro u v
    refine hint2.mono' ((hH_meas.mul (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards [hH_bnd] with q hq
    rw [norm_mul, norm_mul,
      show -Complex.I * ((q.1 * u : ℝ) : ℂ) = ((-(q.1 * u) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show -Complex.I * ((q.2 * v : ℝ) : ℂ) = ((-(q.2 * v) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one]
    exact hq
  have hcorner : ∀ a c : ℝ, a ≤ x → c ≤ y →
      ((D x y - D a y - D x c + D a c : ℝ) : ℂ) =
        (1 / (2 * Real.pi) ^ 2 : ℂ) * (I x y - I a y - I x c + I a c) := by
    intro a c hax hcy
    have hp := conv2_corner_eq_fourier σp hT hax hcy
    have hm := conv2_corner_eq_fourier σm hT hax hcy
    have hlhs : ((D x y - D a y - D x c + D a c : ℝ) : ℂ) =
        ((conv2 σp T x y - conv2 σp T a y - conv2 σp T x c + conv2 σp T a c : ℝ) : ℂ) -
        ((conv2 σm T x y - conv2 σm T a y - conv2 σm T x c + conv2 σm T a c : ℝ) : ℂ) := by
      simp only [D]; push_cast; ring
    rw [hlhs, hp, hm, ← mul_sub]
    congr 1
    have hi_σ : ∀ (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ],
        Integrable (fun q : ℝ × ℝ =>
          ((1 - |q.1| / T : ℝ) : ℂ) * ((1 - |q.2| / T : ℝ) : ℂ) *
            charFun2 ρ q.1 q.2 * segFactor a x q.1 * segFactor c y q.2)
          (volume.restrict S2) := by
      intro ρ _
      refine (integrable_const ((ρ univ).toReal * (x - a) * (y - c))).mono' ?_ ?_
      · have hm1 : Measurable (fun t : ℝ => segFactor a x t) := by
          unfold segFactor
          exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)
        have hm2 : Measurable (fun t : ℝ => segFactor c y t) := by
          unfold segFactor
          exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)
        have hm_a : Measurable (fun q : ℝ × ℝ => ((1 - |q.1| / T : ℝ) : ℂ)) := by fun_prop
        have hm_b : Measurable (fun q : ℝ × ℝ => ((1 - |q.2| / T : ℝ) : ℂ)) := by fun_prop
        exact ((((hm_a.mul hm_b).mul (charFun2_continuous ρ).measurable).mul
          (hm1.comp measurable_fst)).mul (hm2.comp measurable_snd)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with q ⟨hq1, hq2⟩
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1 : |1 - |q.1| / T| ≤ 1 := by
          rw [abs_of_nonneg]
          · linarith [div_nonneg (abs_nonneg q.1) hT.le]
          · rw [sub_nonneg, div_le_one hT]; exact abs_le.mpr hq1
        have h2 : |1 - |q.2| / T| ≤ 1 := by
          rw [abs_of_nonneg]
          · linarith [div_nonneg (abs_nonneg q.2) hT.le]
          · rw [sub_nonneg, div_le_one hT]; exact abs_le.mpr hq2
        have h3 : ‖charFun2 ρ q.1 q.2‖ ≤ (ρ univ).toReal := by
          calc ‖charFun2 ρ q.1 q.2‖
              ≤ ∫ p : ℝ × ℝ, ‖Complex.exp (Complex.I * ((q.1 * p.1 + q.2 * p.2 : ℝ) : ℂ))‖ ∂ρ :=
                  norm_integral_le_integral_norm _
            _ = (ρ univ).toReal := by
                  simp_rw [show ∀ p : ℝ × ℝ,
                    ‖Complex.exp (Complex.I * ((q.1 * p.1 + q.2 * p.2 : ℝ) : ℂ))‖ = 1 from
                    fun p => by
                      rw [show Complex.I * ((q.1 * p.1 + q.2 * p.2 : ℝ) : ℂ) =
                        ((q.1 * p.1 + q.2 * p.2 : ℝ) : ℂ) * Complex.I by ring]
                      exact Complex.norm_exp_ofReal_mul_I _]
                  simp [Measure.real_def]
        have hs1 := norm_segFactor_le (t := q.1) hax
        have hs2 := norm_segFactor_le (t := q.2) hcy
        have hnn_u : 0 ≤ (ρ univ).toReal := ENNReal.toReal_nonneg
        calc |1 - |q.1| / T| * |1 - |q.2| / T| * ‖charFun2 ρ q.1 q.2‖ *
                ‖segFactor a x q.1‖ * ‖segFactor c y q.2‖
            ≤ 1 * 1 * (ρ univ).toReal * (x - a) * (y - c) := by
                refine mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _)
                  (by norm_num)) h3 (norm_nonneg _) (by norm_num)) hs1 (norm_nonneg _)
                  (by linarith)) hs2 (norm_nonneg _) (mul_nonneg (by linarith) (by linarith))
          _ = (ρ univ).toReal * (x - a) * (y - c) := by ring
    rw [← integral_sub (hi_σ σp) (hi_σ σm)]
    unfold I
    have hIs1 := integral_sub (hI_int x y) (hI_int a y)
    have hIs2 := integral_sub ((hI_int x y).sub (hI_int a y)) (hI_int x c)
    have hIa1 := integral_add (((hI_int x y).sub (hI_int a y)).sub (hI_int x c)) (hI_int a c)
    dsimp only [Pi.sub_apply, Pi.add_apply] at hIs2 hIa1
    rw [← hIs1, ← hIs2, ← hIa1]
    refine integral_congr_ae ?_
    have hne1 : ∀ᵐ q : ℝ × ℝ ∂(volume.restrict S2), q.1 ≠ 0 := by
      refine ae_restrict_of_ae ?_
      rw [ae_iff]
      simp only [not_not]
      rw [Measure.volume_eq_prod,
        show {q : ℝ × ℝ | q.1 = 0} = ({0} : Set ℝ) ×ˢ univ by ext ⟨a, b⟩; simp,
        Measure.prod_prod, Real.volume_singleton, zero_mul]
    have hne2 : ∀ᵐ q : ℝ × ℝ ∂(volume.restrict S2), q.2 ≠ 0 := by
      refine ae_restrict_of_ae ?_
      rw [ae_iff]
      simp only [not_not]
      rw [Measure.volume_eq_prod,
        show {q : ℝ × ℝ | q.2 = 0} = univ ×ˢ ({0} : Set ℝ) by ext ⟨a, b⟩; simp,
        Measure.prod_prod, Real.volume_singleton, mul_zero]
    filter_upwards [hne1, hne2] with q hq1 hq2
    simp only [H, segFactor, if_neg hq1, if_neg hq2, ← hchar_diff q.1 q.2]
    ring
  have hI_tend_fst : ∀ v : ℝ, Tendsto (fun u : ℝ => I u v) atBot (𝓝 0) := by
    intro v
    let g : ℝ → ℂ := fun s => ∫ t : ℝ in Icc (-T) T,
      H (s, t) * Complex.exp (-Complex.I * ((t * v : ℝ) : ℂ))
    have hg_int : Integrable g (volume.restrict (Icc (-T) T)) := by
      have hi : Integrable (fun q : ℝ × ℝ =>
          H q * Complex.exp (-Complex.I * ((q.2 * v : ℝ) : ℂ)))
          ((volume.restrict (Icc (-T) T)).prod (volume.restrict (Icc (-T) T))) := by
        rw [Measure.prod_restrict]
        refine hint2.mono' (hH_meas.mul (by fun_prop)).aestronglyMeasurable ?_
        filter_upwards [hH_bnd] with q hq
        rw [norm_mul, show -Complex.I * ((q.2 * v : ℝ) : ℂ) = ((-(q.2 * v) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hq
      exact hi.integral_prod_left
    have hrl := tendsto_Icc_exp_neg_mul_I g hg_int
    refine hrl.congr fun u => ?_
    change ∫ s : ℝ in Icc (-T) T, g s * Complex.exp (-Complex.I * ((s * u : ℝ) : ℂ)) = I u v
    unfold I
    have heq_m : volume.restrict S2 =
        (volume.restrict (Icc (-T) T)).prod (volume.restrict (Icc (-T) T)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hi_u := hI_int u v
    rw [heq_m] at hi_u ⊢
    rw [integral_prod _ hi_u]
    refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
    simp only [g, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ => by ring
  have hI_tend_snd : ∀ u : ℝ, Tendsto (fun v : ℝ => I u v) atBot (𝓝 0) := by
    intro u
    let g : ℝ → ℂ := fun t => ∫ s : ℝ in Icc (-T) T,
      H (s, t) * Complex.exp (-Complex.I * ((s * u : ℝ) : ℂ))
    have hg_int : Integrable g (volume.restrict (Icc (-T) T)) := by
      have hi : Integrable (fun q : ℝ × ℝ =>
          H q * Complex.exp (-Complex.I * ((q.1 * u : ℝ) : ℂ)))
          ((volume.restrict (Icc (-T) T)).prod (volume.restrict (Icc (-T) T))) := by
        rw [Measure.prod_restrict]
        refine hint2.mono' (hH_meas.mul (by fun_prop)).aestronglyMeasurable ?_
        filter_upwards [hH_bnd] with q hq
        rw [norm_mul, show -Complex.I * ((q.1 * u : ℝ) : ℂ) = ((-(q.1 * u) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hq
      exact hi.integral_prod_right
    have hrl := tendsto_Icc_exp_neg_mul_I g hg_int
    refine hrl.congr fun v => ?_
    unfold I
    have heq_m : volume.restrict S2 =
        (volume.restrict (Icc (-T) T)).prod (volume.restrict (Icc (-T) T)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hi_v := hI_int u v
    rw [heq_m] at hi_v ⊢
    rw [integral_prod_symm _ hi_v]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    simp only [g, ← integral_mul_const]
  have hD_tend_fst : ∀ v : ℝ, Tendsto (fun u : ℝ => D u v) atBot (𝓝 0) := fun v => by
    simpa [D] using (conv2_tendsto_fst_atBot σp hT v).sub (conv2_tendsto_fst_atBot σm hT v)
  have hD_tend_snd : ∀ u : ℝ, Tendsto (fun v : ℝ => D u v) atBot (𝓝 0) := fun u => by
    simpa [D] using (conv2_tendsto_snd_atBot σp hT u).sub (conv2_tendsto_snd_atBot σm hT u)
  -- First send a -> -inf (for fixed c <= y)
  have hstep1 : ∀ c : ℝ, c ≤ y →
      ((D x y - D x c : ℝ) : ℂ) = (1 / (2 * Real.pi) ^ 2 : ℂ) * (I x y - I x c) := by
    intro c hcy
    have hlhs : Tendsto (fun a : ℝ => ((D x y - D a y - D x c + D a c : ℝ) : ℂ))
        atBot (𝓝 ((D x y - D x c : ℝ) : ℂ)) := by
      have h1 := (((tendsto_const_nhds (x := D x y)).sub (hD_tend_fst y)).sub
        (tendsto_const_nhds (x := D x c))).add (hD_tend_fst c)
      have h2 : Tendsto (fun a : ℝ => D x y - D a y - D x c + D a c)
          atBot (𝓝 (D x y - D x c)) := by simpa only [sub_zero, add_zero] using h1
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp h2
    have hrhs : Tendsto (fun a : ℝ => (1 / (2 * Real.pi) ^ 2 : ℂ) * (I x y - I a y - I x c + I a c))
        atBot (𝓝 ((1 / (2 * Real.pi) ^ 2 : ℂ) * (I x y - I x c))) := by
      have h1 := (((tendsto_const_nhds (x := I x y)).sub (hI_tend_fst y)).sub
        (tendsto_const_nhds (x := I x c))).add (hI_tend_fst c)
      simpa only [sub_zero, add_zero] using h1.const_mul (1 / (2 * Real.pi) ^ 2 : ℂ)
    have hev : (fun a : ℝ => ((D x y - D a y - D x c + D a c : ℝ) : ℂ)) =ᶠ[atBot]
        (fun a : ℝ => (1 / (2 * Real.pi) ^ 2 : ℂ) * (I x y - I a y - I x c + I a c)) := by
      filter_upwards [Iic_mem_atBot x] with a ha
      exact hcorner a c ha hcy
    exact tendsto_nhds_unique hlhs (hrhs.congr' hev.symm)
  -- Next send c -> -inf
  have hfinal : ((D x y : ℝ) : ℂ) = (1 / (2 * Real.pi) ^ 2 : ℂ) * I x y := by
    have hlhs : Tendsto (fun c : ℝ => ((D x y - D x c : ℝ) : ℂ)) atBot (𝓝 ((D x y : ℝ) : ℂ)) := by
      have h1 : Tendsto (fun c : ℝ => D x y - D x c) atBot (𝓝 (D x y)) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := D x y)).sub (hD_tend_snd x)
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp h1
    have hrhs : Tendsto (fun c : ℝ => (1 / (2 * Real.pi) ^ 2 : ℂ) * (I x y - I x c))
        atBot (𝓝 ((1 / (2 * Real.pi) ^ 2 : ℂ) * I x y)) := by
      have ht := ((tendsto_const_nhds (x := I x y)).sub (hI_tend_snd x)).const_mul (1 / (2 * Real.pi) ^ 2 : ℂ)
      rw [sub_zero] at ht
      exact ht
    have hev : (fun c : ℝ => ((D x y - D x c : ℝ) : ℂ)) =ᶠ[atBot]
        (fun c : ℝ => (1 / (2 * Real.pi) ^ 2 : ℂ) * (I x y - I x c)) := by
      filter_upwards [Iic_mem_atBot y] with c hc
      exact hstep1 c hc
    exact tendsto_nhds_unique hlhs (hrhs.congr' hev.symm)
  have hnorm := congrArg norm hfinal
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul] at hnorm
  rw [hnorm]
  have hc_norm : ‖(1 / (2 * Real.pi) ^ 2 : ℂ)‖ = 1 / (4 * Real.pi ^ 2) := by
    rw [show (1 / (2 * Real.pi) ^ 2 : ℂ) = ((1 / (4 * Real.pi ^ 2) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hc_norm]
  gcongr
  calc ‖I x y‖
      ≤ ∫ q : ℝ × ℝ in S2,
          ‖H q * Complex.exp (-Complex.I * ((q.1 * x : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((q.2 * y : ℝ) : ℂ))‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ q : ℝ × ℝ in S2, ‖sadikovaChar μ q.1 q.2 - sadikovaChar ν q.1 q.2‖ / |q.1 * q.2| := by
          refine integral_mono_ae (hI_int x y).norm hint2 ?_
          filter_upwards [hH_bnd] with q hq
          rw [norm_mul, norm_mul,
            show -Complex.I * ((q.1 * x : ℝ) : ℂ) = ((-(q.1 * x) : ℝ) : ℂ) * Complex.I by
              push_cast; ring,
            show -Complex.I * ((q.2 * y : ℝ) : ℂ) = ((-(q.2 * y) : ℝ) : ℂ) * Complex.I by
              push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one]
          exact hq

lemma sadikova_cdf2_bound (μ ν : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {L₁ L₂ T : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hT : 0 < T)
    (hlip1 : ∀ x x' y : ℝ, |cdf2 ν x' y - cdf2 ν x y| ≤ L₁ * |x' - x|)
    (hlip2 : ∀ x y y' : ℝ, |cdf2 ν x y' - cdf2 ν x y| ≤ L₂ * |y' - y|)
    (hint1 : Integrable (fun s : ℝ => ‖charFun2 μ s 0 - charFun2 ν s 0‖ / |s|)
      (volume.restrict (Icc (-T) T)))
    (hint2 : Integrable (fun t : ℝ => ‖charFun2 μ 0 t - charFun2 ν 0 t‖ / |t|)
      (volume.restrict (Icc (-T) T)))
    (hint12 : Integrable (fun q : ℝ × ℝ =>
        ‖sadikovaChar μ q.1 q.2 - sadikovaChar ν q.1 q.2‖ / |q.1 * q.2|)
      (volume.restrict (Icc (-T) T ×ˢ Icc (-T) T)))
    (x y : ℝ) :
    |cdf2 μ x y - cdf2 ν x y| ≤ sadikovaBound μ ν L₁ L₂ T := by
  let μ₁ := μ.map Prod.fst; let μ₂ := μ.map Prod.snd
  let ν₁ := ν.map Prod.fst; let ν₂ := ν.map Prod.snd
  have hcf_fst : ∀ (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ] (s : ℝ),
      charFun1 (ρ.map Prod.fst) s = charFun2 ρ s 0 := by
    intro ρ _ s; unfold charFun1 charFun2
    rw [integral_map measurable_fst.aemeasurable (by fun_prop)]; simp
  have hcf_snd : ∀ (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ] (t : ℝ),
      charFun1 (ρ.map Prod.snd) t = charFun2 ρ 0 t := by
    intro ρ _ t; unfold charFun1 charFun2
    rw [integral_map measurable_snd.aemeasurable (by fun_prop)]; simp
  let I₁₂ := 1 / (4 * Real.pi ^ 2) *
      ∫ q : ℝ × ℝ in Icc (-T) T ×ˢ Icc (-T) T,
        ‖sadikovaChar μ q.1 q.2 - sadikovaChar ν q.1 q.2‖ / |q.1 * q.2|
  let I₁ := 1 / (2 * Real.pi) *
      ∫ s : ℝ in Icc (-T) T, ‖charFun2 μ s 0 - charFun2 ν s 0‖ / |s|
  let I₂ := 1 / (2 * Real.pi) *
      ∫ t : ℝ in Icc (-T) T, ‖charFun2 μ 0 t - charFun2 ν 0 t‖ / |t|
  have : IsProbabilityMeasure μ₁ := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  have : IsProbabilityMeasure μ₂ := Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  have : IsProbabilityMeasure ν₁ := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  have : IsProbabilityMeasure ν₂ := Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  let M := I₁₂ + I₁ + I₂
  have hM : ∀ u v : ℝ, |conv2 μ T u v - conv2 ν T u v| ≤ M := by
    intro u v
    have hdec : conv2 μ T u v - conv2 ν T u v =
        ((conv2 μ T u v - conv1 μ₁ T u * conv1 μ₂ T v) -
         (conv2 ν T u v - conv1 ν₁ T u * conv1 ν₂ T v)) +
        (conv1 μ₁ T u - conv1 ν₁ T u) * conv1 μ₂ T v +
        conv1 ν₁ T u * (conv1 μ₂ T v - conv1 ν₂ T v) := by ring
    rw [hdec]
    have hA := sadikova_conv2_abs_le μ ν hT hint12 u v
    have hB : |conv1 μ₁ T u - conv1 ν₁ T u| ≤ I₁ := by
      simpa only [μ₁, ν₁, hcf_fst] using
        conv1_abs_le μ₁ ν₁ hT (by simpa only [μ₁, ν₁, hcf_fst] using hint1) u
    have hC : |conv1 μ₂ T v - conv1 ν₂ T v| ≤ I₂ := by
      simpa only [μ₂, ν₂, hcf_snd] using
        conv1_abs_le μ₂ ν₂ hT (by simpa only [μ₂, ν₂, hcf_snd] using hint2) v
    have hB_nn := conv1_nonneg μ₂ hT v
    have hB_le := conv1_le_one μ₂ hT v
    have hC_nn := conv1_nonneg ν₁ hT u
    have hC_le := conv1_le_one ν₁ hT u
    calc |((conv2 μ T u v - conv1 μ₁ T u * conv1 μ₂ T v) -
            (conv2 ν T u v - conv1 ν₁ T u * conv1 ν₂ T v)) +
            (conv1 μ₁ T u - conv1 ν₁ T u) * conv1 μ₂ T v +
            conv1 ν₁ T u * (conv1 μ₂ T v - conv1 ν₂ T v)|
        ≤ |((conv2 μ T u v - conv1 μ₁ T u * conv1 μ₂ T v) -
            (conv2 ν T u v - conv1 ν₁ T u * conv1 ν₂ T v)) +
            (conv1 μ₁ T u - conv1 ν₁ T u) * conv1 μ₂ T v| +
          |conv1 ν₁ T u * (conv1 μ₂ T v - conv1 ν₂ T v)| := abs_add_le _ _
      _ ≤ |(conv2 μ T u v - conv1 μ₁ T u * conv1 μ₂ T v) -
            (conv2 ν T u v - conv1 ν₁ T u * conv1 ν₂ T v)| +
          |(conv1 μ₁ T u - conv1 ν₁ T u) * conv1 μ₂ T v| +
          |conv1 ν₁ T u * (conv1 μ₂ T v - conv1 ν₂ T v)| := by
            linarith [abs_add_le ((conv2 μ T u v - conv1 μ₁ T u * conv1 μ₂ T v) -
              (conv2 ν T u v - conv1 ν₁ T u * conv1 ν₂ T v))
              ((conv1 μ₁ T u - conv1 ν₁ T u) * conv1 μ₂ T v)]
      _ ≤ I₁₂ + I₁ * 1 + 1 * I₂ := by
            rw [abs_mul, abs_of_nonneg hB_nn, abs_mul, abs_of_nonneg hC_nn]
            refine add_le_add (add_le_add hA (mul_le_mul hB hB_le hB_nn (by
              exact (abs_nonneg _).trans hB))) (mul_le_mul hC_le hC (abs_nonneg _) (by norm_num))
      _ = M := by simp only [M]; ring
  -- 2D smoothing step with a = 8 / T, α = q² ≥ 25/36, 2α - 1 ≥ 1/3
  let S : Set ℝ := Set.range (fun p : ℝ × ℝ => |cdf2 μ p.1 p.2 - cdf2 ν p.1 p.2|)
  have hSbdd : BddAbove S := ⟨2, by
    rintro _ ⟨p, rfl⟩
    calc |cdf2 μ p.1 p.2 - cdf2 ν p.1 p.2|
        ≤ cdf2 μ p.1 p.2 + cdf2 ν p.1 p.2 := by
            calc |cdf2 μ p.1 p.2 - cdf2 ν p.1 p.2| ≤ |cdf2 μ p.1 p.2| + |cdf2 ν p.1 p.2| := abs_sub _ _
              _ = _ := by rw [abs_of_nonneg (cdf2_nonneg μ _ _), abs_of_nonneg (cdf2_nonneg ν _ _)]
      _ ≤ 1 + 1 := add_le_add (by simpa using cdf2_le_univ μ p.1 p.2) (by simpa using cdf2_le_univ ν p.1 p.2)
      _ = 2 := by norm_num⟩
  have hSne : S.Nonempty := ⟨|cdf2 μ x y - cdf2 ν x y|, (x, y), rfl⟩
  let Δ := sSup S
  let a := 8 / T
  have ha : 0 < a := by positivity
  let B : Set (ℝ × ℝ) := Icc (-a) a ×ˢ Icc (-a) a
  have hBmeas : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  let q := ∫ u : ℝ in Icc (-a) a, esseenKernel T u
  have hq_lo : 5 / 6 ≤ q := esseenKernel_mass_Icc hT
  have hq_hi : q ≤ 1 :=
    (setIntegral_le_integral (integrable_esseenKernel hT) (ae_of_all _ (esseenKernel_nonneg hT))).trans_eq
      (integral_esseenKernel hT)
  let α := q ^ 2
  have hα_val : ∫ p : ℝ × ℝ in B, esseenKernel T p.1 * esseenKernel T p.2 = α := by
    change ∫ p : ℝ × ℝ in Icc (-a) a ×ˢ Icc (-a) a, esseenKernel T p.1 * esseenKernel T p.2 = q ^ 2
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_mul, sq]
  have hα_compl : ∫ p : ℝ × ℝ in Bᶜ, esseenKernel T p.1 * esseenKernel T p.2 = 1 - α := by
    have hsp := integral_add_compl hBmeas (integrable_prod_esseenKernel hT)
    rw [integral_prod_esseenKernel hT, hα_val] at hsp
    linarith
  have hα_lo : 25 / 36 ≤ α := by nlinarith
  have hα_hi : α ≤ 1 := by nlinarith
  have hΔ_bd : ∀ u v : ℝ, |cdf2 μ u v - cdf2 ν u v| ≤ Δ := fun u v => le_csSup hSbdd ⟨(u, v), rfl⟩
  have hstep : Δ ≤ 3 * M + 48 * (L₁ + L₂) / T := by
    by_contra hlt
    push Not at hlt
    set ε := (Δ - (3 * M + 48 * (L₁ + L₂) / T)) / 4 with hε_def
    have hε : 0 < ε := by linarith
    obtain ⟨_, ⟨⟨x₀, y₀⟩, rfl⟩, hxy₀⟩ := exists_lt_of_lt_csSup hSne (show Δ - ε < Δ by linarith)
    have hkern := integrable_prod_esseenKernel hT
    have hdiff_int : ∀ u v : ℝ, Integrable (fun p : ℝ × ℝ =>
        (cdf2 μ (u - p.1) (v - p.2) - cdf2 ν (u - p.1) (v - p.2)) *
          (esseenKernel T p.1 * esseenKernel T p.2)) := fun u v =>
      ((integrable_conv2_integrand μ hT u v).sub (integrable_conv2_integrand ν hT u v)).congr
        (ae_of_all _ fun p => by dsimp only [Pi.sub_apply]; ring)
    have hconv_eq : ∀ u v : ℝ, conv2 μ T u v - conv2 ν T u v =
        ∫ p : ℝ × ℝ, (cdf2 μ (u - p.1) (v - p.2) - cdf2 ν (u - p.1) (v - p.2)) *
          (esseenKernel T p.1 * esseenKernel T p.2) := fun u v => by
      unfold conv2
      rw [← integral_sub (integrable_conv2_integrand μ hT u v) (integrable_conv2_integrand ν hT u v)]
      exact integral_congr_ae (ae_of_all _ fun p => by ring)
    dsimp only at hxy₀
    have habs_cases : Δ - ε < cdf2 μ x₀ y₀ - cdf2 ν x₀ y₀ ∨ Δ - ε < cdf2 ν x₀ y₀ - cdf2 μ x₀ y₀ := by
      rcases le_or_gt 0 (cdf2 μ x₀ y₀ - cdf2 ν x₀ y₀) with h | h
      · left; rw [abs_of_nonneg h] at hxy₀; exact hxy₀
      · right; rw [abs_of_neg h] at hxy₀; linarith
    have hineq : (2 * α - 1) * Δ - α * ε - 2 * α * a * (L₁ + L₂) ≤ M := by
      rcases habs_cases with hpos | hneg
      · have hlo1 : ∀ p ∈ B,
            (Δ - ε - 2 * a * (L₁ + L₂)) * (esseenKernel T p.1 * esseenKernel T p.2) ≤
            (cdf2 μ (x₀ + a - p.1) (y₀ + a - p.2) - cdf2 ν (x₀ + a - p.1) (y₀ + a - p.2)) *
              (esseenKernel T p.1 * esseenKernel T p.2) := by
          intro p ⟨hp1, hp2⟩
          apply mul_le_mul_of_nonneg_right _
            (mul_nonneg (esseenKernel_nonneg hT p.1) (esseenKernel_nonneg hT p.2))
          have hF : cdf2 μ x₀ y₀ ≤ cdf2 μ (x₀ + a - p.1) (y₀ + a - p.2) :=
            cdf2_mono μ (by linarith [hp1.2]) (by linarith [hp2.2])
          have hG : cdf2 ν (x₀ + a - p.1) (y₀ + a - p.2) - cdf2 ν x₀ y₀ ≤ 2 * a * (L₁ + L₂) := by
            have h1 := hlip1 x₀ (x₀ + a - p.1) (y₀ + a - p.2)
            have h2 := hlip2 x₀ y₀ (y₀ + a - p.2)
            have ha1 : |(x₀ + a - p.1) - x₀| ≤ 2 * a := by
              rw [show (x₀ + a - p.1) - x₀ = a - p.1 by ring, abs_le]
              constructor <;> linarith [hp1.1, hp1.2]
            have ha2 : |(y₀ + a - p.2) - y₀| ≤ 2 * a := by
              rw [show (y₀ + a - p.2) - y₀ = a - p.2 by ring, abs_le]
              constructor <;> linarith [hp2.1, hp2.2]
            calc cdf2 ν (x₀ + a - p.1) (y₀ + a - p.2) - cdf2 ν x₀ y₀
                = (cdf2 ν (x₀ + a - p.1) (y₀ + a - p.2) - cdf2 ν x₀ (y₀ + a - p.2)) +
                  (cdf2 ν x₀ (y₀ + a - p.2) - cdf2 ν x₀ y₀) := by ring
              _ ≤ |cdf2 ν (x₀ + a - p.1) (y₀ + a - p.2) - cdf2 ν x₀ (y₀ + a - p.2)| +
                  |cdf2 ν x₀ (y₀ + a - p.2) - cdf2 ν x₀ y₀| := add_le_add (le_abs_self _) (le_abs_self _)
              _ ≤ L₁ * |(x₀ + a - p.1) - x₀| + L₂ * |(y₀ + a - p.2) - y₀| := add_le_add h1 h2
              _ ≤ L₁ * (2 * a) + L₂ * (2 * a) :=
                  add_le_add (mul_le_mul_of_nonneg_left ha1 hL₁) (mul_le_mul_of_nonneg_left ha2 hL₂)
              _ = 2 * a * (L₁ + L₂) := by ring
          linarith
        have hlo2 : ∀ p ∈ Bᶜ,
            (-Δ) * (esseenKernel T p.1 * esseenKernel T p.2) ≤
            (cdf2 μ (x₀ + a - p.1) (y₀ + a - p.2) - cdf2 ν (x₀ + a - p.1) (y₀ + a - p.2)) *
              (esseenKernel T p.1 * esseenKernel T p.2) := fun p _ =>
          mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (hΔ_bd (x₀ + a - p.1) (y₀ + a - p.2))).1])
            (mul_nonneg (esseenKernel_nonneg hT p.1) (esseenKernel_nonneg hT p.2))
        have hi1 : (Δ - ε - 2 * a * (L₁ + L₂)) * α ≤
            ∫ p : ℝ × ℝ in B,
              (cdf2 μ (x₀ + a - p.1) (y₀ + a - p.2) - cdf2 ν (x₀ + a - p.1) (y₀ + a - p.2)) *
                (esseenKernel T p.1 * esseenKernel T p.2) := by
          calc _ = ∫ p : ℝ × ℝ in B,
                  (Δ - ε - 2 * a * (L₁ + L₂)) * (esseenKernel T p.1 * esseenKernel T p.2) := by
                  rw [integral_const_mul, hα_val]
            _ ≤ _ := setIntegral_mono_on (hkern.const_mul _).integrableOn
                  (hdiff_int _ _).integrableOn hBmeas hlo1
        have hi2 : (-Δ) * (1 - α) ≤
            ∫ p : ℝ × ℝ in Bᶜ,
              (cdf2 μ (x₀ + a - p.1) (y₀ + a - p.2) - cdf2 ν (x₀ + a - p.1) (y₀ + a - p.2)) *
                (esseenKernel T p.1 * esseenKernel T p.2) := by
          calc _ = ∫ p : ℝ × ℝ in Bᶜ, (-Δ) * (esseenKernel T p.1 * esseenKernel T p.2) := by
                  rw [integral_const_mul, hα_compl]
            _ ≤ _ := setIntegral_mono_on (hkern.const_mul _).integrableOn
                  (hdiff_int _ _).integrableOn hBmeas.compl hlo2
        have hsp := integral_add_compl hBmeas (hdiff_int (x₀ + a) (y₀ + a))
        have hbd := (le_abs_self _).trans (hM (x₀ + a) (y₀ + a))
        rw [hconv_eq (x₀ + a) (y₀ + a), ← hsp] at hbd
        linarith
      · have hhi1 : ∀ p ∈ B,
            (cdf2 μ (x₀ - a - p.1) (y₀ - a - p.2) - cdf2 ν (x₀ - a - p.1) (y₀ - a - p.2)) *
              (esseenKernel T p.1 * esseenKernel T p.2) ≤
            (-(Δ - ε - 2 * a * (L₁ + L₂))) * (esseenKernel T p.1 * esseenKernel T p.2) := by
          intro p ⟨hp1, hp2⟩
          apply mul_le_mul_of_nonneg_right _
            (mul_nonneg (esseenKernel_nonneg hT p.1) (esseenKernel_nonneg hT p.2))
          have hF : cdf2 μ (x₀ - a - p.1) (y₀ - a - p.2) ≤ cdf2 μ x₀ y₀ :=
            cdf2_mono μ (by linarith [hp1.1]) (by linarith [hp2.1])
          have hG : cdf2 ν x₀ y₀ - cdf2 ν (x₀ - a - p.1) (y₀ - a - p.2) ≤ 2 * a * (L₁ + L₂) := by
            have h1 := hlip1 (x₀ - a - p.1) x₀ y₀
            have h2 := hlip2 (x₀ - a - p.1) (y₀ - a - p.2) y₀
            have ha1 : |x₀ - (x₀ - a - p.1)| ≤ 2 * a := by
              rw [show x₀ - (x₀ - a - p.1) = a + p.1 by ring, abs_le]
              constructor <;> linarith [hp1.1, hp1.2]
            have ha2 : |y₀ - (y₀ - a - p.2)| ≤ 2 * a := by
              rw [show y₀ - (y₀ - a - p.2) = a + p.2 by ring, abs_le]
              constructor <;> linarith [hp2.1, hp2.2]
            calc cdf2 ν x₀ y₀ - cdf2 ν (x₀ - a - p.1) (y₀ - a - p.2)
                = (cdf2 ν x₀ y₀ - cdf2 ν (x₀ - a - p.1) y₀) +
                  (cdf2 ν (x₀ - a - p.1) y₀ - cdf2 ν (x₀ - a - p.1) (y₀ - a - p.2)) := by ring
              _ ≤ |cdf2 ν x₀ y₀ - cdf2 ν (x₀ - a - p.1) y₀| +
                  |cdf2 ν (x₀ - a - p.1) y₀ - cdf2 ν (x₀ - a - p.1) (y₀ - a - p.2)| :=
                  add_le_add (le_abs_self _) (le_abs_self _)
              _ ≤ L₁ * |x₀ - (x₀ - a - p.1)| + L₂ * |y₀ - (y₀ - a - p.2)| := add_le_add h1 h2
              _ ≤ L₁ * (2 * a) + L₂ * (2 * a) :=
                  add_le_add (mul_le_mul_of_nonneg_left ha1 hL₁) (mul_le_mul_of_nonneg_left ha2 hL₂)
              _ = 2 * a * (L₁ + L₂) := by ring
          linarith
        have hhi2 : ∀ p ∈ Bᶜ,
            (cdf2 μ (x₀ - a - p.1) (y₀ - a - p.2) - cdf2 ν (x₀ - a - p.1) (y₀ - a - p.2)) *
              (esseenKernel T p.1 * esseenKernel T p.2) ≤
            Δ * (esseenKernel T p.1 * esseenKernel T p.2) := fun p _ =>
          mul_le_mul_of_nonneg_right (abs_le.mp (hΔ_bd _ _)).2
            (mul_nonneg (esseenKernel_nonneg hT p.1) (esseenKernel_nonneg hT p.2))
        have hi1 : ∫ p : ℝ × ℝ in B,
              (cdf2 μ (x₀ - a - p.1) (y₀ - a - p.2) - cdf2 ν (x₀ - a - p.1) (y₀ - a - p.2)) *
                (esseenKernel T p.1 * esseenKernel T p.2) ≤
            (-(Δ - ε - 2 * a * (L₁ + L₂))) * α := by
          calc _ ≤ ∫ p : ℝ × ℝ in B,
                  (-(Δ - ε - 2 * a * (L₁ + L₂))) * (esseenKernel T p.1 * esseenKernel T p.2) :=
                  setIntegral_mono_on (hdiff_int _ _).integrableOn
                    (hkern.const_mul _).integrableOn hBmeas hhi1
            _ = _ := by rw [integral_const_mul, hα_val]
        have hi2 : ∫ p : ℝ × ℝ in Bᶜ,
              (cdf2 μ (x₀ - a - p.1) (y₀ - a - p.2) - cdf2 ν (x₀ - a - p.1) (y₀ - a - p.2)) *
                (esseenKernel T p.1 * esseenKernel T p.2) ≤
            Δ * (1 - α) := by
          calc _ ≤ ∫ p : ℝ × ℝ in Bᶜ, Δ * (esseenKernel T p.1 * esseenKernel T p.2) :=
                  setIntegral_mono_on (hdiff_int _ _).integrableOn
                    (hkern.const_mul _).integrableOn hBmeas.compl hhi2
            _ = _ := by rw [integral_const_mul, hα_compl]
        have hsp := integral_add_compl hBmeas (hdiff_int (x₀ - a) (y₀ - a))
        have hbd := (neg_le_abs _).trans (hM (x₀ - a) (y₀ - a))
        rw [hconv_eq (x₀ - a) (y₀ - a), ← hsp] at hbd
        linarith
    have h2α : 1 / 3 ≤ 2 * α - 1 := by linarith
    have haL : 2 * α * a * (L₁ + L₂) ≤ 2 * a * (L₁ + L₂) := by
      have : 0 ≤ a * (L₁ + L₂) := mul_nonneg ha.le (add_nonneg hL₁ hL₂)
      nlinarith
    have h2aL : 2 * a * (L₁ + L₂) = 16 * (L₁ + L₂) / T := by simp only [a]; ring
    have hαε : α * ε ≤ ε := by nlinarith
    have hΔ_nn : 0 ≤ Δ := (abs_nonneg _).trans (hΔ_bd x y)
    have hΔ_ge : 1 / 3 * Δ ≤ (2 * α - 1) * Δ := mul_le_mul_of_nonneg_right h2α hΔ_nn
    have h16 : 16 * (L₁ + L₂) / T = 1 / 3 * (48 * (L₁ + L₂) / T) := by ring
    linarith
  calc |cdf2 μ x y - cdf2 ν x y| ≤ Δ := hΔ_bd x y
    _ ≤ 3 * M + 48 * (L₁ + L₂) / T := hstep
    _ = sadikovaBound μ ν L₁ L₂ T := by unfold sadikovaBound; simp only [M, I₁₂, I₁, I₂]; ring

/-! ### 6. Rectangle bounds (`Ioc`, `Ioo`, `Ico`, `Icc`) from CDF bounds -/

lemma four_corner_bound (F G : ℝ → ℝ → ℝ) (δ : ℝ)
    (h : ∀ x y, |F x y - G x y| ≤ δ) (a b c d : ℝ) :
    |(F b d - F a d - F b c + F a c) - (G b d - G a d - G b c + G a c)| ≤ 4 * δ := by
  have h1 := h b d; have h2 := h a d; have h3 := h b c; have h4 := h a c
  have heq : (F b d - F a d - F b c + F a c) - (G b d - G a d - G b c + G a c) =
      (F b d - G b d) - (F a d - G a d) - (F b c - G b c) + (F a c - G a c) := by ring
  rw [heq]
  rw [abs_le] at h1 h2 h3 h4 ⊢
  constructor <;> linarith

lemma quad_diff_bound (μ ν : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {δ : ℝ} (hδ : ∀ x y : ℝ, |cdf2 μ x y - cdf2 ν x y| ≤ δ) :
    (∀ x y : ℝ, |(μ (Iio x ×ˢ Iic y)).toReal - (ν (Iio x ×ˢ Iic y)).toReal| ≤ δ) ∧
    (∀ x y : ℝ, |(μ (Iic x ×ˢ Iio y)).toReal - (ν (Iic x ×ˢ Iio y)).toReal| ≤ δ) ∧
    (∀ x y : ℝ, |(μ (Iio x ×ˢ Iio y)).toReal - (ν (Iio x ×ˢ Iio y)).toReal| ≤ δ) := by
  have hlim_fst : ∀ (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ] (x y : ℝ),
      Tendsto (fun n : ℕ => cdf2 ρ (x - 1 / (n + 1 : ℝ)) y) atTop
        (𝓝 (ρ (Iio x ×ˢ Iic y)).toReal) := by
    intro ρ _ x y
    have hsub := tendsto_measure_iUnion_atTop (μ := ρ)
      (s := fun n : ℕ => Iic (x - 1 / (n + 1 : ℝ)) ×ˢ Iic y)
      (fun m n hmn => prod_mono (Iic_subset_Iic.mpr (by gcongr)) Subset.rfl)
    have hunion : (⋃ n : ℕ, Iic (x - 1 / (n + 1 : ℝ)) ×ˢ Iic y) = Iio x ×ˢ Iic y := by
      ext ⟨a, b⟩; simp only [mem_iUnion, mem_prod, mem_Iic, mem_Iio]
      constructor
      · rintro ⟨n, ha, hb⟩
        exact ⟨ha.trans_lt (by linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]), hb⟩
      · rintro ⟨ha, hb⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr ha)
        exact ⟨n, by linarith, hb⟩
    rw [hunion] at hsub
    exact (ENNReal.tendsto_toReal (measure_ne_top ρ _)).comp hsub
  have hlim_snd : ∀ (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ] (x y : ℝ),
      Tendsto (fun n : ℕ => cdf2 ρ x (y - 1 / (n + 1 : ℝ))) atTop
        (𝓝 (ρ (Iic x ×ˢ Iio y)).toReal) := by
    intro ρ _ x y
    have hsub := tendsto_measure_iUnion_atTop (μ := ρ)
      (s := fun n : ℕ => Iic x ×ˢ Iic (y - 1 / (n + 1 : ℝ)))
      (fun m n hmn => prod_mono Subset.rfl (Iic_subset_Iic.mpr (by gcongr)))
    have hunion : (⋃ n : ℕ, Iic x ×ˢ Iic (y - 1 / (n + 1 : ℝ))) = Iic x ×ˢ Iio y := by
      ext ⟨a, b⟩; simp only [mem_iUnion, mem_prod, mem_Iic, mem_Iio]
      constructor
      · rintro ⟨n, ha, hb⟩
        exact ⟨ha, hb.trans_lt (by linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity])⟩
      · rintro ⟨ha, hb⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hb)
        exact ⟨n, ha, by linarith⟩
    rw [hunion] at hsub
    exact (ENNReal.tendsto_toReal (measure_ne_top ρ _)).comp hsub
  have hlim_both : ∀ (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ] (x y : ℝ),
      Tendsto (fun n : ℕ => cdf2 ρ (x - 1 / (n + 1 : ℝ)) (y - 1 / (n + 1 : ℝ))) atTop
        (𝓝 (ρ (Iio x ×ˢ Iio y)).toReal) := by
    intro ρ _ x y
    have hsub := tendsto_measure_iUnion_atTop (μ := ρ)
      (s := fun n : ℕ => Iic (x - 1 / (n + 1 : ℝ)) ×ˢ Iic (y - 1 / (n + 1 : ℝ)))
      (fun m n hmn => prod_mono (Iic_subset_Iic.mpr (by gcongr)) (Iic_subset_Iic.mpr (by gcongr)))
    have hunion : (⋃ n : ℕ, Iic (x - 1 / (n + 1 : ℝ)) ×ˢ Iic (y - 1 / (n + 1 : ℝ))) =
        Iio x ×ˢ Iio y := by
      ext ⟨a, b⟩; simp only [mem_iUnion, mem_prod, mem_Iic, mem_Iio]
      constructor
      · rintro ⟨n, ha, hb⟩
        exact ⟨ha.trans_lt (by linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]),
               hb.trans_lt (by linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity])⟩
      · rintro ⟨ha, hb⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (sub_pos.mpr ha) (sub_pos.mpr hb))
        exact ⟨n, by linarith [min_le_left (x - a) (y - b)], by linarith [min_le_right (x - a) (y - b)]⟩
    rw [hunion] at hsub
    exact (ENNReal.tendsto_toReal (measure_ne_top ρ _)).comp hsub
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
  · exact le_of_tendsto ((hlim_fst μ x y).sub (hlim_fst ν x y)).abs
      (Eventually.of_forall fun n => hδ _ _)
  · exact le_of_tendsto ((hlim_snd μ x y).sub (hlim_snd ν x y)).abs
      (Eventually.of_forall fun n => hδ _ _)
  · exact le_of_tendsto ((hlim_both μ x y).sub (hlim_both ν x y)).abs
      (Eventually.of_forall fun n => hδ _ _)

lemma rect_measure_eq_corners (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ]
    {A₁ B₁ A₂ B₂ : Set ℝ} (h1 : A₁ ⊆ B₁) (h2 : A₂ ⊆ B₂)
    (hmA1 : MeasurableSet A₁) (hmB1 : MeasurableSet B₁)
    (hmA2 : MeasurableSet A₂) (hmB2 : MeasurableSet B₂) :
    (ρ ((B₁ \ A₁) ×ˢ (B₂ \ A₂))).toReal =
      (ρ (B₁ ×ˢ B₂)).toReal - (ρ (A₁ ×ˢ B₂)).toReal -
      (ρ (B₁ ×ˢ A₂)).toReal + (ρ (A₁ ×ˢ A₂)).toReal := by
  have hrow : ∀ S : Set ℝ, MeasurableSet S →
      (ρ ((B₁ \ A₁) ×ˢ S)).toReal = (ρ (B₁ ×ˢ S)).toReal - (ρ (A₁ ×ˢ S)).toReal := by
    intro S hmS
    have hsub : A₁ ×ˢ S ⊆ B₁ ×ˢ S := prod_mono h1 Subset.rfl
    have hsd : (B₁ ×ˢ S) \ (A₁ ×ˢ S) = (B₁ \ A₁) ×ˢ S := by
      ext ⟨u, v⟩; simp only [Set.mem_sdiff, mem_prod]; tauto
    rw [← ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top ρ _),
      ← measure_sdiff hsub (hmA1.prod hmS).nullMeasurableSet (measure_ne_top ρ _), hsd]
  have hsub2 : (B₁ \ A₁) ×ˢ A₂ ⊆ (B₁ \ A₁) ×ˢ B₂ := prod_mono Subset.rfl h2
  have hsd2 : ((B₁ \ A₁) ×ˢ B₂) \ ((B₁ \ A₁) ×ˢ A₂) = (B₁ \ A₁) ×ˢ (B₂ \ A₂) := by
    ext ⟨u, v⟩; simp only [Set.mem_sdiff, mem_prod]; tauto
  rw [← hsd2, measure_sdiff hsub2 ((hmB1.diff hmA1).prod hmA2).nullMeasurableSet (measure_ne_top ρ _),
    ENNReal.toReal_sub_of_le (measure_mono hsub2) (measure_ne_top ρ _),
    hrow B₂ hmB2, hrow A₂ hmA2]
  ring

lemma rect_bounds_from_cdf (μ ν : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {δ : ℝ} (hδ_nn : 0 ≤ δ) (hδ : ∀ x y : ℝ, |cdf2 μ x y - cdf2 ν x y| ≤ δ) :
    (∀ a b c d : ℝ, |(μ (Ioc a b ×ˢ Ioc c d)).toReal - (ν (Ioc a b ×ˢ Ioc c d)).toReal| ≤ 4 * δ) ∧
    (∀ a b c d : ℝ, |(μ (Ioo a b ×ˢ Ioo c d)).toReal - (ν (Ioo a b ×ˢ Ioo c d)).toReal| ≤ 4 * δ) ∧
    (∀ a b c d : ℝ, |(μ (Ico a b ×ˢ Ico c d)).toReal - (ν (Ico a b ×ˢ Ico c d)).toReal| ≤ 4 * δ) ∧
    (∀ a b c d : ℝ, |(μ (Icc a b ×ˢ Icc c d)).toReal - (ν (Icc a b ×ˢ Icc c d)).toReal| ≤ 4 * δ) := by
  obtain ⟨hIO_IC, hIC_IO, hIO_IO⟩ := quad_diff_bound μ ν hδ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c d
    by_cases h : a ≤ b ∧ c ≤ d
    · have heq : ∀ (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ],
          (ρ (Ioc a b ×ˢ Ioc c d)).toReal =
            cdf2 ρ b d - cdf2 ρ a d - cdf2 ρ b c + cdf2 ρ a c := fun ρ _ => by
        have hsd1 : Iic b \ Iic a = Ioc a b := by ext z; simp
        have hsd2 : Iic d \ Iic c = Ioc c d := by ext z; simp
        simpa [hsd1, hsd2, cdf2] using rect_measure_eq_corners ρ
          (Iic_subset_Iic.mpr h.1) (Iic_subset_Iic.mpr h.2)
          measurableSet_Iic measurableSet_Iic measurableSet_Iic measurableSet_Iic
      rw [heq μ, heq ν]
      exact four_corner_bound (cdf2 μ) (cdf2 ν) δ hδ a b c d
    · have hemp : Ioc a b ×ˢ Ioc c d = ∅ := by
        by_cases hab : a ≤ b
        · have hcd : ¬ c ≤ d := fun hc => h ⟨hab, hc⟩
          simp [Ioc_eq_empty_of_le (le_of_lt (not_le.mp hcd))]
        · simp [Ioc_eq_empty_of_le (le_of_lt (not_le.mp hab))]
      simp [hemp]; linarith
  · intro a b c d
    by_cases h : a < b ∧ c < d
    · have hbd : ∀ x y : ℝ,
          |(if x = b then (if y = d then (μ (Iio b ×ˢ Iio d)).toReal
                           else (μ (Iio b ×ˢ Iic y)).toReal)
            else (if y = d then (μ (Iic x ×ˢ Iio d)).toReal
                  else cdf2 μ x y)) -
           (if x = b then (if y = d then (ν (Iio b ×ˢ Iio d)).toReal
                           else (ν (Iio b ×ˢ Iic y)).toReal)
            else (if y = d then (ν (Iic x ×ˢ Iio d)).toReal
                  else cdf2 ν x y))| ≤ δ := by
        intro x y; split_ifs
        · exact hIO_IO b d
        · exact hIO_IC b y
        · exact hIC_IO x d
        · exact hδ x y
      have heq : ∀ (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ],
          (ρ (Ioo a b ×ˢ Ioo c d)).toReal =
            (ρ (Iio b ×ˢ Iio d)).toReal - (ρ (Iic a ×ˢ Iio d)).toReal -
            (ρ (Iio b ×ˢ Iic c)).toReal + (ρ (Iic a ×ˢ Iic c)).toReal := fun ρ _ => by
        have hsd1 : Iio b \ Iic a = Ioo a b := by ext z; simp
        have hsd2 : Iio d \ Iic c = Ioo c d := by ext z; simp
        simpa [hsd1, hsd2] using rect_measure_eq_corners ρ
          (Iic_subset_Iio.mpr h.1) (Iic_subset_Iio.mpr h.2)
          measurableSet_Iic measurableSet_Iio measurableSet_Iic measurableSet_Iio
      rw [heq μ, heq ν]
      have h1 := hIO_IO b d; have h2 := hIC_IO a d; have h3 := hIO_IC b c; have h4 := hδ a c
      unfold cdf2 at h4
      rw [abs_le] at h1 h2 h3 h4 ⊢
      constructor <;> linarith
    · have hemp : Ioo a b ×ˢ Ioo c d = ∅ := by
        by_cases hab : a < b
        · have hcd : ¬ c < d := fun hc => h ⟨hab, hc⟩
          simp [Ioo_eq_empty hcd]
        · simp [Ioo_eq_empty hab]
      simp [hemp]; linarith
  · intro a b c d
    by_cases h : a ≤ b ∧ c ≤ d
    · have heq : ∀ (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ],
          (ρ (Ico a b ×ˢ Ico c d)).toReal =
            (ρ (Iio b ×ˢ Iio d)).toReal - (ρ (Iio a ×ˢ Iio d)).toReal -
            (ρ (Iio b ×ˢ Iio c)).toReal + (ρ (Iio a ×ˢ Iio c)).toReal := fun ρ _ => by
        have hsd1 : Iio b \ Iio a = Ico a b := by ext z; simp
        have hsd2 : Iio d \ Iio c = Ico c d := by ext z; simp
        simpa [hsd1, hsd2] using rect_measure_eq_corners ρ
          (Iio_subset_Iio h.1) (Iio_subset_Iio h.2)
          measurableSet_Iio measurableSet_Iio measurableSet_Iio measurableSet_Iio
      rw [heq μ, heq ν]
      exact four_corner_bound
        (fun x y => (μ (Iio x ×ˢ Iio y)).toReal) (fun x y => (ν (Iio x ×ˢ Iio y)).toReal)
        δ hIO_IO a b c d
    · have hemp : Ico a b ×ˢ Ico c d = ∅ := by
        by_cases hab : a ≤ b
        · have hcd : ¬ c ≤ d := fun hc => h ⟨hab, hc⟩
          simp [Ico_eq_empty (by linarith : ¬ c < d)]
        · simp [Ico_eq_empty (by linarith : ¬ a < b)]
      simp [hemp]; linarith
  · intro a b c d
    by_cases h : a ≤ b ∧ c ≤ d
    · have heq : ∀ (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ],
          (ρ (Icc a b ×ˢ Icc c d)).toReal =
            (ρ (Iic b ×ˢ Iic d)).toReal - (ρ (Iio a ×ˢ Iic d)).toReal -
            (ρ (Iic b ×ˢ Iio c)).toReal + (ρ (Iio a ×ˢ Iio c)).toReal := fun ρ _ => by
        have hsd1 : Iic b \ Iio a = Icc a b := by ext z; simp
        have hsd2 : Iic d \ Iio c = Icc c d := by ext z; simp
        simpa [hsd1, hsd2] using rect_measure_eq_corners ρ
          (Iio_subset_Iic_self.trans (Iic_subset_Iic.mpr h.1))
          (Iio_subset_Iic_self.trans (Iic_subset_Iic.mpr h.2))
          measurableSet_Iio measurableSet_Iic measurableSet_Iio measurableSet_Iic
      rw [heq μ, heq ν]
      have h1 := hδ b d; have h2 := hIO_IC a d; have h3 := hIC_IO b c; have h4 := hIO_IO a c
      unfold cdf2 at h1
      rw [abs_le] at h1 h2 h3 h4 ⊢
      constructor <;> linarith
    · have hemp : Icc a b ×ˢ Icc c d = ∅ := by
        by_cases hab : a ≤ b
        · have hcd : ¬ c ≤ d := fun hc => h ⟨hab, hc⟩
          simp [Icc_eq_empty hcd]
        · simp [Icc_eq_empty hab]
      simp [hemp]; linarith

/-! ### 7. Automatic integrability under finite second moments -/

lemma integrable_abs_of_sq (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    {f : ℝ × ℝ → ℝ} (hf : Integrable (fun p => f p ^ 2) μ)
    (hm : Measurable f) : Integrable (fun p => |f p|) μ := by
  refine ((integrable_const (1 : ℝ)).add hf).mono' hm.abs.aestronglyMeasurable ?_
  refine ae_of_all _ fun p => ?_
  rw [Real.norm_eq_abs, abs_abs]
  change |f p| ≤ 1 + f p ^ 2
  nlinarith [sq_nonneg (|f p| - 1), sq_abs (f p)]

lemma sadikova_integrable_of_sq (μ ν : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {T : ℝ} (_hT : 0 < T)
    (hμ1 : Integrable (fun p : ℝ × ℝ => p.1 ^ 2) μ)
    (hμ2 : Integrable (fun p : ℝ × ℝ => p.2 ^ 2) μ)
    (hν1 : Integrable (fun p : ℝ × ℝ => p.1 ^ 2) ν)
    (hν2 : Integrable (fun p : ℝ × ℝ => p.2 ^ 2) ν) :
    Integrable (fun s : ℝ => ‖charFun2 μ s 0 - charFun2 ν s 0‖ / |s|)
      (volume.restrict (Icc (-T) T)) ∧
    Integrable (fun t : ℝ => ‖charFun2 μ 0 t - charFun2 ν 0 t‖ / |t|)
      (volume.restrict (Icc (-T) T)) ∧
    Integrable (fun q : ℝ × ℝ =>
        ‖sadikovaChar μ q.1 q.2 - sadikovaChar ν q.1 q.2‖ / |q.1 * q.2|)
      (volume.restrict (Icc (-T) T ×ˢ Icc (-T) T)) := by
  have hμ1a := integrable_abs_of_sq μ hμ1 measurable_fst
  have hμ2a := integrable_abs_of_sq μ hμ2 measurable_snd
  have hν1a := integrable_abs_of_sq ν hν1 measurable_fst
  have hν2a := integrable_abs_of_sq ν hν2 measurable_snd
  have hcf_exp_int : ∀ (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ] (s t : ℝ),
      Integrable (fun p : ℝ × ℝ => Complex.exp (Complex.I * ((s * p.1 + t * p.2 : ℝ) : ℂ))) ρ := by
    intro ρ _ s t
    exact (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun p => by
      rw [show Complex.I * ((s * p.1 + t * p.2 : ℝ) : ℂ) =
        ((s * p.1 + t * p.2 : ℝ) : ℂ) * Complex.I by ring]
      exact (Complex.norm_exp_ofReal_mul_I _).le)
  have hcf_sub_one : ∀ (ρ : Measure (ℝ × ℝ)) [IsProbabilityMeasure ρ]
      {f : ℝ × ℝ → ℝ} (hf : Integrable (fun p => |f p|) ρ) (hm : Measurable f) (u : ℝ),
      ‖(∫ p : ℝ × ℝ, Complex.exp (Complex.I * ((u * f p : ℝ) : ℂ)) ∂ρ) - 1‖ ≤
        |u| * ∫ p : ℝ × ℝ, |f p| ∂ρ := by
    intro ρ _ f hf hm u
    have h1 : (1 : ℂ) = ∫ _p : ℝ × ℝ, (1 : ℂ) ∂ρ := by simp
    rw [h1, ← integral_sub ((integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun p => by
      rw [show Complex.I * ((u * f p : ℝ) : ℂ) = ((u * f p : ℝ) : ℂ) * Complex.I by ring]
      exact (Complex.norm_exp_ofReal_mul_I _).le)) (integrable_const (1 : ℂ))]
    calc ‖∫ p : ℝ × ℝ, (Complex.exp (Complex.I * ((u * f p : ℝ) : ℂ)) - 1) ∂ρ‖
        ≤ ∫ p : ℝ × ℝ, ‖Complex.exp (Complex.I * ((u * f p : ℝ) : ℂ)) - 1‖ ∂ρ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ p : ℝ × ℝ, |u| * |f p| ∂ρ := by
            refine integral_mono ?_ (hf.const_mul |u|) fun p => ?_
            · exact (hf.const_mul |u|).mono' (by fun_prop) (ae_of_all _ fun p => by
                rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
                simpa [Real.norm_eq_abs, abs_mul] using
                  Real.norm_exp_I_mul_ofReal_sub_one_le (x := u * f p))
            · simpa [Real.norm_eq_abs, abs_mul] using
                Real.norm_exp_I_mul_ofReal_sub_one_le (x := u * f p)
      _ = |u| * ∫ p : ℝ × ℝ, |f p| ∂ρ := integral_const_mul _ _
  have hsad_bnd : ∀ (ρ : Measure (ℝ × ℝ)) [IsProbabilityMeasure ρ]
      (h1 : Integrable (fun p : ℝ × ℝ => p.1 ^ 2) ρ)
      (h2 : Integrable (fun p : ℝ × ℝ => p.2 ^ 2) ρ) (s t : ℝ),
      ‖sadikovaChar ρ s t‖ ≤
        |s * t| * ((∫ p, (p.1 ^ 2 + p.2 ^ 2) / 2 ∂ρ) +
          (∫ p, |p.1| ∂ρ) * (∫ p, |p.2| ∂ρ) +
          (∫ p, |p.1| ∂ρ) * (∫ p, |p.2| ∂ρ) +
          (∫ p, |p.1| ∂ρ) * (∫ p, |p.2| ∂ρ)) := by
    intro ρ _ h1 h2 s t
    have h1a := integrable_abs_of_sq ρ h1 measurable_fst
    have h2a := integrable_abs_of_sq ρ h2 measurable_snd
    let c1 := charFun2 ρ s 0
    let c2 := charFun2 ρ 0 t
    have he1 := hcf_exp_int ρ s 0
    have he2 := hcf_exp_int ρ 0 t
    have he12 := hcf_exp_int ρ s t
    have hcov : sadikovaChar ρ s t =
        ∫ p : ℝ × ℝ,
          (Complex.exp (Complex.I * ((s * p.1 : ℝ) : ℂ)) - c1) *
          (Complex.exp (Complex.I * ((t * p.2 : ℝ) : ℂ)) - c2) ∂ρ := by
      have hexp : ∀ p : ℝ × ℝ,
          (Complex.exp (Complex.I * ((s * p.1 : ℝ) : ℂ)) - c1) *
          (Complex.exp (Complex.I * ((t * p.2 : ℝ) : ℂ)) - c2) =
          Complex.exp (Complex.I * ((s * p.1 + t * p.2 : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((s * p.1 : ℝ) : ℂ)) * c2 -
          c1 * Complex.exp (Complex.I * ((t * p.2 : ℝ) : ℂ)) + c1 * c2 := by
        intro p
        have hm : Complex.exp (Complex.I * ((s * p.1 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((t * p.2 : ℝ) : ℂ)) =
            Complex.exp (Complex.I * ((s * p.1 + t * p.2 : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        linear_combination hm
      simp_rw [hexp]
      have h1' : Integrable (fun p : ℝ × ℝ => Complex.exp (Complex.I * ((s * p.1 : ℝ) : ℂ))) ρ := by
        simpa using he1
      have h2' : Integrable (fun p : ℝ × ℝ => Complex.exp (Complex.I * ((t * p.2 : ℝ) : ℂ))) ρ := by
        simpa using he2
      have ha1 := integral_add ((he12.sub (h1'.mul_const c2)).sub (h2'.const_mul c1)) (integrable_const (c1 * c2))
      have hs1 := integral_sub (he12.sub (h1'.mul_const c2)) (h2'.const_mul c1)
      have hs2 := integral_sub he12 (h1'.mul_const c2)
      dsimp only [Pi.sub_apply, Pi.add_apply] at ha1 hs1
      rw [ha1, hs1, hs2, integral_mul_const, integral_const_mul, integral_const]
      simp only [probReal_univ, one_smul]
      have h1eq : ∫ a : ℝ × ℝ, Complex.exp (Complex.I * ↑(s * a.1)) ∂ρ = c1 := by
        simp [c1, charFun2]
      have h2eq : ∫ a : ℝ × ℝ, Complex.exp (Complex.I * ↑(t * a.2)) ∂ρ = c2 := by
        simp [c2, charFun2]
      rw [h1eq, h2eq]
      change sadikovaChar ρ s t = charFun2 ρ s t - c1 * c2 - c1 * c2 + c1 * c2
      unfold sadikovaChar
      simp only [c1, c2]
      ring
    rw [hcov]
    have h1_c : ‖c1 - 1‖ ≤ |s| * ∫ p, |p.1| ∂ρ := by
      simpa [c1, charFun2] using hcf_sub_one ρ h1a measurable_fst s
    have h2_c : ‖c2 - 1‖ ≤ |t| * ∫ p, |p.2| ∂ρ := by
      simpa [c2, charFun2] using hcf_sub_one ρ h2a measurable_snd t
    let m1 := ∫ p, |p.1| ∂ρ
    let m2 := ∫ p, |p.2| ∂ρ
    have hm1_nn : 0 ≤ m1 := integral_nonneg fun p => abs_nonneg _
    have hm2_nn : 0 ≤ m2 := integral_nonneg fun p => abs_nonneg _
    have hdom_int : Integrable (fun p : ℝ × ℝ =>
        (p.1 ^ 2 + p.2 ^ 2) / 2 + |p.1| * m2 + m1 * |p.2| + m1 * m2) ρ :=
      ((((h1.add h2).div_const 2).add (h1a.mul_const m2)).add (h2a.const_mul m1)).add
        (integrable_const _)
    have hpt : ∀ p : ℝ × ℝ,
        ‖(Complex.exp (Complex.I * ((s * p.1 : ℝ) : ℂ)) - c1) *
         (Complex.exp (Complex.I * ((t * p.2 : ℝ) : ℂ)) - c2)‖ ≤
        |s * t| * ((p.1 ^ 2 + p.2 ^ 2) / 2 + |p.1| * m2 + m1 * |p.2| + m1 * m2) := by
      intro p
      have hb1 : ‖Complex.exp (Complex.I * ((s * p.1 : ℝ) : ℂ)) - c1‖ ≤ |s| * (|p.1| + m1) := by
        rw [show Complex.exp (Complex.I * ((s * p.1 : ℝ) : ℂ)) - c1 =
          (Complex.exp (Complex.I * ((s * p.1 : ℝ) : ℂ)) - 1) - (c1 - 1) by ring]
        calc ‖(Complex.exp (Complex.I * ((s * p.1 : ℝ) : ℂ)) - 1) - (c1 - 1)‖
            ≤ ‖Complex.exp (Complex.I * ((s * p.1 : ℝ) : ℂ)) - 1‖ + ‖c1 - 1‖ := by
                simpa using norm_sub_le (Complex.exp (Complex.I * ((s * p.1 : ℝ) : ℂ)) - 1) (c1 - 1)
          _ ≤ |s| * |p.1| + |s| * m1 := add_le_add
                (by simpa [Real.norm_eq_abs, abs_mul] using
                  Real.norm_exp_I_mul_ofReal_sub_one_le (x := s * p.1)) h1_c
          _ = |s| * (|p.1| + m1) := by ring
      have hb2 : ‖Complex.exp (Complex.I * ((t * p.2 : ℝ) : ℂ)) - c2‖ ≤ |t| * (|p.2| + m2) := by
        rw [show Complex.exp (Complex.I * ((t * p.2 : ℝ) : ℂ)) - c2 =
          (Complex.exp (Complex.I * ((t * p.2 : ℝ) : ℂ)) - 1) - (c2 - 1) by ring]
        calc ‖(Complex.exp (Complex.I * ((t * p.2 : ℝ) : ℂ)) - 1) - (c2 - 1)‖
            ≤ ‖Complex.exp (Complex.I * ((t * p.2 : ℝ) : ℂ)) - 1‖ + ‖c2 - 1‖ := by
                simpa using norm_sub_le (Complex.exp (Complex.I * ((t * p.2 : ℝ) : ℂ)) - 1) (c2 - 1)
          _ ≤ |t| * |p.2| + |t| * m2 := add_le_add
                (by simpa [Real.norm_eq_abs, abs_mul] using
                  Real.norm_exp_I_mul_ofReal_sub_one_le (x := t * p.2)) h2_c
          _ = |t| * (|p.2| + m2) := by ring
      rw [norm_mul, abs_mul]
      calc _ ≤ (|s| * (|p.1| + m1)) * (|t| * (|p.2| + m2)) :=
              mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)
        _ = |s| * |t| * (|p.1| * |p.2| + |p.1| * m2 + m1 * |p.2| + m1 * m2) := by ring
        _ ≤ |s| * |t| * ((p.1 ^ 2 + p.2 ^ 2) / 2 + |p.1| * m2 + m1 * |p.2| + m1 * m2) := by
              gcongr
              nlinarith [sq_nonneg (|p.1| - |p.2|), sq_abs p.1, sq_abs p.2]
    calc ‖∫ p : ℝ × ℝ, _ ∂ρ‖
        ≤ ∫ p : ℝ × ℝ, ‖(Complex.exp (Complex.I * ((s * p.1 : ℝ) : ℂ)) - c1) *
            (Complex.exp (Complex.I * ((t * p.2 : ℝ) : ℂ)) - c2)‖ ∂ρ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ p : ℝ × ℝ, |s * t| * ((p.1 ^ 2 + p.2 ^ 2) / 2 + |p.1| * m2 + m1 * |p.2| + m1 * m2) ∂ρ :=
            integral_mono ((hdom_int.const_mul |s * t|).mono' (by fun_prop) (ae_of_all _ fun p => by
              rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hpt p))
              (hdom_int.const_mul |s * t|) hpt
      _ = |s * t| * ((∫ p, (p.1 ^ 2 + p.2 ^ 2) / 2 ∂ρ) + m1 * m2 + m1 * m2 + m1 * m2) := by
            have ha1 := integral_add ((((h1.add h2).div_const 2).add (h1a.mul_const m2)).add (h2a.const_mul m1))
              (integrable_const (m1 * m2))
            have ha2 := integral_add (((h1.add h2).div_const 2).add (h1a.mul_const m2)) (h2a.const_mul m1)
            have ha3 := integral_add ((h1.add h2).div_const 2) (h1a.mul_const m2)
            dsimp only [Pi.add_apply] at ha1 ha2 ha3
            rw [integral_const_mul, ha1, ha2, ha3, integral_mul_const, integral_const_mul, integral_const]
            simp only [probReal_univ, one_smul, m1, m2]
  have hcm := charFun2_continuous μ
  have hcn := charFun2_continuous ν
  refine ⟨?_, ?_, ?_⟩
  · let C := (∫ p, |p.1| ∂μ) + (∫ p, |p.1| ∂ν)
    refine (integrable_const C).mono'
      (((hcm.comp (continuous_id.prodMk continuous_const)).sub
        (hcn.comp (continuous_id.prodMk continuous_const))).norm.measurable.div continuous_abs.measurable).aestronglyMeasurable ?_
    refine ae_of_all _ fun s => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (abs_nonneg _))]
    by_cases hs : s = 0
    · subst hs
      simp only [abs_zero, div_zero]
      exact add_nonneg (integral_nonneg fun p : ℝ × ℝ => abs_nonneg p.1)
        (integral_nonneg fun p : ℝ × ℝ => abs_nonneg p.1)
    · rw [div_le_iff₀ (abs_pos.mpr hs)]
      calc ‖charFun2 μ s 0 - charFun2 ν s 0‖
          = ‖(charFun2 μ s 0 - 1) - (charFun2 ν s 0 - 1)‖ := by ring_nf
        _ ≤ ‖charFun2 μ s 0 - 1‖ + ‖charFun2 ν s 0 - 1‖ := norm_sub_le _ _
        _ ≤ |s| * (∫ p, |p.1| ∂μ) + |s| * (∫ p, |p.1| ∂ν) := add_le_add
              (by simpa [charFun2] using hcf_sub_one μ hμ1a measurable_fst s)
              (by simpa [charFun2] using hcf_sub_one ν hν1a measurable_fst s)
        _ = C * |s| := by ring
  · let C := (∫ p, |p.2| ∂μ) + (∫ p, |p.2| ∂ν)
    refine (integrable_const C).mono'
      (((hcm.comp (continuous_const.prodMk continuous_id)).sub
        (hcn.comp (continuous_const.prodMk continuous_id))).norm.measurable.div continuous_abs.measurable).aestronglyMeasurable ?_
    refine ae_of_all _ fun t => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (abs_nonneg _))]
    by_cases ht : t = 0
    · subst ht
      simp only [abs_zero, div_zero]
      exact add_nonneg (integral_nonneg fun p : ℝ × ℝ => abs_nonneg p.2)
        (integral_nonneg fun p : ℝ × ℝ => abs_nonneg p.2)
    · rw [div_le_iff₀ (abs_pos.mpr ht)]
      calc ‖charFun2 μ 0 t - charFun2 ν 0 t‖
          = ‖(charFun2 μ 0 t - 1) - (charFun2 ν 0 t - 1)‖ := by ring_nf
        _ ≤ ‖charFun2 μ 0 t - 1‖ + ‖charFun2 ν 0 t - 1‖ := norm_sub_le _ _
        _ ≤ |t| * (∫ p, |p.2| ∂μ) + |t| * (∫ p, |p.2| ∂ν) := add_le_add
              (by simpa [charFun2] using hcf_sub_one μ hμ2a measurable_snd t)
              (by simpa [charFun2] using hcf_sub_one ν hν2a measurable_snd t)
        _ = C * |t| := by ring
  · let Cμ := (∫ p, (p.1 ^ 2 + p.2 ^ 2) / 2 ∂μ) +
        (∫ p, |p.1| ∂μ) * (∫ p, |p.2| ∂μ) +
        (∫ p, |p.1| ∂μ) * (∫ p, |p.2| ∂μ) +
        (∫ p, |p.1| ∂μ) * (∫ p, |p.2| ∂μ)
    let Cν := (∫ p, (p.1 ^ 2 + p.2 ^ 2) / 2 ∂ν) +
        (∫ p, |p.1| ∂ν) * (∫ p, |p.2| ∂ν) +
        (∫ p, |p.1| ∂ν) * (∫ p, |p.2| ∂ν) +
        (∫ p, |p.1| ∂ν) * (∫ p, |p.2| ∂ν)
    let C := Cμ + Cν
    have hsm : Measurable (fun q : ℝ × ℝ => sadikovaChar μ q.1 q.2) :=
      (hcm.sub ((hcm.comp (continuous_fst.prodMk continuous_const)).mul
        (hcm.comp (continuous_const.prodMk continuous_snd)))).measurable
    have hsn : Measurable (fun q : ℝ × ℝ => sadikovaChar ν q.1 q.2) :=
      (hcn.sub ((hcn.comp (continuous_fst.prodMk continuous_const)).mul
        (hcn.comp (continuous_const.prodMk continuous_snd)))).measurable
    have hCnn : 0 ≤ C := by
      have : ∀ (ρ : Measure (ℝ × ℝ)),
          0 ≤ (∫ p, (p.1 ^ 2 + p.2 ^ 2) / 2 ∂ρ) +
              (∫ p, |p.1| ∂ρ) * (∫ p, |p.2| ∂ρ) +
              (∫ p, |p.1| ∂ρ) * (∫ p, |p.2| ∂ρ) +
              (∫ p, |p.1| ∂ρ) * (∫ p, |p.2| ∂ρ) := fun ρ => by
        have hsq : 0 ≤ ∫ p, (p.1 ^ 2 + p.2 ^ 2) / 2 ∂ρ := integral_nonneg fun p => by positivity
        have hm1 : 0 ≤ ∫ p : ℝ × ℝ, |p.1| ∂ρ := integral_nonneg fun p => abs_nonneg p.1
        have hm2 : 0 ≤ ∫ p : ℝ × ℝ, |p.2| ∂ρ := integral_nonneg fun p => abs_nonneg p.2
        have hm := mul_nonneg hm1 hm2
        linarith
      exact add_nonneg (this μ) (this ν)
    have : IsFiniteMeasure (volume.restrict (Icc (-T) T ×ˢ Icc (-T) T)) :=
      ⟨by rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
    refine (integrable_const C).mono'
      ((hsm.sub hsn).norm.div (continuous_abs.comp (continuous_fst.mul continuous_snd)).measurable).aestronglyMeasurable ?_
    refine ae_of_all _ fun q => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (abs_nonneg _))]
    by_cases hq : q.1 * q.2 = 0
    · rw [hq, abs_zero, div_zero]; exact hCnn
    · rw [div_le_iff₀ (abs_pos.mpr hq)]
      calc ‖sadikovaChar μ q.1 q.2 - sadikovaChar ν q.1 q.2‖
          ≤ ‖sadikovaChar μ q.1 q.2‖ + ‖sadikovaChar ν q.1 q.2‖ := norm_sub_le _ _
        _ ≤ |q.1 * q.2| * Cμ + |q.1 * q.2| * Cν :=
            add_le_add (hsad_bnd μ hμ1 hμ2 q.1 q.2) (hsad_bnd ν hν1 hν2 q.1 q.2)
        _ = C * |q.1 * q.2| := by ring

end OMA.P_mo_110960_c2

theorem OMA.solution : type_of% @OMA.S_mo_110960_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F G δ h a b c d
    exact OMA.P_mo_110960_c2.four_corner_bound F G δ h a b c d
  · intro μ ν _ _ L T hL hT hlip hint x
    exact OMA.P_mo_110960_c2.esseen_1d μ ν hL hT hlip hint x
  · intro μ ν _ _ L₁ L₂ T hL₁ hL₂ hT hlip1 hlip2 h1 h2 h12
    have hcdf : ∀ x y : ℝ,
        |OMA.S_mo_110960_c2.cdf2 μ x y - OMA.S_mo_110960_c2.cdf2 ν x y| ≤
          OMA.S_mo_110960_c2.sadikovaBound μ ν L₁ L₂ T := fun x y =>
      OMA.P_mo_110960_c2.sadikova_cdf2_bound μ ν hL₁ hL₂ hT hlip1 hlip2 h1 h2 h12 x y
    have hBnn : 0 ≤ OMA.S_mo_110960_c2.sadikovaBound μ ν L₁ L₂ T :=
      (abs_nonneg _).trans (hcdf 0 0)
    obtain ⟨hIoc, hIoo, hIco, hIcc⟩ := OMA.P_mo_110960_c2.rect_bounds_from_cdf μ ν hBnn hcdf
    exact ⟨hcdf, hIoc, hIoo, hIco, hIcc⟩
  · intro μ ν _ _ L₁ L₂ T hL₁ hL₂ hT hlip1 hlip2 hμ1 hμ2 hν1 hν2
    obtain ⟨h1, h2, h12⟩ := OMA.P_mo_110960_c2.sadikova_integrable_of_sq μ ν hT hμ1 hμ2 hν1 hν2
    have hcdf : ∀ x y : ℝ,
        |OMA.S_mo_110960_c2.cdf2 μ x y - OMA.S_mo_110960_c2.cdf2 ν x y| ≤
          OMA.S_mo_110960_c2.sadikovaBound μ ν L₁ L₂ T := fun x y =>
      OMA.P_mo_110960_c2.sadikova_cdf2_bound μ ν hL₁ hL₂ hT hlip1 hlip2 h1 h2 h12 x y
    have hBnn : 0 ≤ OMA.S_mo_110960_c2.sadikovaBound μ ν L₁ L₂ T :=
      (abs_nonneg _).trans (hcdf 0 0)
    obtain ⟨hIoc, _, _, _⟩ := OMA.P_mo_110960_c2.rect_bounds_from_cdf μ ν hBnn hcdf
    exact ⟨h1, h2, h12, hcdf, hIoc⟩
